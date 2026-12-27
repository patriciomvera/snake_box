import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s688759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980418765) (lf 90117) (lf 90117)) (node (lf 122608365592727) (lf 3277079) (lf 122608365592727) (lf 122608365592727)) (lf 8254906427) (lf 712789)) (node (node (lf 79791760605869319544422404) (lf 68727597867061) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981128999046) (lf 3440961) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200551866527) (lf 103972048137830297584173080)) (node (node (lf 918813498284261508) (lf 13946306041455445885018) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026049777679) (lf 3473761) (lf 61026049777679) (lf 61026049777679)) (lf 12027736550504854511622) (lf 1135028616763703500)) (node (node (lf 30238247673863) (lf 70926889590881) (lf 30238247673863) (lf 30238247673863)) (node (lf 16443220149) (lf 1245208) (lf 16443220149) (lf 16443220149)) (lf 1495245658989821964) (lf 7047258181))) (node (node (node (lf 10000343173) (lf 62129856700463) (lf 10000343173) (lf 10000343173)) (node (lf 532505) (lf 3260709) (lf 532505) (lf 532505)) (lf 35738222026797) (lf 102762974726248130400518164)) (node (node (lf 110512261243017) (lf 1135043461982748852) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 3424585) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 9150593986187843240136)) (node (node (lf 81604190059559036492267526) (lf 114852675792889672658288700) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 3506535) (lf 131404458745999) (lf 131404458745999)) (lf 48933166964745) (lf 105784551419033653416149022)) (node (node (lf 48929945346057) (lf 141304358772929) (lf 48929945346057) (lf 48929945346057)) (lf 16577405111) (lf 52232104534087) (lf 6912794663))) (node (node (node (lf 2617368583) (lf 140203773485231) (lf 2617368583) (lf 2617368583)) (node (lf 55528357404677) (lf 3326251) (lf 55528357404677) (lf 55528357404677)) (lf 139100906021037) (lf 6376054855)) (node (node (lf 9597722763) (lf 136905775440087) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 3359055) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 14967070923)) (node (node (lf 113811198828687) (lf 69827243728991) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751766673) (lf 3342709) (lf 106114751766673) (lf 106114751766673)) (lf 972891882211819656) (lf 122609976598687)) (node (node (lf 2080595979) (lf 3195139) (lf 2080595979) (lf 2080595979)) (lf 35737953542169) (lf 131406606491851) (lf 62129454227497))) (node (node (node (lf 22541129293831) (lf 202318730371182) (lf 22541129293831) (lf 22541129293831)) (node (lf 56628540153895) (lf 3309875) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 1777753)) (node (node (lf 42332338626565) (lf 113643749955257345633878072) (lf 42332338626565) (lf 42332338626565)) (node (lf 11068316684945203691532) (lf 3211609) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1026937276964864197) (lf 68725987057741)) (node (node (lf 114910844559497) (lf 9445881521099734106302) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094107701) (lf 3277179) (lf 4094107701) (lf 4094107701)) (lf 120410416455883) (lf 141302345441489)) (node (node (lf 761917) (lf 3383707) (lf 761917) (lf 761917)) (lf 136901614297241) (lf 132505178595529) (lf 1925291)))) (node (node (node (node (lf 1138821) (lf 1135039063198040268) (lf 1138821) (lf 1138821)) (node (lf 999903581552459926) (lf 3244315) (lf 999903581552459926) (lf 999903581552459926)) (lf 94905178124558541550600218) (lf 1794261)) (node (node (lf 92919001325703) (lf 68727329300533) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174537) (lf 3178821) (lf 31338833174537) (lf 31338833174537)) (lf 140200551768223) (lf 119311441666201)) (node (node (lf 1171471) (lf 140204713140411) (lf 1171471) (lf 1171471)) (node (lf 11142328842320922066958) (lf 3162467) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 118210990497927) (lf 69825498701915)) (node (node (lf 100615985504407) (lf 70926889394241) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 1425454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832738507) (lf 13134604255219358924836))) (node (node (node (lf 11074117765) (lf 69826438291503) (lf 11074117765) (lf 11074117765)) (node (lf 794689) (lf 3227943) (lf 794689) (lf 794689)) (lf 8389107771) (lf 14564368533)) (node (node (lf 7379454317793767399556) (lf 69827109511271) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 828759099802173576) (lf 3162443) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197728433) (lf 6241869899)) (node (node (lf 96216999387275) (lf 16980599029) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 3375473) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12101532526851584983048) (lf 140202833862875)) (node (node (lf 101715094462613) (lf 141304224686305) (lf 101715094462613) (lf 101715094462613)) (lf 12282290327) (lf 12322920488879339946054) (lf 16040911015))) (node (node (node (lf 9597689991) (lf 131407143362735) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552453) (lf 3457325) (lf 95119098552453) (lf 95119098552453)) (lf 139100905971885) (lf 103367511432038939215052822)) (node (node (lf 10403045515) (lf 1144050661371592886) (lf 10403045515) (lf 10403045515)) (node (lf 102816082649227) (lf 3539279) (lf 102816082649227) (lf 102816082649227)) (lf 46734412128261) (lf 14698504347)) (node (node (lf 1140973581) (lf 115457138711704186634747998) (lf 1140973581) (lf 1140973581)) (node (lf 132504104607913) (lf 3309943) (lf 132504104607913) (lf 132504104607913)) (lf 58829174317131) (lf 9371950412022486253726)) (node (node (lf 10404369013426501148682) (lf 3285391) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 66524279119897) (lf 122609439662223) (lf 66528037642313))) (node (node (node (lf 40134925950983) (lf 16175194321) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628003266567) (lf 3473719) (lf 56628003266567) (lf 56628003266567)) (lf 96114251527134608856891422) (lf 48934106505241)) (node (node (lf 3020005381) (lf 1153058410315284664) (lf 3020005381) (lf 3020005381)) (node (lf 11611234445) (lf 3359067) (lf 11611234445) (lf 11611234445)) (lf 1630279) (lf 6241820749)) (node (node (lf 936845489248256136) (lf 2105473) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094074917) (lf 3391869) (lf 4094074917) (lf 4094074917)) (lf 129207314800843) (lf 1153045214564942032)) (node (node (lf 1302559) (lf 3293449) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 132505178595473) (lf 16980517099)))) (node (node (node (node (lf 2483101701) (lf 1135035764260307116) (lf 2483101701) (lf 2483101701)) (node (lf 253969) (lf 3391773) (lf 253969) (lf 253969)) (lf 16845873339) (lf 6241853525)) (node (node (lf 92918464454789) (lf 139104933028053) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999369) (lf 3342661) (lf 57728185999369) (lf 57728185999369)) (lf 35738356260921) (lf 123709622493337)) (node (node (lf 43431850270727) (lf 1144052860663447770) (lf 43431850270727) (lf 43431850270727)) (node (lf 97318524510351) (lf 3309923) (lf 97318524510351) (lf 97318524510351)) (lf 127007486173319) (lf 69825498701855)) (node (node (lf 118209782161559) (lf 141304359002361) (lf 118209782161559) (lf 118209782161559)) (node (lf 7986421815) (lf 1687630) (lf 7986421815) (lf 7986421815)) (lf 121510062301325) (lf 16443547845))) (node (node (node (lf 13221798021) (lf 132507192090799) (lf 13221798021) (lf 13221798021)) (node (lf 6510092305) (lf 3375401) (lf 6510092305) (lf 6510092305)) (lf 68723839311917) (lf 16443416773)) (node (node (lf 5033271307) (lf 66528440279095) (lf 5033271307) (lf 5033271307)) (node (lf 25841543503883) (lf 3293515) (lf 25841543503883) (lf 25841543503883)) (lf 1153027620231151800) (lf 8255168603)) (node (node (lf 113809185431687) (lf 17249050813) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751783081) (lf 3482023) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 123710025162911)) (node (node (lf 119309428007063) (lf 141303956250817) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 12322920488879339913230) (lf 1108016365720617126))) (node (node (node (lf 10134610055) (lf 8855513644349823500462) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631073957) (lf 3408175) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956091) (lf 14564384919)) (node (node (lf 13624369291) (lf 66528440393785) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 3277139) (lf 1417261) (lf 1417261)) (lf 11953940565911115702276) (lf 53332555817037)) (node (node (lf 97316511015053) (lf 115457138711701987074490430) (lf 97316511015053) (lf 97316511015053)) (node (lf 8855234388183685070992) (lf 3424633) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829040082955) (lf 123710025212113)) (node (node (lf 119857371897994) (lf 3350935) (lf 119857371897994) (lf 119857371897994)) (lf 66524279021593) (lf 8191291231262545068174) (lf 1925227))) (node (node (node (lf 40133852209157) (lf 132507191877809) (lf 40133852209157) (lf 40133852209157)) (node (lf 100617059377319) (lf 3359035) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 66526426865737)) (node (node (lf 95117487743115) (lf 1153058410180837560) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 3211615) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 56630687899719) (lf 139103322218715)) (node (node (lf 46732801122309) (lf 70927023841345) (lf 46732801122309) (lf 46732801122309)) (node (lf 7852171285) (lf 3359103) (lf 7852171285) (lf 7852171285)) (lf 51132458688581) (lf 876645)) (node (node (lf 86441664369572064459407374) (lf 3375377) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 136902151184553) (lf 123709085556881) (lf 16980467885)))) (node (node (node (node (lf 4630683653) (lf 62129856929839) (lf 4630683653) (lf 4630683653)) (node (lf 4362330137) (lf 3522847) (lf 4362330137) (lf 4362330137)) (lf 16845856939) (lf 6241820741)) (node (node (lf 110512261111941) (lf 136905641074869) (lf 110512261111941) (lf 110512261111941)) (node (lf 10920940896786378440712) (lf 3293511) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 11806492703664705601592) (lf 136904298930377)) (node (node (lf 25840603750407) (lf 2072701) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971431) (lf 3457381) (lf 131403384971431) (lf 131403384971431)) (lf 1035945575865442438) (lf 69825364418639)) (node (node (lf 963870386017198214) (lf 141304358969569) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730989123407757334) (lf 2064508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13758931085) (lf 7047274567))) (node (node (node (lf 1543577607) (lf 140203907735759) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 3522857) (lf 55528357437477) (lf 55528357437477)) (lf 8389107765) (lf 1761367)) (node (node (lf 2885902347) (lf 13798732086115580952630) (lf 2885902347) (lf 2885902347)) (node (lf 58827831894059) (lf 3440973) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 14967087323)) (node (node (lf 96217938911371) (lf 9445872513900345000124) (lf 96217938911371) (lf 96217938911371)) (node (lf 132503030849681) (lf 3195253) (lf 132503030849681) (lf 132503030849681)) (lf 972891882211819716) (lf 140202699612367)) (node (node (lf 972878684850667668) (lf 9482770506747171700928) (lf 972878684850667668) (lf 972878684850667668)) (lf 31339772715033) (lf 131405666967695) (lf 66527500754985))) (node (node (node (lf 13355901063) (lf 1974385) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 3162419) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 16577650887)) (node (node (lf 3020005387) (lf 113643749955258445950943320) (lf 3020005387) (lf 3020005387)) (node (lf 11068316684945203691532) (lf 3359063) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 125908377215173) (lf 6241869901)) (node (node (lf 114910844559503) (lf 140204578693311) (lf 114910844559503) (lf 114910844559503)) (node (lf 1532085) (lf 3162491) (lf 1532085) (lf 1532085)) (lf 12175256455500821782538) (lf 141302345490641)) (node (node (lf 4093861901) (lf 3514795) (lf 4093861901) (lf 4093861901)) (lf 106115288719513) (lf 8781650092016033906830) (lf 13355992209000575352874))) (node (node (node (lf 40134926016521) (lf 1153054011731607728) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875364007) (lf 3309887) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 53332287234073)) (node (node (lf 112709673787525) (lf 69827377979451) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637770743823) (lf 3342687) (lf 34637770743823) (lf 34637770743823)) (lf 56630151012359) (lf 139103322218701)) (node (node (lf 117110136316053) (lf 70927023743073) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622741) (lf 3473791) (lf 12416622741) (lf 12416622741)) (lf 1495245658989871172) (lf 1925351)) (node (node (lf 122606218076303) (lf 3522833) (lf 122606218076303) (lf 122606218076303)) (lf 9150418326558640242840) (lf 132505178546321) (lf 16175112365))))) (node (node (node (node (node (lf 90119) (lf 16980418733) (lf 90119) (lf 90119)) (node (lf 122608365592719) (lf 3293463) (lf 122608365592719) (lf 122608365592719)) (lf 3959775259) (lf 745559)) (node (node (lf 84122371432583) (lf 66528306045013) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981531652230) (lf 3473729) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 105015642808479) (lf 123709622509769)) (node (node (lf 918828891648401546) (lf 13946297033705294348346) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61027123585039) (lf 3490145) (lf 61027123585039) (lf 61027123585039)) (lf 118211393167559) (lf 1135030266232471756)) (node (node (lf 10256632915856673923078) (lf 70926889590849) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12148056213) (lf 1294366) (lf 12148056213) (lf 12148056213)) (lf 114912724082885) (lf 7852564549))) (node (node (node (lf 11074084997) (lf 69826438324271) (lf 11074084997) (lf 11074084997)) (node (lf 794649) (lf 3309861) (lf 794649) (lf 794649)) (lf 4362575931) (lf 14832836821)) (node (node (lf 7379454313395251101828) (lf 1117027413064843444) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828759099802173604) (lf 3457353) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744817) (lf 9150562459341049888920)) (node (node (lf 81605370651179753903570950) (lf 14020102025499227422780) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 3359083) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 48933166948361) (lf 105785658228184424664186910)) (node (node (lf 5973155865) (lf 141304224751857) (lf 5973155865) (lf 5973155865)) (lf 12819292327) (lf 43435743043599) (lf 108203214782563847118569510))) (node (node (node (lf 4764852231) (lf 131407411798191) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599102173188) (lf 3375405) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 106115557138605) (lf 7986733143)) (node (node (lf 10403029131) (lf 136905775440055) (lf 10403029131) (lf 10403029131)) (node (lf 96218878664843) (lf 3408207) (lf 96218878664843) (lf 96218878664843)) (lf 46734143692805) (lf 16846151899)) (node (node (lf 7600842263877932630150) (lf 69827243728959) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132504104607917) (lf 3211639) (lf 132504104607917) (lf 132504104607917)) (lf 972891882211803272) (lf 140202699579551)) (node (node (lf 3959676955) (lf 3219847) (lf 3959676955) (lf 3959676955)) (lf 66524816023605) (lf 122609439694991) (lf 66527500738633))) (node (node (node (lf 40133315338247) (lf 1657395039200723048) (lf 40133315338247) (lf 40133315338247)) (node (lf 56627600613383) (lf 3326259) (lf 56627600613383) (lf 56627600613383)) (lf 69823216672799) (lf 53332287348809)) (node (node (lf 3020038157) (lf 141303956283577) (lf 3020038157) (lf 3020038157)) (node (lf 1351112876580175884) (lf 3277145) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 1026932878649892996) (lf 6510321741)) (node (node (lf 792713258540826760) (lf 9445881521099733975230) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3825639461) (lf 3309947) (lf 3825639461) (lf 3825639461)) (lf 129206509478091) (lf 9445746397716005191888)) (node (node (lf 4093812749) (lf 3178761) (lf 4093812749) (lf 4093812749)) (lf 106115288703145) (lf 114912858284177) (lf 16846282987)))) (node (node (node (node (lf 1138823) (lf 1135039063198040236) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 3277083) (lf 999903581552459918) (lf 999903581552459918)) (lf 12819341499) (lf 1794263)) (node (node (lf 110511187370119) (lf 13724918087123332661300) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833158153) (lf 3227973) (lf 31338833158153) (lf 31338833158153)) (lf 9371810785588751548590) (lf 136903762043033)) (node (node (lf 25839664226315) (lf 139105067163835) (lf 25839664226315) (lf 25839664226315)) (node (lf 11142328850567594852366) (lf 3195235) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 127007083520135) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 70926621089889) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 1572928) (lf 1499191) (lf 1499191)) (lf 121509793849485) (lf 2007269))) (node (node (node (lf 13221601413) (lf 69826438094895) (lf 13221601413) (lf 13221601413)) (node (lf 4362280977) (lf 3260711) (lf 4362280977) (lf 4362280977)) (lf 35738221977645) (lf 14832804037)) (node (node (lf 1138699) (lf 69827109511255) (lf 1138699) (lf 1138699)) (node (lf 828759099802157192) (lf 3195211) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197695665) (lf 8255152219)) (node (node (lf 113809185431691) (lf 139105067245789) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524526761) (lf 3408241) (lf 97318524526761) (lf 97318524526761)) (lf 12101532535098123534344) (lf 123710025195679)) (node (node (lf 119307280507029) (lf 141304224686273) (lf 119307280507029) (lf 119307280507029)) (lf 16577388711) (lf 12322848423038629232654) (lf 16577781959))) (node (node (node (lf 10134560903) (lf 140203773255855) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 3506477) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913260) (lf 14967054551)) (node (node (lf 11476787339) (lf 1117028512710705334) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064430763) (lf 3162451) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505150469) (lf 16846119067)) (node (node (lf 1140973577) (lf 115457138711704186634747966) (lf 1140973577) (lf 1140973577)) (node (lf 132503030800529) (lf 3342711) (lf 132503030800529) (lf 132503030800529)) (lf 43435877294091) (lf 1843297)) (node (node (lf 102815008776331) (lf 3293443) (lf 102815008776331) (lf 102815008776331)) (lf 35737953443865) (lf 131405532684431) (lf 66528037642281))) (node (node (node (lf 22541129293829) (lf 16175194289) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540137479) (lf 3178809) (lf 56628540137479) (lf 56628540137479)) (lf 106115691405487) (lf 66526426882073)) (node (node (lf 5167489029) (lf 9445854497302812229816) (lf 5167489029) (lf 5167489029)) (node (lf 12685025453) (lf 3391835) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 8389369941)) (node (node (lf 936845489248239752) (lf 70927023841401) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7852236853) (lf 3416479) (lf 7852236853) (lf 7852236853)) (lf 120410416439435) (lf 1153045214564909264)) (node (node (lf 34636696870927) (lf 3358987) (lf 34636696870927) (lf 34636696870927)) (lf 136901614280873) (lf 123709085556937) (lf 16175161549)))) (node (node (node (node (lf 4630585349) (lf 1135039062795190444) (lf 4630585349) (lf 4630585349)) (node (lf 532511) (lf 3473693) (lf 532511) (lf 532511)) (lf 12819325083) (lf 5973385285)) (node (node (lf 110510650499205) (lf 139104933028021) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920724715757726105608) (lf 3211591) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4362592317) (lf 136903762026697)) (node (node (lf 43433863553039) (lf 1144052860663447738) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458762415) (lf 3342691) (lf 131404458762415) (lf 131404458762415)) (lf 963883583378350214) (lf 69825364451407)) (node (node (lf 100615985488007) (lf 141304359002337) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309031) (lf 1835104) (lf 4228309031) (lf 4228309031)) (lf 14027432077) (lf 16443547813))) (node (node (node (lf 7231862348606289805445) (lf 140203907735783) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 3408169) (lf 1351717) (lf 1351717)) (lf 8389140541) (lf 14295802005)) (node (node (lf 1812062219) (lf 66528440148023) (lf 1812062219) (lf 1812062219)) (node (lf 58827026571307) (lf 3342667) (lf 58827026571307) (lf 58827026571307)) (lf 1153027620231151792) (lf 8255135819)) (node (node (lf 96217938927759) (lf 16980549853) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524493969) (lf 3506545) (lf 97318524493969) (lf 97318524493969)) (lf 114912455598217) (lf 140202833862863)) (node (node (lf 119309428007049) (lf 141303956119745) (lf 119309428007049) (lf 119309428007049)) (lf 35737953558569) (lf 131405666967755) (lf 62129454243913))) (node (node (node (lf 11208351879) (lf 9372026984762365821102) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284316102788) (lf 3440943) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356211759) (lf 14967038151)) (node (node (lf 7453250302387237781643) (lf 66528440164409) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 3293523) (lf 33538124898341) (lf 33538124898341)) (lf 117111747322053) (lf 68725987057755)) (node (node (lf 114908697059469) (lf 115457101795695841518534718) (lf 114908697059469) (lf 114908697059469)) (node (lf 450613) (lf 3449251) (lf 450613) (lf 450613)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 119859250970779) (lf 3416479) (lf 119859250970779) (lf 119859250970779)) (lf 94300641436780481776877592) (lf 8781587041621250719886) (lf 8255266891))) (node (node (node (lf 40134925950981) (lf 17248952529) (lf 40134925950981) (lf 40134925950981)) (node (lf 96218610196615) (lf 3391803) (lf 96218610196615) (lf 96218610196615)) (lf 106115691372703) (lf 48933972287513)) (node (node (lf 112709673787531) (lf 2056315) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 3244383) (lf 1433647) (lf 1433647)) (lf 47833655336967) (lf 139103053766861)) (node (node (lf 10182981059645284720644) (lf 70927023808625) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593222676) (lf 3383707) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 42336231399437) (lf 194620672491620)) (node (node (lf 87421577519247) (lf 3408145) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184537) (lf 132505178579089) (lf 15772262573)))) (node (node (node (node (lf 4630814725) (lf 62129856897071) (lf 4630814725) (lf 4630814725)) (node (lf 6509813785) (lf 3178789) (lf 6509813785) (lf 6509813785)) (lf 16845856923) (lf 7852499029)) (node (node (lf 92919001391241) (lf 139104664461525) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920940896786378424328) (lf 3342663) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115691421881) (lf 123709622395033)) (node (node (lf 43432789794823) (lf 68727732084829) (lf 43432789794823) (lf 43432789794823)) (node (lf 131404458746027) (lf 3539301) (lf 131404458746027) (lf 131404458746027)) (lf 1646665) (lf 52232641437727)) (node (node (lf 963870386419851398) (lf 141304358969537) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819308727) (lf 2080894) (lf 12819308727) (lf 12819308727)) (lf 14832738445) (lf 7047274535))) (node (node (node (lf 2617319431) (lf 140203907735727) (lf 2617319431) (lf 2617319431)) (node (lf 29139809902597) (lf 3244331) (lf 29139809902597) (lf 29139809902597)) (lf 8389107757) (lf 6376071255)) (node (node (lf 5033385995) (lf 140204444672231) (lf 5033385995) (lf 5033385995)) (node (lf 58827026554891) (lf 3457357) (lf 58827026554891) (lf 58827026554891)) (lf 46734412161093) (lf 14832853195)) (node (node (lf 113810124955787) (lf 2089087) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766697) (lf 3228021) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 122610245034143)) (node (node (lf 972878684850667656) (lf 9482770506746634698944) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524279136297) (lf 122609439695047) (lf 57731273269289))) (node (node (node (lf 13356032135) (lf 1657395039200723048) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 3195187) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 14430036119)) (node (node (lf 5167489035) (lf 113643749955258445950943288) (lf 5167489035) (lf 5167489035)) (node (lf 1351112876580225060) (lf 3424599) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 117111478853765) (lf 8389369947)) (node (node (lf 97316510998665) (lf 140204310257855) (lf 97316510998665) (lf 97316510998665)) (node (lf 1532087) (lf 3187075) (lf 1532087) (lf 1532087)) (lf 12175328513094859710474) (lf 123709890961617)) (node (node (lf 499733) (lf 3522821) (lf 499733) (lf 499733)) (lf 136902151184567) (lf 123709085573325) (lf 1958123))) (node (node (node (lf 40134926082057) (lf 2007157) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427527) (lf 3350935) (lf 127005338427527) (lf 127005338427527)) (lf 140200686117023) (lf 66526963769369)) (node (node (lf 112711552868493) (lf 68727732002907) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123585067) (lf 3375457) (lf 61027123585067) (lf 61027123585067)) (lf 56630687883271) (lf 139103053717709)) (node (node (lf 116558434312324) (lf 70927023743041) (lf 116558434312324) (lf 116558434312324)) (node (lf 16443187381) (lf 3506559) (lf 16443187381) (lf 16443187381)) (lf 12249052438445024641036) (lf 15705358564)) (node (node (lf 122608365592731) (lf 3178773) (lf 122608365592731) (lf 122608365592731)) (lf 1531963) (lf 132506252353681) (lf 16980517069))))) (node (node (node (node (node (lf 141837671120900) (lf 15369609389) (lf 141837671120900) (lf 141837671120900)) (node (lf 855771350710796430) (lf 3522841) (lf 855771350710796430) (lf 855771350710796430)) (lf 8254873643) (lf 185823505596500)) (node (node (lf 92918464454791) (lf 66528306044981) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 3522881) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 136904298930391)) (node (node (lf 918828891447050372) (lf 13946306040904549089338) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11142112669538808283150) (lf 3514795) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 127007486189767) (lf 1826911)) (node (node (lf 10256777044238889312262) (lf 70926889525345) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16443154597) (lf 1376296) (lf 16443154597) (lf 16443154597)) (lf 114912724082829) (lf 7852564517))) (node (node (node (lf 13221568645) (lf 61030076637231) (lf 13221568645) (lf 13221568645)) (node (lf 532497) (lf 3326245) (lf 532497) (lf 532497)) (lf 4094124077) (lf 14564368581)) (node (node (lf 7379454317793297612932) (lf 1135041811574325428) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 792726454291169416) (lf 3490121) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115557171377) (lf 1794139)) (node (node (lf 81605370723245044522893318) (lf 14020088513050675216444) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715651750) (lf 3391851) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532535098123534404) (lf 105785658223678075989245982)) (node (node (lf 84628054252196339615170568) (lf 141304224751841) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819292311) (lf 52232104534031) (lf 16577847527))) (node (node (node (lf 4765048839) (lf 140203773452495) (lf 4765048839) (lf 4765048839)) (node (lf 10773348927599370608644) (lf 3391789) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 139101174472885) (lf 6376054807)) (node (node (lf 11476770955) (lf 140204310323415) (lf 11476770955) (lf 11476770955)) (node (lf 129204361732267) (lf 3457359) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715013) (lf 14967070875)) (node (node (lf 7600842271574514024582) (lf 69827243532351) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132503030833297) (lf 3228023) (lf 132503030833297) (lf 132503030833297)) (lf 1663051) (lf 140202699514015)) (node (node (lf 6107160603) (lf 3227907) (lf 6107160603) (lf 6107160603)) (lf 31339638497305) (lf 131405532717199) (lf 66527500738601))) (node (node (node (lf 22541666164743) (lf 202318730371176) (lf 22541666164743) (lf 22541666164743)) (node (lf 30239724199943) (lf 3522869) (lf 30239724199943) (lf 30239724199943)) (lf 69823216607263) (lf 66526963769431)) (node (node (lf 5167521805) (lf 136905641107641) (lf 5167521805) (lf 5167521805)) (node (lf 11879686315) (lf 3293529) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404100) (lf 8389402717)) (node (node (lf 936828446616682632) (lf 9445881521099197104318) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825639445) (lf 3342715) (lf 3825639445) (lf 3825639445)) (lf 113813212455051) (lf 1013431976714764496)) (node (node (lf 6241624085) (lf 3211529) (lf 6241624085) (lf 6241624085)) (lf 106115288703129) (lf 132506252353743) (lf 16040943787)))) (node (node (node (node (lf 9262121092) (lf 1080992568731861164) (lf 9262121092) (lf 9262121092)) (node (lf 999903581552427150) (lf 3293467) (lf 999903581552427150) (lf 999903581552427150)) (lf 12685107371) (lf 14631485652)) (node (node (lf 110512261111943) (lf 13724936101521842143284) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999397) (lf 3260741) (lf 57728185999397) (lf 57728185999397)) (lf 9371806279240076607646) (lf 123709622493385)) (node (node (lf 43431850270731) (lf 139105067032763) (lf 43431850270731) (lf 43431850270731)) (node (lf 11142328850567594819598) (lf 3228003) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 127008023109831) (lf 69825498701911)) (node (node (lf 100615582834823) (lf 70926621089857) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228325431) (lf 1638472) (lf 4228325431) (lf 4228325431)) (lf 13758980237) (lf 1876165))) (node (node (node (lf 11074183301) (lf 140203907735787) (lf 11074183301) (lf 11074183301)) (node (lf 6509764625) (lf 3309863) (lf 6509764625) (lf 6509764625)) (lf 4362575925) (lf 16443482325)) (node (node (lf 1006739467) (lf 69827109511223) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 3244363) (lf 1400875) (lf 1400875)) (lf 869299194305118384) (lf 6241869851)) (node (node (lf 87420906365063) (lf 139105067245757) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751783085) (lf 3441009) (lf 106114751783085) (lf 106114751783085)) (lf 12101532535098123517960) (lf 123710025162959)) (node (node (lf 101715094462601) (lf 141304224555201) (lf 101715094462601) (lf 101715094462601)) (lf 16577388695) (lf 12322920480632667160590) (lf 16577781927))) (node (node (node (lf 11208302727) (lf 9372026984762366017742) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 3522861) (lf 99517145063557) (lf 99517145063557)) (lf 1564735) (lf 14564384967)) (node (node (lf 13624270987) (lf 1144050110474928310) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578930204810) (lf 3195219) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55531042021381) (lf 9224371956933029609626)) (node (node (lf 1224988445433233416) (lf 115457138711704186634616894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 132504104607889) (lf 3375481) (lf 132504104607889) (lf 132504104607889)) (lf 58829979623499) (lf 6510338137)) (node (node (lf 120407194820747) (lf 3318163) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023593) (lf 131406606491791) (lf 62129453998121))) (node (node (node (lf 40133315338245) (lf 141303419363537) (lf 40133315338245) (lf 40133315338245)) (node (lf 10847144912192706764806) (lf 3211577) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115691405471) (lf 53332287332425)) (node (node (lf 42334217674757) (lf 1121531563521802424) (lf 42334217674757) (lf 42334217674757)) (node (lf 12684992677) (lf 3473755) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 8389369933)) (node (node (lf 1220629) (lf 70927023841393) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 3473789) (lf 3557072917) (lf 3557072917)) (lf 1053962173263995018) (lf 1153045214430691536)) (node (node (lf 34636696838159) (lf 3211535) (lf 34636696838159) (lf 34636696838159)) (lf 136901614280857) (lf 114912724066449) (lf 16175161517)))) (node (node (node (node (lf 4630618117) (lf 1957999) (lf 4630618117) (lf 4630618117)) (node (lf 794655) (lf 3490077) (lf 794655) (lf 794655)) (lf 16845889723) (lf 7852466261)) (node (node (lf 92919001325701) (lf 136905641205973) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920940896786378440740) (lf 3227975) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 4362592313) (lf 119311307448473)) (node (node (lf 25840603750411) (lf 1135045110511911098) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221903) (lf 3391845) (lf 131403519221903) (lf 131403519221903)) (lf 1035941177416278150) (lf 52232909873183)) (node (node (lf 118208171532423) (lf 141304359002305) (lf 118208171532423) (lf 118208171532423)) (node (lf 7986470967) (lf 1966192) (lf 7986470967) (lf 7986470967)) (lf 14832738501) (lf 15369543845))) (node (node (node (lf 1105927) (lf 132507192058063) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 3424553) (lf 29140078370853) (lf 29140078370853)) (lf 4094074925) (lf 16443416725)) (node (node (lf 2885804043) (lf 69826975162455) (lf 2885804043) (lf 2885804043)) (node (lf 32438613270539) (lf 3375437) (lf 32438613270539) (lf 32438613270539)) (lf 1153027620231119024) (lf 8255135771)) (node (node (lf 113810124972175) (lf 16980549821) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751783057) (lf 3539313) (lf 106114751783057) (lf 106114751783057)) (lf 119310502109321) (lf 123710025097375)) (node (node (lf 828746454143238280) (lf 141303419248833) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558553) (lf 114912858300559) (lf 62129454243881))) (node (node (node (lf 13355835527) (lf 9372026984762097385646) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682362613892) (lf 3506479) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956087) (lf 16577716439)) (node (node (lf 1155085) (lf 70926621122649) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 3342675) (lf 24741897609229) (lf 24741897609229)) (lf 125907840344261) (lf 6510321755)) (node (node (lf 97316511015049) (lf 141304358887647) (lf 97316511015049) (lf 97316511015049)) (node (lf 168229171806260) (lf 3473785) (lf 168229171806260) (lf 168229171806260)) (lf 58829174300683) (lf 123710025179345)) (node (node (lf 119859250946186) (lf 3449251) (lf 119859250946186) (lf 119859250946186)) (lf 94300641405253634983526424) (lf 8781650092566125297806) (lf 8255266859))) (node (node (node (lf 22541666230281) (lf 17248952497) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338443943) (lf 3211583) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 66526426865689)) (node (node (lf 112711552835723) (lf 69827377979499) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770743847) (lf 3293535) (lf 34637770743847) (lf 34637770743847)) (lf 56629748359175) (lf 123709890928845)) (node (node (lf 99516071190661) (lf 70927023808609) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685090997) (lf 3408255) (lf 12685090997) (lf 12685090997)) (lf 51132458688525) (lf 1892581)) (node (node (lf 105014032031895) (lf 3440913) (lf 105014032031895) (lf 105014032031895)) (lf 136901614182553) (lf 132506252353737) (lf 16980517093)))) (node (node (node (node (lf 78582687194285503361908741) (lf 69826572574799) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 6510092319) (lf 3195173) (lf 6510092319) (lf 6510092319)) (lf 9224227824150619963546) (lf 7852433477)) (node (node (lf 110511187435657) (lf 139104664461493) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335497) (lf 3375433) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421873) (lf 136904298930329)) (node (node (lf 43433863536647) (lf 14020102025499227619420) (lf 43433863536647) (lf 43433863536647)) (node (lf 105015105872015) (lf 3359079) (lf 105015105872015) (lf 105015105872015)) (lf 48933166964805) (lf 69825364418591)) (node (node (lf 1253401) (lf 141304358904033) (lf 1253401) (lf 1253401)) (lf 12416639143) (lf 8117504253868195217548) (lf 7986864231))) (node (node (node (lf 4764803079) (lf 132507191861423) (lf 4764803079) (lf 4764803079)) (node (lf 55528088969221) (lf 3260715) (lf 55528088969221) (lf 55528088969221)) (lf 106115557187757) (lf 5973401671)) (node (node (lf 5033517067) (lf 140204444672215) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380184383498) (lf 3490125) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55530505183301) (lf 16846135515)) (node (node (lf 96217938911367) (lf 70927023824991) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390276241) (lf 3277173) (lf 97318390276241) (lf 97318390276241)) (lf 936859236700815496) (lf 140202699612319)) (node (node (lf 972878684850651272) (lf 3162371) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524279136281) (lf 131405532717255) (lf 66528037642341))) (node (node (node (lf 7305658333200028598407) (lf 1657395039200723048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841275035655) (lf 3227955) (lf 25841275035655) (lf 25841275035655)) (lf 69823216705583) (lf 16577650839)) (node (node (lf 42334217674763) (lf 113643749955258445950812216) (lf 42334217674763) (lf 42334217674763)) (node (lf 1351104630041640972) (lf 3490135) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 125907571875973) (lf 68725987057749)) (node (node (lf 114908697043081) (lf 140203773386943) (lf 114908697043081) (lf 114908697043081)) (node (lf 12483739828) (lf 3219847) (lf 12483739828) (lf 12483739828)) (lf 12175328519691929477130) (lf 141302345474265)) (node (node (lf 499725) (lf 3547567) (lf 499725) (lf 499725)) (lf 101717107875993) (lf 114912858316945) (lf 2056427))) (node (node (node (lf 79790579942186610048679940) (lf 68727597867109) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819750800968704134) (lf 3375425) (lf 819750800968704134) (lf 819750800968704134)) (lf 105015911243935) (lf 66526426767385)) (node (node (lf 112711552835717) (lf 68727732002875) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 3408225) (lf 61026049810447) (lf 61026049810447)) (lf 12027664488512367419398) (lf 1008927827197329612)) (node (node (lf 116560313360516) (lf 70927023611969) (lf 116560313360516) (lf 116560313360516)) (node (lf 12685058213) (lf 3539327) (lf 12685058213) (lf 12685058213)) (lf 1495237412451287052) (lf 1876069)) (node (node (lf 105014031999119) (lf 3277077) (lf 105014031999119) (lf 105014031999119)) (lf 4228358203) (lf 8855446076609906966728) (lf 16980517037))))) (node (node (node (node (node (lf 1106053) (lf 16980222125) (lf 1106053) (lf 1106053)) (node (lf 999886538786652302) (lf 3162395) (lf 999886538786652302) (lf 999886538786652302)) (lf 8254873627) (lf 1761493)) (node (node (lf 110510650499207) (lf 68727329300565) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 3547567) (lf 22542605918217) (lf 22542605918217)) (lf 140200551833759) (lf 123709622509721)) (node (node (lf 918828891648401540) (lf 140204713140443) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11142328850567594852390) (lf 3539297) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 113812943986823) (lf 53332690034767)) (node (node (lf 87421443301511) (lf 70926889525313) (lf 87421443301511) (lf 87421443301511)) (node (lf 16443154581) (lf 1409068) (lf 16443154581) (lf 16443154581)) (lf 13758980293) (lf 6778560549))) (node (node (node (lf 10000375941) (lf 69826438291535) (lf 10000375941) (lf 10000375941)) (node (lf 794641) (lf 3211559) (lf 794641) (lf 794641)) (lf 68723570860077) (lf 16443449557)) (node (node (lf 7379454317793767399558) (lf 2023543) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 828755251310133384) (lf 3539273) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728441) (lf 6376104027)) (node (node (lf 87420906365067) (lf 14020102025498824769596) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 3285391) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12101460469257547055112) (lf 123710025195727)) (node (node (lf 84122774184073) (lf 141304224751809) (lf 84122774184073) (lf 84122774184073)) (lf 16577454263) (lf 52232104501263) (lf 16040911047))) (node (node (node (lf 79187223900077411688054791) (lf 140203773452463) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 99517413531813) (lf 3440941) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 7986667591)) (node (node (lf 13624254603) (lf 140204310323383) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 3490127) (lf 102815948431499) (lf 102815948431499)) (lf 55531042086981) (lf 16846119115)) (node (node (lf 1187857) (lf 69826975096895) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 3252619) (lf 106114751733905) (lf 106114751733905)) (lf 50033081294923) (lf 9371954918371161194702)) (node (node (lf 3959644171) (lf 3260675) (lf 3959644171) (lf 3959644171)) (lf 66524279119913) (lf 131406606491847) (lf 57731139051561))) (node (node (node (lf 40133852209159) (lf 17248952559) (lf 40133852209159) (lf 40133852209159)) (node (lf 56628540203047) (lf 3424567) (lf 56628540203047) (lf 56628540203047)) (lf 96111964126363120197550110) (lf 66526426882121)) (node (node (lf 42334217707533) (lf 1153058410315284696) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 3342681) (lf 95119232770189) (lf 95119232770189)) (lf 1026937276964839556) (lf 68725718556749)) (node (node (lf 936845489248256140) (lf 9445881518900173848766) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7852204085) (lf 3375485) (lf 7852204085) (lf 7852204085)) (lf 120410282221707) (lf 1153045214564942040)) (node (node (lf 10478164998019837231116) (lf 3260681) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 136902151184565) (lf 123709085573265) (lf 16846250155)))) (node (node (node (node (lf 1089541) (lf 1135039063197843628) (lf 1089541) (lf 1089541)) (node (lf 253977) (lf 3326235) (lf 253977) (lf 253977)) (lf 12685107355) (lf 1744981)) (node (node (lf 84122371432581) (lf 139104933028069) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 3293509) (lf 57727112224777) (lf 57727112224777)) (lf 1581121) (lf 136904298930389)) (node (node (lf 25839664226311) (lf 140204578660539) (lf 25839664226311) (lf 25839664226311)) (node (lf 91277957943849737030778894) (lf 3260771) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 118211393151111) (lf 69825498701903)) (node (node (lf 118207768879239) (lf 70926084087873) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655847) (lf 1671244) (lf 3825655847) (lf 3825655847)) (lf 14832771277) (lf 1876133))) (node (node (node (lf 13221666949) (lf 132507192090831) (lf 13221666949) (lf 13221666949)) (node (lf 6510092313) (lf 3326247) (lf 6510092313) (lf 6510092313)) (lf 4362575917) (lf 14832803989)) (node (node (lf 2885787659) (lf 66528440279127) (lf 2885787659) (lf 2885787659)) (node (lf 32438747504683) (lf 3260747) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933595545776) (lf 6376087627)) (node (node (lf 96216999387271) (lf 16980599005) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524526737) (lf 3457393) (lf 97318524526737) (lf 97318524526737)) (lf 110514274869385) (lf 140202833862871)) (node (node (lf 119307280507017) (lf 141303956250849) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651826838) (lf 12322920488879339945998) (lf 15503777959))) (node (node (node (lf 13355786375) (lf 9372026984762366017710) (lf 13355786375) (lf 13355786375)) (node (lf 125905424130181) (lf 3359023) (lf 125905424130181) (lf 125905424130181)) (lf 35738356244527) (lf 16577667287)) (node (node (lf 11476885643) (lf 2039929) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422538) (lf 3227987) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 11953940565910847266820) (lf 1810525)) (node (node (lf 79724190736521) (lf 115457138711704186097745982) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827497320616) (lf 3408249) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 50032947060747) (lf 12987084341976450695256)) (node (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023577) (lf 8781650092566125297862) (lf 66527500509225))) (node (node (node (lf 22541666164741) (lf 141303419363505) (lf 22541666164741) (lf 22541666164741)) (node (lf 10847144912193109417990) (lf 3309881) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200686117051) (lf 66526963769429)) (node (node (lf 5167751181) (lf 1153058410315055288) (lf 5167751181) (lf 5167751181)) (node (lf 12684992653) (lf 3490139) (lf 12684992653) (lf 12684992653)) (lf 43435608825863) (lf 123709890977997)) (node (node (lf 5704425477) (lf 70927023841377) (lf 5704425477) (lf 5704425477)) (node (lf 7852171301) (lf 3539325) (lf 7852171301) (lf 7852171301)) (lf 1679437) (lf 843877)) (node (node (lf 52231030431767) (lf 3244303) (lf 52231030431767) (lf 52231030431767)) (lf 106115288604825) (lf 132506252353741) (lf 16980467917)))) (node (node (node (node (lf 2483200005) (lf 69826572574827) (lf 2483200005) (lf 2483200005)) (node (lf 2080579601) (lf 3522845) (lf 2080579601) (lf 2080579601)) (lf 12550758555) (lf 5973385237)) (node (node (lf 110511187370117) (lf 136905641205941) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940888539839889416) (lf 3260743) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 4362575929) (lf 136903762026649)) (node (node (lf 43433863536651) (lf 1144052309766652090) (lf 43433863536651) (lf 43433863536651)) (node (lf 96218744414351) (lf 3424613) (lf 96218744414351) (lf 96218744414351)) (lf 1035945575462789254) (lf 69825364451359)) (node (node (lf 819742003801809030) (lf 141304358969585) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7986405415) (lf 2031736) (lf 7986405415) (lf 7986405415)) (lf 121509793800333) (lf 1892455))) (node (node (node (lf 1006706695) (lf 132507192058031) (lf 1006706695) (lf 1006706695)) (node (lf 24741763391493) (lf 3457321) (lf 24741763391493) (lf 24741763391493)) (lf 68723570810925) (lf 9003002018649834291348)) (node (node (lf 5033287691) (lf 13798705064517816729654) (lf 5033287691) (lf 5033287691)) (node (lf 58826892337163) (lf 3391821) (lf 58826892337163) (lf 58826892337163)) (lf 1153027620096901296) (lf 104576584825608357357895706)) (node (node (lf 113811198713999) (lf 16980353213) (lf 113811198713999) (lf 113811198713999)) (node (lf 132504104607919) (lf 3178869) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013001) (lf 140202833862815)) (node (node (lf 972861642219094152) (lf 9482770506747171700960) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023607) (lf 131406606508239) (lf 66527500755017))) (node (node (node (lf 11208417415) (lf 9372022478413690945710) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682631049348) (lf 3522863) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738356146207) (lf 14967038103)) (node (node (lf 1140957195) (lf 66528305946681) (lf 1140957195) (lf 1140957195)) (node (lf 33538124849165) (lf 3391829) (lf 33538124849165) (lf 33538124849165)) (lf 112713432342661) (lf 68725718605901)) (node (node (lf 114908697059465) (lf 141304358887615) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499317) (lf 3506553) (lf 1499317) (lf 1499317)) (lf 12175328519692063703115) (lf 141302345490649)) (node (node (lf 499739) (lf 3482023) (lf 499739) (lf 499739)) (lf 106115288719529) (lf 8781650092566125265038) (lf 7181262891))) (node (node (node (lf 40133852274697) (lf 16174948529) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875314855) (lf 3244351) (lf 127005875314855) (lf 127005875314855)) (lf 106115691307167) (lf 66526963769417)) (node (node (lf 95117487743109) (lf 69827377979483) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 3318163) (lf 25841409253391) (lf 25841409253391)) (lf 56630687948871) (lf 139103322218709)) (node (node (lf 117108257235077) (lf 70927023808577) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622757) (lf 3441023) (lf 12416622757) (lf 12416622757)) (lf 51132458639373) (lf 1925349)) (node (node (lf 122606218076311) (lf 3490065) (lf 122606218076311) (lf 122606218076311)) (lf 9150449853405433594024) (lf 123709085524113) (lf 16175112397)))) (node (node (node (node (lf 9463472261) (lf 69826572574767) (lf 9463472261) (lf 9463472261)) (node (lf 204817) (lf 3227941) (lf 204817) (lf 204817)) (lf 1548349) (lf 5704818709)) (node (node (lf 110512261177481) (lf 139104664330421) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 3408201) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744829) (lf 136903761928345)) (node (node (lf 43433863667727) (lf 14020102025499227619388) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458746023) (lf 3424615) (lf 131404458746023) (lf 131404458746023)) (lf 40136939708425) (lf 69825364353055)) (node (node (lf 31337759301641) (lf 141304358904001) (lf 31337759301641) (lf 31337759301641)) (lf 12416639127) (lf 1695823) (lf 7986798631))) (node (node (node (lf 1543626759) (lf 140203773485263) (lf 1543626759) (lf 1543626759)) (node (lf 55528894341157) (lf 3309867) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 7986683991)) (node (node (lf 80396297311661228071944203) (lf 140204444672183) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10994736881380318601226) (lf 3539277) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 42336097181701) (lf 14832853147)) (node (node (lf 113810124955783) (lf 70927023595583) (lf 113810124955783) (lf 113810124955783)) (node (lf 132503030833321) (lf 3309941) (lf 132503030833321) (lf 132503030833321)) (lf 972888033719779464) (lf 140202699579599)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 113813078204559) (lf 62129454227529))) (node (node (node (lf 1122313) (lf 202317723713640) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 3277107) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 9076798002144061472918)) (node (node (lf 1140957189) (lf 113643749955258445145505848) (lf 1140957189) (lf 1140957189)) (node (lf 1351112876580225036) (lf 3178841) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 117111747289221) (lf 6510321749)) (node (node (lf 114910844559501) (lf 9445881521099734106334) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 3244411) (lf 1482805) (lf 1482805)) (lf 12175328519692063694858) (lf 141302345474257)) (node (node (lf 761869) (lf 3358983) (lf 761869) (lf 761869)) (lf 136901614297257) (lf 123709085573321) (lf 1925323))) (node (node (node (lf 79791760533807327459983364) (lf 68727597867093) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531660455) (lf 3408193) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200551866543) (lf 103971162662587912732344344)) (node (node (lf 774698310208405636) (lf 69827243630683) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 3440993) (lf 34637770711055) (lf 34637770711055)) (lf 12027736550504451858438) (lf 1135030266232520908)) (node (node (lf 1237015) (lf 70926889590897) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 1179664) (lf 12685058197) (lf 12685058197)) (lf 1495245658989871116) (lf 7852597349)) (node (node (lf 122606218043535) (lf 3293461) (lf 122606218043535) (lf 122606218043535)) (lf 4228341803) (lf 8855378520966094717072) (lf 16174915757))))))
set_option maxRecDepth 524288 in
private def p688759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c5f34cc588e612d20daccc517ee06d43b687690d221cac30641b5836a0f941ec835d087e11b443b84b2999b09643d841b58bca17d46628cc9199a1a443aa860d036a06241ae8445199d06d66648cd1036a334c1bf8cce99a70d7423984b50412083419b81cd02fa001c0a14cd19992333c222835d08e612d4104820d066e07340248142999f21dc25b4ccd99922fdc3b3872b0c1a333466581ba999b33240c4820106ba11142584ccb837200840bc80a3001601246634cc9887e11b42584cc783aa0d742398204998b181c30586870e62062c3b585f50bca33140dd81b90042028c0be800b00920d640ea8206998b0f941ec835d087e11b42598209041a0cdc0e58143000e01240be81b69987059c0b5812701211bce37d86f30c1927fe0458097001927364e689fe998314040028a9316ba2702531ca630c0a274456a4a5f94be0d524b3c96717352ef65de8354997f308c5414cbd8396107263dc12718f528664ee8a18939f00144e889ce908b21145cd49c393862a4a241c48306b932ee410886099730d543b98a5f196f2c9c5874cb5826a1cec2ea4cb393ae2a8a5dec005177a297a193c327171132c61d681989847275c6114caf9042218a656c09b19570ccc6504b118bba328a4e5c9cb15ee2c42654c697112218da653c697112223c2652cb311589328e09a8164994304cc0b14c9f96a62a8264ec6b112452fce226845708b22fcc5c1427186560ca4193827105820d72648c00519222a2264dc7c910c922f645e8b9a98971c3c4a843d587aa29ae1aa8c4b14d5201e4038b869933309c53e4c8f971e323c5c34c5398a605ca5f9cb9b0e862fca64bc35513a2298a381c6170cca2b2a37fc7030c121bfa565cacb02e532565b98ac0992700f414b4c9196b626f2647c7ff172932362778c8b89d62f9a644c1b918620eb44774c87982e2182642c81d10c531c6638808302d50b161628b88990721ec4934c818ba22e42606c083181931e663c8c3098ef31dc5c04c7f84b20c3263ec81f10c131ee096800c812302140484c798c4618325d2c96312ca1e945d24c778d16062c0dc4c75861a2184639ca4f16e62ca2638c16702d6049c6064c6f8c4618b44784c6d866a0d341a38b89172a2e1440f89318f9621723fbc93117311fae3f587f6906320c443c4c6b8fda1dea634cb63141b2bdc5064c678bea2e32632c40b06b9318e330867d0ed617dc5c64c0b86ea102c6054c6193c227c262fcb43116d313e5c28271171125863f68c4e925b23ac4968960938b27140024c5d88de11d41ae45278a5a149c3cc850098af315c4e2482f905e20d43bd4a0f93a2283a62dcb47159d31665608b7315391fde3fb877a905b20cc4164c57968e282241cc83910f12d665ad8b588bf317e45c64c558ffa2e1a52cca5906a9314e4fe8c51977a0012565c60513f62d6c5654831906e20c4627c7f90ef531360db839f0379312e5ad8a58989320dc418877a940f2d6c50340a181422e12623cb5d15e1311649d87469887197432a8208988323a432788f0950b27745424a37966228da61fc8ef172d26fe4df8acb0c0920b6416877a987b239c5cb4c3b91e22e5a61ccb73149d0246048800c986f28245a38a5c986b305c4324b2f96622cba619c209041604b40cc4c31837206f4025819a932f265c5cb4c2f960a2c0a616cb35053230ae4ee8a3898530f640c88c24984f2dcc5b84c258d0e06e2611cb2f10c130865958c1f96d62da260ec0931719306e382886518331d3c60bcb2f16622c0260ac9631735304e382870f041604d45c84c118d72188c607c64b0c193036047800c98170e6c1ae4c0981362e12603c7cd10c93016226845b170604cc1064c0389ae150a600c68f11dd0e861d0839b12c52ffe4bd898717362e643978bf697fb12cc25b846d08e60f9c1ae4bfb97f61dac3b486f10d1d2fee39587310d1e2fdc3b64bf985e22e1a5f1c815103a2f8c19344859122224c447860d06ba211c39788bd090a259a5f4c93911262fbc23fc47f17d12fb64838bec97ef1bdc378860c97eb1cbc5f9c8bd12c52fbe4478bef108e22f44b04bf18bee1a642a0480390062e1a5efc42f17be091452c8b5b14352fbe448888f0c1a211c5f6c72912c91d8e39985e70ec52fae0da8b808d1f1a143474be9890a0d725f3c4bf09762efe0028bbf0c092f9645e865e97c704dc5c84be18ed21db432587290d1f1a3c3064bdf885a108c1aa4bdd825e04a400647e98fea1fa43bd48479082211c3bd4bdb90fa23825ecca1314932cc45244bd78a86150426a84d70ef6142c0064bd58ca618325e9c92711c22da45b58b4e97a31f6c2a185410f1a1e9c3bd447988f22e225e7cb6b156d1fee5cc87fb171d2f365ca883b10f12f2e15682de97932c443b94ba98dca2ea430d8acb16b62cda5e3c6ef0c192ee65dc8878978b1e141714bc3800a27344e54bc1975200145dfcad1177b2c9c4e34bbb92be2e6a3f7cb8f0fde2e625dcc7db05560aa43c787a90ef52ede1eb83e306b92ed64198878976720c45c44bb195fa28465b58a10975b1f245d64baf931a1f2c4704bad931a23825d5c6830d1a18325d4c6d50dbe18125d3c7f7171d186e30d888c974b0eb40c588ca97471f2433b88d884eb2e1413a8b88854f0a9c5c24ba18f9219dc2924b9f91c223641c888b8973b14b4292803d0a01) (ReplayFast.packedGroup 6 0x49c69b42cf93521dec02489b5171626744d78a2f11420d5c1ac838111920bc406582cf001a0c5c3d88513012634da0a7c01f0182053c0804c6b8ffa26d45c589af135231ac6988049001a0094011801f004234e43fc87ed1a7e18dc45083811a7a0bc269fc6911a7534f61ac82cf028234d2698cd310ffa26d45c58d3d1a6e17940b34d3d8ffe1ff44da8b8b18d6007c0068101010634ee1108b809a6321d43fe4c6b8ffa26d45c58d3118d634e61a28d37844a2dfa698c12b02762dfc1088b8298d71ff469885e51a6e1fe46358d1501e2059a635c50518d534de4da8b8b0bca219c2eb87351a6b084c5c14d318ffa26d404d8b8a98af315c0e4409b844208945c0809b16fd2a9647a88f7196d27664ec8aa4986f0d5461b81c88ffb1ff419f8d310d222e04699c221041e2e2c5c18d1d998a34720dac983036934c63fe833f0eda17ec6878b7e9a4311644a74d1d99aa2c3a662c3d71989343e1088225043e2e0c5c58b81161e3474623c47319a9225644a8b968e4718143918c471599278627687b70a5520c625e85808ffb18246878b850c1e1824303805f171a34845c080a70bf60d143b4876d0e0a19843478b9707a21f3c3ff8b8f1a1621e44188b91102a1fb43fe87f917122e643bd882d0dda1e5c5cd874903f6316469880d502ce01240938d2b04422e2a0fdc96b171a2e143e78705014e2e0402f810902ce035400f82ef1a5e2a7405289e100962dc46998d0103f611646894d3392d604240b3820501aa34bc54e844d184e340254eca9d156a14ac2d1857e9a6334bc66c4c598b6231642954cd989da13ac6938ced19b22b0a697c4bd1a061604696cbcf153d34ae0848b910e0a2e240a2873704062e6c259882b12d6107c69484bd10fa340c4938c1f153d34a64b58d2715822b144f089d7169a2d9c5bc88df1246250c6804d278b5e33f42d84d218d221db43b385fb1a41349669283d907ca335462e84b29a4b12dc25a844318b9348e2a5854709d62efa690cb7f042208945c18ccb1715347e49c8b9899973454348860906863474101820108da331c1f28cca9a3b12cc25a83d919a9346e3d385389a330ca45c449bd937a001268bc009001602924b0c50512c13456004800b0145120e5c4847d0905344e2598b8a9a230f841f6835c9a1f2eac2fa876c93f3053404cc9dd13f1023604c808d0019343602785129a1721e43fc882e98af315c0024d0990fa249a4eac7490ec927264e489d49933326424c40a9809e14e2053c0a9000e029a683cb5d1599272e3b989cb0009326664c8d009a0b1c143b24d038cfa1f0c2964a2f8f260e144d789a9114127464e88a2e9a03253c4a888f511ee33fe45588a9196d33f62758cec99f70b041914cb399662d5267ccb73169933de2d78c61829a31845604cf5803e0032679c089012a0032678c1b9170133be39a876499db151c2a48cb78c0a1dcc65b8ad091cf26bc4734c83897215c4641863699d71cdc4b24ce99042217a673c965173533962fd876a961b1e843cd852a836b2e0c5ca8b7f171606d4586487790ee2e52671c43705c5338612d84610619337e157845d0615337638985470b5d336e158830a99b3274c55b857e99af12cc25a83750d1e2494342872b06ba103c104820b00a2066266ac43d08860d72669c5470a9633465f38580999f03240ea4c8d961e111421f835d176e3312587c4b7096611b45db4b0d843e2e024eacb0f0ee5249623983db096923be586877291ab1cd45c841b5836a0fbc1a484b7096a11cc236847b06ba2e6c2228381173225ac5cb869d11e106d65c78b7f170a06d45cc88d50c161cac47787670ed21a7434d85e5172e2e344b587cf00f22e6c23d89250d9625944b1883310e2232c1ec84b4924b1a745cb896b173611ec5c8869b171a198439586a516fe333c10581870362042425a83370286039437680ab029a27cc4fa89d313aa2adc5508581191a14aa477c72b0d4a182c30481b517321b3c35e86bf199e0624668869d07e61dac492835d11de11b425a887111e225944528775119933465cb896b173611ec5d24925836a2e646678cd107ca061c5c28b7f0ed606f42fa85e500be028c5c68b910012249410584b5066e050a492c0e5089a11dc23d8b891736044c415896b029a2e5c4f889f311e227844e9887b0702293c5608ab716d212dc185830d068609745c3843b056216044928be7127a13ac2d84cd187ca06ac1c3837f096211ec4788b9b12d62e5a667c20908e611b423d835d17360f944b58b970d3a06e41c388f091ab2e3c0da8b99170a2dfc66788d50c1a1a1c380876699170f941ae48d596fe2e140da8b99199e1a443b3876b0d9e17d42f28b8d19a20ec41f283d907e60d745cb846d12d62e6c46a84b3081e10445d2820891ab25ac5cd87cf08da2dfc03c80e517220cdc1a1887117122e1c4b28113087623cc20d814d041608244f989f500a2050c4e989d501562adc5b48a35154216042bf89250532151c46a825d191614aa668c62f037206f40c380a3001231bc5cb896b173611ec5d284b50962104419b81d50286082a667c7050e621cd439b860d17222e6c348896b172e0fcc637876d0bea2e3403c88f1113218d40dc818904020d7425a84b1087a0cdc5c38b8901ce044c41586ed029a27c44f989e113a62b0455b85b10b5e160427784eb0a8e)) (q (ReplayFast.packedGroup 6 0x160c5c740a3828e146c14280a2820b0b442b7810481ff0b440a380fe82870bcc2cf81470285058e0b18b7e8417082c5c1420d841a2e0a0b2c16516fd05a60b48b7e8bab17545c844e78ade139a0bdc19d02f5139628d84e48d0b2e4c3428b96832b06545c1418b9706062c5c04807971e201c5cc444797322e2c2238b8681f72e3c5bf80fb170d0cf65c38b85067a2dfa195cb89170e0cac5c24343970e2e2c1a18b9486832e2c5bf8341170d0cb65c38b8b065a2e2207ecb8701fa2e3a07bcb7f01ee2e1a197cb8716fe0cbc5c447498b3e24ec0f48748828b0bcc2cf81e90289059e0b38b7e82d705ac5bf4bfd972e2e0c5fe8b8a8b1f163c5c745dd971e2dfc2ee8b908bb72e3c5c985db1721164e2c98b8e81eb2e3c07a8b8681e72e3c0798b7e81f32e3c07c8b7e974f2e9c5ca45ed971a2dfc2f68b8e8be32e3c5c985f116fd1fee3fd8b948bdf2e3c5ca85ef172517ce5ca8b7f0be62e3a347cb970d1e2e4a2cdc59b171d16262c48b8e8b17162c5c745958b2a2e3a37bcb930dee2e625fbcb9917ee2e4a3adc75b17251bbe5c786ef17251bee5c786fb17311bd65c786f517251d4e3a98b928ebf1d7c5c945918b222e3a37ccb8f17261be45cc46fd8ade1d2c37e46ff92321d2c2b786fe8e7f2e6c39f8b908e5b2e443968b928e5f2e6c3978b928e872e6c3a18b828e532e6c3948b928ea31d445c947558eaa2e4a5fdc74b0b3e311239dcb830e762e423a0cb830e822e423a2cb9117361d145c1473d97361cf45c141ff83fe2e0a39bcb9317361cdc5c148d5972623545c1473197061cc45c9472b97061cac5c9476d8eda2e4a3b2c76517251dae3b58b928e0324642b78700937724643a5848f10b224ec4dd49b99232233c247893b10b226e24d9cb83172e2e645fd8b92866f2e245c5833717290cc61988b8a866b2e2c5bf83351711266e5cb8b9b13362e2a421cb8b172e26cc5c9434997162e541a48b84869b2e545bf834d17151d1e42188490ef5081610682050d8a1d1a478c991112623c26a1c9271246220447c835492cb2bfc4b1cb5316a1257e4b283a712bd24e64b18965127222ec44787db0ef5082610481bb041a03244ff4331970a0cc45c44d418d221a1c3064d3f80f201d45c6869b8d362e0269ec5df0d321daa69dc5df0d3634e63b5876d0e5a2fda69bc36d02e524b621f844506ba22fc4964c6198c216c2683c3e707b60d72549c8ab115213fc3028d07152532164b98c849a6b21fc43e8cfe9a5f26a45fb876896af2c145ab4ad18c0a2a94568826318a134ae12f825d139517462b285d093bb21744e98b3519c2165e4ee8a568a13165c07c80f3001a021c284853a8fe71fcc5c34d0f8ac6174267dc5030ba106de0db8b8099eb2ccc4fbcb0513ed19d666388db11b20f2433a87fc93a7217459589d316d233964918927199723e447b8cc790fe22043fe4c8b818233d25e3c6f5178d31e62f587690ed61bbc5d54c6f8bea015c1024c47843e08841078b7f17162e0c1a3809f14c705ac07c8c7b02d1228e49c880111451ff653183548beb08141058657033112ce02480cb0019095e15482a30046095a194c77904f20c9419480cb0599115e16f82e3055e0acc11a823919710cfe1ec8c8a8373311c5c1414f889a115c054c2051705024e0548092814f31bc5cb4093812617d42fd833f014e181c2f28d0d16fe053c3af87ed0ff221a43bd81b9172e31bc1f987fc8373181c46784b30ffa188c31781b90c12181c25a81fb074a31e2259c225171634941ec83e5119233541ae87b109660134235827c867f024c2fd8b7f029e1d7c19f8d0e98e3091c1c449d796da275c55d85808e6b04e40e5847d0415029667d8b88812702a4049809b171626d468e8d330e6a2e02049c0a90126053c31180a50e6a311c5bf8225171626d466587fe988f30340788c708e6b02a40a786230c12181c5c1821104262dfc5c58c0d136a03c43b58d2502ce04ac3a440a581522e04110820f17162e0c4da81fb014a31ac5fe41fb896e311c25a40a5812602a40538d2b02ce007c052804b01aa2e5c0a78b81041e2e0c3118221171626d4672873717361cd45c88d170dea2e3c3038bf717321b3c3078609198e110c2598477171220ac5c08b8d0cfa2e143e7870500be07ec6978d3199b23162663c3f906b6331a695cb8101262e345cb867d170a0f443e7814f0dea2e3c053862304422e2c4da820f1706339439a8b910e6e2e6c3828d170152181c5fb8b990d9e183c02f8109009204cc5c4882b18b213b46954a0593ba2812635c3db19a907060e181c1177928be568860492c31fe4416887885e30bc43fc837704a9081e1038b82914308245c147ff936a1daa18bc96b1a0102a61a18345062d024e0a7862b0c4602a40a786230c56024c5c889610a71024e0a7809316fe181c31586230b3e1ffc1128b8b068622823ffc0930ffd1ff61128b8a814302845c04093868a021c049809d001a2e0407887fd041e2e0a450c8791a36146429c47fd824e059a0a7c14f114217ec1a287fd02cd275655289228ffb22843fe89b5171603c46068d3a91431ff43ffc9b5062f34dc5c542cf98e22e0a0a7c04918d61ff44da8b8b133a181c3ff87ed0ff2219c43a8873029e0b3c4ea88a1004a003418b8d3493ab34fc5c548a180922e2c30486070c6e008400689d5062f) (q (ReplayFast.packedGroup 6 0x20ec5ca415982b22dfa189c313171105560aa8b7e86672e245c2833316fd0d165c38b7f068a2e5219dcb8717160cec5c2434b972a2e141a58b7e90df21bc5ca433997122e5419c8b7e868f2e2c5bf8347170912ae2558b8a895312a45c54561971e15845c8473997361ce45c8472797221c9c5c9459d8b3a2e3a3b1cb9317362dfc3b18b9097c32e6c5cb8be117252f765cb8be517351d9e3b38b928ed31da45c9469b971a1a6c5c941ab83562e020d9c1b317011a265c0868917191a2e5c0868b172d1a1e5c9868717011a0e5c9868317192eae5c68bab172514de29b8b8c8a6b14d45c645318a622e3234ecb9717261a745c04693972e1a4c5c6468d97261a345c64699971a2e4c34c8b968d431d2c28d88cf0d4120065c78801173120165c38805171d1fce3f98b8e97a32f445c642eb85d62e1a49bc937173124ce4998b98925f24bc5cc4935926a2e62494c92917311fc65c387f117310bb61768b868feb2e543fa8b9890d721ac5ca486990d22e523fccb950ff22e1a3f6cb950fda2e1a0a9c15316fd0ba61748b8685cf0b9c5c342ef85de2e1a078cb8701e22dfa0afc15f16fd05460a88b7e8de32e643788b92936b2e5462a8b9890e321c45ca45e3971a2dfc2f18b908bbf2e4c5c885df171916de2db8b908bd72e3c5c985eb171917de5c98b8d0bee2dfa4d8cb9318ce2e522f0cb95171a17845c845e5972a2e4c2f28b908bf72e545c985fb16fd179e5c98b910bce2dfa2fccb950bf22dfa2f4cb9516fe17a45c847578eae2e4a433c8671729127e24f8b8a8eb31d645c947618ec22e4a439c873172921b64368b948ebb1d745c944a7894e2e2a4aac9551735265e5ca8997173526665cb8b9313322e6a4d2cb97173226945c9499397362e4c4c98b98935f2e5c5ca89b1171526b65ca8b97135e2e4a4d1cb95172e268c5cc499197362e5c4c88b98934f2e5c5cc89a7171526565c58b9b132a2e62471c8e3172d26ae5ca8b9913562e2a4cfcb951736267c5c5499d972a2e6c4ce8b9293532e545c989a9173126865c58b99135a2e4a48ccb8b172626d45ca48cd97162e4c4d08b9a90eb21d45ca46a3919e146c0ce86a2820f0b440a3856f020d04062b78147020121665c48bdd16fd040e168856f028e040a426c59f10b224ec42648519276233228bc51b0a2d14662cf85188a2b167c28d851485e70bcc42c859f10a12156179859f1276216442a484f85e6216449d884e8fd32e543f48b98908f2e6c4238b8890270b4448c88590ade204a404c91910b215bc404481192320b442b788109017246416888591015229648c88a484a30a14168825089c715bc28d84e28ba7174c5c84bed97322e6c5f68b92864b0c945c44bd7971a2f5c5c7480d85a215bc42c880c922b246448a4911923224ec488485785e6167c49d885690a70bcc2cf893b10b2214a489c9191276244a48bc93b122d203e48c856f05a2216440748cb972e2e6c5fa8b9283a707a40e941d183d20742166c2d105990b2e17982d105950b161628b8685cb0b945c3431b86362e22188c31117110b0e5c382c317110b261648b88858f0b1c5c3431f863e2e2218cc31917110a7614e8b8484e72e241398b8485030a14140427b84f62e22141c2f3050509e613c8b8884ef09dc5c2448d85e607a449d848c84ff0a14179827e84fb0bcc142827c891f233c465419b83d2066a0ccc19d0331065e0ce81e9032d112e48c82d1089511fe5cd847f17110fe64678285033a0fe21fbc8cf050a123c1fb4441973211045c3443d970e10f45c542c197120b045c3443f973210fc5c5490f921e2e6a486c90d1731073e0e78b8288eb2e2c23a8b9a894312845c5449d893a2e2a24dc49b171511be5c5846f17350c861908b88863b0c745c4446b971211ac5c54471971611c45c4420184022e0a4abc957173507f60fe8b828407080c5c144a389462e2a245c2f3091e24ec245448997362e0c2448b8889032e6c2408b8288fb2e0c23e8b8888f72e2c5c1847b173511e65c58479173511de5c58b8308ee2e22239cb8b08e62e0a236cb8b08da2e0a2e7c5cf1721175e2eb8b908bb317645c844d5971e13545c645998b322e3a269cb8f09a62e3226fc4df171d138628d856f09c1136e26d8b8c89af2e3c26b8b8c89b313645c644dd89ba2e32299c533171926de48c88cf0e9624ec42c89b697c72dfc5f18b8885570aac5c248eb91d62e5a0dec1bd170106ee0dd8b8097732e145dc8b94895b12b45c544b5896a2e2a476c8ed172d23a64748b968a7f14fc5c6453d8a7a2e322a1c543171915062a08b8c97e32e5c5c68b7f17e22e4a29cc539171921e643c8b9497d32e5c5cd8b8917322fa45c9480390062e6225bc4b7171512c62588b8a895f12bc5c545ff8b3e216428d856f028e17fa2fec74b0b3e15bc42c851b0bf914be2978b8c813f2e345bf809f170905760ae8b7e82af055c5bf429f853e2e1204bcb8d012e2e020d7c1af170102765c68b7f013a2e0260ecc1d16fd023e5bf808f170102565c280951701056e0ad8b7e814302845c6408596fe02145c2416182c22dfa1a8c2f310b2051c14282d106a10d3e142848f05e60b4442c834e84ab0a1412a4253850a0b4412945858b0a2e3a2dac5b5172115b62b7856c8acf159c5c745878b0e2e3a2b5c56b172116362c68b8e8acb2e3c2b28b908b07) (ReplayFast.packedGroup 6 0x2e5e5988aba96a32d445a98b7697231d7c0b44b8d8d8a07525c4c0f70122003413982a4970722a44a44b8181aa058a52dcb5d14b60d5249dc5810afe12f4676474b84ea0a8a3a3cd13096e11ac5db459f97221d1c5c442059276167c3a58205170523c65cb8b9911e22e6a4afc95f173524e65cb8b9b12722e62104cb8d170208245c14b93970235045c94c8d9a7e2e4a635cb93172e2e4469e8b8c972b2e045cc8b8d172634ec5c84b8b97222e6469c8b92925b2e645cd8b97125a2e2a5c7cb971a0e2e2a5bfcb95172634bc5cc45d1971e17445c8450996fe2e3c2848b8c970f2e2c5c38c6b172d024e5ca8b8701262e4a624cb9518922e225c2cb811a222e5a492cb97170624945c5419d97062e4c0ce8b9719ae2e2a3ffcb9517161ffc5c9408d971a02345c24c47970a2e346238b8e8137026c5c248e797162e145cc8c8d170520be6828b928adf2e4467d8b8c836b2e444178b94828f051c2b781b51725146e2cf851b1a1920b65cd882d1729233e5c98b9511ce2e5a451cb8f119e228c5cc45f5833a17d45c14c6f833a31bc5c1448389062e0a638cb8518e22e1a65eccbd170502960528b8699ab2e2c66a8b8683732dfc5c081b9170d33ce5c38b8b170634745c24ceb970e34cc5c24961972a2e1c6858b9086532e6c5ca8961170d0bc65c18b9319d62e6a168cb8905a20ca2142cb95170e0a14178473597121cd45c141fb970e2e2c0fd8b82998b2e2c5c18cc517092c3e5c58b83161e2e124ffcb8d13fe2e0212bc2d104ae2e12664cb8b173233245c14a6397062e3c5318b7e867f2e0419f8b8a99df2e046798b8499872e1c5c58b9b1a4a2e0265acb93170633bc5c84cb1971e343c5c84cad9a362e325e3cb8f178e2e4a655c2850a36067468b4ca9850a146c0a38d1498f32e3c5c98c791719329e5cb8b8119522e62138cb87171209c45c2409196fe02445c24c0d96fe30345c04ca396fe2e146618b8297e72fcc5cb4ba59736233c5c08ba5170532865bf8b83196a2e42644cb971732329c5c042cf97020b3c5bf4c7b833a32c263bcb8117122e145bf8cad170531b65bf8b8319462e42633cb8517122dfc6558b8298c72dfc5c48ca117052c465c78b9116fe2c445c141e9972e07a46448b8098bb2e5c63b8b8298ab2e2c6368b7e8de72e3c3798b98989b2dfc63d8b8298632e040f48c308fd72e543f58b8e98072e3c6018b8c988b2e2c62e8b9a9887310c5c14c4196fe318c5c94bcd97362f345c44c33989a2e02614cb81171630a45c94839972a2e6c41c8b9098032e5c6008b92984b31045cb4c13970230945c94c0996fe06746198b8287430e845cd4c05971230145bf4bff96fe304c5c14bf597fe2e4a422c845172121265c88849171120ce5ca8833173520de5ca8837171120fe5c8883f173521065c4884117352ece5d98b949217242c5cc48c191822e5a462c8c51735231e4638b9a9187230c5cb48bb973622ec5cb489b91362e6244bc897172d227644e8b98911f2e5c4478b98925724ac5cc41f383e62e0a0fbc1f7170507d60fa8b8286470c8c5c448bf972e22fc5cd419383262e0a449cb9711262e6244fc89f1731226644c8b9682ef05dc5c0417982f22e020bac175170106460c88b80830f2e040c38b82834f069c5c04189970206245c143dd970a0f745c045cb8b962e422e3c5c7172114165c68505172114362868b90917b22f45cb4bef97362e645cb8b9317de2e22483cb9b120e2e62425cb911712212c5cd4485972e2e6c5c48b93090a2e624aec95d173525664ac8b9a92b7256c5cd4909973624245cc44879736121c5c148e591ca2e5a1eccb8b07b22e021f7cb8117160fbc5c243df972e0f7c5c243e1972e0f845c043eb972e0fac5c243e597020f945c543e997020fa45c243ed972e0fb45c043f5972e2e141fa8b80835b06b45c043e7972e0f9c5c543db972e0f6c5c541a983522e020d8c1b117010fce5cb8b8107e62e2a224cb9908922e1a221cb8708862e2a222cb99088a2e2a252c4a517151a7e5c68b970d3e2e02125cb8704962e12127c24f170914ee29d8b8c85470a8c5c242a5854a2e12150c2a11709091e5c28247170d09265c3824917090aa61548b84849b09345c243e3970a0f8c5c543d797160f5c5c24bb7970a2edc5c54be5970230245bf43f1972e2e141f88b8a976b2e545da8b9a831b06345c0418f831e2e02285c50b171914462888b90810f2e340438b7e81172e340458b8081132e040448b8481072e040418b7e8397072c5c141cd839a2e0a18ac315171116fe2df8b9083f307e45c145c98b922e422e6c5cd172104a65c4812916fd04be5c4812f16fd04c65c8813116fd04ae5c8812b16fd16e62dc8b90824f2dfc0938b8282732e2409c8b82827b2e2409e8b82825b2dfc0968b82827f2e4409f8b8282772e0c09d8b9082672e0c5c4813316fd22465cb889117311a565c6869517011a5e5cb869717011a465c086911725144e2cf851b0a252326467893b11911cce5c98b9b0e662e42281cb910a062e322b4c5691721158e5c88563171d16f62de8b908b7716ec5c845c18b822e422e1c5c3172117162e28b908b6716cc5c84507971a141c5c8450f8a1e2e4209bcb91171204dc5bf4835972220d45ca483d97222e5441e8b8882832e445c48141170504d65c88b7f026a2e0a41dcb9b1712)))) (q (q (ReplayFast.packedGroup 6 0xec419f803507f6375c55d8b3116f22d545b68951129e22ac45688f71a86331c53088e115ee19c4550cad30c090a160ce82ed1bbe083c1a18deb10f2330c6b08961042a2f443e7811f0e3e20542328c8f136a017c0478c0d012602ac078816701962a8419f843d05092a863768cc312d612dc25a841f19aa110c1d2817d19e219845c98c590d4a13ac2778be70a5a2a7c5bb8aa097a3027434d8bd085db083c6f5834305d937ce21c8df19102249a6f7c7330bad37b630586a296ef2dac5a98b6916ee249c684887f1a0137ae10a89189bd303c46f3c0f7026200326f2c8f3129d378e0b4816701e202426efc343043e08446ef8de183f60cfc21e846d1a25377e113891885db0fbc25b84b505da33541d182a29ac3233c19f843d1ac137761f782a89a87350c214843906a9376e46a813f0bad23963e28bda9187091c155419d935e23940ce83430fda1fe43bd8ddb07e6230a6edc19d068626bc6ecc20f170d375e2bf85810a92152c25e84bf13950a160b58bf900460a12461c8c3096d2e1e0fd8b8717f91e063c387809187335422188c3187e23a431388a49bab233c5c78b871ac311ac68948cf896e12d42388cd4833b26bc4678337033a35841f982151ba1374e1c08c3a9ba311dc25a4daf86b60d5c2388dae9ac3088c0ce4ab79ac20aaa192c83510f106766e889af11ca233c19b8ab70fd611dc5fe84b507e22e3c1f9840d064a21a40ce4dd1935e233c19b88e5041e0fcc34e84b5096e11ac238844b06fe0e046e7ccf11862370e32e88ea9b6712ec2c04d97957e364e5438a4c864b12d4192832707b6014c1404ab78ef21dd441b88110bde21e2467cab71b2617bc4d788cf0d3a1a3c3778769041e1caa6c4c2390f8e36a2467c7eb0bde23944d7876d178e1bd44608db3119d2ade55b8d9311ca26bc1f98d891b2e2ff425a846d08960e046a04d978d3a365a6c4cd930d3a0fcc47289af1b12365e43b8d990ed61ae405387009b130fcc25b84b50816112c1ab837f0702123461888bd11d52ade6cb8d89041e364c0ce493396d62dcc55b8a311b85126e12f8298833b26bc5fe892511ca21e43ed88110eea1e2c499849b033a1dac61e87370e622142499c925096a23a461289329b9b05ac0b480c1020a001c0a24dcb809205126d4cda905c5354e6a9830a9b13364c6c44dc98e561da26e3c7310c19370e14c825f12750b4e4158dc70e0a293c560830b061a33846e1825f157e115c54382d314720a6a6e3c7051486292c5b98b0515822af46e14dc587ce12da6e1c6cf0d72160430684bb097a1cc408f8cd89b831a642a14dbf884e36f615782de99c708d46714dbb94c20d526dcc5390a86013c28c4db7843611b26dac3a7187d36ce61f878b07ce22926d8cbbb12ce105448a4d938446364a66cccd90b6136be22584ae9b5b007c0824aa395fa2c045b58b31156e2a8c29584ed09d624ea6d4c29b148a2dac51943b987720a6252ccb5b14b1364e113834d11ca26bc1f984b7096a102c22583570702364c6d44dab823a26f65ad89bc9b5326bc1a683f3096a23a461288511b4f085423d4da58a8a1b326c9c7790eea204447485f30f4a21e26c8c4d30a71316e2af860518b62ab2499c85108f523964d787e911ca36446c98da5126630ec25b8da3069936964d787e911ca364425b89af1b260d3443b8da3044e1db26d1c2270d39354e18682b31aa536866788d9f82fa36760dd802119e1366e09d85d49b331a743b64d939b26365e10f834c9b2b1c9c3064d93935e1fa44728d91096d36362368d8c9b2324d421f844511d2230c1ae4d8f896e2494664844506b93636239835c89cf14e427385409b1715fc2c08ced04721e063c0829a91cb239411183f289cf009427348e5971e10fc4d78d8b11ca1a3c378890d1a3d362e3f489af1b162fdc49988c11879362e4d783f30eda362610f85fa9b0f08d41714d8590ee2dfa3f3cb8f11d110663f38419059528d65a98a348f2b1e542724d8380c22a4a180c10906021754382894e9b0326d43708c8e9aff1b042e9431b84e60b0418d8bb70546091c125835d075e1dea6b8c46b08e20d72581cb031ae2216a6bec2c105ce2edc1504d7b841a2e340544c8b8092322a3c9c2570f260a8a6bcc1bb17d618a40be44b3864a12cc68c43af8f4a0aa402583ae9aef22944764d758d3e06ea6b9c7a9050135c65828b329adf0f9c44989a718752f8e40f8be29adb1e0c4934d6b974e20b443c4d698b8e01726b3c5450afd359647b89229ac72dac5228d6184660b8a6afc7450ba9357603d87cd0536356e4318d59946a2d4c5964d578ac614443bd4d5596d629126a9c2b11a55268e4d188789aa318cc0bd4d4f8cb614626a6c6610cee150a6a5c221042635263958b929a8f195c5fb4d458cc21db26a0c69d187534fe2cb8b7c9a7b19dc33d80a09a772ed43f44377844a0dda69cc04d050534ce43c8d2f906a1fa21bbc09b06ed34961bd838505453486382871f189a083268bc7f518910dde68b83769a3b1c143878711026a175268bcd0d1a2e21e43d487e89a3705b41c44d17845226a268ac82b1a4134461ba837d0541343e1be82aa9a1b08a42fd4d0b891e2eea683c597061934161178be486ef0a941bb82a899f703dc42c4cd7858603c45fc408d811a0aaa5cdc977115225425ccc4eb0b5124ee2c084bb1275) (ReplayFast.packedGroup 6 0x14442e94b4d83120832598c13b00192b462c68c8b0ba52b1635c860c958317245c586f117252ad612d8298836706cc108834c8b2b32342ca8542953f17245e386870e5a1daa462c72f118a36c2527caad0ab929162128dbc946308d414d495d863a235c2228c4487c70f8c222843f188a2edc25a49338d9e1d3a46bcd13096a10fc19f41b38366084410a85fa90730fbc25b471b899e24145ac8a888a17193429e42d3888a10fc1ae41b3842206cc142850b05a6384238ac7390c190c7625b8d1307ca31120d9c2d3133e34ec285828504220b4c4cf820f181a03bc04e8839015606745f287cf00be2f3408f8879102a20b43be86ed063a333410a88d70e0a1c5438d876b17ce06cc12e84ef096a14ac2268d07154d235e66684bb1a610c7640a87cf0ce2199c54e870512ba336425a8ac315820ec449942d38a1608441428deb063a1fa41698dfb0fe9204667f88de8b931db43b4872717250c96330867717150c8643c87a70a790b4e18e87e90f2e37ac285828501de083c108819d00be2f94606809d0f9e02ac192871f05a60c8466684bb097a1fd408f882b1a610c8638f805f01de1b3c37186d90eda06cc25b84b5083e111421f8e0106ba047c415838b18b2115c27784eb148a2f9c5b58a9f0a590b4e3e786771a8a199c54e86cf126e1bdc49d84b71a262ad41d8844d1c022dcc08f82d2863b37ac285828501de083c108819d160e25ac376843b11ae05a40b581090182041400380290b920c743e78879102a1f6c408877d149e1c7c6e68321096a0ec45188bd310fe34a466c88a9169a2b1a518c6771461293e40a87cf021210ec376896b026e17342328ba707620cfc1fd8a9d042a1dac5c986a517a621fc562871d198e22b467088df19f2293a562c96b1bce2d4254ec6610cee1daa18ec3ef1a5a0c722e4c21111ae05ac142850b02d2030408280270056001c5838deb041e172451c86890a3214f251cc53b1a9e06da2e4c169042a172246bc50b0dda06744b58285160e37ac077820f0422017c0418be5181a02743e78879102a1f6c408877d1c2a030406288d70e3e21cc10a8a31199a12ec51c8d01089a12d419183d91ae528e666684bb16e22de45b98b31153a2b1466c4a318cc235145ab876a91af142c1428deb033a083c1088be5013a21e43ed88110efa20543e78c0d0156017c21d86ed01de20f42328215174e06cc3b5870511ae017c4b583b103661dac393872d0c1a183c51c892311ee23d45a848d78f9e25ac33886671a022dd45b88b6b16e629145b48a3105c6249c491823711ae23dc56882989c2b059c70188570255384e34d876c9c23267c5e68dcd1071383e3b687691c1b1ca45d54dfb9b9a0c926fcc6610cf61db25a8c96b19fe34045a888de80df01bc11b8da8863b12d418e82a09a5b12d415083a30505275e25e89d71a11339668984b506ea112c1ad83f887c712dc68983e31889334e277852a999b1604696852c974f12dc25a840b091a0d5c2254b6799a615fa5abc6b90e02181c3a44b4d96ae237a58cc96b19c928e64b58b6f16ce2a1c5b98a3916e20a6c11c8d0090e71f6c42b450b8fd637ec108820f1c16142c3f58797174e1fec142819d12d6119410a891910e605a40b5810901aa166c07c80f31a8a1da43b6843b001a1c143488b930262014402986a5105637e43e78de7138e0ec452b8b73149e2dc4670895108ae34d45228b6b169e238252bca43169a115c526c8ad11bd271e25b8beb06fe05f2439ce0b08ca25ac5f2808f181a1f3c05580f302ce042409580cd10561c7c6f3843b1c1a1b3c5e388730c722dbc5b68b67150e2cc45b98a4d14ae2c645b88ce10616337c186894f08ae097447b80e905aa331c0028ccd0f12271c2608b27145d38362ce876d0d221392705ce0301f203cc42c8e09981a05a2701c16b02ce04a4606450b8fd602740b58e0301f203cc285800c9c0f08cc0194e05978e1672701c16b0b33166429e4535810e307429a800d01e61672624c6090e911fd63fa8c4910f134460de8beb1a221944139819a9c0311c4235833f06ba111425b4dff8ed21db46fec729172521ce4b58bc70c7210ec4394dfb933e2ed26fcc3ef0546095c1be84b68b2b16543b64aa996b62aa26fbc40d059937d60448273055137b630486a08b931a6c3b6876b0d721724380862b0a75379e15988f51046253c69f830a9bbf135c29e4dc787a20a626c0c64b0c1e1a8a4e1c77309fe270c5854d4384be096c65c4ccd88ca20ac66d8d2a951b2c9c5464bd199c2115a583c7790eea2042569c8a7199921ce493892310fa21fc55242858686377c1428ad31bc221cc0dcc1b90ff12b4e6ef8ad3044617ea569cddf050a323c4da8343033a1fe455d8ad30446024c5838b778e56371a583c7690ed637b43804ad3844624623fcc1690ff205aa55dc087183a313400680f102cd21a66518de30ff303dc62642859bbe1fb43fc877b136a0d0c0ce8deb041e330c6b0896b08ca0a1443485fb0bf217a46c087110cee20ac08f874f160e2c0457d8a8716622dcc52b8ac516e216c44a884e9114e31fc3d84a6185da30340b48de702d50bbe07b800c85db03c40958166850b26d464783430ff2377c10786ed05da37ac6b08cc308ca06744b587ed0ef61e5c43c8961102a1c7c10a8bd10f9e0a140b4816b01aa0bbc07884b7028a)) (q (ReplayFast.packedGroup 6 0x80c4d687eb8fd62f1c34287310ed51fae3b687690e561a3a101ce51191e17cc7228a6316d2395c48c8203026611dc0b384b51a2603cc39f8375012201341fc8d1906460d6c5d982cc8407394472b89190be639145b4867d191e298c02f8833040603cc04883d10ff6166c4b58ce50eda1da42268d8108761f3c06a85f30fd6166c7198d890f2e1da44158a570e0a309c18b42039ca2395c48c85f31c8a2da433e8c8f14c6017c41981670ff6328c0848c4d026a1f3c1e8800f105610ec672844d04062d743b4825b0d9e2f1c31c896b16322f4c5b7887d0b2e354a72bc5f31c8a08845b44e559152115a729c417059939461148b7096d32da45314d658da635925cdc8271735393e27485b09c9b23e44a74e4b99fe1f5416f4e4982d6059c60e88589c4338840dd4e478e4e1a3a722c2130365390e3b4858b1901390636d8d649c7f020c0b44e338fd620d47194e3d91c234d446f4e3b8562036416f4e3990fe1bac4934e37911a134471aca8f167d38ce2f985110fd538c600b82e29c5f001c00481449c5b30340b54e2b98a21b743698a2e9ad708dc17148338fd620cc2f98d6b133a21e2288c58d01f21cfc5ad851095a70a6456988de9ad708a46b54e298e6e1da2713cc97169622e2712c1351abd353633d809d1a9923163f588330ff626744628bc6825305ac0b381290121388e11b829a9c4306dc1f2817c9c3f182c3504e1d978e1cbc70dc6870ed5386615782b31971385e5468a5e9ad7267c2f98d6a9c2b25fc4304e118e5e3806394860c9bf723346ff4deb956228fa6f1c46b01492e0e5e18dd5179223dc5c14dd5939e2acc2ae4dbd91de13e44e24db187e630ea6c7c8bf187d358603b867d1a9535463e58c849a9f1db43b486c10d1d352e3e4852c964701245914d4586460c9c3d4884c9677206c40c8bc892571b7c36a860481ff001c00580ff0bba04c404281688e7f03e4079800c87cf22f439f89a712ce2cec2e78c45125619341f388ea9a77217c22b8c999b262cd2496c9070c191c5621f8b8f088a3114496868b0e2920fe422883f0ef52fbe25b84b5087e0e9c1ae4b7385ba0b6c06c842517792dae02f816a96bb0c3414c8a3514a52c5611c8b1496b704c4095800c96a72f0c4e78bc911fe181238ac43f088a0d7445f83f3134e24b434b871512cd2d1e30e84d0968b27dc5998864967722f439f8bba8f7f1efc3d989c89673210c3478b24964f1c9c2b08c80964b1db43ca876a964700940064b218d72320258fc16702d604c40958b1d983a003258dc16702d604ac0484b1792fe21f458ac85d159e2cb2589c00d0ef619443d4805c96171f243e68b0987e20aaa582c233005a0a6c1d881bc95ef25a464d88428cd719ac57ac8ab11bd2bbe5508a2f179208f462847958e5a2f1a07ac0f501fa0032018c0310f292bb634a86890c1929ee26986950a7525664ac85d486370cb418d48c58ef223122c9c0f10b25051e4bf8146944b29ec5124a4194f62902550caf715412bae57b8af495cb2bdc5724ab195ee2ac254ccaf715312a3e57b8a8e93d32bdc4f44a0395ee280a557cb27155d2a5e5938a9694432c9c51049e7964e279a51ecb27147928ae5938a2a91df2d1c47749eb968e27aa1aacb4706a927165a389c495d32d1c5a24add968e2cea54acb4715292a2e5a38a8a943f2d1c50f4a29968e28a2566cb5d1599277e5ae89de800b2d740024aab96ba2ce2543cb5d155528765ae8a1c94e72d6c5394373950e0dca00eca870039285e5438a168d6f2c1435b4649960a192255ecb0515792b1e5828ac6942b2c1450a4ad996a62b62567cb53159d29965a98a6493832d4c4e047d996d61f623c4cb6b0f1129c65b58a708c432dac310440996d6102256dcb7315b52b5e5b98ad694cf2dcc5334a5d96e629724edcb7313b502fe5b980be808f2dcc02347d9964a1f6256dcb230fb11e8e59087a295b32c7c3d14ad7963a1e8a3c4cb150f112b5658d8788959f2c5c3c4477396261dca566cb0b0ee529ce58487728d6f2bbc35b4a7195d61ada534caed0d6d299e57486b68c932b743244a6595b6192252ecad90c91188656b86208c0b2b5430249eb959e18124efcacd0c091026539840893b729c4204439994d20e624e0ca6707310dce532837286ab29741aa40bf93d602fa023c9df008d00764ed801c800b2704002493992e23262180c2ff06010c6e3f2831a925b264449648c58c162312242c99109090ebe4c8893884ef09dc1d74be990c217925c4c99117dd2b464c88be88b270ccc5c4414792d2051a29bc59315a114d629b85349a6f380446b4abb95761fe25ffc9a71b1d2e060738b808b231c445ff45098b221422698c6771a891e4e6928792980b1164602482f8e1e20ba168c35b05a11c0e33d8702988319ec6204ba393162e8a5efc36917bd2ebe1e68bae9a5b26845604a9f8bb62a7a4aec99512b90f8e4ca83e28e8f0cc43a34869867a21a2694c33d1bc5341e1968d60932f0cb46ea48cf865a233a194c997065126ce4d289b2972b26845ca4cf3867633ca5f0c99917c12fb64c98bec99af0cbc66b48cb9332232a680c2291a95005e00b8d3697eb263c5fa4cf9805e354263dc65d18f52f3623b8326974f174c2ea87410a2d2dc60d98227069a17cc531822316d30b3c0798c0c96af344c25b846d067d2d4609e800c8a23) (q (ReplayFast.packedGroup 6 0x26827a3ce731e3308b477ac9a11a2531c61388bb718e13b6e35c8bfa9d8f0ec41f787cf11bd15b635d856c9a731c243868aa0854734e41514b5182722d4269fc3171a7e2df403589f89d1f061c02e4a3780d608dc747814c873328dc1cc49658e9e25944724d319a6236ea728cab51e3d391e4a0891c9a632a3c2674c018972150a4e0c3bb04b622b44e047fb8cca1fea5bdc1f519e11fee455870d0c922dec4a845ef8d321db2101ce5104063b1c1a685ef0ff626b478c49398ed2391c3b646858d0a1dac32a8c00918b3b2c3b947fb84063b1c72885ef1dea23143fd8dff069a1da410c87368ff724e477a8f471ca217bc76388c51a62080c1a5834d06720d144bb845910561fec38287689d8b1ccc3b4493984063b1c72885ef1dea23142e4834d0ed2086446a48c59dea080c763834b1e8e0d3419c83451ca217bc36786f90dde10bc4628edb13061f3c1e684591056126453f8a81183e258c6848ef312721c141108f48918b39444628e5104063b1c1a685ef1dea1bbc5e3872d1e923d1c1a5807b0c721be44c18345085e1f3c1e6833908b2126453f8a81183e28d455a8ec49e932e4c3b54f479dea3d1c1018ec71ca217bc1a682211c251a367a1868d0ed93d1e77a82031d8e0d347288f458dea084c7a1cb7718f13d0638986049e233b846df82df05623c4279fc68d16ed3cf6028800c9d8f08947634e1b8f5e0a9a598c7311c3504fe09f8b3086f31d7460183789e7706cc76c41c58db61c5c0e24ec78422394448c8ec69e730a6414d825f04722f2279bc18905a50c1615883049e6b061c4504f33813a1a7c2a1450b8a16150a798cc4d1e5f02740b24f2d93fe06da795c11d04ba0c3258ec23905291fee3fd87cf079a10c424c8a8112c623947798938884310846dd4a71810e2c72209c4130915071647b81c514e12c4602f8b109e5331340c382069e4f300c6264f25832a0832791c8f911ee1ff23e2c87d0f893c86230825b16b9393622e8e4c9e3f0a6c14c825d1d4919a627586690a5538367068c790e5e2f1a78ec4ed18c13c6e45488ad04dd3c6610987ea9e2f1eec2954f1597c22f1c39786850ed53c4e6ff87690eda1cbc3514edb8442084c76d4f1197862d8c5e489051e1f21f448f4e0d98f238343b64ad3946a258c5694f0d846a0f1c14d4f0b821e042c6284e43964a1da4721864d178d3c2643d88e09e0f248446d88a915493c1634b860c913322f445f860d11320d7255ac3bb15693c0e106820b174a030c3658f018836075277fcd8d06ba06241024c5d99123094345818b18ba224c6cf4efd85a612c277dc4d1151226fc27989bc98bf13b42758c5e9df325943a74c33836e30cc0cd4ef79aaa3b8277ac87504052bd63338af49de721fc33888e09de3120c0544eef89da22a456b4eed9dae150a775c4eb115616c44a88ac716f53b7676e8dba90231f0c4084ee9862e20a45e44ee78b16215a3e2c7c504721e22772c2050c96083275ac5d5040e08342b08eb49dc701641064ee185660b7a769c8231da53b7e11c82e29dbb0ac45e14ea99b263aa276dc7371c3a1da2766c69b014215021bcc6f50eba06dc0dd837902f91d5e3ab8ecc9daf1a6c2698ec090af215c65a4ecd8baa215e2b08b928407215c1018ed7044a0844763c21f1d8d37266e48b929d8f17bc7668ec69db323543b44ed78406215c11289189dab35545284bdb950a12620c0c9cf0302325a3e1c7c317b53b4e15988f50fb13b26103820d08263b22768c2a505560e741414ecf8b3a173c26f8d949d9b2e4c3778dc89d9723d44914ec9840e17440ea4ec7923217bc3ff876d0e622f1a762c6cf08762c62761c8ab0cfd1ab647b86ad12453b065bb87649d7f23d44a74e4b9c9609b26cac72d1b29165602f85948ca7194c71084d70a753af663c87310e562f1c5d5876c9d7705046af47258e4a27ac5794eb999fe236a75bc207041a3ad620981d49d67117447c84089d6302846ee4eaf88ca254269fcd531a7e0c5a756c29b05323aae11c8d2a9d53165c16c828706093a9e52c89fb02e53a9611b8235177905be4f5816f13893a8e0d881ad0a853a863dc8aa48adf1d042b74271890609c274fc8b711ea252274ec4ed09de2f2411c829b052e0e3c1374e9b84720a5a507ca0f15653a662418139064d3a5e33081ba8f27119418643a387460e9c3c988e89d2b02941ae44818902121c1ae4e93848e0a822f9c8df0be614aa748ce4b04dd3a3e14d8a3513e93a365128a909d1709241554e898c1e1832743c9d104dd3a160de8beb0ca2066a741ca8f145939fe4408e7e9c5713ac2778e2a9d0322b46dd4e7f878e23825e0c5b1061213ac1588bc09cfb0acc4e44e7b83aa02a273cc18b0e82083273bc187001939d639d87410c1939ce19f84ac9ce3061c0544e6f935639b646b8b571cd711cc1694e6982fa001c0a14e57910232e647c88f519712dc622584ac90af395c5b846dd8eee1dd442b46d38dba1b4c3024e678c521a82732c9ab11cd398e15983089cc31e0c5a34e5f951a28ba72ec273027a346272dc20d0826081a72cca5f1442090a72bc2310405392e0028a269c6723944708bc9151e2d1a65bc4eb196d36063e98922991f37d40064bb38aca17522f9c6471171080e2f98e45040620ca52bc94f1c962542419ca63010e307439f8c4d02cd080e72285f31ca2) (ReplayFast.packedGroup 6 0x1a742f882131ee33b040c58bc69edf116c22c81329edb269437c8d989ed717ec4d6876c9ed30b8c16d892301ba10145de4f678e7a12041054f659aaa2cac4324f63865e318a177c0f105dd3d860c381f3001a03dc0b14f5f8266318c05480f101ee39da7aec13504153d665f581bb0c521a2c3064edd855e3b727a8c9231e8f29245b64f2586ba00341fd80ab17793c662f889931c1a3c4c5f04f018e863c926f5c7d70abe37ac15f4e9d8da21812514c5e516fd242e6a48206900b21943fbc2ad06f70dec59544af8fe620143bd4195903e20740a04075832a1fdc03a8195087e12bc19f8227059912be1118074873b1f94257437b9aaa0b7a166c477066a12d203ac19505a610fc4d082cd0e5628a41bd8075043e2e4a1bdc47702660cd405484b503aa0e74067832280eb0b343988bf713421db4514873711aa2ddc307872b0e0a01d40ca82d312160e2c21f841f08ee3a741bd8d511652309c59a809916563554508897301c6207410f81bb19e2017c0b6814d0212044408680a9037e07540f38ca90bd61b6416f82e304723a941ff8a569d3b065416689a116ee10fc5c78f469453065416989a108ee28a25f7c89111d50b360ca82d3134211dc1668a29873e06247a884b48efb28b474e42cd832a0b4c4d0890b088a10fc23b820d114204e40ea86f10d961d9c3be82cc92170cc4662477d8282207403a813301c60424646814d13ee2ccc6a886990f9a217a166c9a108ee0bc460a83a1062a2fba0cac477032a28a41668b5104190b360ca82cd066a01d40718f5908ee268425883b106623c643e587050e6e1cc45bb88d512e620746a88bf70c1e2cd4594809918563254613821f067e1a441fd876d18f2017c03c81b70bd618d468f88f30836242c4a480a9101a22a445581090efa33b42d74c79829a0a6c14c8041021a3a941c988ad12a128a60ca82cd066a01d40718f5908ee268425883b106623c643e5800f14521cdc5bb88d512e620746a8860f166a2ca459680991856309c4b1821f067e05dc34883fb036e017c04b814d05360a6457a8041021a08e47528261072622b45a9894a9453003c0048195059a0cd403a80e31eb211dc4d084b107620cc478c87cb041a22840848141062a06fc1648973190a2cac59a8b2d043e28445e7809912c60cfc0a683fb00be018464680790ece06dc63c86cf17ee05b40f3857f0b0218e421a854b0a8e2f0c4e78dbb0c0a22b430e88da85930bc45f68f00832b0b3419a80751eb211dc4d084b106623c640ca82c9043e226e0c581b108cf2fdc3b342c9800e0e7c07183b113421f2c39b873116ee23544b98bf7033205dc642833f07ca06c40d68b35165a0fec3b680991856258c16480790bfe053414d829909be01040868ea50c6e22b443d88da859300242f584db020618dc019889b04a10656166833500ea3d6423b89a109620ec41988f190f960654382873711aa07dc4b9881d190a2cd45948c2b184e087c19f818707f60034164841d11e625244a788ad08ce29d453b8a5b145208d414d829500c23c6a0cacf5908ee268425882cd06623c6419a81950e6a0dee10f833e832b0e7c006813d030e065410583f917ee0d641bd81d51eb71b2c68f4f59859a089c19a4f57942e2cd27aac78f04a53d4e3e08864902f205c43043ab87561eb432a88509ea3087c19a4f4f91aa082a7a6c3f309613d2e4fb8b3310bd3d1e4488c3a9e33269c166833508ee3976258821f07e51a4e34988911879394e1ad8359001604e41648e991ae60c8a6e3c9c513dd35f640e886098e327dc59988608637196c0cc4319864635cc5e642cd88ee3d2c140c4771dea12b4140822307dd0a0623b8d13132a269c25681331dea01d418c82811a321f94257820b01520e7c18d82cd1ce6002c2fa431b873e11dc0998d190fca0d6416483f91c1230340c381b10b6e058c006884d01f200ac3d385fd0a7d0a0618c84771a26269c3e58075132a25a425681331dea0e7418d82810ef21ebc25785f50152164419f81b1035a0b240b1800d01f200ac371853f10ca19dc60c4c6f985e1d3a257c0cf1ca50c6e00580570152105c3f082cc863311dc6898995095a04cc1918bcd073a1ea4257407588ee111c1968f4d06320c6c1918bcd0f5201d42568d13073a2654257c28100ae013410681690b6e1f6c6a2407586320cb423b8f4d06360c8c5e687a9102a096422384af12d2269c3e58863166a30ac6378e7300ea371a637cf4d065a0c6c5e6847706320c8c3d4844706b20d6c1408007001631c2257c447095e0e741408007001631bc1ac8c7198e204044034c7197f2200c12a4c6f888e3d1a18dc32d088e11dc1608e731e320c6a3a5c0e5100d0c6e18d844708ee0cb41608e7305863d3468989a10e9634644248c71001a0ba40b3816318de021a638c0f702ce058c60e8c6f8bfa201a3a5c27b04f2003463780f702ce058c4038c1d0bfa0754305873b0332083218dc2c518e10c667a6832d08ee0c643a582c3001a0c6c72e474b865a11dc1918bcd04ea35f218cc32d04921d2c00f8f4f06322f346bec7db18e3200c3bd431988ee09243a5801f1afa313c7a78027088e0b04162831906ba1dec44e8c709afb0cb46be83228e970cb42238bf910061fc4160877b176e1d2a7a7c275065a0a92046c7c901193d36099832d08ee111c7a5cd13044e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac0dd8f8b0d3a01a40398b710bce3e045958b351aaa165c7928f871e253c967ba8f13859a2dce76e8b7296e301ec7c58b930d3a18a403c806900e63c4c7be8b7116562cd419a8d550b2e3b7440f8f2506120c1c7c28109089a35241064f8b80f61a7403c806900e625a448c8761119a1e4c5b8833518aa3dfe76e8f8296e31e4c03c806900e6017c5b58169004e21645ad8c4d1f0a31cc642479380f601e402f834114c22dac0b481b9190a207407b8109166a21642cb8792838301ec03c81d305220a24145805f07620704343869d07760f1c7bf896912321d844d088cd16e20d045b5816901ee03c479e4b7180f201a40398f8b16e20cd462a8edd103e119459a8597060d2dc603c805f02d201440cd835b06ae0e945b84f8b80f2017c7c58133066a05a27c5c06900e63b7440f8f899f0621727bfc07b0d2206ac5c9869d00f2017c7bd8f7f059a3e242fd834d096a07f40b44f8980e601a476e807b0d222e4c34e80791f123c4c7c18f7c9f133b742f3882110be3e0e5958d5516e53dfe03c807b1ef601a4039805f1f063dfc78985e71f022cd42cb8f879f0a0cd423c84b49f0b3b7408f882106113e064328ce912fe34de19a8d369e273c4c378897f0876301c64c8f809f0717ec1a684b502d20e940288e849eff01ec03c806900e63dd47be8b2b1aaa3dfc20f8f8180f201a403982e305b6035476e833516d53dfe25b8b731dba0cd2792cd2d1e4a2a7a7bec97310c93dd62f38f75193232127bdc341096e110c7b94f758be23dec19a8d371e4b10ec3b141c180f601e40e98291051601a4039805f076206f40e0817502ee3c947b98335069a0d0456285e70be22084077885f1656355417182dd083e10d42588edd188a3dd46c64ac58eda2b143b54f7b903e11947bd85e69ee712dc25a840b074a0d72792c07b00f2074c02f83b1037a0704013817702ea05fc1488289051601a403989191342233442183bb078e3c947bf8b6b0bce17c438f8c850dda2cac5948bcf183e29745b381dd16313c960c581891b1a2ddc306835d039e0fec1058dbb021204cc09a81951786321459a859706120ac41a0874999aa12b20e0c07b00f2074c02f83b1037a0a44145806900e607040c58187189a00340558bc30e920d7c0bc837f16ee18340e6820b08f611dc79289191342210c251881f0776058c6dd80d501e210947548e149e4b12dc3b3876b069a0d045fb8bc70bce207421d896d01de3aa442e4749830e00340c483b11b1a0d740e5820b16ee18d43a488431a811d261dd83c71e49070603d807903a6017c1d881bd05220a24145874903820d7c1b083c710863dcc3b6876b0c5e2b1632b8ac49ee7210c2fd85e70be23dcc2268c45074a20741ae846b1ef7047c7be4f73896a0cd476a83408ec703bc171474980f601e40e9805f076206f4148828905160e2c1c683bb10863dcc1ae8f7b081605f425a862f0e920cd41a68763023e20847bec85f18e60c327bdc4b1188a1d240be4f75903e179c08f8ce118e6217a3a4c6070c1218bc3b3876d0e92179a7b9c84306b205e41bf83871ef612dc2588f7511d63df419a83410cba256c21d860d0ece1dac37785e71dab03bc6748ea999320b8a0e0c07b00f2074c02f83b1037a0a44144828b00d201cc0e0835906ae05e41bf83871d52183431c818f0cae00340558bc314de36ec1e98ed512d224644d088cd08523dcc3b285e70be2207437689d29ee701cc0348079119a24647bf805f0ebe3e040608b6a9dab1dac25b85fb0bce0cd41a0811f1dba20841848ed516e53aa60bf807900d201cc02f860b033601447b986f10dde1ae47c0876b096e12c42fd85e7066a0d042268ce9023e3b7421d80ef1d522cd27c0c919119a3dfc5c84f7397b23dcc7ba891910863dfc0b481630bce17c406a871f190a1bb45958b29179e29745b34f7f866a0d0476e881f08ca3dfc5b94f75896e12c424683349ee726843b386c31a3d070603d807903a6017c0bf829105120a2c034807303812f6639488cd0ecd07061d881bd02da07040be86070c12183c3178f7317b23dd42fd89190ed93dd67ba87650e922d6c0b2816901aa0cd41a08edd103e119421d82d91eff3b541834f7592da179c2f8871f0e922074376876710c6210c5958b29183e309c52e8f23123a23444a44a5d8cce13ac4558a5c97b323346228dfb096a12c42f88341083e1bb407782e317b2079a7b9c9a10eda1d9c2fd85e70be21d24622895d09620cd41a0841f023e3b7441080ef05c63b5418441d385220a24034807300f6017c1d883b3079a0efc114869d037606f40e9817702f2084c792c189030e3c920e8c00d03a2061a0e9c07b00be1a740de8079037601a40398f7b1eea0d641c381751efa3dcc7bf81d3031618327bfc213030e07340064f7d934a35027b9cf7308663dec4c3869d0dda21945958b35183e165c109892316ee061c626800d041602ac2268bc31b7623e4202899909121dac18388210bcd3dee34e82030bf626b47b58d470ed61ae43804f7580f6017c34e81bd02fa009c03c81bb00d201cc7b98f750bce084c34e8b77031606241ae83fb1b762f0c06d854b1ef2119e4d284669ef3261c37688650afe3dde55e8b329eeb1a740b281091a8e261c4328b350b2e084c5bb8c6d02661dac41089991ede0c326a3c69d134a36646a3876a9ee7) (ReplayFast.packedGroup 6 0xd0410a81b887cf02fc4b481d305220a2c034807307ce266c1dd83c71efe21922abc38d072233841838c4b1f0225421f3c1c1017e25a4148881f10c62cac6aa81d305120a2c03c806900e601ec1f388631656307c6aa805f0dca10ec7ba892312a638ec16d84051ce10f9e4d383bb078e2dca05fc1c100f2074c1488289051601a4039805f0762271c5378b6b066a0d041f386e50dbe1b5405f8979103e218c38a8b2905620abc1598c27178631445b18a2f12061c344a48391116a0c0e0f081df1a7502fe0e983b100f601e402f807300d20a2c14482910382271c5378b6b066a0d042cd8a7907ce1b9436a8da70762107c169838b1f1a0f1c4c58edd1e261c5440d8819167627245588bc316c2297c2ab80d91202071c16c8a43017e0c0c4ed47159efa218a1f3ca790b3601e40e983b114de2dac1a08335138e070403d82910516017c7818f89102a207c1f384b1083e1c544c288651656355417180d5042a31b21f3c341093a311423a8f8f02ca03541f3898508761636754886487cf311444983e71a3e16344ac4f89938e0a447c4885e87cf1bcc2c583e69f1f04d45ad813102ea3a127c6c715100220fa7c4c07914f2070402f807b00e601a414481d314de0ec45b583350b360d041458f7d05620abc738c00513da2f0c59a85971ce236ec1c6830d042a048a738cb2b14220d7c1b283611ce23e0e10a81349ce3059406a873f03ce06fc10a8d8d1ce13df659a8597165635541838309089a04242588165083e035416c4f038b3601e40e983b114de2dac1a08335138e070403d8291051601a4039805f077619dc1e3898b1dba3c4c7818f889e6f12c479b820c9e273e0c7a94f039032206c40f8edd13162cec4e48bc314be036421282d9149630bc3a782150e0a04d423d8f0318d929e603c81d3076229bc5b58341066a271c0e0829105120a2c03480730dc603bc4a98a791656301c4c589c7038201e40e983b114de2dac1a0807300d20a2c19a86e301de0a24148895314f22cac6038985103e20542cd807b0e2a369e6d384b094f335545e782dd0b020ac425e8bc31675254e077885f16562cb46aa8bcf05ba0b8c2c082b1056610d425e851f17863b744a98bc88b3701e40e983b114de2dac1a08335138e07041488289051601a403988210b361b8c0778ed519d210d45958b2d1aaa2f3c16e8dd71dba13b44a9c39115b1166e53c844d03a601e41d88a6f16d60cd44e3882105220704144859b02120c3461c8b291e26218a2cdc1d3076229bc5b58a79093a113403c8335138e01cc034828b052207041a08f7500f60a2402f816501f21cfc7c58beb037618a40be835f070e0354410859b19d2347c5958b35165223cc6aa8597184e0b7476e83911efa1c3c4a94f8b842a061a6bcc357074a35e253cc07300d20a2c14881c1138e01e40e983b114de2dac1a08f75066a01ec02f84b1083e0b4c76a8a7902ca233c0c6873e94f30424039806905160a440e089c700f2074c1d88a6f16d60d047ba84b105a60cd4410885f0716074c03c83b114de2dac19a89c710420d040e0807b051201a4039805f166a2ca42cb8c95061a0c2415882af05663b741e38215178629e41c5846903121c3c7ac85af0d4a37527c3c54501a53e0605a8711000a27b40914efd9dba0b6c16e842701ba2ef2715c36706c2249a537c3b100f2074c03d8a6f1ef6271c0e0829105120a2c03480731c5617747ba8d371f0225e410a818908f63bf27c0c3b11ef621944108b351652165c613821503120b4c258844d08f63e041c88c4a9f030c1c1868edd023e0d7c0c48cc906b93df61d8838b071a0b4c18684b1023e11ea7bac6e5130a10ec4328b2b16522ccc6aa8c1f192a309c61782e305b6249c49180d906ce1f542028bc316c628fc6dd82bf071a0e444108c4b120a1c1c359874f0a4216a2715c3b100f2074c5378f7b138e070414580ef1c56261421d8ea9180d38ae1d8807903a601ec5378f7b0382271c148828900d201cc7928189059a0b4c258847b12f238aa792c215038131ce25d8c5294df271c0e0807b00f2074c148828900d201cc02f83b114de0cd41a08c73096238ac789c9791b4d38ae4328e2b06be113459a8b290b2e309c10a847b103e0c3418380b51dba00141c889ed12a21c3c0914e2b842a3632639c0790762017c03d82890522074c0e089c714de05645f5849d06fe31cc1ae840f042a02a2639c05f076201ec03c81d305120a440e089c714de12740ac835b00f60ec402f81bb17d618a40e0837f02fa08540048d7a96e338ac3a74a6f97d612dc25a88cf06fe11342058163188a0d74084897908e2207c532c30d18e6218a4e3c1c100f601e40e9828b00d201cc02f83b104060d3425b84b508162dac2f48a6517d606ec467862906fe058c6c6835d08e238bc4e34a65876212dc20f805f02fe3dec7b9835f06fe11140de86e501de19841718a4714962af42bf858116ce375c2a5851f0e162f0c5328a6f072222bc1e94b6b80f601e425a84b700be2dac0b488cf1ee60e940fe805106fe3a12467cbeb037618a41bf8793804e05f20e0c07b00f2074c14882890516017c1d881c117d606ec314869d07760f1c7c587930bf60d345b58027138d1e4e02f807b00f22fac0dd8f8b0d3a18a45b88341119e330c0fd8793138e179c0138e2f02c52dc603d805f00f2)) (q (ReplayFast.packedGroup 6 0x17ac42183f30eda2f1c37786849f2b0cb41608bf89f2729cc6958a1b1f153e46101881f1042233454f4f8f885210e46dd4f8d884610b46dd4a4f9b7a293a7c5c299052e0d8c1224f8988820d72660c88f18791d2e071874a8f431e840228cc089eb080c3e48a2f15422a346288b4909a213d43c18b9e9f0b10cc4034f81903a1c7c2d8461f8c3e00645654f7f879a0f2c34e4f7d8e6e1d9a65bc4ed196d136626c853e9c8f2604332874e96ab2d545b68e4711b13d4647c84271ea236fa128c00904a23dd608180329ed3140c3064f3d9da2015c1524f3b9cea3c96100817919e131a64828c6909b921d62a086250a7921ae04e82908c8b069c31b45c791aa1daa215c8ab0c8a25421d2c5c70b960e92210c42b08410e9610383a5041517865508b628ad30d340b444dd9c7629140e4409789ba307404b85e1045214e60d9834d05211376113809684572cfc6d240978bc2025c29c85cb045630744358168845717840048097036a137410f821793fe1a6c2a140978a72140c2f088750ad23c9430684db0a86025c10b88d504561ffa792c8750bc21c9c3ff82250ad1283e507855e9e0707246bfc4cf151628222b4c8750bc214e42828503000e30742a184dd09b600bc3bd860d0ad21c9c650876b186624642b48219194121d62f0869b10ea21e46bf8221069935fe10f869a90eb14e434d85310bc2246443a822b02d215b610781348a73178429c856d1afe1a6c5d587271e4a173c2b486bb0ef63c0c26e853d04563072792cd7f0bc214e434d81b509ba14f410f8c1c9e2710ec4934d7f8bc235fc0da84dd0a7a025c1168c1c9aff178429c8f25183a3c4c29e85d71afe136c6074021805e008429e4f258bc23c9429e822d012d3c962f08f250b9e15b426e87df0ef53c962f08539045a2bb45b5873a8adb3c94113856c9aff35fc2eb4f258bc23c9429e84db0ada3cec5b58e749e77178441a856d0bae3c4e5b581348adb178441a87790a720024101869b17561c9c2eb85cf0ada3c0c789821902693c4e34d85e11e253c9641a87790bc214e40048203012e30741168bab0e4e173c2b68f1384563c0e48c8f3a8a73150401285389ce3097414a4e578cda198c718cf2312452aae5558b429bd727842f94dc380d2334a6d3cb5b02c936966718bc51115361e06a816499a336ec7528bc301da0b8a5b8cdbb139a38c25b5c21d036529e644088e083a7118c0e94a6f886a361a4edc4bf0a59271e1c1817c92b302f46f5436586ca2b2a480c7cf1e3d1c5621d858c8aaf06fc2ab467b869a198433d8677013a17e40b581690b5706f40dd80c1004e3cf22cdc823062d163668489231cae249a2bdc97515fa2bec60f8c271aca249c69a89508aaf23cc6d2428b87e612dc67881bd00963dcc1d2819b0702370a144c3f30969074e22f8dba838308540fd40bf8d3a30fa059c3b100be01ec039806900f20a2c0e981c1017e25a4144820313560d344cf89af0dc20eec33b83c7071a1d3c57e8b0115f628446aa8bcf183e329461385570b1a17a42cd8715016623e449088d1129a113422f84ad031a3d8a059ca5914be27ec628854b01b615ec25d851f02e616ac05981e68e2b107c256821508ed166e7b4842714be31442a580dd0afd163603c805f0b35155e1018efd07fa17a453043fd9056393452f8c51022e152c2d7438d8e221c3c2f48291826a05a2144c0bf12d207040e9829105120a2c03c806900e60f9c38a838d068221945958b351652355460f8597184e0ff44ca899b07760f1c77e8edd0bba0b6c4108f85084e0c1c234835514ed0ff64b4881f0aae0ff41e38edd060e0c2422e8a5f18a202b416e43fd92d2207c2ab89a71202163416d830706120d841fe80ad1779163676e86e51c550e3638a80bf12d2070403c81d305220a24039805f0b1a058c08489db10c6299459a8b291666165c64a8c2f06120e344d3899b08ca04d438785af0b6202f42908b70871b1c5414489db00be01ec03c81d30b1a058c08481c1017e25a41488863166a165c1848a65071a0ec44e3806900e619dc1e38edd12b1276e1d8805f00f601e4144829103a6070405f89690e2a16340b189c707ce0a2c0348073103e20844ca899b0bba0eec33b83c712b2219464c8efc938f04242268a65103e208462284751f1d25664b484ad087a111c66a86e5186a25a410a874f026a049c0c487050e1e2fac0dd88a1133618a470f81d48b1b1c5405f8969038201ec03c81d305220a24145806900be0ec406a858d12b203ec07b80f1001a271c3308f8b0375271e37184ad089a25a44328b351666165c61782150e9e11ec3868709103e0c3418380b5157a33424acc0d50e2a02fc4b481c103a60a44144828b00f201a4039886516562cd45948d550b2e309c48083bb078e3b7416e490192d2266c40f855705ba0b8c1b08edc8b1b035420f858d031b063466a471587ce02fc0e0807b00f2074c148828b00d201cc02f83b1066a1c547928f6308ee03c47af84ad1ec2233a0c6c0f701e2233c0c6800c8e2b25a438a88631656355448085dd1eea254e10a807492030cd407782e3083e10ec10a82808e2b0cd44b4805f102a240409b871502c524067ba881d13291c560a980d5066a21945958d5505ba0ab410a8bcc87cf070403c81d300be0f9c19a859b82d2085409943e7838201ec03c81d307ce) (q (ReplayFast.packedGroup 6 0x3ef20dac2471fdd01de18f807700f2018c036805f036a16cc0df822507de36346b387af0c12073c35f86c906ba0e2c0c481bb17d61a740b6817d005e009c3e48ea901ca1f940a386ed10ca2cac50881e7083e3dd23f2c6a513422fb467984b112e6207c20f886316562cb45088d5512c6079c16f82e30dd20acc76e823f86c608fa3d7cff1172618340de81bb02ee06240e885d983960d722d9c07700f217643d7807700be16cc0de47af863e386c0da88d500ee01e402f86870d3a2e4c3e488350312061c0d8835d0fca08947fb897f121e207c4318b2b1aaa2f3c60f8f670ec23fe42e785170f5e0aa4153833b0466038c7fdc43b05c53fe62a2856101ca3fd6376857e9ecf25fc18f807700f2018c0368a9f19e60394376843b1c76275c49382e317860dbc5118242921f233448782f09c3701dc03c82251acf24641f78d8d18af0d2425a45b5979e359a2d9c05f00ee3fc446a85b317ee16d43b38225134116d603b88d50b6916ce03b88d50b6616d60d588348b67017c03b8ff102da06d418f88d500f2018c03681bb0312061c1ae8f670c1a05f401685b30eca1aec2e78e1b0a2d16ce35283fb11aa176c2f286ed01ca16cc10585b51fea1af43af8ce712da207c5f48b2b142235541128cf3087638ec62b81e69feb176c2f286ed0ece25a436688f30822243c40f8be91656307c49184331eeb10ec19d84ac9ecf23540bb813f1ecd06d646a807700be3dd47f881b5172618340dd81bd02ee06240c3813f06ba00340e58f678b66082a0dac05f00ee01e47ba831f11aa18240da81cf0d7e0d740c48beb02fa00b41278f670b721f941064f678ed2089448c8dfb1e7b1f6c4274ea98bb616720dac8d5036a20d645087e5844a36320dac60900be01dc7ba81b5037a05f403c807700be06f4016818703120c7c1278283054d16ce112846c849f1ea415341b580be01dc7ba8ff1030e21bc0c4835d00f23fd418f88d50d3a16cc5e386bb0d7a1d6c3ae814701ca320409f81fd174a20d414187e5036a093c15347e5902a01e402f87c9109e218c3f28b2b083a3554153841f04660b8c124483581ca205403c805f0f5220d415387c904660924431843b1d5121be3d385168b6701dc34e818906ba061c02f80791eea3fd418f88d51ff600347fc86cd0b6617143b48f67041611b44dc81b5106a21bc1278f3c9ff301dc46a8ff90d3a205418f807900be1f8c20a890f041625ac2dc87691ffa246425687c9109e0cec43187a901c610ec5958d63054d3ff64dc88669ff704ec2b5820b082a1b327fcc41108161b342e2820a9feb01dc7ba8ff503120d741128ff7934233227fac077044a3fce46a8d8d1a5a16e41064ff183161a1c0dd4f7580ee01e42ec431f91aa01dc03c805f02820c7c2418e79041a082c0c4818706ba1cd40e7800d172618340bb81bd0bb308941f7431f8282235418f8ff504190c7e46a814100ee017c03c818b030e3dd418f83e91fee00341268ff11902176c2ec859f03563fcc081878d00653fde03b805f00f223540c581871eea0c7c5c98141039a082c7fac22508ed0c7e1f48141037a39dc1c181791fe218342ec81cd063e082a7bac077031601e41f4805f1eea06f473b81790ad618327bac54500ee061c0c5807907d2050446a805f0d3a2e4c0d5856b0ac21b24006820b049a11dc2448ff112ee0c7c2eb85e51eea3fce19582aa9eeb017c64d80e716562f3c2be84b91ee90c7e18f8313054139de0de81bb02ea39da7f8c51704ea0a9a2aacc510aaa27227f7c33b05553fb63b988ad192d3fae15f8a410ee50406003800b0201226661d8899187d3c163458f0483d31a7431781e89fd31ccc3b5453f8c6614fa69ecd3d055537761988ddc9fcf1f2454c8bc3097e14a46a586670a013f9657b869a9a230d5c1bf8d109fc708cc1554fe1897216727efc5db0ec93f764bf8864968b2d140a64fdb81c201ac0a64fd98bbe140c2a04fc18bbe3f027ebc9f71fab2ccc6a84fd392d235f448c481790ca205c7a987b517913f462be857f0c32133a78ec0791e393f3e30e84ce9a5f179469789a292030ec448083f29f9b21fc493483992320d2441c4eb98c3e16026d9caa10dd236ca11fc23f06de3ae27e5cbc3147d31ae1f985c9014e36546354fc98dda248a38ac6ed0e293f1e30e861311b13f1612f8d2b0ee601ac7868c968e3b22ac38e89509f8722b41c788de9f8336543b24fbf88760b7a7dec7ef1f7720043bd4d5b84ba096c5e18c5114be28fc1e382bd1ab63ab27dcc7050e3e176c3b44fb78c6a30ea7dac35702f230c27d9c4bd0af13ec61f981bc9893181c6244faf8cc21a7434d87c910c62cd45968099193e053400a8d4a99eb33d40a64c7198e205327d6c8611eee1602748c4ef09da3a426c7cd8f06b938064658e0118293eae4cc8f149f531e942574fa795062cbc42e4fa581ca3e8e07184ae810326f44f180809f431ef442e46eb8dea1baa758c7c91d61064634381908dd72f1c3ae81908db71b6c3758aa09f3f1f2442d4f9d877a0f246dd4f9b8f7a397e4bf89d2968f21fc72f8b469847308c5b64f1b98462de24eace3913a932be4bf87c9195d383612c82a09b3f17ac706455b938a273c556855b0c0930a651a896305323c6c46d419199aa110c2538c290322367a2adc55b03893e66294852b1f2f184c26846858d32) (ReplayFast.packedGroup 6 0x2ce22b1c3130446020a29ec2031962083423d884f08ed0c4e29e83130aca088c606453d8626080c2b185c10b8a1cfc2ee853d02ce0cd442788cd0b9716243b4453d84060c4c2b280910ac61dec2e085c50e7e016c2ee853d095e20040b387650ed20d3c34789b9109514f62c483138e7e017c02d88150bba135c367853d0e722f943da8bc70df22e4c0b386390b962c9443a89570626223a4abc203069e12ba447c2131cf121d626a82030f9a17741a083351672233421d89d318aa356455a47b589aa080c3e685dd0e7e135c36788150fca059c3da86610cee21d46408229066a02fc79e874490eb080c28b86590fb612bc3bd88010f16381461e834f1376212a39cc7390fca177439f84d7102a017c29e84d50cf2080c36785dd02ce1ed43e6822f068d1f96101898b130a25e44c787e5111e20fa3dac863165a2ccc64f8c2f0a561d3c274870519011ce629e85dd0e7e135c367805f00b6205426a82030dea2f1c37c8d950c72320432685cb02ce1dac39c8221068223341a38335167210ec4e9825b0b791ce610187c90f9a266479e83328b9717744b48b248a7b04d45ad820f011d142e024804f1901016e285805b0ac218242ee85cb0092013c593853d1901172e28585610c16177439f87b509ad142e02d85610c1613542ee808f181a020c5ad80f310de2c8426b405b8c12182c26a85dd0406142c07c873f01f62d6c4ec8739183a38fc5938d95178e016402d887512ae1d942178c050b96126410983b11efe396c10683331af2122a2e5c5cb102a3e9c1014c1d8a16276439c80f916b603cc2ee8229040638244abcf3d06691ce607c8b5b0e7e1584304860b09aa177439c8c8100b2255c1148e210d4202fc23d820c92af1cfc07c8b5b0ac2177439c8c8100b2182c5e38e431bf6255c109820c93b3142c111822113b12f5e1018987131a2c4e447831e93b3182c5e386091b2a03e45ad84d50bba1d9435188431c8521d607c8b5b0bba25a472145cb84061f343ed877b109e1e3c19982a48b33218c292852f93b22cca285c5610c16177426b8bc71f0617740b244d78b3a1f6c3c6877a89ab135c2ee850b0a0e1cfc26a85cb02c9135626b85070e7e140c26a85990bba14bc2ce87b584462f1a2dec7cb07a230b442e453595422cfc5178a3d11f223d455287b5057e21745958d55183e0b6c493836f1115135e26a85dd0b7a2d6c26b88751b22188c29a45bd983a377a29ec21b1ce9126e3da849a89af13542ee8c811cea365410d859889ab142c2ee85610ac617142b285bd14e214f45eb887509ae1354589860c8a17142c11185989c0b23b42558c3c9933097469589cf11f618122c3c99b188a339a285c5dd1932161c7978b5b01f2135c2858e049e5f177464c85870ba6141c281873f178e3cba2c3c5610b0e2eac2a14f2f8baa16742698d949933177460e808714e22d6c39f85650ba6140c2978e048b7f3b7c64c8fa080df03a403745998bba16642df8f2e8b3302742ee873f0a0e16622dfc09d0bba2d6c26b853d0a062d6c07c84d70bba16fc2ce8f83178d3dd63e5885d16562cd460f85971a12354a742cbeb1d0a0ea41504f67866636d65f281628fe31fc43bd4c8f81e203dc6474c31870e22924adc25f04b622da3d6c21d017d123636986050cda1d3a1d6c11904ba299205fc7ad017d07a606a810902c902fe10a81e905160cd41f9869d1b6a05842f381bb017e19741d68bf705a61d9c258895b091a31241ac8c30817f0fcc05f4db58d3a0fcc6a3876d0ed61bdc5fb86551b4214fe44988ea83d30fcc0f4869f187e07a472c83f30d3e02740dd8db50cba0eb40cd800700b214fc0be4f158fae0ac42ae4da78bba369a0f4c21503d1373e0dd81610ed507a634e8db505160fcc6e781e9187e36841d68c319b4230c40be8007033507a61f98db50d3a373c145834108760d341a387cd066a183c0f487670eda1c142f385f1023e20846748ed501de1bb45948239192a33626e7c607187e19746d04c31837a33c461881610c0e2b126dac3f306ae36d4258838106fe085434e8dce9cb30fcc34f809d037936d61ab835905160cd42468db502c208541f9869d0eda1dac39786b91f6a18326dac3f3042a1a740de838718750a2e3d6828a88170e4414c428b87e6102c14484b706fe36d41454d778dc21d3a205c40b0f5b0854421405780ae0a0c0cd87750f5a181c6bb4e2780ae0aa2643cc870e9d386e3e688628817102c6dac2150d39102e1448d7107e612dc2058c451b6a12326cbc2e31b2e16026c7c25b04be389a478c88d15422cfa1b6c8f11b1d006600c836d0f0e39626c5c2631b15230645d82828f83181464b82351daa1f043da8cec904b290c59484570f6a33a2368c6d10a8e15fa3f3c549104a16ba394c8c10d1630fa17dc2fb05f216ba182c5e30baa04246a9881910362cec3b98ab1192e157c12d83048b67088434e431f8fde0c7c45d8fba863f1f9418f89070fce16ca18fc991187a0c7c3f2899111d2302c68f86f30df208bc345431f93221ca418f8c3c921f17c478a4729863e1f944c887291212340460a47298fca1ca448387e78d1e08bc782472993221f9460a88e9170a08bc394868e8fcb0c7c4c887e5087e1f9a41ac82109d61c2c2d847e58fca0c7c4c887e7121211bc68f8c150c961bca3f2c31f0b67264461e431f9176)))) (q (q (ReplayFast.packedGroup 6 0x20045ad81c30e7639d444882231e0a36c2192c203049e177426a80ff025620045ad81c3064a25e43e6867708ae1d0458880751b4e1bcc40f886304462cb46068c9f0aca3f846a54457842a093a192c2150e8904ae114824e809f2d6c02d85dd0256003402785d6849f1774127832508ae14440b28c0d0256084c46a451184420c9222bc5c106490f7e40c885c864b0c94127805b09aa177410184570a1e0f7c0b28c0d0106159409585d30e5a145c3bc877510150f7e2ee89d3064a093c101897f07be2cac60f84570a1e10ec71c8a9f119a39045948c27166a165c6aa80ff021204d45ad8137001e3e442328e3b061a1c7412e8bbe88af17744e984d50cfa03fc1e8807b064a080c4bf824f0f9a0f7c5958b35165a355460f8c2b12c60a6c14c88e511be0e5c3cf856d04fe059c21d8237066a38ec22b825d1d4a2f0c4e78ead05aa23f459d8ab30fb2248c354855887bf135410180ff0f9a016c2ee885d0a222d6c09b881f0e6623345928769178e162432683de8a2317744e9805b02ce315439988cd0b961752192c24f09aa080c07f87cd00b6177437c85630a7a34b44d089d30a2227646ca807b0e722c9419289730c4a3aa43f785c30b7620040b3877b18aa2b4c596458b869e201a2b1c6f900b6177411082130b9204d43ab8cb48ab722341228537944a2d02127c627049d14463998630849f177402d80f916b6093c079873f0ac6274c4ab85cd0a6e156c3f785108ab70cd42328203103e03fc07d873f006a035421d8c5516562ca46aa8c1f184e38ec77082e31c721c742ad45118bba016c40085110ef514de2ee805b0e7e03e45ad8169009e14da07fc5dd0b160d1c37d881101fe1cfa393c7791da1016602c85d68b1708a42c546fb8bba03ec19e8b1a8d4f04dc19981688cbf21f4684891f0d562412318c9930df21da22c5c58b0c4f1cfc2ee805b01e603e45ad82130b99173e5978c7c8b9b376c46a805980b23ad22c5c5dd0b1605942e0c2130269162e1108be487bf3b3c3ca85ce870b19f471e424f8ac21c9c2ea41c380b6177409585d50bae355c006412b80b617740958bb2832f1a9c64e405b89aa080c02d85c103861f340cb873f010a08a444741978406177426a85c103861f340cb805b102234140b2419789aa080c02d85c103861f342ee813516b603e410e881080b7135410185c103861f343e4805b0f4e1dd43bc85dd0c4e065c3478b2716b603e43188b1a832f135410185c103861f343e4805b0f4e1e942ee8b25049e23b41ef83f5070a2f1c3a9865f0b1604d409881968b17135410185c103861f3402d87a70bba174464080910b1605921c2c4d5040617040e187cd00b6189c3ba87790bba0e12127c5dd164a189c26a82030b82070c3e6805b0eea1de412783858eca17344058d28849f135410185c103861f2447186270f9a016c3d387a90eea177437a8753114a0e14692824f02aa1744048463190160cf2313c4d5040617040e187c90bba1be44d289388b83016c42285dd04061f943da896d12f61c9c29e41c380b61e9c0e186310c4e17043ba87790bba080c40582131a59189e2ee813511aa189c7738c808c63070c02d87a70f52177410a813516d218c439f815b1d1d18c60e185dd042a2da409a8203102a016c42484d510c62cb464f85c10f4e1e94636805f17ca30341a785650ba239d437d859d09721894318852d0cee381237dc7750ef2080c40586fa90230d1c58d45c180b61e9c0e180fb0b82189c2ee82130a1d189e2ee813511aa31b42e88c0c8b83070c2ee82290a1f0d0453041c38442143c111805b108a21243cb881509aa1774101881108ca274c0e186f9134214f47dc8b250b823654313862510ba3aa45958b2901aa1cfc6aa8c2712a2253c45688f31a3e107c22b834701fd070e101843b10ba2cac5948b2d1aaa309c4b18e3b0385276630586090e4e1bbc351876493a72ce442187270dde1da20e1c1c30876307c72084650cfa1c7471c8a2f15422abc7ce85591da638f20e1c43b03860abc75948118446143c02d87a7108a212440a84d50bba080c09a88d5164e17446408b390a8a19f429e843b10ba2cac5968c1f1da6258c7208e3910220f44048888e8a7b1be44d087688a1f177407d820f044204d413f45018626140426bc6410c8e2542189c04500860c3213fc34102cd016e13f82290626135c09a805b0bba23540b280f31d6e09fc18984d70bba04d40b2873f0442061a13fc4d7026a0c4c2ee820314c6059419a873f04fe23544ab8e43109e128c7718cb084ff177418984d7026a059439f8a63066a223c02d84d50446061c4dd850f07b20cfc13f8d691cb5143e0c38beb037618a43508e750a1e14f24ddc3f31eb121d633b867907e6061c7ac44d7842a135a2e2c30d0616097c73e44d78626084c44784d5040621d43e4805b0f6a20542ee89bb02d605941a083350212171426b86cf178e1be431c843b13ba23341078e1c93770c4c10982030bba03e45ad8169066a3cf44ab455b846e156a4abc733119a390a447c5dd068e05ac39f80ff01f521d6109805b0bba2ce4109883f843602fa3dac2030fca158c4bd87b5107d158e4b485dd04062ce44bf89730df23b12189c3130ac51ed6101897b17ad158e2b188d50f690c4e189820f01051ed62ee8313009e0124025805b1d911ce62ee83cb07a2) (q (ReplayFast.packedGroup 6 0x138e1978f5f0e6a04cc0e78f611d6d110605783f300b2261c34580571976105460385f6882b0cbc7018cfb02d1066e70d85f680b31a2c34e80af170a0fb41f989a50336119c303841512f6242445e80591c01105602b868b0d3a26940cd876b0bee1f343b385e708ce1aa40578b8508820fcc1098f63031620840db8863166a165c20a8c4d1cb5105630589a500123adc0848159005a2fe449782ad17e60c2a0cdc6a9015e2e14220868b134a1a7402b83f307c21c1420a80070eae06dc32b8d4717ee066c2fb85e709c63d8c5bb87370f9a22444bd8d1f10c623cc5948c271a291d5e20a868b015e0fcc0bb87568e831f342fb8dc089c72074410890915a110560578b8508821a2c4d284e303521dec44886f70e82347c62684148ef702bc27183ed02f9138e057868b0d3a0fcc0db86571a8e2fdc2fb85f11006138c653875784262dda354c0af170a110434583f301ee0bbc10986a8831f181c0c7817d036d1d064d283ed170a05f431786351b32347c2f38c4912111aa64d2869d136631340c38e5b036e1d445bb86351a3e105620d841501511a2e057822907e519e62f18c6c8b7723cc20d84150b22253a057c563015d0bae1a285e912c102be175869d1fe206ec0de818703120bbc2dd8511015e1ddc3bc885111da30fc31a8387114a2692288c3450bf605aa057c2eb0d3a06f40dd818705de1a2c7f88f630b7619e43ba879700ae207c3e680af0be2179c3548c4d02c60d0422c897b10c62ca461386270a22119c453872d8e0a2542313c459103e1f344bd8863166a165c7958b2b183e2f3c37684331bae248c07588f90c4d1aa634e817716ee2024233462792da11643e6881f10c62cac59a8bcf183e165c5428f2b08b21f3421986ed0ba612644938dd711120ecc06d8bbc815f015c3e6818705de3d8c40f81890d3a06e463689b302ca0d044b68433021231340ff8f6f10c62994007817702ea1d945958b3504b60974313835d0d9e2f3c60f85970ba60fec18589271bae222452f80af18a11a2e2fb8f31005e3cca33cc1890d3a015c3bd8851187e25a442189ad134a10cc476887b112e22543c8817d0012189c376892716da2cbc60385f7042d189e2f88f708ba710cc40f84590dda301c5958b35183e165c5428ecb1246126447c83b3077e297c6a18a3d14ca0c1c05a82bc8b770bac34e81bb1fe2015c4cc87371ef61d9c3b586cf17ee17ec2fb8433130e301c2c4cb2b183e249c43d8d4085d70bac62686a905d631341ac83570cf216240de8beb1e0a061c00680f1039a058c313820b1a020d022c4c67906ae0d642c482eb189a16ec2e981bb1cee062c078872902c6189c0e6820b0d821cb22e9c70f00ae1984345869f0356081431380fb0dc626d44bc881d0ba51736581874e8b77162433c870f05d6313402b86e512de16ec73b86610d3e1d3c5808b2f0b9a1ce640e8e1a8cf30bac62686790b7639da33cc2eb189a1ce433c8bea8e733c1439e81ab0e7117764c88d1e8b130bac62685dd0e8a162439cc20d045211ea2c4c2eb189a17743a28589030e062c00680f102c61ca40e6856b0e5b0b9406947299e0a1bee30685d982f206f22c4c4810b12082c0c381890bb200322eec2eb189a1774354c5890cf3061c2dd800c8bbb0bac626835906ae0d7c2ee800d1cee00d40c386611e0a1a7c5f586a50e7605b4794820d037e189c06a8229009e1b8c02b82850682145c23b8979103e386c5958b35166628445e78597185e079c2bf85810e9e10a425d870d0c0a2f9c64b80b719c1189e7b1816309160d022eec2eb189a16ee07885bb02c5175e3a28481169a170e240835d081e082a175c5d705d6170a2ebc0f70b9a170c7b1805702c604d441082290a2e378466a86e5130a266c0c4870f0376198434f85d38e9e305c70d45cd868a08a42e5c9af1bc1170e07b85bb02c608a42568d8d03fa17060ba8bea8b7708a41a0456d935a17ec5dc4563842602fa02bc0570ac603c400683f517ca0cf42b68e270b132fac0dd869702f915b61fa88c28ab321ec61d40578ac615641fa8be5067a058c62687ad0d3a06ec02882a905560ea412382830336015c4d287288ac70fd45f2833d1d1515661fa8be5067a15640b18e8b10b115661fa833d191d14f60c48cd5095a230c6c6451785162ffa288c9a50d3a23ac0de8893112205f226ac8030fe1115e49c8b8b0de21a3a095c04f0256115c4d388e9184a0e9c42887790eea203222bcb8f1b6e0fca1f3cd1f0fba2032095c893107e363207fc81f1e363aba02dcea516e501661098480809f093c10a812b009e03e45ad80f30e7e093c02d84d50bba016439d80ff0cf2303443a40ff8406093c2ee805b009e1cfc07980f916b601643a289791cea183c39d870501fe03ec06a84d50f9a088c6068b69030e0cd44dd881f10c62cac59a8b29165a2ccc6aa8c2b184e327c4b18c2f0e9e1b540f085bf14ae1174230832507ce395446f43258dca1f34786852b192e2d04495861b0c8e2e8a027c24f0bba013c22b8223011e31b20e1c6770cf202fa027c24f09aa0c9433b81c30dca080c4c280ff0f9a369c60d804e864b093c0e186e5040626140958b5b09aa03fc3e6805b0bba115c6d38167009e0d0439d843b10ca088c5958c0d01063c1460f8565124e174c5d3887b0f5638120e1c24f042a04ac19289a7049e) (ReplayFast.packedGroup 6 0x24041f7492f92d62752194c13b0651243e2ef821691fb25ac5aa458d92d61632474c98112c9238e38c8eea9187008c58240af86b602ba39cc96d0e7122967f2891886f317ac1bc489792d638f20c7c007031d223e2ef8c6a90eb3f4c46641918c0e0642435c783168d1fee4ba87fa90af263464d43a387360e8a2cac5eb0b2921263de8b16908b2bdc48c424f9042093a41fc8211c3515b61a5856c86db26441b6483388763f22405c0e71b0d200e4b68eca8fe31f2c75847eb8e3229723f2c46113811ed637c8f188d1b17b43464281866a0a023d6c39b1af102363e5808c8f5717ac76b479f8bb6215a3cac96f1ac91dee33b8d4c8edf38746ff47419332243a354c43d1f2916ae64585aa8d17178c435447d88fa394a32bc5f10fd5189e2fb8e128ba7233471445cb800e3ca22e4c5e70b9116de4668cc28ac7212c75d45178bd63af223fc32d1bc50f7e2ed8b26874f176c4e94129866604a2163c5e3163d0a2e2f68832828f26040a3414f805a271a02cc4bd0f8e14b202bc56300ae0d140dc8d0d0b95015e16387ad047a016404e82c707be17f414583a702ae058402b814f181a03c4055805f045211fa280c81510420b0c193447f930a1f344cd881d10c62cd45948b33192a309c617847f087a110c66a849f1dfe062477286071b4111fe38784ad089a363423b894f06be39342d288f711ea096c6dd8c97156212342ae8b9887bf0a2c1d382c700b208f40ab8161013a053c60680f1011e015c02783df0452266c4c28c07166630bc5968c9f1652309c59a859718562cac60f8a110dc21f34055805f08fe138c256844d1b1a11dc40f8503040e069c28b85a504be097412d8f8f15322f0c28084bf0a5116962cb8c2b052e0c1c1198559855a2fe228bc35f1246249c47c887b071208cc14b829b04b629ac1e945038e763c1479d44e399aa127c0c480a888ff266c37080ab037e033c0e581cd1e0a11fc20f844319aa127c4918927071606241068d6519e2368438285b702da183c3a78e9903ce198c075848d145e3c8c6288a25111209747c5447f8eae2fe4739838316f50f7e3d682c68517016411e816107be0a2c6f043df84520b1a1d3c059058e08f40b0814f0452145a163c059047a055c0b0814f181a03c404780570d3a158c23f89a507be0b1c06784e306ba06240548da1074e2fba1efc4e307be30ea271c893187511fe02c8563047a17c42f3815702c2027402b87cd0106303402f86ed08fe25a442189990eb210cc40e873916562cd45948b2d183e2a146138c9f1246249c76588f909c60b0c288844d090612641af83b3192e2d04281876f09da222c25d85288a07120c1af88f9089a12641d98c971696297c28189c9116e12f427585288a2308341938323031235ca281c8f9089a120c24c895106be0ecc38c8a5f1e46221c4e444e38f9a174c3b7862688ff08f42f88059029e1a742b186ed02c2015c04e81fb130e10cc60383e19656307c2ac892687bf24d43ab424f902a207423f8326847b093c114823c865339e43a2820b01a2357c12ac86f190108f602b805900be0274606824f01e2095419483df09c602ac34e89b307c211042198e1b08b22cd45948597150a309c24c83b3077e325c52f8dbb15662be45a58a3d047a140c47b88f5057a157c2ae830704be189a281c94f12961abc321895b0e42169418644e38652108c114869d13660f8470d8b2b1652307c61384411c9a23e438287650d9e248a220c9990e6e1daa1efc213049f0d0414581b8847b0f7c5968c9f1652325459a85971656307c5e784330f9a1164220824f1e56314411e84e30b5214a438c84c31e81138e27684eb0ee61b6c765423d993e1f34262823d0a5214b47208acf09d6185430244418f9a1bb47d985d287c31a74410881f09c50f7e3e683df1ea6386c40d89c88653263c34e844084ab0cbc701414f87e60164194834502c2015c04e8c0d035a023c0418b8507da0f8412a8155029e084c11489b2888325a44c78d9917ea1daa0a7c3f3170a0ec44c384330882208470d8b35150a084c24c81cb029d11061f98987180e2cd454282290cad0ca61f9805700b2023c6068b8507da0b1c0d680f10eae302c207821305d731340544255858e0cbc42c80af1816095466b40af814a35cc1934059815e0fcc114805905d60d1405783ed0d3a17ec4d68f6b0a220ca40dc876b01ee0bbc35c8c49031e1832175c3450bd20bac0dc8b6b1359016605783f30d161a7402c89870882179c20a865715062cbc281885d103e26647f445038882016405783f3130e015c34585e7082a195c5418b2f180e1a743a08bf10a0e140c1778c6d02ca30cc0178b5a8caf0fcc21989870d3a0ec424c821308b2138e4cc85c6888302bc02c868b00ae1aa422080fb0be210540b285f117c20fcc22c881d130e0ec4219849915062cbc70d8656888302bc1f98059130e1a2c34e8b85076210cc3768441103a21845958b35183e2a144938499042621ec22684591ede138c1978415014a1d641d58c3c8eaf2fe412ac78f04a91aa605783f30d162e1435484150ea2084c23e84e28d531b3c220881d015e0fcc02c8433130e0ec422c8cbf0931195e34e83f304263c9a220c0af07e6016421989870d162e141d8899908822cac59a8c1f150a1264109844d0e6e248c4798ce7182a22ec27187db05e5))) (q (ReplayFast.packedGroup 6 0x352437b876d05ca0cfc4eec91713ba12c258dcb1b134201d41a884b51cd612da58dcb770c1e1c1440e896d10c22cac59a8b29165a355460f8099184e327c0a681130222043421d8edf05c60b7c58f8237139e2f0c5488a3f09a2390430283ff0d0a13ac3e6852887ff295c45583ff1636252258fc2e305be08dc5e18a3f106623e458dc8f5057d2b16299805f0406246458d8189035a06bc5628a6b096a12c43ff8093066e107c16987050e6e044c415814d18c233dc4f989f10a96355461c8dbf19c633845e884f919a12c6e29989191662080c02f88a101522ddc39b8d490212183c049876d0d9e2fdc317843b19e20ec41f783f312d605344f989f113ea35545e78c1f187228d44b182df0afe390405e885113fe04e4415899117a121462c087cf15ea2f9c6c582988a6714cc4d88851114202a45bb87371a921d440498b1b07de29aa58dc0490212080c02f8ca90146050c5918d9d02ee053419b863707e627cc737887b12d6307c3768f1290a314cc48c81ad10ee12d2299c05f0a662334421875904162284084885119ea3542299c05f0a6622840548b770e6e35240848b1107de02846788635029a30ec58bc9f70f922ccc6424b1180be05344fb8b331aa20fcc7db8cf08a67062c0c481ad030e069c0d78851096a12c420f8cd505a60d4458885eb13fe14cc376813904162ddc39b87510c6e20744b6887b10c230844934b1180be17fc05187cd178e003c0128f7d0ece20744b68b7710b618dc5958b3510f6355460f8099123e0b7c0a688f911ea02d40888fcb057d29ae48c8c5690a302840d7805f07de06240c585ff178e29ac4fc88511efa2084089896d18e127e63ac887504162cd408489f8960b0cec3a445d98c1a2e4c2ec4b0386ba072c0e78cef0f5d2bde1f781bb17d619846a48b930d3a1a443b08851118212c4450820d06fe073473448c1822620843e4844d08f636344b98c8506be299459a8b2d0132165c4b1814d06163f0c03680631db90a0e040828307de06ec29e85db11aa06f40b68189118229ac3b3843b0dda25a44668845165628446aa8bcf183e079c16f857f1c82100c153895891830fbc0dd853d0bb617940de816d030e06247f886cf17ee18bc3af8701029e214435286bd054e2cac5078e1510c225b44608c3e941f205440f847b05e10a9e21d8a111aaa2f3c0f38ee11c7615fc50784dc8507235404083ef037a05b40dd853d1fe21ffc696876b0eca25a446688430d9e18bc5e3843b108a1f2430689d716562cb43528a111aaa2f3c60f896303ce3fec2c0857f100638e411f80bb01c3006c2af8243143e2ab2040c3ef0376061c0c481bd0102177c65a862f029e3b3415382ab0a0a0a0c19840818102038456fc5eb1dd903861f781bb0312020453581bd02da14f40c38ff101c22b443b3896912322334421881d1c2a2cac5088d55179e307c569860d0aaf10ec376883303ce155c2bf4ad382da183c0bc817706ba10ec376800d0e6a079c72085811a1235fc26e4ad1830e2ddc39b81f703fe05e40bb8d670876040c376800d12da20744308b2b1aaa2f3c5e58acf9f0e15fa535c9a105a61d9c10084b081c302041f781bd14d61db44288f7d0ece26c4410896d16ee218431a80e1187529ae1f781bb0a7a24644668843103a38545958d55179e3fec00d8a5d8dda1602040c3ef037614f40c38189037a3fc45fb862f16ee053c30686bd14ba1d7c4d888511042044c5358b2b166a02046aa80991ff600440a64a6b90c238544b6847b182a230646082a6810329743af8851022626c441083ef037614f47f881bd0c5e183435f86a516ee2f1c5fb843b0d9e05b40c38b2b166a28446aa8bcf0132165c0f38ffb1c7616040a684dd0f0e0204504803b143e0c34121844d06be082c0be8009028529761f78ff1037a18bc30686a516ee06ec29e8bc717ee10ec367816d0ed625a44218875165628446aa8bcf183e079c7fd82df0b0215fc71c8d090176100c00d8f028a7b0fbc19d853c81c3038459a809916562f3c6aa88d5043e2974089814d1fb6004c0088cf30b0207841714a5d81c22cd46158b2b1aaa341c23b8851046e0b8c20f84b100d60ec43aa485188ee0cc41f784b48eab1f2c71142e5887e26842368e5d0eaa235421f89a108da344c664835b06b22ddc1fc88510c6a0b92494c5ff0a8e19fc4df8ade85cb11b421f892910ee01d41a8880705ca17fc20e8cbd03ee3cb2428c8d5087e26842368d1316ee1bdc30787370e0a347c479887700ea20744b98d5102260d4459a8b29100e026464a8c270bfe16c42d7894901ca151c6c1814c8f1b2ddc37b843f1342347c20d87dd08da344c664835b06b21cc439b834706820d3452e87550be2056440680a90eea1e344288637187a0fe40d44a5d96ee1bdc4d9876d07f235224eec89f1b19245e68f87dd122d2766239835b0312228435f89d59142333c10649d39a8a1f6c19349c785aa16024e0c2af089e0c2a4c8c25f0f720a624c7c5490afd25962bf85490b021b4425d8cb719b21c2c3a68f17127525866218c14808f13bc034804692b70d3405f8d8d0511255e68b89a290ab0d142fc8aba90a7185449345358bca171a192c96d0a69041e33b83248207040c0048106902721543bc8852901f204c3bb880e8a3b1f2c4ee44f58a3a13d249cc96b1e0d24d64b58b829203) (q (ReplayFast.packedGroup 6 0x103c66a82d3081a08ac1908645030e09940998335179a0c8c1058d7317310996190835b05a608ac4c086e519aa103c20f822708da0fec132820b0e0a1d3402787451cea1bfc40f85871c2a198460c474d88da103c1fd8227083e0d6c66a82d304560c84132820b0e0a19140c589810dca208470a8b2b16522ccc5088d55179e307c64a8c27185e391c3a7870301d20b8c119823707de0d1c69e47038cee02744c086e51a12248c71c8e3b0aba047462889cf145e2a4435286b3099e18342d4857909d217b453d426593021b940848c4d026a003c4108e1516562cd45948b331422355460f8597192a309c6178e3b1c72249c491855d0e9e16443858707198e2a843028b63139e24141328e628abb1d344c086e5124e220468489231c7238ec2d785b10fa61acc52787030ab919164c086e505d62284054800f0e0a04240998135104238545958b29166628446aa8c1f192a309c6178e3b1c72249c4918d090b5e16c4723874f11021f4c3598acb149e157644a855c8643103c113846d064202a43ce81328643089c236840f069a191425a88ed0a720fbc115840d08220d6c1698cd5083e061c1908133063114e62f4853886430d3425a81b10352061c47689810dca256c57e8b4f064219dc763874f114e1c141c68c14864317e40b482cf189a00ac1908a3892b706c40d4818b04061bfc077834d13021b946aa8bcf183e3b842c0857f0da238e4684854519061834366873d0e0a07fc67f81690bf219dc77c8ec68f3b11b4113840f069a191425a88ed07de0d6c66a820301de0b4c11589810dca107c1fd82eb114202a43828109026a1e740db8027059e17e433b87cf0e9e2a8c57e8aff00d22f3c4b18b671bae22bc763479d8e0a0fbc1d880ef13021b94330874f11d22bf45808afb15fe35545e78c1f194a309c4b18ee10da238e44938923112a1cf44828aed16be3b1c66c879d11dd23b604781ad05d519161ad82d304061bfc66a80ef044e0d3411589810dca1034207841f08da0fec253899f0cf616443a78afd16022bec6aa8bcf183e32946138581124e12e443d88ed026a3d742f480a91cea05a40d7864491db34244938867933e080c1a688950266219c5e6489581de0b7c71c8e411056295c23082f9198e1c5427b85b08457089c1ac822b075726bc4ad422b87e60d6c16986e5081a3354207841f044e11b41ac8985045604d47ae804f0bae39d437f86970b0e39d409a846d066a2f34191859f07562254476458781de207c4308b2b179e307c2c0857f1c82320c1f0c16d054d08ae1ad82d3130a1b9466a8411081e107c113846d07f60d645f8822b0cc23c1434f86a50f9a21945958b2d1666355460f8c9f185e248c6e1874f0e0a16441058587133604cc6268c151c76003c45d89c505e62d7c5eb422b844e0fcc1ad82d3130a1b9420f822b13360b3441083e110c11e4e1718a6f03ce08dc629455d920a2d7c5b08b6313d62abc506863d039216a40f380ef0ab908ae1f983590cfe2fc41ad82d3130a1b9466a840d081e107c113846d07f6164440e886116562cd45948b331aaa307c2cb8c95185e3904493892310061d3c43d87c1041602a45fd86c104561e4c2548c3a8457185404e8c0d0cc6034c55080d504551e4e33f879303791f0630a881d021204cc62685af0b62338471d800f0c7a3c8c3e08889149d2fc61ad82d3130a0fcc372840f044e11b41ac834717ca12d44cd8591103a21845998c2f0e9e198433f81bb037a1e4c1058c4d005a0aaa3c9c1ff17f6058c304879297af1f444824bd193363d325c1c46d17052f2e0de85431806134c0be4b83887e2e0a5decf0b14bd0e6612d88ad08c20e6455a4abd886e338c7a389268f472a346a189c9099e22a44148581157a1e8a5bdcb7b08392ee65e78c1f0b02247443e84ce9767350c14c4ba391e620ca5ccc3ef08da0cc46e884ad136e10344aa8bcc8eef1ddc4884b958a8e152c5df4b83934e3d325bdc7dd12212dce4b4898b1e992dae6738fa91829136640a881f19cd025e3038203000e05dc26d82510eea136428c809696732bb44ff8b390cfe06ec306817703a12d5673c8e88969b33bc4ff81d1168f028c024820c96770d4403a4b3993fe2bb40de4ae7839e072c21e84b112d20d6419683430676201c7c888cd10862e4c3d789ff1c362ca457387650bb6044c0ef81dd164e08340bf87eb0a392c9e02481428cff181c33f4ae7978e1bd433fc18b1b4116566f083431a0e1d9c367876b0b2a03942c74595903e25b41f987cb10c62cb44b18c9f166a30ac04c833f07f60ec425085df153e01e457a814d156a264414d8e5f0216043c7f383691b75128640f896d07e61f2c4318b2d12c62cd42cb809916562f3c19f83fb0762044c0a68ce100c201ac03c85950afe16042a3854b0a92273c5e1889715ce36ec309867f110222ac46d43e59342111c6838de106860d0440f82e51642135c19f84a107ca0fcc44d89730f96228410681cb039e04243068b9310c62cd404c814d00be01e47ec8b25831e050a26bc2e5103e2684258844d164a19845c9869d0d36323435289730f96386c59a8b29165a02646138c9f029a14b429581130216043c54f84d717cd2c964d0876717ee1bc40c58ff11b3a2c945ca813f19523ada592c05f022605344fb8fd518b92c8634886f70ecd0b964d08b770e56) (ReplayFast.packedGroup 6 0xc0a1b5c6070316194a181cbfb1db6182445142f5844e0a041438183007219dc0c783470f9611b41158b7310c62cd46158b2b179e3554332866f0cc20d041fd835b132a242425883b105ea1d0c39e87450c1a0bdc2f684d30ef50bde3e586e301de15fc3688a6f0b02152c55089bf1ca236ec544801304b62c7426742f5813a2e946738c15041a1e940ac848f0cb215020c1c46d103e20844ca89090e8a136201cc227031e0d1c3e58341050e0a04236822b16e6218c5968b3312c630bc01c8995121212c41d888df11c2229c43d8c151a3e1c1449940398f96218c5958d5507f600e412d82d90e1e04d4027818301de29bc6dd42d984b6097c3e58863166630bc181874e80731f2c4318b33185e2cb44b18b350b2e30ac5958d5507f60aec1e383bb1b76325c5a0803906120c1c084820511b2060c3a781e10c36077c76f41838b221c3c69c81cf16a900e61fd87cb10c62cd46158597165a258c5998c2f05760eec1e38c9716ca36ec54c8a031652309c5958bcf05660ac416c820500720bdc0c18ea5052e02cc17a892b09fa0bee387874e85eb180c38689031291060e17a8c928073060c17a8039052d0816455894704090bde61788d915ae1dcc4418d390e9e192449542f59682258c11c877311522b6446c84f909f622345d4804f0c3a271a16cc2b1055a0ec44318b2d193e2ca46138b3518560fec1ac85bb14ca107465e81cf167202cc14b852b00863a9215dc8df11c20a6414a88ad00220b641b787851aa60c1c01b8edc831f0a1c140846d04562dcc11383fb06b22574256881f07620fbc3e5886316562cd45948b2d166628446aa8bcf1856165c64a8c27193e258c617818f0576238446f88a9115622b417a8299052a004416c836f14ca36ec05a803717850bd6156846d045612b41f78281044e257440f8b7307f6097417b82f50b76107465e81cf181a0bec09a804f0d1639e40b186e30c1a03543a7860f10621c1469c8bc9041a0acc7b042fb87de2574387874f0b5e1b8c49580bd0516273c403807312010aee40f87cb10c62ca46138c950cde19dc345828b0e1e0aec12e82f705ea16c42d78c4b0a8e2a4a15dc6770d161f2c4318b29192a2cd42cb8c2b05320a5400882bb1e56299403f80b506d50aee17c82fb0b6200f415d418f831e0c241838299052a118401b801105b219dc345807f022e0dae4de89e285b3238446f836f1156251c64b820592561d3a0c7c25d04be096c0c78dbb192e2a6410288df115624ac3a7870f1a72013c34584bb1739081654c866f0cca19dc69c8aa109fe1a2c14585470b51063e1ca836b11c2198433b809d0d16058c06a818f05de08d421a82d8831f061c0c7820486d70dac1b8836f0536017c0b180d505b203dc17780fb030e1b8c17581bf03cd0e560848c4d026a003c38785b10b5e0aec3a788e111be1b5436f88850c8e155451742bb8cde199433b8b9505150a1e140846d04562dcc11383fb050e04246268135001e208419084ad1a260ec41f789b70f96219459a8b2d0b2e258c15d830b06120e4c12f846914ea29dc52d8ae9110239fc46d866511710aee3e58865166630bc59689631652309c64a8b3518562cac60f8d551422003c37282ad072a03dc5fc823305360a5412e825b0aba10e47c789e9178601fc15d86770f86350a2aec9271246220443e87d51a850e563e588210dca10ec7ba855d124e248c3a788df0d621c2c1ca8cc68643208437283470682385421d8b2b166a2ca45998a111aaa307c2cb8c95184e30bc71d8d09124638e42ae874f0e1e1ac43858c9915420c245b182b312090a1e372828108da08ac5b9822707f60c841a383410f9610ec4328b2b16522ccc5088d55179e307c64a8c27185e0a1c156841705be082c05480e901de1c140c5804f1c8e1d3c4108702850f1b94236822b16e6089c190834108760a041a387cb10ca2cac60f892311e6249c4408e391a122ccc6178b350b2e30ac6aa8a11165a0fec1ac841d197a073c606828709622ce44db86770e9e1c14358820d031607443068177037a18942c382b31a8624145af89eb11de0d5445986410c8b206c56c458785be0b6c06a8e06850f089c115846d197a303420e81cf06820a0471d8963193e0d1c3e58b7307f60ec42558e510b0e0b7c16d80d501de0a1c0b2804f0bda208433b8dc31d8e0c1c1ca8ea48b0f38ec72881bf0566350c14a82d5046e1e4c0f3803900d205b47538aed0fca06dc0fb8ba486431b94140846d04562dcc11383fb095a344c1d883ef136e1f2c4328b2b166a2ccc5088d55179e307c6158c2f0642191421d8d091c76161c49389231c723944159888111e6017c6a1841d02c60a540df80d503ce1e4c00b803500d227ec39f868b16b21b44482464586b219143ce80d50e991e760b1808f0ead1d3637280fb05de03dc2c0857f006a061c78082eb041a073c38287450c1a391c368860f15422e547c7801315691916372892712462204479841d197a06fc6068f6102c6083406a80fb0e0a1d140f386d10b02391c30f4587887638ec16f8e5101aa017c0b14321855a105c05488ed030e058c17780d51f7d0a06236822b16e6089c0998335050212b468983ef07e626dc3e5847d181a318c06a8321055a0b0421d8f6505bd0c86236835b179a0c8c4aa8d7304cb061c106422b844e11b41fd835b083e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c46a8b771a9207fc0c187370e561c1423689691232210c4d087590ea606540d381770c660e5400680c1019a032c2ce841d0dda039443088f312222cac59487d1179e307c613857f123a25242a38d34872b04240248055027a06ec29d83ef00f232bc59a8b29013232540a685af01aa0394181c5450b39069e08481b719e2017c0248c8b07620fbc25587cb1aa22cd404c8c2b029a0a6c07183948307049c6268c0d02ee06da02dc109007211b41fd88a102fe060c0d3822b12d224644668843134206541818133024e313409a8c0d001e0eac330869b03621f2425683470682219421d8b2b165a355464f89630fca38ec6e18e7f00b50eae0de876507620fbc0cd85f70be21f2c5948b2d0fd61bb464a89630fca14747798f8f19ba2a82181c03908da22840d3822b123223340ca89a1108625a40c18f3502120c0c25683b107de06c43e5876510c62cac59a8b29165a2f3c04c8c2b192a258c1b580d501c603942ed85eb00f20a6c1cac23317f21aa4065814286d71f2c0a680790bd6177c37685810afe151c2a488970c2624a431e87190b610c0e01c8919119a06544b4846d114205fc79a810906b612ac18181bd0eca017c1b5814d0a660dee4fb8b3317d10dae07180e5160a0cb42ed85eb062332a45934303895600e448c88cd032a26844218969021211b41ad83590cc22e4c34d87610d4a1f244318b2b166a2ca45968d55179e307c04c8c9f05ea0c0c0a6852d01aa038c25c832d0b3a159c0a1879e86073234031807700da2c1419887eb087638ec71c8bbe85eb1bb4072857f0b02053425f84bb00c601dc3f58b94845712c40d88766834f060c23688a103163cd4084803907f61b3c5fb8bc70456039417a81a709623d341d883ef03621dac17b853513620d0c19b87cf00f2050c0a680ab13ea28d472842f780721dac0a383ef01ca0fec3e5886516562cd46aa8bcf183e02642bf8fdb029a018403c85df0a8e152c2a489c5137a2d7c54482f7120a247443f8bb885ef00e41f780e50b2a128421d8b1e834f04244b48919119a069c0ca805f18e10bd601c846d1142062c5e38183045603943678109095a344c1f783f312d22464466875f0f9606544318b2b166a2f3c04c8581029a12e403c8ea2845700e40c58bc717ee1b3c084846d07f604cc0938135181a08ac2568d1307de0fcc4b488cd0ebe0b3c0dc80d512320a0621d882110c22cac5948d55183e3254613851d0b7e249c38c8894845705640d384b103621daa0d3c4ab0eba06f20c1c46d1142062c79a803906b206a40d581a7095a12c47fb8969123223344218183178e18bc306817d0d7a0024017841d055a0c44115834118aa10ec077837a84570654084803901ca050c4308283166a02640a68079121d060e01c846d114206a425888cd1fee12b479a81830c1205dc00681d981962dea0c1c03908da22840d5876502b22464466819512d206a47fb81a702da062c79a83590c1a05f400481830bb617ac0a1832d0662038c03c89f883070564084803901ca21845958b3514222f3c60f80990aae053429e832d00f2050c2ef4039844e11b41fd8359045600e4101834d07561b8c73784ad1a2626041d883ef133e060c140870f0e9e2bf457d8aff183e23a45e7896305ea21543e78ef31d8e2bd447088a9115a33b45528cc714ce1e540ec86d085eb00e4113834d1cde0d641d5898108da08ac256818304061b8c689899f05021c3c3a78afd1aaa0fbc1d888e9183e0fec21d818f124d0a06236822b044e00e41a684ad0bd214e447681cb026a38220c7c20301de10ec16f82ad133e2604371870f0e9e2bf45808afb183e329461388668307198433b809d0bf205a41678c4d004e00ac75181b6807308ac113846d07f62dcc140803907e6015c5c18bd1095a10ec372881f068e21845958b3516522ccc6aa8c1f0b2e325461788030f2a248c49388f3031e060c382874f0c2a0a1c156841d197a073c0fb8c0d1eb10a1e71d82df05b603a4077836f0472013c4458d43166e36ac184418387e611b40c1818b030e0dac047820b039e3c1430681770379063e372843b026a1c3c3e0874e830711b410688a102aa073c4dd4039850211b41158b73044e0fec143818f068e0d043e5818310c600e45958b351652198433786650cee35545e78c2b192a027417a8303072a0bdc23484f9041a06dc0848c4d026a00bc3878e4f0a7513e61fd809d072a0bdc0c3836b18061b8c077858109723a8a234c677013a19840de81bb030e0dac017877a872b0fec1ac83b1078e0eec33f81bd037636ec0c38aa10d4a18340bb836b989a00340e5820a86070bd40c78227068e1f2c236822b16e60a04143818310c62ca46138b2b179e00e4332866f0cc20d041fd83590e0a0c0c1d883c70776234c33f8dbb192e2524550892b0d4a1acc5fd804f01de15fa181c22705020a1c0c180390cee02740c783470f9611b41158b7310c62cd46158b2b179e3554332866f0cc20d041fd835905ee0c0c25581bd037607fc0b2802702fa18cc3bd42f78bc60bdc2f64303844e0a0414381830072063c1a387cb08da08ac5b9886316562f3c1a08303009e1b8c077858109721dea181c2f5044e0a041438183007219dc04e818f068e1f2c236822b16e6218c59a8c2b16562f3c6aa86650cde19841a083fb06b20bdc1b58bfb121a) (ReplayFast.packedGroup 6 0xc56466831d05ef05643b541a78bf61ffa02ac6cf0dda0c52011c03900a6073c5c981f303f2072c0df810908da0d6402a89691232233442189a1032a0f941d8802307de038c21d87cb05ee21745958b3516522cb45088d55179e307c04c8c9512c629bc1718e411c7208dc1b587650d9e2f1c0f386391595008e02a846d00a6072c0e781f903e600e45c983e509560ec448c88cd032a26844218969081e105c084835b06b20e5417b8023036e11a409f8e210eae354437a80d516562cd45948b2d034e1d92234c0fd005a2fe2011c1f919162d340118bf887cb36745a681ba872b0fbc58242f781ca2e4c4308b2b166a2ca45968bcf013232544b1814d00be1ebc0db83b106d61d94317870080ab00e402981cf172607cc0fc840f0396106c084846d06b212c43b383ef072a0154683846901ca0bdc5fb83e505e23fcc5938b2488d300e402a846d00a6103c25883ef039e2e4c0fc876708361be42ca8b6a80ab11b4029840f09620fbc7a683950f9600e40e78b9303f21dac5ab810901c62cec02a897f0bd6219403c8cf4872b014c0fc8039039e2e4c3b3840f16ae07cc0e583590a6a0cdc5938143036e001c317817c80ab014c2078b5708da12c41f78039039e2e4c0fc810905ee2cea029c109007211b41ad835900a6107c66a82d3082201546a48b930d3a1a1c34d8f35114205fc0d881af03560e540718469096a2e944b584a709f206544308b2b166a2ca45e7809905e913e637680390d3a25ac071869b0cc20d646b38337191a1f3c0a68ccd13e627d425f8d55183e327c3f282df14de14ac76e871509f62c62253c203178e0654366876910c203342c28583165600346b1803288d301541ca835b00a63354071846d0072352445081af0362107c08484a9114a2cac59a8d5501320b8c0a68233191a0aaa1cac03900aa1a1c6a4805308220d6c1698cd5021204cc09a8395178e17c45b484a90ed10e5623680391a9222840d8869d17260fec37680ef00b612d45d28347069a25ac140405b8eba21d436685b51655015601c846d00aa0764450818b00b60dee5e383158be21d920eccb7703fe060a02dc055024e303409a8c4d02660d6c02982d319aa042401c846d1142062c02d85ab037a05b40bb860d03b212a4716875f12d203bc43a8b2b14222f3c60f855683b31dac0ac84b480b70d6c66a80ef05a61bb4208803908da0fec1f783f3094e2e943b5896b050217ea02ac35b00a60b4c66a8411083e042401c846d07f60d64071805516ee3cd4450818b0c1a1a9402d87670ed61b3c5e381d90a6a2b146b389b100f205344f989f5142235545e78a3512c60b7c2c0857f097602f418a81bd07620fcc0a388511749076601c805516ee016c3b5846d1142062c3b38bc70d9e18343528f3506b6014c66a80e305a6107c08483fb06b20bdc25a81d913e628446aa8bcf05be15fc18a81bd0a66050409f835101290c563eb80bd02da05f40f380090392282c51e8aaf057e050c2af41d988da04241ad82d319aa0bdc25a80390ed61d9c36780e30822107c1fd8359029a017c0ec85df010201847ed828f138a2f0c50481c9037a0d4418a816d19ce079c4b68a13165e205a17bc0390ece1b3c17b83f2851f017c2a5857f157e2f3c50b8d9316560b7c17180b9051e079c432816d12fe3ec20ecc5ff00ed02ee02f808103b2133a02dc46d007201545bb88a102fe0d6c0298cd501c60b4c20f810906b225a448c84a9094e233442181951c2a2cac59a8b29142235545e78c1f01320b7c1718e39029a08cc008805f037a05b402d86ed05ea271c0f3857f1a12020426780bb03b30184648405b80be3dc42f58079055501561ad805319aa038c169841f021200e41ac860f00aa25a448c84a7119a210c0ca8e1516562cd45948a111aaa2f3c60f809905c639040a6801100be06ec0de817f030e07fc0bb862f027e00343b280ab00b617ac3f58063177d016e07182f515a501561ad805319aa038c20882d3021200e4236835900aa235429a85c7028216e42ef8a0f19ce01dc4b6837b029901561ad805319aa038c01c846d00aa016c3178cf1037a07fc299876a80b70d6c0298cd501c600e423687670eda07fc29981ba80ab183c1ad805319aa038c169841f021200e41d883ef07e601540b6862f0eda3df402d81951aa22cac59a8b29165a069e5e78099192a258c1b5405b92d6038c10189b10dda01e40a689f313ea28445e78c1f146a258c0f3857f1c8202ec428405586b6014c66a83ef07e6038c1698109007201540a6805f00f206dc28b81ff0dda1dac17b89b080ab0d6c0298cd507de0fcc1d8860f0c0e038c1698411007211b44f989f513ee2f3c51a89631666015445087670ed62e943678bc712d635442bf85471362152c03c885080ab0fcc1f7835b00a63354071803908da1cdc0ff8d51158a06da029c109007211b402d8b770e6e23546a481ff0306069c2588f4d07de014c0db805f00aa05347eb8ac480ab012401c80e301ca341c28b8ca90285014e01c805b0e6e2ddc6a481ff030611b40d384b107de0b94398835b1e9a23241d88b5711aa183c3958705021205dc317876d03b2003401a805500a604f441583951aa2204c1a88b2b166a2ca45968bcf013232544b1836b01ca0eae3d884ae872b080c4d8834301ca1f3c03c8a3719ee348c63041a78072)) (q (ReplayFast.packedGroup 6 0x24d20c1c3ef01ca1bb425041019056044c4b5846d07f6038c21d818302961bb42bf898f0a96040415682df1486291c5248c39146a1f945b683090e2a34243cd8fc482030d6420e8777020108ae029803903622354382846d09620fbc1d8824f12d6025c1fd8d07066e038c21d87cb103a35445958b351652355460f80991856309c16f8c79055a01e420e8ba30a2d06c623684b107de093c4b5809700a6008c01c83fb041a082c115817f031606b40d881a9037e072c0e786cf178e16540e8860d01ca040c21d800f0c1e18ac019823305c6291c5258d55149228545958b6d03ce249c4408ea702e61f944e68817066d093e011803908da0d6c1ac8737119a170c106820b1e9a106c5d24097804600e4236835b06b207e404b8737119a170c18e41f987e602be42184b4812f014c011803908da0fec1ad8359015e344c6f084b5083e103c20680e307620fbc7a7820b01521c145bb8d4902fe061c0d681a90632044c0a581830dda040c2bf84a10b02151425c80d3001a025c01980790f9e08cc6d441839056044c10185170f9601e478e83991a75040637681008297038c55f8ab90132364c3f2814d05c638ec0308ea48203040c071857f0b02151425c80d304a20032057c053004600e4236835b06b224640c180af07de2c142568b0301c610347a7824f1c2a2cac6aa8fe31ff502be0808187031605fc0c18039123225ac029802308da0fec1ac87cb015e23547a781cb039e105c20787af03a22e4c30685110762003c40f886316562cd45968d5518561f940a580e308760b7c71d8a6f1ca2018476e414b903e25ac3e58863166a30ac04c8b2b183e052c03c85df09b6150a0a5c00f118626445fc80d501fa05343768f0b0b1a10e452f40af8202061c0c5818300722464029802308da20746a88b35165a30ac4b1814b01c6039421e8bc7095a0ec40d88adf03f2044c16080ae83f3038c3e5896b00f22bd414c81dd03be096428e847e8297354459689631652325459a809916562f3c40e818703160d640a5820b0396073c20b87af03a2183428883b1022605341b5807909b63a8a0a5cd511652325459a809916562f3c40e870516ee35243ac8753029605340cd8079097229743d5414b8c1e3544596896316562f3c3e5896b02260444086847d001a003c0bb8c51178606f45718a2d0762052c43d863709b6137c57a86ed16cd052e4b18c2911b6238403c8ec28203060c01c891912d6014c011846d07f60d6410680a90e0a2ddc39588d51a921d640e58417081e1ebc40e81b707620fbc0bb86330f9635440068b35165202646158c95184e04040718c790296066a080c81d0eae0354080819b02261fcc6a2419b8b62053427480790a75060e01c891900a6008c236835b00be060c10680a911aa1cc40e58417081e23244ff8cef095a1f3c28d8d5107622cd404c8c2b053209641918113102605343d88fa48307017c4b58053004600e423683fb06b60d640bf81ad095a107c2078cd5081a3d3c10580e31636093c5bb886119de02843078b2b166a2ca405587eb1aaa307c04c82df1c8205345508113147e35143e882be80a7008c01c846d07f6014c39b88d50306066c4b4891910861d640fc8e0902d2059c5b481b90156072c04e8be501aa1bb421d80a90f9e211423e828102fe3b54596811d0fca3a920fcc03900a6235439b819b123220743ac884312d2060c5bb860f1a92008c23683fb068e0d0425583350f9610ec42e8b2b166a2ca45968a111aaa307c6158e41034e017c04e8c0d156a3c340e58c97015218140bf87ea834f10ec71d81bb037a05940bf818702da035439f87e514de1bb461b81e68337060c01c80531a921cdc5bb802308da066c05481bf0396103c6068b571e9a06dc1a0896b02da18bc21d876d18aa17c459586ed01de28440f3419b830600e40298d4911aa1cdc5bb802308da066c6898289096a107c4b583ef035a06a40b481630ea217ec2fb85f101aa1ce43768b2b179e307c2bf8c830b01066e02981f702fe060c01c8d490e62235439b8b770e0a008c23683fb06820d3440e896d03360fcc7a68657081a218437680ef16562f3c7db857f037a1514606815b01a5066e1a6896d068210ec19a83470f9631545958b29165a355460f8c95184e1f940cd876d0d9e2f1c4938d091129066e40e85f70be21fac3768e5e830700e40298b770c1e352446a873707f626847fb843f170634dc3c686f716ae1db41d883ef105621ec31a862706820d340b085f10f9e03bc4b98861036e2cac5948b2d02fe35545e787eb12c61f9453788db192e22a430286d91275014e011803908da0834105818b039e183402989a11641014e2368023041600e40e78359039630343d783ef07e62e4c0d387cb041a062c1bd860d030e00340bb840f00a62d5c3b3876b06820cd4315815f0bce10ec01982331da9014e2368023041600e40e78359039630343d783f31726069c4bf805507de1f2c1d8820d03160dec3068187001a05dc307841702fe23342558be31ec238240b18b91170210ec2fb819b0bce00ac31b85bf16562ca4596887b183e1fac4b18938804700e408480530396073c20b840f03f207cc5c980230266313409a8c0d030636740db89bb0c1a053c1f780270c72069c410831505ee268425583e517f10bde17b8b5687cb25cc21d80550a39) (q (ReplayFast.packedGroup 6 0xcc4d0801f067e182434886f71efa1db44ee82d308e6062446b8161037500ce4d0801f067e00cc5bb872b0e6e23546a486f70eda1d2c4ee82d3088e11cc0c488d70376367429981d5001600e459d80ba8073007c19f80331a9226845bb872b0e6e1bdc4ee82d3031206ec02f847311ae1d2c46a8331069202040898c89162e0532019c74b1342025c03b801f067e014c2588d8d0072239c1988cf306922c84040810d0cc22e4c34e875b11822a7c0bb803303ea1b2c0c1cbeb02070e1c68f4033972605dc198801f067e081c0c381ab020605f4006824d00660e243c884e082fb15ac06984190d9905de67781af039a081a086c0390102268400f833f00a612c46c6835f11ce0cc41a4847b103e113467987670d9e1be45fb86391fe2017c6b787c912e6217c5958b35165235545e78099184e29142bf8581029a12ec25f8f0b14be28bc45686af0d66253203bc0390e9601dc040c69b0142020203bc039134233cc47383310692007c19f805309621d2c03b813b012e17fc37c87670cc2230434e409796622fdc3b4407783fa363400f833f19de39dc5f586610d3a1a6c0ba88c1027d014e4d0803911ce0cc467983491642007c19f82d3088a24dc24e81890e9636843b480231142275434e869b0212032436587c919de283c57b80771e96053201cc9a1003e0cfc01c847b12ba12c401182d3088e24dc0c48b3b1bfe228443880c9059100e64d08b21003e0cfc029803905a6111422384730312275446b88a10c16073459d8a29066e39a404b4101800e05f201cc0531342007c19f84b116ae363423b80390e96135c04b81751b0a3fc459880490177028c4d84097982633c45f58a2906221a6a029c9a1003e0cfc0118d8d08ee11145ab8039040e014c3a584d680a736143058ff1166226c465481d4807326846c6844516ae11dc00f833f03162fdc3b4874b09ae21da011c01f067e3cda00fc46d0072008c029824f003e26847fb843f07de0b9444d820c803f093c029803907f6025c05d89691232210c25581010f960434196881f003e044c6a88b2b166a2ca45e78c1f0132165c64a8ce102ee035407281dd03be060c38287590b6216bc2a287530b3a1eac2758e5e8307014c1fd8039012e02ec4b48919108612ac080824f021a0cb440f801f022635445958bcf183e2cd404c8b29192a165c670817701ca008c2368ae7041505de0a6805f191a018403c806b1fe200945e385eb0f561d94382819a804b1bb42bf854b18a22f0c52f8f8f1be1007e01c80bb1232093c04b810d065a207c08084ab108625a4029802308da0fec1ac88d51e9e39e410681cb039e1ebc0bf81d11672017c007801f004a386c0a58b2b166a2cb407286ed183e02643f2814d1e1637cc52f410d8202025c05d84ab007224644b4824f00a6008c23683fb06b2038c21d8351021a23547a78e79041a1cd40e787af03a22ce400f8025108a2cac6aa8bcf183e0b7c72089591fea052e5e3879f1d510436011803908da04341058d4902950436080805301c610ec04b824f007202ec48c88431aa22cac6aa82e3046e25a460f8e411c722cd404c8b290956008c23683590396073c3d78b3900be2c6c0a6820d022204340bf8c510fd628ba0a5c43b012e014c071824f007202ec48c8101108635445958d5505be0ab460f84ab095225a4011846d06b2082c20e8759163623cc02f807910662f2a080c097017612ac01c891912d2093c029802308da0d6c1ac8b0506622c0c071843b103e3d3c10580a902261c146a4887516562cd45948d55183e026464a8e3b05c63b84720814d0b6216bc02f8011007a06f45688dd48177014c011803908da0d6c05d83f30d3a3d342078cd51e9e082c0718b771f6e06f429980a70ed902ee04b824f00a6008c01c846d06b60d644b58101083e103c66a8f4f041602a407187051a9205fc05d8d670662207470a811316562cd45948d55179e307c04c8c951c760b8c7708e41029a16c42d7805f002200f404082f51ba902ee23680230202103c054818702fe00e41058d4916ee014c7a7835b19aa038c04b84a5081a107c12783fb0176080c56283370dda040c0de811302ee052c567800c817700e423680230202103c1058b770c1e35240298f4f06b633540718097094a107c127896b103a354458d85bf165601e40358d55179e145c16f82e30dda271c14780ba8203093c4b5809700a6008c01c846d07f612c41d883ef03621c1446a8d49020202a40df81831a0e0cdc071843b0f9620746a88b2b166a2ca450880991856309c63c805f00f206dc28b816d0dda079a0c1c46d0046040405481bf00a600e40d888d516ee183c38284b107de0ec404b824f07f6044c415818304060d0c07286ed087606a45b78099142e364c2cb8fdb03ce338c6708ea6835310ec37680e51056044c4b588331a12249c47a8d3f1102118452f8f230e2a1ee478e84f7146e1e8a0c1c03903622354127882b00a6044c382846d09620fbc1d8896b0f9635440c18b2b166a2ca45968517183e02642cb8c95184e258c03c8af519c216c412885ae8203014c01c81b111aa1cac382846d09620fbc1d88097049e008c0bf8187035a06a40fb822b022620ac08083431aa22cac59a8b29165a307c04c8c95184e1f942d885af0306145c03c87eb04a313bc0a681dd03be035c06f8f9b1006) (ReplayFast.packedGroup 6 0x48c22e8dbb192e057e5e18d3909e63a743a741238626354c4e28edd13de0c1c0918b0d1a5613ac2d18b5315b504ae0838023004226ac03a8995134e25a4019801f067e0d0422384ad1b1a11340dc86e3025604340b182ef01e2061c73b8beb0c520e0c046815f0bc639d4350817d8c163ada0afc661103e1c3c2e6412b903e017c04e8c0d17ca01dc0ae86770bfa02ac70d8b35165a2ccc2d28c9f185e14b4295874f097e1c343d04107900e00844d58075132a00cc011804f0e1e269c4b4801f067e041c04e828b0bda0d1c095881f0f96218c5998c2f165a258c5948c27166a165c6158b2b1aaa1d3c36a86df03be078476f8a5708ba118416c82bb078e325c5a08205111a2362083c021135601d44ca80330046013c387881f134e25a433b87c910c62cac59a8b29165a2ccc6aa8c2b0b2e309c64f8963185e1d3c36a86df03be07840af8edf14ae117423082d9057602cc083415f8046013c01089ab00ea26544d389690066007c19f834717ca05f40b1815f01e6182c0c58eb70c9606ea0bec70f0cee207c3e48863166630bc3a786df0daa2cb44b18b29192a2cd42cb8109189a16c441a800f09da13bc5178bc114563f0c136415f80462f941a3804f004226544d38033003e0cfc77f81630e7e03cc0c38e771cce2faa095c6610376061c39f8c031e6102ee57686fa80ef1f2c3e480a080731b2c36188a0804339b40108023844e00ca010c01f067e0b34019834706820d3401c84b1083e0b4c222838b031201dc01089d50e0a1d0c02987450c1a008c67881bb1b3a05b43198161013a30340ad82eb0f9a06fc068859d0dc603bc0f38f5719d1008e41086610d2e18a434a862513161f2c5f58e1b00be023c0b08c0d02b62cb459982eb193e30bc068852d13c21d3c2ce85771a75008603b801f067e00e425882d303121114019860b0c12241c39e8da1182a008c46388bf189a04b409a815902aa1464350802117d501de00f833f007212c416981890716111420f834d06820d1c166803312f2207c03b86091b42198404b802313b22284626813502b205440aa81bf0d921c3c5f5816d005e167437180ef0e9e2ec40f340978e0a1b1436086b901520bac0ac815102aa2fac017859d0dc6321a03bc9d500ee303c6d04077903e25e4303860f17f604d402780a90dc603bc0df8861165628446aa81e714de29145b84053982233c43178da080730d041a3801f067e11ec6c6849d007218240bc889f13ba0e2431181bd011e3d5201cc01f067e0b341a6847b103e00cc4bc8d8d089a0d041a3807700721b3c029860d0de61afc35c86bb01de172c4308b2b166a35545e78597148a160404b80bb021b07f42e08c4c81770d041a6847b12f20b3440f886116562f3c2bf8581166630bc5948c27166a165c3528d8d06be1134103817f017604ac3e882b30fa6263c185830706020434640412b869a25e440f834110c22ccc6178b29184e2cd42cb8b2d089a0d1c0af812b19021f942748dbb192e1fec55886050abe132426380b71aa5057e3878c4b129e1d3c481863f0c26178205dc5810d4a25e441884bb0176312c081898f19fe224a05dc2551941025e04e8c0d02aa056c41884bf0156034c15682cb060e1f4469540538d9e207c4bc860b0176027470d8b291666309c617809700a6040e3878c4b0e9e229c330867711d5025e04e860b0d9e224c33b874f0e1e014e37e804e807301dc00f833f059a0d3423d881f006625e424e8d8d089a0d041a380390c1618e40c58917070e224c44e8cf117d61f2c32586890c9a023c606815502b6218c10384e501a22cac59a859d19022f3c2cb86e301de3cac5b3403980ee007c19f82cd069a11ec40f803312f212746c6844d06820d1c306803900a60274606815502b6386c0e68b29184e025c10086c3020633c204bc81f12f205f4387894f11e6347c366889d0ace1f7c4064053903e25e473b81bd0016049c1c381651a3e1cfc06387dd11e60f9c43087751652213c6138d1d129d00e63068077003e0cfc166834d08f6207c0198979093a36341a386610072027434f87cb10c62cac5998bcf185e025c029818703fa07d40b280d50e7e1b8c2bf874f0a8a1c3c68e86cd19021f8c086c505109d014e5f5805302ea313204bc2010d86060a03bcd8d08f6007c19f82cd006605840868097040206ec3258076821b05840af8159003e0cfc166834d08f6207c01989791b1a0d041a386cf0176182c35f86bb10c22ccc617810d1cee034c3f082ca821b0d344bc83410cc21d3c38785e30d4204aa05dc6cf103e25e4306818b0376198457686fd1c36013c599870f18dd025e0b0849d1b1a11ec00f833f012e183448b818b070e2faa04bc16102be056424e8d8d08f60d0400f833f059a00cc305805303ea01dc73b81bd070e347c363841901a501de1a68979068e198401c869f0bc617b43e58c850e1e1b8c60c4039869a207c4bc849d089a0d041a38e1b0d422ca4449812b184e347c3878de480672684019803916ee025c05d815900ee11ec01140bb934239b203bc9a1003e0cfc01982cd00722ddc04b85e70bf620842f885f7068e0d040ac81610f9a008c7f88ce9089a363424e8bf70c1a2cac59a8b29165a0d7c3b386a51aaa2f3c2cb80ef0d3a2914795805302fe1fac3f28b671b761ba4550405397d6081c1c38f5a8073)))) (q (q (ReplayFast.packedGroup 6 0x7c19f81fb08861d643b085a500aa097c6eb858d01d62f0c7c741a788ee11ec010809712fe26dc0918de0831f007c19f8d8d021a069c0c78168834f06c400f833f1b1a04341af8477012e11ec40f844d004225fc1a383411c2a2ca45998c27185e069c027870f1896253c72688ab115a325c79186d30cde1d3a0d3c81f1c2a2cb44b18b29184e2cac60f8bcf1aaa28443e5897f0dc2048c4058f510afe06ac21d8e39034e16fc77082e3062e198444b82370e1e1c341b282a68363007c19f8d8d021a11dc04b847b103e00844bf81b11fe217640b4872b09460d1c1a087690ed61f2c5e386bf0d3621741038b2b165a05fc60f81cf8fca05ca0d8c477012e11ec40f802112fe017c04e8be500ee386c5958b35165a307c6158ab5031e128c1a08b31035205cc5e341a99b921db20c7c09700ee2f9402f847708f6207c010897f013a386c59a8c2b156a2cac60f8b2d16d206e40b9c7150dda10ec58c88a904be13c456c410d824e30340864097803e0cfc1a6817308f6363423b80970bf60b3c0ba8c8b021905d66c6801f067e24641a684b706fe17ec16785691c12030c0ba890b19e105d610081af0ed505ce1a6801f067e12d448c899f012e05d40b985f882eb04cc1a6801f067e12b40108569059e06e4704808317ca112c0628357063105ce00f833f069a12d44cf8919012e04cc33d8203095a1b8c20f8969004217a4436870f179a34643a7825915fa2bec60f8d0902e605fc3f5892f104e22a427687b715ad05ce0548ee5019e30340dd410797ca0aac5f581bb0c52053a04bc2850042080c370834d12de008c40a882b026a14e434585e9181a020c16780c7160e2e9a011c0ef004210ec00f833f012e12d45ab844d1b1a0dfc1c0835f02be008c430812316562ccc0de8bcf183e30bc33085811c821d3c387870d0c3e0a9a011c021003e0cfc33d80330e0a0e343878023013a303404181350bd2062c083415f8042007c19f8e59017621840ce412b81de10ec5088bcf183e1b44493888b166e2cfc50389cd039205cc0f340bb81de10ec5958b29166635545e78c1f184e30bc7708e3b0afe16044188e41124e040c25d855f11162b74556409781de008421d801f012e06241ae835f017626bc4308b2b165235545e78c1f192a0b8c7708e3b0afe160472089270f0e006c30e888b166e2cfc55489bd137e2a3c2af811d106a133a05dc01f012e06241ae835f030e062c01089b701761c141c6870f013a303409a85e9020f0b3c06382551a3902ee00f833f004226dc33d80ef1ea210ec3a78afd15f635545e78c1f184e0b8c2c08e391c82342449383170036063c2308ea7054d025e010801f067e025c256844b06fe2fac678808f181a31341758ee5018607340b38f05136e17a204bc0ef004210ec00f833f089a363424f835f012e26bc4308b2b142235545e78c1f05c61604720892704661e1c43d861d0712222c0b68b3703ce281c26e40978042007c19f89b70cf6008c019c74f15fa3bdc2bd40238e0a0e343878c0d026a17a410380c3059d008600f833f006600844b489ab134e265403a881f0046041c0958861166630bc09180bb17d606ec04b86611b1a128c086817502c61b8c08280c30e9e1c1410340bb817600cc01089ab00ea265440f812b12d2041c4308b29184e2cd42cb8b2b179e355401189a7003e06241ae80ef0dc60d7c522857f02be128c0d581b103522d7c5b08355155e22b4625894b0fa6157a0d4c1ab033606a4740894a836302dc66d41ab8e121acc4a741a98336253c387870d1b661a2a0cdc7d31205057e0958107004603bc0198021135601d44ca881f12d221845958bcf0dc616042bf8d55148a007c0c4835d06be0b4c0c5817f0176269c0918b33185e2cb419f84ad068e1f946dd815f024e066c0de81790c1a07342c8820b035239d20cdc6e30cc21d3c2c887090e1a07346d98aec82bf0d7c0bf881f10c22cb43f28a5f1b761f2c2a2818702462ccc6178963166a165c0068e77001e19843a787050b221c3c3848d3903e612ec7e384c70bc60c144548c81139214143e8884e817700cc01089691356269c4ca80750046041c0958123103e21845998c2f165a258c5958bcf1aaa007c19f844d08ba118405d809703120b4c25683470f96057a04bc033004225a44d589a7132a01d401181070256048c40f8861166630bc00f833f0376025c330819b0dc60bec09a415f83120d7407786e314de39dc2c08dbb192e1984102874f1f8e34e204bcbeb0376198431480970c1a192c4ea40978dc6025c3a7820d0e1e04d205dc021132a26ac03a846108ba11340198969134e008c083812b0246207c4308b33185e2cac5e78d55003e0cfc093819b068e057c05d81650bc61c3c0d4c0ef0dc629bc36885810e9e325c30986650c0902ee09380d501861b8c53780a90b22160464b818b03121d3c309835d0cca181435280ba833700cc01089691356269c4ca80750046041c0958123003e0cfc256816305a60624467415f8042269c4d587c9006619dc055899500ea118422e881f025625a40838861166630bc5968963193e2cd4615815f016601cc03488df139e08120afc6771e1a14b42958dbb192e12fc25d815e8247207c4308b33185e2cb464f8b350b2e30ac594805f013a30345f280771e1a2ad433b80ab0a5a14ac02c84bf0976) (q (ReplayFast.packedGroup 6 0x2f3c60f8c2f087603bc71c88331a1229147708a6f05c616042bf8d43046e1acc4828b5f151627ac47784cf1c8e13c43218644805b0054010803f0dc2025c019897f003e0cfc20f802d00b60d1c19a84a90f9621945958b2d166628446aa8bcf183e30bc491892710fe2204479841f0dc203bc2258e3b148a0b8c2bf837f046e1acc5f581bd034e05fc33087e50e9e1c145d2405b803e0cfc010802d0066112c1bf81bd0cc22fac0c3837d06ae00540778097007e12d44db841f0dc225fc02d813305561f2c402831880b70df41af841f055603bc4bf87cb10ca2cac5968a111aaa2f3c60f89631c76291477082e30afe38e441982370d66069c48283bb16be237c45989ea805b107c00a8021007e1b8404b803312fe007c19f8341037207ec66a818d136e0e2c0c4816318c62fac0dd8109024e313409a816d005a1984046800f0bfa2084576885b05561a9439e8b2b166a2ccc4508a11183e165c61781bf1c72342449189270e9e079c38580db198e32642008405061d00fe019801f067e055401f84b5095a016c0dc8cd50ec206240dd405b80420054019803f0dda007c19f84b5119a12b40aa8ff1012e25fc077844b06fe17641be8beb037a1cac0c3876102d20a44084813303e63d4402d82810e4e244a01fc097004200544bf834706820cd40b988cd18aa207c5958b3516522cb45088d55183e165c61386ed01de10ec71d8a451c7229bc1718e41046e069c3f2846119c210ac01f8bbe834f30dc75381e682e70cd41a0834702aa00540198097003e0cfc258841f0f963fc4010897f0dda112c1bf85d917d606f4395817f0d36301c5958b2d183e248c4798a0f039e2e920aac097004200544bf805f013a2f9403b8155035e069c0d58341066a301c5958b35165a307c6158ab503621dac2e38737104205ca0d8c02112fe301c5958c1f165a233440f81728357069c0aa818902fe02740478c4d17ca020c6068021002a00cc00f833f059e06e425a80c5018610ec37688cd108a0c647a78b2b16522cb43f28c1f0fd62c620d3c15502fe025c04e808f189a01dc5f28083181a008400a803312fe007c19f81610bce12d42568865119a1d6420f86ed16522cb440e87eb0416397c06787e50a2105560478c4d0066007c19f820d02aa05843ac84b482ab007c0478c4d006608345bb833f1a9233c40bc835d07162f9404e88d5012e005401087370e722cac60f8b2d103a303417580c300ee25fc167827f02e60cd200ac033003e0cfc00a85f116d2069c0478c0d02b605540d582eb041a03445bb8d490dea33c4319859c8357025c00a85f116d20d1c3e5802112fe013c19a88210682217459a8c2b034e017c55a8f0d013a2ca46138b2b183e05fc0c581af178e10ec71c837b1bf6390438287eb1c9a1ff20d3c097002a17c45b483470f9600844bf804f066a20841a0885d166a165c5958c1f165200cc00f833f1fe22f1c6fd818f087638e40b28e410212337c670803d02fe06240ff835d0eca0d7c34d8dbb0fd62a8201ec5f102ca31347f88bc703762fac6a48b93005e2284364859c802b013c0198021012e25fc00f833f0dca063c01e805f011e02746068be500ee313433b80ab034e062c0c4835d06be21945958b2d1666284464f8963185e352c295874f09d61c1438787070416187c0df81cd0c1a183c27a801503ce107c21d83410959069e33b897f0152083406787050e9e2c04597883f066a0b345e689b712a9063e079873f030e04b46bd403d831e058c626800f02120a2c33b80970f9200cc00f833f095a107c63180210dca013c4bf886516562ca45968b331aaa307c64a8c9f185e20d43a787050e0e00f466a818917d606ec4ea86291c3d00f633b86e512fe38ec4938e3910d628bc6a58ba1007a31420c7c0210dca013c019809712fe0d1c1a083350f9610ec410885b16562cd45968b331422355460f8597193e30bc71d89231a1238e40c781650212313400783210802354a0c7c04f02b217b433b874f1b861c14358870b041628bc0df8c5101d21e4a019c021012e25fc23d8477103e063c70a8b33185e00cc02785f10bda1c3c33b86e50e9d00ce019834108ee025c23d881f004238545948c271656307c6aa849d068e3634226897f003e0cfc0d386e101de10ec72085bf1dc20b8c4938e3919fe08cc43d8c4b07c20e220d3c0330682063c23b809708f6207c0108e151652309c59a85971656307c5e78b2d068e1f2c226897f0bee179c79580ef0dda05cc5b3815d88561f92019c18f003e0cfc6c6810d06be11dc04b847b103e1134010897f02ba058c06a80330dda069c2fb85e71fe217643e486a510b62cac5948b2d179e309c2bf85811062152425d8cff062e32dc4a58719154a3c8c1338ad8834f008400f833f1b1a05740868163012e113423d8477031e00cc376881f12fe26dc0118de08067035440f897f009e17c407d828b0e1e19dc372843b006505760c78d8d06be11dc04b847b103e1134010897f00be02745f280771c362cd45948b331856309c6178ab502ba013c2f8870f1896253c72688ab11ee325c246415d812e01dc5f2805f08ee11ec40f802112fe027470d8b3518562ad45958c1f165a05cc5f28477012e11ec40f844d004225fc04e8e1b166a165c0c781a70bce3cac03b805f18562ad45958c1f179e3034055815d1b1a) (ReplayFast.packedGroup 6 0x36fc419803f11e62e946784023804605340d781090419016e00a820301ce00840ce8147003e0cfc02d8349011e20e448c8a6b0102359c20f844d06be02ec4f98d0f00be008c0a68d49172604240bb4063821e018c0a640bb81ce1bb44eb8d55179e307c71d82e31dc216042bf8e391c82006c1218a1b155229cc4de89bf0abe20a408788e2812f166c774405b80b6023e1138014811b06241ae405b802a080c010819d028e039c0468f5100b6246429a81131056023c3b589b100f205344f989f11aaa2f3c61c8c9519c616042bf883119c212ec2a38cd91b761c64550408f923214d4101801501ce00840ce8147003e0cfc3828b770876183c04789b10eda18bc67881bd040207dc562408f80f23c744eb8cf719fa3182046c2030dda008202dc20300421bb400a820301ce00840ce81471ea2089c01f8881157900fe34d82030cc2039c64687cf199a12ec25f8b930d4a35240198aa7157e14ac2bf84e90a8a00fc0a6810902261794640403f8f9e080c4f989f5146a2ad46dd8ea7154213ac04b4033813230ac0a68ab5177900b63058dec8047053411381130a69005600f833f002a008c016834d135e12d2016c02d0046005402b8021003e0cfc0198969130a25b425a84b10882112c0b0837f037900ce00a8057011a008400f8033007e112c1bf8c071cb100fe019803f0046005463e8bd08067005402b803f011a00b401180210876007c19f8b2b166a2ca402d8d55179e307c2cb8c27013a396471d81bb031606241ae835f0e5239dc1bf86a5039a049c2588bd10416210c40f87050d821cec37280331c9a249c4018615050e0ab406980d501e60b8c2c08bc5003604aa046c02d0046005402b8021003e0cfc1a38be5095a06f41bf844a80b7005402b803f004210ec5958d551c7600b4011801f067e02340de81bb031606241ae872906fe1a942588bd11086016c019807300d219b43318bbe811b005402b802d0046008400f833f00be016c2588dd30895016e3e68b3518562cac60f801500ae00fc010843b1086266c3728e411006249c019866d0cc6277c4df8aa114da2cdc79c8e2b07a60e3c74d888a807f00b4011801500ae008421d801f067e04cc19a82cd03f212b44b4899b0dca112c1bf837d06ae396467881bd00b6061c6068be501560c6443282ad019e2cac59985911aaa307c61782df05b63904491874f01de08e43368663009e2074192402d8046008400a8057003e0cfc330869d0d3e3c1437286a5005a25a44d7899b00660cd4256844b06fa00fc3a78b01165e219402dc7cd17ca2c2a01fc021003e005402b8023067e198434e8f050d4a00b44b489af133600cc19a84ad08960d5c1be81330d3e10ec382870f041a013c0c381af01de0aac18c87f7180d00ce372843b103e21845958b33179e307c61789270e9e1c3c386804f012e03bc1b88eb8805b005478286a500421a74372869f0cc2008c02b843b003e0cfc25a82cd09620d1c1a6844b07021f344c2835f10ca2cac59a8b2d166628446aa8bcf183e165c64f8c2f1c76248c3a788f30e0a13640168c1519ce22ec019804f1b861c2c17987d1007e36fc157840101d20b6c7558306807f24145af8b63138a05bc50680e90392079a019c9850f9a1b9407786ff011a16042ab807300d231ca016c9450059008e010801500ae007c19f844d08f6363423b835f00b600fc0118c3b0d3e0674016c6e512de207c43080bb16522ccc0278c27185e040a011c02100b61b9423d896f002a00b40c3801f067e3634086847700ae26bc251881f0046013c39f870f0066058a01fc02100b61b9423d896f002a11dc6c68057087621ec1c08927007e173c5b6405b802a00b4100801f067e3634086847708f6015c010843b02ea210c34e896d103e218402a8588805b36340168179002a007c19f805b0946023c34e8b771b9d023e010801500ae10ec23d8d8d005a0dfc01f896d08ee207c4308b2b183e39040b686e5011e013c04bc0ef054d023e01086e500b6128c00a84771b1a00b41bf803f08f625b440f8861166630bc5948c27070e113400f833f0e1e00cc0818d7480b7005402b802108ee3634016837f007e11ec4b6881f10c22ccc617801f067e2d5c42186e50046013c38780331d2e1d3a01fc015069a26bc5ab403388ee11ec41580210dca25bc6c6835f089a005402b843b00be02745f280330f9a33a45958b3516522ccc60f8c2b184e30bc625874f1cae096c205403380421b9423d896f08ee005402b8203069a008a016c01f067e3634086835f08ee11ec226801500ae008421d8e5917d633c46068be50cc21a74782896f0dca073410387050a061d3c4158afd1602307c5978927107e21ec10189af02bd005602d802d007e00540198021012e25fc00f833f136e12d416681230681016e01f802d013a19dc0478c4d012e01dc5f2805f002a00cc010897f003e0cfc02d84ad011a06e422185fd0bad023637080ef180e33345958b2d166612ec5e78c1f193e30bc2bf88330a561d3c35985a10c821c9202dc03f005a027433b809700ee2f940418c0d00be005401086e1006625fc1a0833502c2301c21d80ef06522cac5948b2d13ae20845518bcf192a327c4b2874f0b4e14aa016c015004200fc3708097006625fc00f833f005a12c425689b7068e0d0419a87cb10ca2cac5968b331aaa))) (q (ReplayFast.packedGroup 6 0x20406a80e510c6028459a8b290b2e325404a80bb095a2c1437584430312368467886090c6627543828759060616ba05dc33b089a363424f830b048e156204ac03f012a33bc008813f11aa176c2b285d10baa1e9c2574081804600bc008833b0b6e207c01f8cef0156017c6798969002a005c01080810f92218c5958b3516522cb45e78099184e327c031814d0212044c46a8043014220c4060857f0b02113425f80bb139e2be2060c011003e0cfc065820c817712ec3e4881f062e1abc390863b028e14aa050c015005e044c46a8109007e33bc00880170bb61d942e88bc70a1a12ba021c6cf0dda3f7a01fc011002e007c19f853d0375004600a8023005e005c010801f067e10ec071803f037606f40bf818b03120d741af8e7702f202ac30686a5011e02041418043195e044c4bf8b2b166a2ca46aa8c1f01320b8c7708dbf1c7205340318011139e26f45b2860514361fac0804043803e0cfc00b803f037a06ec0c4835d02f2062c00a80e3004602041418b7710861d9c3b585ff178d00fe00a80e3004210ec011802f003e0cfc02f82270086210c01f896d103e21845958b351a82307c04c887b029a249c08986ed074d00fe00a82270086210c00b801f067e11ec5e88dd3007d010e00a80a119de02ac011802100be089c071843b005e005c4bf807710ca2cac59a8b29165a355460f8099184e327c4b182e305be3b840a6806305fa0be4084811311aa010c23d88cd041a2a7c5d18ba48087235421d8c1f1c72390411f80c101762bc42ed87650d9e2f1c68486390e420c5a017c01700460054010801f067e11dc19884b5095a25a420f802f01c6112c1bf8381037a33c402f8cef011202840bf818b044e02ac09c8845108623345958b3516522cb403b8d55183e026464f82e305be38e4720814d055a2f3443780e70222010c7a788d50a52073406884b90c1a32043af863681cf03044f681251a8a1fac3e88a2f18a2006c1208cb70a51030600289df0cce01b2017c33108ee005c00f833f160a0624627813b0375005e00a81230046043400b87cb004225fc00a866100f2089c5c9802f0d4a10ec071886516562cd45968a111aaa2f3c60f8099193e0b7c71c814d0a5614b408480b501ce010c0a48be70dda20cc2bf84eb0f26101c4ac402f802e005403c8023021a1f2c010897f0cc22e4c343814b0212034c5e3802f02863e4409f85db0ac2386c07e859d165a12e464f8d4a805f008400a8023021a25fc00b87cb00f2052c08480d31726030400f833f08ee0cb46838141027204f4256800d01ea33540c48beb005e04aa0a5cd49003e0cfc0a48477065a0834256818919a905265c986a5002e005403c8023021a1f2c010897f0cc2050c0a480e50dda333406984bf10ca043c0858b2b166a273c5e18bcf183e30ac559857f156a157c7c78d8082930f7c7c884e91c3614bc295414397261a9403c87cb12fe1984657882102262cac59a8b2d01a63ebc60f80991856327c4b1814d156a14ac2968dc313c239fc06b81df03ba13ac0028bc310d62d0c6dd892111f22e7a060c017002a01e4011810d0f9600844bf8661035e32a40608143044e35245c98687041a1a94226847b08e6207c4648e1b16562cd45948b2d179e165c6138c9f0a5614b4274814707be044c409830d04b20eaa0a3c81f12fe039437680d3106212fc25d8f0b062e1904517414382122c9c6458b2301a6089c343814a81a703945a240c1802e005465481af003e0cfc23b832d1a0e12b4060810901a60504591812b044e2e4a095c017002a01e40868023005a352446687610eba22846a886c9166a167404c80e50299030623b801f067e0cb42568d07041a2e342714017803e0cfc0608017066204ac5828c4f1bba04ee677813905860c8a095c0c1003e0cfc00b8331095a008400a844b044e35245c98d0f035e33bc0bb80c91141005e00a80170247089c34d4017802a089c00b40cb83122c1200bc10d00461f24060802112fe0054330801f067e35245c98691002e32bc5958b35165a355460f8099193e258c065835d072a0d7c21d80e3148a38ec17182df1dc2018c03689c5137a048c5af8a1b0203197c12140cb86ae0624450820d039a2c9c0a1810117d5005e348801f067e032c00b833b0a7a2fac0a782aa802f2e4c352810d00461f24010897f002a198421d80e310ca2cac59a8b2d1422355460f8099193e258c17182df1c763b8471c806300da27146288a0913fa137400b81e70dda2a7c466823f024501b6036801b0a59048e5e18edd144622b4121878511b103060118021021a25fc00a8661089a11ec6c6847706be207c060843b01c621845958d5505c608cc113869b118202ec54f84a3003e0cfc15580cb97263524677813b02ed03062398d8d08f604340118021003e0cfc66a8cf30676091c4db8d49172606d46778177019603045fc410d9b460052081c6191f99039e0a48edf05c60b7c00d80b51df5034e64588ce80b72d1c1044023850a007c19f8023066e3744047891880470054113801f067e016c23d899f096a0d242588015007e0dfc011805f191a06f201fc01f067e11ec258844b0041008e00a805b133e1cdc00f833f08f612d41a484b10406039c0ce802106be0dfc01f89f3004605347f885d917d604245d286cb041500fe10186ed0e6e039c0a38d55183e) (q (ReplayFast.packedGroup 6 0x42016c03f12ba0d3400880bf068e0cd41a0899509b2305467388a70c9e1e94247838b07b212c420f802d042a1a6a016c02d008708545c9402d8f96182401687b50de203bc2e48d3b104a097c045403f84220042019c2b310320c2a017c8cd1bf61dac011c72f17ed00863198542803f350c14b40178366004200ac97f180d0046008847b003e0cfc04788cd09621cdc00b876713b23354010802306ba0dfc678818b101e2f1a008c08f0046005400880170042007c19f896d007e207c019805f00f201ac03081bb037a3fc40178189001202ac1ae89cf17860d7c2ec817915662184352872b039a2cac59a8bcf183e165c02d80e50dda15fc2c08049021204fc670804308ba36ea024c4b90a8a207c4b6820b089a010c2ef855f0baa1f44656884e80871bb40898549061a33846958f8f1ad900ce0478011002e005400f833f0066182c0c58ff10e62367402180a31952012475b40438086007c04780330e62062c30589d5089a0cfc7f88639007e004400b8023002a008434285eb13fe1d9405586cf00a6042408985650add014e3e5881f12da218c59a8c2b156a02645958c1f14ca053412f80e301be07747cd8ecb1f25010e00f833f002e00cc33f835f011e1cc43058607007e008c010896d002a004403187010ece3f0442181130f96034a019c023007e207c010896d011e00540088017003e014c0198189030e0d741af804303fa01dc07286ed10c22cac59a8bcf013215fc2c0814d0a8a12e408980630bbe02042ea406381ca207c4b68861166a02640a68113021e1bb45958bcf0afe02dc2c08c2b183e284403184bf03ae1ab44e788031566157a03bc27d178e1d9c3b288430bd6176c4648d510226204c28987b1166a02647d1814c8087007c019818906ba0d7c0bf808f002e008c00a8053007e207c010896d0022010c10581bf00ee1f3470d8b2b166a2ca45968a11179e307c04c8c2b00c62f1c3b387651086176c3f281130fd6053407180d701be077c0ee8f9b100634ac7778f92811713b456b40638f9a039437680d310621604031810b097e12ec4de8bc318a6286c0f3843b1f1e096c7c54077811e005c011801500a6010c105801f007e01dc08985df0eca1afc30681d50c5603446cd8081995a3cf203bc08f002e008c00a80530086082c019803f103e00844b6801f067e01dc0de89ff0186034404040438066023c00b8023002a00fc40f802112da007c19f81090b56010c03b81bd13fe0334040c08101ca31c2040cbc70f5617ac2ce4077803e06241ae808f004600540088017067e05e41bf84b110861f2c069805b8bd63dc2021c017021200cc0c4803f0022061c13e808f00460054029881f004225b43e68e1b01a62cd45e380990ece1d940a688430bb6038c46488130a260eaa019c017002a014c008801f067e36740dd805b002e007c19f8cf1011e008c00a8053007e207c010896d002211346c6835f02f20dfc1c183870c1a01dc25188430f96218c5958b3514222f3c04c85970066053418580d501c61562019c0230022023c42187cb002e007c19f8cf102da06ec00a80210212044c1038043037e073435f89ff0eca176c072858103ce12fc214803280ef25b43b38c3b178e1afc3e582070212034a029c08f002e007c19f8b7700a63c946c64053802a00fc04788d502262ddc011802112da004400b801f067e02046788d9d0376014c319862f0b56012459380cd0192028c03b85170eda03942994081802a00fc04788d5022602343828023103e00844b68011003e0cfc0bf8189030e0d7466a835f0962210c3a987cb1aa2034c59a8b29165a03d404c8c95184e1f940a685af0b62393406b80df0a8a297c03b8c5109de1eaa029c015007e023c46a811316ee1cac011802112da004400b801f067e33c40dd80a90102014c31981d51952030c06880770a2e0394588407790861d643e580d30b3900fe0478011002e007c19f8477007e028402f89ff011602541618139065a341c03b84ad0a220c8c0c4819116ee23543ac827919e218cc6dc40a183763fc4017818902720d742ec81cd0e56082a04ac01501c600fc0508b3501320534008801501c6008421d803f01422cac6aa82e3046e0b7c05a80948143008c010896d011e004443288610f962074421888e812b11dc0468109041606fc00f803f067e005c104818906ba023c0118015030e038c010843b12da00445958b291422355460f8c2705c60b7c76f8e4104660ab42888095108612a471c80a105be25b440e8111139e2f0c3028a3f0e320ffa04ac01501c6008421d803f004625b40478011002e145c3b58b1f0222177a01fc477004600844b6808f002a004400b801f067e01e43e6803f06ba01dc21d80e310ca2cac59a8b291422355460f809905c60b7c0a68233046e0ab405a8109010205fc0c3808d041606fc04a831906fe12a40de876719521afc0ea40959c8212c44218e39012a0286021892703ce21ec68d40958fd604445df408d802a038c04780110046007c19f8b1b11a90206678820d02f22dda03bc32d0e9100fe0088017002a007c19f8189007e32a40dd403f803e0cfc00b802f06ae11cc0c48d9d1b42003430480491cf500be0dd8e770119004600a801119e600bc1138842805f00541138023007e01dc00a801119e625a419d802f002e007c19f85b7103e) (ReplayFast.packedGroup 6 0x2cac59a8b29115622a44568d550b2e3254613830b061a337c2d885af129e0c4c3598ccb008600240178ce3086e15d428e404384b20ac40038011007e02fc1f7834717ca0a841368e4b0466289c5438acd1e2a132c4244033803a001c008803f017e0cd401980171c06035402183ef17ca05a4097885900a700a40138e84808720744bf87cb10b62cac6aa8ce31652309c60f8bcf0e3e10ec3768e411c7216fc171858114ae018c11b84cf151e074a019c03f000e007400880bf0066010c1d8833f07f6085440e897f0f96216c59689631652309c64a8b3316561c7c2fb85f115ea3bcc02d831700c6118c21b8c971e46181436b85470b5e07ac35b4043803a001c008803f017e00cc02189b70ec21d642fb80530be1018e40e897f0f96216c5948c271656307c38f806312a21c7418b88ad00d5018e40e897f0f96216c5958c1f0e3e117c23180630c0201ae3738b1880c720744bf87cb10b62cb44b18b29184e2cac60f80630dae01ac4a4891f1156331a035c91b1286236c46c83c70cce3c8a031c81d12fe1f2c42d8b2d12c6327c5958c1f1246200c58c88f7196e199c57a80b30a55014e40e897f0f96216c595805b1652309c64a8c1f179e355438f843b00aa03bc4198e411c72160447c8a5719b212fc231811b0049010e00e881d000e004401f80bf12fe00cc3e5885b1652309c5958c1f066a1c7c25a843b042a113471c85f70be2016c18b4033807e0cd4003801107de2f9401987471b5e12d46888c64806700fc5f283ef000e007440e8011017e25fc4db87610bee17c40dd87c901de1bb421d817f10b62cac5948bcf183e1fac49d8b67163213b4454826b15ad0076008803f003a2f9401980790d4d00ce01f801d17ca0d1c1f78007002202fc4bf8465103e218459a8b330b2e30bc021881102d204245ad830d0052383200ec007002200fc05f897f0f9600742878c3500850076008803f017e1f2c003804f12fe21945958b3516522cb45998d55179e307c2cb8c27193e30bc021803308ca207c38e83ad003a014c36786e10dce1b5c5178aa1152e016c04b85c50e0a04543b28be718a21984039852680b712f43e2405388ca1f2c4bf881f075a21945948c270e3a2cb44b18b350b2e2cac60f8bcf165e014c38b805b123a249c47e8941086e19c446d83bb1e45016e43e887f145e171408a8be718a203b42c0405388ca1f2c4bf881f075a21945948c270e3a2cb464f8b2b183e3abc726894f115222b458c8437005e297c7918115152e314433884c31739010e01f804f000e00442f185e703861c446bb4033807e0cd402780071c060354419843b0dda23e447b82df12b215fa00ec04f0f9602744bf8465103e21745958b351aaa30ac2cb801d1016338c6df802f02320454019830705ba096c75240339aaa338c01980051dba279403f8ab48067355411b8ffa805f25fc3e5881f10ba2cd42cb8b2b06160c34670803304ba350c76e84cb0f89007640f87cb02122d6c185830d0066337c00782b104ba356c00289e500fd005e01f83351c1500261588ea51e2a3754556835513d610dc1e3817106e5001e008803f017e007402d8063000e0d041a68017023e1c7c3e5881f12e611941d6886314ca2cd4594825f0b2e3254613830b0066337c2d7871d129e0ac43598008802f012401740098f96240c5af89c511de27ac44184cd1629001e0218011000e014c25b400780d6018c00e801100b61194021803f017e127c222844705a63dcc1c580770f9e001c02f8049005e1c7c08f8017105625cc6428b35165230ac2cb8c95184e3c3466f85af129e325c3598b650335001e008803f0086016c03582d3093e11147b987ad119e001c004816b02c6051403cc2150bcd01de04e87ad119e001c0048163028a0b1a035c01100a6235a031c049007e2f941a3805b008600444d0802f096e12d422282d30f5a3dcc71788cf02c501866fa873e80b7004401f8d3700a708544d04043808626d4021833f07f60fbc00e8011007e02fc4b987cb009226840178d070e3e2074232811f190a2cd45948597192a309c18585af129e1f5405e86b303360af4023ca4116c9010e0088043042a0fbc00b8011007e02fc3e5801d12e60cfc21f83fb0762268431385c91a6e1c7c40e811f107e119459a8b29165a30ac2cb8c95184e258c1858f81129e0ac44798e511a3e14847844043802206cc367833f07f60fbc00e8011007e02fc4b987cb042a26845fb86f91a6e18e40778465103e21745958b35165235545e78597192a29bc017811f1f023cac021871f01fd010e45488ad1b762a6449d84fe805f00fc2f38d2c805b229c60a401d805a012400e86f117b1007601f895d009200b41a68011017e0d1c3e583350682265400e8b210ed61d9c30687b50bee179c367863901de047c4108ce916562cd45948b2d179e165c64a8c9f16ce1604418825d1e56370c3098cd903de011a00ec011042a1c14016803f12ba0d3400880bf068e1f2c19a83410e6600bc397811f104217c42fb860d01de183c42f8b2b166a2ca46aa8bcf192a16bc3f385b10a8e152c27584ef09da32dc5f38b67172a2bbc76f807303ca0072016c011005a08546fe402d802200b44838042805b00fc4ae834d0682265400880bf005a11d424e804916422e4c34387b50de2347c3c5880d0ef21f6c6854049842a))))) (q (q (q (ReplayFast.packedGroup 6 0x211c23c831f17da2e244848484819b000c03d82030f9a033407e897f0cfa0f44047804f10ca20845958b35165a35746158c9f12c6038c4c88d4b0cd239fc470801b10d6398471988fb0aa62a243ec82b914b103f605080031086023c1078656819b011c0508477011e17c419a8133019a298c39f80fb01f2012c02684b305d60e7419140f580723052073c843011e195a072c4ed16923a7c3be40e384b60ee206bc0d3044a035a06fc815103a06542ea40d784061be406989870866163c5e386390dea1bbc367804f01ae2ddc099812902ce059419780df04422e4c0c58b31013a30341038c05041a26e43e68c07015606fc24183ed16562cd4596835f19e2284460f8a85193e05b449189270932079c47c83b301d23c8c6dd86151b862f0a06fc13309120834110818a81af084c069c08f008e0332068c843132d03362f88133066a059a032c25d00ca0a6201cc8a10072106c4ea40cb88a60ecc24c40c985a622fc23a8c14818326a45988bf7035102fe4b48b3103522fdc4b889830d3a110205dc403017230da04cc22d0131028e15182aa813308c4001408d811a0efc1e183c1076202640518225016f2f942b640a3811a0f0405b83c300ae261c1b1836101de0b8c5248b6d014502de112808c81471bb471540898112061c0dd4099811a262437083c307820d8c1b383610132015c4938b6f1b261d8a04cc231011b0d7c1d8800307920f1404680990143088c00140999b1a210c04bc4b5012b0d1c047c21f0005023600183c507920d7c1d8802f108602346b88331096902360d983b100060f240178843078a08441a384b506be3114376896d103e308c715408b89d618ec29540818d3a3daa03fc34d00f32ff449282d280ef01c44ed406b90420c2a031c2ef0b2609cc173832280b709d426a40539206252a024c0ed1ad5002e00581270be9001e008829b000e0a62023c20f000501165478a3e80871f2c7ee403f81da03745e140338a0e0662017c21b0005005e42185ee802b23346cf4011878a28c2004c3f1108612da003c2391a85000e00881b3000e004401f80bf12fe000c004843b002a005c4108215119a00bc37680ef10c22cac5968d55179e307c71d82e3148a3b842bf85811c7220cc68489270036151c440890516be287c54589c511de36f41aa8243099e09743d988b115b100be2f8876e802f00fc00a80070012000c00880bf12fe005c01788650f9208542fb402f92fe2cac00e82150be1007660f8bcf1aaa10ec37680ef005d005e00a8007001210ec0018011007e02fc4bf80170dda03bc00e87c910ca2cac6aa8bcf183e00be16f857f131e20cc05e84050a8e241402382be803b00fc19a8e03002e00540048003000e004405f809d02d204bc42c800f0052009c00e83ef1d09007607786ed087625fc3e58865165635545e78c1f1dbe0b7c2bf8581131e20cc71c84050a8e1c6a00ac007001210ec0018011007e02fc4bf804f01de00743e58015066a11e44258137100a0c9a00ac01d001200fc02780ef000e1bb421d8003002202fc4bf807900922334399802f1e9200543528b2b1aaa2f3c60f8a451c763b842bf8833120a157c5588b62805f1ccc34d876a803b004401f83ef068e2f9403c881102d22d6c0988052801300fc0018341009216da001c007002200fc05f80090682000c68389b7005e17c4008803f017e001c00480031a0e26dc1a0802f0bee1f2400e881d0e3e25fc42d8b2b16522cb45e78c95184e327c019804301aa0bbc01a86ed1bae2d9c276871d0fd607b47c04043983e2f3c01f8341000e004405f81630dda042442c85b10b5e003c27784eb0a96151c5ca8be716ce21fc3388e3903c61882019cbcf00221c7c003803f017e017c60680ab0dda00cc08d80430b5214ac29485470cce2f9a021c11b0dda2f3c2d184eb038a2f9c2bc40338b6216bc27784eb0a8e2f9c5b3852d01d619c45ca402f9c0610540788c0c8007002400e881d00221c7c003803f017e25fc232811f005e000c4a78b79194a2cbc2d884e90092216c3e485f71d99000e008803f017e001c00e881d00062de459780430e3e047c65285af0b622df42cb88f511f21194004834112fe00cc02d8044806728ec477879910b5000e00388f511f2004401f80bf003a0024017811f08ca207438f897f1d5e1c7445488ad00662b2464a8a190b2e2ca402189c90ee628044e88a410006061413681f1061e02e415e4003800e23d4008803f017e007440e871f12fe3abc4548033192a2ca4021877314822b242cb88f90012047c232834100060af4022c30f04b21fc442d4033802200fc05f801d103a1c7c003897f1d5e22b445484650e3a23d447c8009005e047c2d885af00c6011461c8b290066010c7cf89c280c7001c47b8011007e02fc47a801d103a1c7c4bf8eaf1a6a22a4232871d001200bc5f283ef06822a6c3b986050f7a010c595803309fe13047f18788808b2744520805b061e0114136405b817a0af2021c97f1f4100ce01f8011017e001c00e8009005e2f941f78341006a13bc177816b0bee26dc0e0402f823e119440e871f12fe1f2c1d68a6510ca097c12d8b351652165c64a8c27061616c42d78e4d0e3a253c3e980bd057a28ec54a8355138a23bc27f823b098a2122004c01d103a004438f8007007e02fc4bf803308ca047c43080ff1bce) (ReplayFast.packedGroup 6 0x42c08486b10b5d019e0338cd2811722041e18bac80fb0edc2298498806f00dc009807c80c3080c4c38111009e01540188061104208a42f88fab08b2218459a8a8509320ec411085f117ca1a740458ff10e7e0dec0ec816480c30444018833300c204562f88a631946021439f4061845e00c4088833318ee0fd40304111844a023a057c33108ee0fc405740ff96622f1c0d440fb861a126412c83b105410156018841f01f601540018347161e03fc080c223134103fe07d803100aa10ec43480a10be103ee02a808e80f304f4139832b00f237d206bc69d0ecd022e1fa869d011101e61f4806d09060292036c3dd07d20d7202ac42f1f0900c610187cd006201b41e6805500f203ec07f804f043a1be42f8808b132608646ff408b931a116c0458c8480f30154018806d079a080c4c680ff01ae01e407281010be2043203cc20301fe013c018806d131a035c41f8b2d12c6327c4108055079a1f34088807b0cfa35744708d4b06d21e1400d80788223080c07f803101ae015408085f10b162da206bc0ff009e0154018806d079a080c4c687cd022203ec07f8133009e0154018806d079a080c4c687cd020217c45b4810d065e321459a8b2d18562a1464f8499089a114422a80d702ca044c39f818f1a92061c72d40d7809e00c403683cd040626343e6805f181a0a6c78687550156035a089c5f102ca1cfc0c7818706b20d6c1fb81ba81f7015407d8030822301ec117867d0be20434642881d166a2cb46ae8c2b193e258c14c89e11b86352c4708fc304de006c7418e60821b1cdc31840fb885e201a072c81f08b2022c70d40d78472325c0728a911f3102b64c98f7c81172f6c59a40558062084c05680ff009e00c403683cd040626343e680d710ca2cd45968c2b150a327c4b18499089e116402a807b0cfa19a414c88df1cfe363a02ac1010062035c10180ad00da26341e680ff0f9a219459a8a850932116439b844f165a258c77980cb193e2ca464a8c2b1656307c02788210be22da41a780fb13220a6417f808b0b6216bc275810b0db601545a486610be5042e49389230d66331a07dc0ff01f600c406b8203015a01b44c683cd0f9a219459a8a85093211642278b2d12c63bcc0658c9f16523254615804f104204042f8805f00e6059408480d911be39fc64b8a5f1522288447284d1048a149414a84eb1b1d036633385210b6216b4357872281af00c411080ff026604042f880ad006201b41e68203131a2da40218b35150a126422680d70e7e063c0ad818706b20d6c72d83f71a9206ea06bc203006201b407f81010be22da41978043166a30ac3e683cd026603645968c9f150a02b4027898d02ca035c60681a9015626e407287370a5619843b240d9840600c4056806d131a0f340218b35150a126422680ff020217c402f810b02ca1cdc066c2650e7d022e04581970e4502b6219803080db080c01880ad019a01b44c380d880db0334056803100da036610e82190be23db2036c0cd009e02b410180310f9a036410e82190e82116c40e871f10c62cd45948b2d150a309c64f849912a2253c1d983bf016601b447c8a5b18be14aa06cc0cd015a00c4218821900ad033610880ad8062088401880ad01fe08a405c401f9d4a007a05cc9a50cad02b6101803101fe015c056834f16d208a42f840ad840600c43e6898701fe015c4328b2d193e2ca46138c95166a2a146158b2b183e35545088431009e04cc08085f10d3a3eac40e810b1c8202b4296852b1b8613ac06680d9016a0b7c53787050172187c02a81e6819b13ac21880e507660efc066870500aa248c493861d1e45039614d8299093208dc1c98e90819b13ac21883b3092a03944a788f901d102b61018031130e1f3402b88651656307c21885f11f563904027881d0d3a2ca464a8d551422033406c80b1015a02d416f8edf0b5a1c1405c82b700aa32dc30b81e681d32f0c75280e905c5042e0278203103a00c43e688651652325459a8a851656355402f80b300d2059424c80d50e7e03e4226845508a20b8c0c38ea51a4202d2080c229006102d605885af015b02d405682de816302c405e82de81ff089401840f38d3a26647be40cd840600c43e6898710ca2cb464f8b35150a30ac218806d05360a6424c8237046a08e422a845114be3a445468f970a5101b64c387cd103a218c5968c9f1652309c5958c1f07660efc24a849700da022c31f895080db207403686110d023c8c570894f0e26277a036c8531c6100c60238031019a080c03680f3131625cc37c85f10ba503ce066820300ea01b40278821000600c41e8867d00f61f346ae883f166a2cb46158c9f12c6352c4708781003603ca036c0cd040601d404c89a100da11ec39b880706a212d468982d3073e00e41d0406d8406000c01883d10cfa033403d87cd12e6207c6ae8e1b166a2cb46158c9f12c6358403688e10f0203ce1b780798c3a38da018c047000600c406689a70446195a018c203006203344d380f306a2084403c40f3819a201a018c0cd134e000c10180750202013c19a810b0df203fc2f887691a9e3124079803119f20434689810f896a10fc5c740f3900e269c19a804f0006080c2ce87ef10021cfc07c80f3025e05ec129810d1a2637dc6a2410d88d611c46b88b8f05a6224c1c4410b92a6080a080c0cd0406084403a40ff9626)) (q (ReplayFast.packedGroup 6 0x300404740b18862114422a8c1f0162040c085cd5501620b8c67180490f0e34c2058cd55179e338c16f813106aa02c409e810a80a3014463d405b9682181445588df00b623720f1c14d0271077e1ac83f683ab177c0ea41d993521fd20ebc1b31cc9016e3bf888c801b0cac02d800d0549075634d8cb483a711247c441d1848e016c15241cf9342177c46a8ed9039b1dac3788baa802b3eb400a408d811a005201fc03f0029007600e80148393373400a407780ee0052024c0490029016602c8014838b2e5400a41c3931e0052012c025002907064078014837f36cc00a41b59fa200520d8cd97002906be41980148357334400a41a9901600520ccc8310029065e1fe8014832b3de400a41939dfa00520c8cdad0029063e5b38014831b2c1c00a418989ce00520c2cdd7002905ee666801482f3275c00a417797020052082c105002905d6380801482e724ec00a4171901200520b7cced00290586693801482bf15cc00a415b8ae200520aac6e9002905463738014829f12ec00a414d8a8e00520a5c6d90029052636b801481bb037400a40db81b600520a3c54f002905162a58014828712f400a41418a9a005209fc551002904f62a4801481db03b400a40eb81d6005209dc4bf002903be0778014827315e400a41318afa0052095c6ed002904a62bf8014824f2f9c00a41258416083444d81891605048e38986b5129d047e1f482aa8233309c21587ea81ff1c4c2d7406d9cb601b204cc2e90645023e2c0801481170dbc171406f93aa182c30486f10d461d9a030c9ad0d3a14d202ec8d50282082a027c0b1057d00361958247049200342418b511d29003662784830656092c1248b5104e20c8c423859f05860b14426800d0f4e064c13b829f00b900c600a854911ea2b6a017c0150cfa12f43e18cb31a050056018809900c2000c00a89a1041e145a00ac0610006013c10180ff10420264017803112fe022c3e583d1002a023c21d885d00de2cac59a8b2d1aaa307c61589631c7638e472080d380ca19ac5df408f80c2023c001820f01a5023e030808e811701840018031013217ac6234061842602640188061178e1a0c37a82250bd63d0c110809d01150186109809900c21cdc01885eb0eca044e110869a80c3084c0898119044a03fc101858b00c1046e7d384988233084c08982250442026437c8031013e17ac34d8eec822700c4101802f013226e47a28203005e00c411289b90132084c34640ff813200c407f80150426044c07f809909121cdc099820d04420264018869b03160dea089c21101fe02640188225119a145a07fc0ff041e043407fc09901fe1be410180750232088403083330266026401885eb005e1a6c04e8ec10eca044c241820102f206da08cc20301fe089403a40ff81fe083c08c405594e2015208cc0ff021b084c00140ff821a03fc030822106690436108810c822b22a47f6410d843e03fe01880990bd600bc1018003137203fa027c04f011e089402740fd80523b42073c451192d034e1a0806081730b0c0ea4099844601c61148002805f03f41098225017200c403885ed005e080c04c822f16d20d3c018809f0bda1a7c1fa8c0301121cfc7984099840600c403885ed045e08f2038c211044a0264073402f805e0844038402f821a00c401786990bd6005c5e3850901a504361098070821728ec15f40f986621d1c25a847105a5033621b84271b7500be038802f043a01c603880e7044a02e61108031013a00c42f580ff0d32370426987ab01173dc41bc40718452026419a806180620a2a01ec3a305a500c601e8003041e00c202ac12f02d100f6109803080770fa474940318062044401d83470142045201dc11100aa00c41018061045217c405c8115021a26343e4833308b2207c4318b35150a12641d883cf00e200ec39f8151031e061c0448d491cb500ee03882290062044408a80550406018405c898d066617c40868459103e1f244318b35150a12641d883cf17ca3fc41e1807d165a327c2cb8869009e059401e8109189a07fc185830d001e0dec01d8edc80e300c40888061045202e408a80550406263419985f1021a116440f87c910c62cd45428499079e0ec45f283c300fa2cb464f859710d2013c03881650e7e03e40c380890f5a104c4854071821231340fe8cdf06160c3400781bb1b760ac45e1803b8cc213bc01d852a80c3044402780550062080c4c380610f9208a42f8811510d20ccc4328b2b166a2cb46aa8a85193e258c03e80cd0cfa0f3c033808b09321f0c22c844f14be325c5108b4b021601c46f5410b84863b7416d40cd80aa080c4c3806100620444114811506661f244328b35150a01f45968963193e165c5958c1f1aaa013c41085f110d22f9407f89b90e6e042c0458e391c7600dc52f8dbb151a046424c87c3089a046c0078c4d019a059208dcbc309a213bc2924119822208a42f8803110d20454199804f0406208403087c9130e21945958d55166a165c5f2803700aa03fc4dc87371c76307c71c8b2d12c62a1403e810b0116327c1d884951fe2004c1bd86a5172500de4e081e91b7d004e4108a5f1b76279c55084eb0a5616640098037178600ec186410b806204445f2811504061f241998865165232545958c1f009e20842f880550cc2199c1bd876503163fc4367806d124e248c1fd8e5b198e) (q (ReplayFast.packedGroup 6 0x60646a813504ca000c11687ff02ce05a40c880c7195614c464040df9c8a02ae132812b004a10ec07780e1040e04d40c080df1ea2207c1a78c7d002a059c0b48b2b166a08840c8809d1422355460f8a85015604ec0a78ce31c82032c0d340df8302081c46a80e104ca08841518b2b180e1a6c0ea809d01bd0a8e0958025087603bc6aa8bcf183e0b7c0948e41035e23e44ac40df90c2037c2a185410d7618ac7b44181840e0384012812b087603bc00182a31ea2207c430801516562cb46aa8bcf183e01246718e3b1dc204a472089270abe18745568ab315ba0d540c087e51b490a8e09a826508ee089c7a7816702d2030c0c842078426011a100c243143e28ea070c0e104520a8a070c2c9026a2354132802501c208fc12781690322021404f80c3018e366c103820119010386095802501de0a8c16382cd08b231f440f8b2b166a00546aa8bcf183e2a146b68e3b03d63b840948e4109320d8c07042cd84ca0a8c165c09b05710b2610982a38006088c04a8003004a099415182c911aa04d40b48191010a030c0638f4f040e3204239831a859306cc0e08024858f10ec01242c584da058c084827300d6092415680fb083e2fe2160c263013e046a130cb0d04c219cc79141118222319a01bc111006d0aee0888db480270444009407f822201fa031c11100c5002e088800a8103044404041c98222072205bc111016d0ae608886a68557044417740578222015a083c111020d0a9e0888f668547044440842a1822229c214fc1110d150a460888290853b0444166429782223d82147c1110b950a2e0888f62851304447b7428782223d7a142c1111c490a0e0888e3e85030444176427f8222298213ec1111c0509e608887f8837304440dc4277822221a2043c111010d04be088812e84eb04446364135822204d2096c111025909ce0888c4c81070444041427182223032136c111067909ae088832e810b0444042409d8222027204fc111013d099e0888c0884cb04442f34263822217da12ac1110bf5094e08885f884a304442f441578222055a127c111194509360888c76849704445f2409182220242120c111066508fe088834a82cb04440b241678222059a11ec111068108ee08888588463044419c422f82220d12116c111069908ae0888cd6844f044419a4133822204ca112c111180905ae0888c4082b304440ac41538222054a078c11101e10486088812082c704440b14169822205a207bc11101ed046e088816a804b044408d80570442009210fc11101220b0c19789d2842b053c339852c8247044404e8678823700941148111042a0094110811b0bf60d140dc411b8222009409184590866046c09582150f92207c4328b2b166a2ca460f8a85124e248c24c807d19960f3408c85e710d1048e08880250866046c0958215065e087c11081b90bf6179c3e4881d10b62cac5948b2f179e307c6138119024638e46848803163224bc67f8cb715ae09841358c7701aa063a10fc111065e0094219811b0256085422a821d0f92088424a81b910ca179c596881d12c62bd472f421d822204cc19785fb0ff2059c04982ef16ee012c602411b8222085401288550bee00c44348459103e0f343e5811a8437208c75f403182220cbc0184215842600960018223004908460468a78833f1fac334819f0cd501563058174804b0a1408880250682000c023820501a2015409a85e711aa05a4176816705de0826025850b1d6e1b2410340558f9219f4095881d10b62cac5948b2d183e327c4b18d09124e248c4018e411c7223e41c28d35196e0ef433a852b033e1faa018c1110bee0134078805505dd00be08880d505de00d40c2402581420a14088804701a20d041028429087200c4001881f004a01ec70d85bd165a096c64f8a59143600ba068c1110682210c5c3402f8f9a01ec33e83d1005e01dc1228d5c804b04441a08047040a00c440f841f00060024068867d0f92216c5958b2d179e307c64f896300ce01dc0128137877a2932012c4291f1e009406d8bc281a304442f38d291bd2204204cc111026e179c0b3404d822217dc7244031800600c411180d080630444023841f068211dc25680990762344c21484390006088c088847702660d0400189190f96013440e885b16522cb44b182050cfa1f0c46f81150fa200c41568d44840b04442fb8aba813304440998bb708fe09cc14e82ef18cd01360888341026e179c0b3816905de013404c4203822204dc2f38d288403196c43741ff811a253c4a888f907220f520fec7bb0f8e23120fdc15102921812027c2df0252070c02741f9886236a46c48499046a29fc5408d55146a3b846df8bb283ef04ec29440b9841a02a4191872b017104c628f813083eb0edc45688db15ea237c4a8894b0c2a1ac44f58af30e4107ce39b899316420bc44b38bed00721974306412593261cdc10681250316226c5d289070bb107c64d08b0e80a3082c02888a0831333043498bd50311032634c81f3019207c45fb88bd119611bc6228b8f0a7d032616980c907b622fc5f78e1083e724245c7836c83e317744498891188a38441d74045808a133a0f7c2df12b204a20d6c3ed035a3bc20f6c545025107ae21882e283d32b7451d4123829a1c4c47b812314d107160e2826302dd00ce35d86bf0baa081c64083a50065079623b8ce48207) (ReplayFast.packedGroup 6 0x2a6030806b004a00a40138459086229fc5958b750152126463e808d04aa08fc0538081079e2dbc5b6824b1b262e5c08d80d5004a00a401384311ea2296450d817905c6023c09d8242814f08fc12a89ad0199020658c858d0e322e6a035c025005210c403580811aaa2f3c60f8923124e23e405380ef011701246718e170115029e0128029086201ac0408c1f124e009c6aa8e3b00922f3c131845900c220ac1d980cb04b629f45408c39146a3cac6708307137a0424544808b01aa0b540b2805f0525022e0478bc51f9d020613180250052009c22c843114fe2cac24c8c7d07620f341e58f7f135a020404e8543037a35040538791186101ae13180250052009c22c8061105610c404f80af016235545e78c1f1246249c47a88f90036035407681650582042411f8c7510c22cd45948597150a3254035849905aa02340c98c97062609a43b985b1110e1c64791401b8116006a058c09f004a00a4013845900c220ac2188a5114fe2cac24c8c7d076208fc0d382a9021231fa057c09f04c60094014802708b20184415843106a602a46aa8bcf183e249c00d80d50582059411f810910c231d459a838f17b5006e171808f0f0a187400d80ae81530094014802708b210c453f8b2b093201f463e83b1076a02da022c1c50531009e02280610216095411880b104fa04ac01389ad0d3a02043b586b902ea3124316813302d209c406181ad1875009e01380d30f9e00a41e6810b04aa08c4058827d01aa00940308431010e04bc099828302d2017c1388da90186031411b80a9089a126453f8a81179e307c51a8963025238e414c8af5038902a60998327064602a41d48d72825f018401280290862116c38f849914fe29f45408bcf184e258c0948b9b1de62bd40b740e788aa039a093c669196619aa085c0d3004e042c01380250052301c5958c1f179e35543e68061103a10c4077812b14de06540d78199002a0b7c0e18927028a23e40a782bf03d2222a085c0250052301c5968963166a2a145958c1f0f9a10c41e68af5093211540958b1881a700a412080d304aa02c41258169042604ca069c0b10256018440e8025005221845948c27166a2a145958c1f004e10c4491892711f2034c06a82a7049a0a2438f849912a223440ff40d3886221845958c1f124e2f3c6aa8199002a07ac027813b06de0802013c027008b08a4014402784c6011411880b1013a1a6c13e8169026608ec0978027005630cc0db865b0a7502c61108028808b00a401280d304c610c4030881d10c22cac59a8b29150a309c0588699024e01143678151105e052424c894f076623e4085414988621154228810a808b018440e8029004a21845958c1f179e35542188923124e23e4022412781de0092022c0491dbe0054027861d008904866e381208163018440e8029004a034c4308b35150a2cac21883cd093203bc05840d38052084c050c2410266069a014c0a10051021e0a182390361021600181c91956372c0c8816680530094042802900c20954116819e805300a40128085123208b400181b303ca0672042c02900060184012881d10c22cac59a8b2d1aaa307c6158597193e021416380491c76021c3e6807b0cd2038c00880d3124607ec4e78c9708ba3caa069c07b0cd223e479181ab0ce6370a043c0250052018440e88611656355404282c71c7601245968963166a30ac0018263010e1b3c0a88149002e0f443e580d2810f011c131802900c220740128861165635541638049010a307c5e78927010e1a64421876b01de2ddc0478edf0c1e049a043c061103a00a40128861165a258c00187cb07a219ac59a8c2b1656307c49189271006342458c88f711f2057400381a10fc90216030881d005200944308b2d193e2cd46158b2b183e2f3c00182c7008e02143e6807b002219a40438843053a03bc09581af076205cc1308298810f000c014807b00c220744308b2d193e1f3433489630cfa04dc72f89e10b7a019c74381fa810b011c23b8133058e089c030881d005200944308b2b183e2f3c0018263009a05a406a812b035e0a84043808f124e23e4061861d0bea0e2c0854029814202540308025010a00a412a819f9232033643c818d10e500a603080851056011c04a8003004a21845958d55179e307c01480cd00120fc4421841f012e03bc0958d8d05c60054493819906be006c0a782430a6e222a014c095013e0b040d380d504e6003c014843b02562c241718d09002a249c71c836f015f090c74684ce810b011c04a8003026602bc23b81a7019a095448c8a6b02d233145db80850122072c2fa40cd8cfa0184012881d0f92216c5958b29165a35545e78c1f193e258c033819f00ee04dc10880cd163205440fd8f23144a273c64b8f0f01ba0ad412182e0819b109c06641a784c6027c0b440cd819a325c01f81fb031d057647a887f1d42225a093c4cf1c6a3692070c1b30301037e01287bb0f8e0a3465c892316de364c70c82da817b017c03481a905be023c158812681570b7c09480bd1fd501860308229014201860958025087603bc07082650156037c09a88d50302069c22c8f51054601841e6849914fe29f45408d55179e307c6138ce31c763b840948e411c7215142af8c5b0baa2ab440a815d06a90a8e01280e10156037c1108180834f0994118883d013205a42ea80c70321)))) (q (q (ReplayFast.packedGroup 6 0x32d47ec8bf680c7084c029405b8442014e001822300b6095411680530016000c1e8800101de018c0c080650f9e01ec0938071021204cc415800719be29446aa8a44800f0f443e7807b10563c8433e80ef000e36ec11a84351b51001e0778079105601ec00380811542053c0bd4081829a03fa003cac315922f3c61581c3000d01c60b3816919560642032c2551342019434187310ffd019612a8bf716fe3cfc3b640638366016e00587cb00060f440298001008e01d440f885d165a258c3358b351856019464f8b2b179e35540778a4514de016c03d867d00ee394400380e31dba01ac054405b80161f2c000804700ea207c42e89a10006073c131805b02d637e437b8b7680b7014c077800b0f96000c1e88b2d12c619ac5958bcf11c2237c02d88a9011e04a430e878302dd016e00587cb00062cb44b1813707a22384335805301de2cac6aa8a6f0002052c0aa88f100b6109476f4053800226d4001822300161f2c0008447047a000c1e889a11dea12dc1cd83f906be011c03a8205103e01ec33e8d5d10c62cb464f89631a9601dc02c88e1029e156a010c2551365002e0108001001608fc03140218016081c0008255018208fc1108e648017081c000802100e208a40058001040e00840388053010235f45948c27166a2a145958d5508b2207c077842f148a0b8c24c83630442026c1d883d50d3a3fc41c8872d08cd0206010805704da00044d28cea80e302541f88bfe8043002c40f807100a621845948c27166a2a145958bcf1aaa081c00080ef148a024422c8221085e08a412582e305be126403e8363076236ec7f88bf7004204640408713154202be0aa814f00290086125869b04c63b0401081bc81230244001407180e2000c114800b00e2000c22c820704da06e41258053103e000410287c9190a2cd45948597150a309c16282ab01ee054c0c380af0e0a1d446a4875916ee253c0dd81b70c6a23cc1ee81d31a3d02be001820d1cb61eb42454071844209b41038001088e088c0f84053840e000402980a700e2000410380530446029e13289b280a7029c0018229040e002c40f80a7000602bc12581350002235413281a900da2fdc0ea8cb51726215c3528b2b166a2ca46aa8bcf150a309c22c8001085e291417182df093201f41b182b31b76325c0df8b651156014a036c24b031601b47f840af800609b40dc822904c9029e11080a6815304fc3ec40a7840e0004048c0950202239a046c23f04a234ca043c26504fd01ae47f806a80f3052c0aa8aa0801b141c155400b801a0904000800b00c708a40eb405b8002325c02d400d801a08a4005401f829a066a006c00b0002254a005c2410002002c12a81d880170034000801f048201e46be8b2b1aaa002c043806280170034000801f00f235f459a8a85165635540058241010e12641d883cf049602340998177156d02060008951129e1014040408d8002084c00f408194be020451087710faa0b7c16d80ed0485021e0068001085e007a040c8ad192e2d9408a890302861aac0f140798002007c13282ca801b00044da8001001a1124123822b012209040e8400d8002007c1018213001901ae6dd835515422d7c0a78155033604e202ec2130442009e03c82ab04990096211842d022900360998483043e003200fc2411342009407c8c0b0e8d002e1208001089a007c012828908b6009c12082550182093c0b487e9012220dc16880c30015009e22680010482009422d8029004e007c6be8b2b1aaa0174031c0ef0442026c17183f51fc501760008241089a009424a800104821134012845b01421f2400f80291afa2cb44b18c9f165232545958d55103a009c144805d05be0ab44e9406181ce181202ec24101aa03740768177054e017c33e852d11be019c0af8947024216ba014c2410132099402e82b901860242013c001048211342498025934212d477a83d705a5007e2268241003e111c77a401f889a0904144845b043a080c10f806302210006014822902560094014802708b20184415843100d6020405380011aaa307c0248e3b1246249c47a88f9003e29f45408c39146a3cac0d589cf1d4a023444481fd1a560a5200fc025005210c40008c1f124623e40138d551c76029c040806100d611644158499079a3dfc1df81ab04ba13bc08e8f2b18ea295412a89ad158e1dac38285b08003029c040806100d60094014802708b220ac2188a3314a229fc5618b2b16ea3cac24c8c7d079a3dfc1df80b304aa26b406f876b0e0a086c7268197000203b4043801e814f0204030806b004a00a40138459105610c41a983b30196096c0728a7f14fa2a0412a8d55179e307c61c8a35009238ec49189271e56338447a88f718a22f0c4e78109167a07f479c8295017a08e43008119111502060308029004e116401284310152307c05880af14fa2a0c6138b2f010231f405340af804a01ac0548d55179e00a42188c1f124e248c47b80af01da02c447c88f5004e38ec0308459105612640468a5f18a2047406283d5014e068c43087bf165a327c03340c580c200a401384591056009421888e3163102be012802908620b8c1b780ae8163009401484310152307c49188f7124e2f3c6aa806b06a603bc057c025005210c40138e3b00c2116441582e30332023c09d814f0486286c51089bf137a2cf408e88e31115) (q (ReplayFast.packedGroup 6 0x229c45c8c151686287447989df159a00140318244804b000423d8737119a000c04a8097176e0f5c587840f08222584133401f800211ec113829d0266344c1068375073e170a00bc00108f61cdc46680030ba61dac31181750017000435f86bd00a23052004c001119a383a003c001119a1ccc13287690ed6001c3788bf70ca2011c000847b026a396c4ea40078002099446687330ed21dac3118003000e015435140078002233413287330ed61da4001804717561a0c09a8032800300040058007001225dc4bd897104aa008403f882b0432016a004c00b000e0024012882b007900260058007102a00044b48973045a095443c40078002001c004897b12e2084c0104009800e0674003803d0006002400f803f002e00c603d80118f9a217c5958b3500222cb200bc007006200044b4869904c6005c3b586f117ee19540c4403f800e000c0008969047a3762018c0070062000201ec001013200c64b6819c8013001c00f8001001225ec4b88255047e268c010807f06ee1b744da87e90f52095c10c83f48013001c0008969012a0fc40048097033a25b401e8446800f00044b98255008200c4024800112ee000c03d87cf003e25cc116803f010a0f4403880ef021209cc007804b009e24f438c8007055e337c2128a5114a635542048a351dc2071c756404f8f9e00044bb800300f60f440258b5d04be03bc33e801f18b213ac0038cdf084a29445298a550b2e355464f8ac7009e08540b0404b800225dc001807b0cfa1f3c00f893f08ba31642758006809300044b9897712d606cc0324031808200044b9896b12d200c4025800112e625dc0d94041800225dc4b9822d12d625a40d988e6803f0004005801f004a25ec4b8822100b5007e00f800b000225cc4bb80e1007f00044b9896b1369007e0058001003e00944bd8971047e34ba012c00b000206744b68052803f00044b4897312d60232005c00112fa00044ba89790339000603a8229015201d40408025001600044d28021103a26cc13187cd10c62cac59a8a111aaa2a1400f87050e261c6401f804100ae035c367842f01de126416f8a6f002a0ecc05d861f03cd01061108074807f007c38280a900ea00940008225007e1a740c58466807f02c4040801f0e321c4c0058075000202a40128021103a26cc13187cd10c62cb464f83cb1aba01ec10a823500c1007e0058075000202a40128021010220744d982630f9a218c5968c9f1652309c64a8b35150a30ac5958bcf134a01044a8894f114e02c4110869d009200fc5b18b490156029c00f40ab8b5213b445b83b3072e126414a829905ae04c2024c081000202a40128021103a002c4d982630f9a218c5948c27008225445968c9f192a13ac31f88b50b52370c2cc8145027a04ec0a189ca8083002c03a8001015200940108081103a26cc13187cd10c62cb464f8b29192a2cd46158b2b179e355422c845508a202c40598041007e10846dd8495016a012411a82951d220a6c2d88069024100fe01089b304c61f34572803f00d213bc6e18529029e1a0201fc9b304c6269401f818f0d9e035c5bb860f014a2a82020cc9f09d616c42d481450082048403981f6808304f42758c9f00d2370c02085290c7e0a640a1815b02be2b6424880aa81671f344318b2d193e2ca464a8b3518560f2c6ae807b042a0a6411b8239046a19a40e28a5f0b5e16a4515804109da09ba058c075004a088402b40a9842601d2053c3fb170a30fa03fc23112ad01d60018223000200944d3804700fe002c03a8081000603444d98d7d04c62cac59a8b2d00f61f34008cd55179e30ac64f866901c6004410a80ef148a1ff4052c14b029a04a204cc9a7044e02446b884451b8902464d3810f1de9020604082290121024e25c8014812302040128001014e086413289a50d3a2e2a040c0250002000c1118053934e099422b402580a608a4012403184a600c2031c2b7028e1f62012c0530002009412a806300d70884060404b84aa0304099823102d2059c038809319560aac5bb804b02fa2dfa02dc9a904aa2b02027c239178a050c56a403184621fd2012c00b00a60f3400087cb0062018c02d8025012203bc217885716562cd45968d55179e2a144b18a6f09322bd4073844d08aa11445a08a5f147a01ac027814b02aa1812035cedf026623541328e7917ee1d943308b93175e1a9430d81ee804b018c018800b0f96014c1e68001103e386c22c80e516562cd45948b2d084610b40f081dd179e30ac613896303322bd401281f501023e346a18aeb00d604a44a781410e410246031803100161f2c02983cd00f232145958b35179e2a14048849903c207740cc80248123002c02987cb00c601e46428b351856016c1e68001089a024412c829900be0a2c155827b09a9009600587cb00a60f346428b2d12c62bd45948c2716562f3c40e8001092610b40f081dd0386009446f895111b619c438988f0812309ac0998323014a0b0c05c8271052e0a1a040c299052a01cc5ef407984d604cc46a82650502026413c8209055500c600587cb00a60f34000826300b61a6c04e806300f232145958b351aaa2f3c5428081006203bc2178a6f00923b7c16f849908aa11440738a5f152228f40da8145027a0afa040c00b00a61f2c6428b35150a2cac5e783cd08b212640f081dd020501e604e869b04c6) (ReplayFast.packedGroup 6 0x3ac06d8c51048a39c200dc0010e6e0994017827101060ca200cc001179e04ac135801d01de09940f68562802b10cc4c1823f04820064136400f8002003c4c98001009e008c013400f8002098c00880050036012434d80090e6e1dac3b2899d130624c459a8a8518562cac60f8bcf0f961b3c04e83cd086638e424c8923124e34242268401110200541a7807d192e297c5488a21005e0094139800f099e09140478139052a036c09e8d2a804b00940b2402f826a09d4012c20d030e0aaa00ac09d026609ac0d480150a85006e008823f038209b200ac12b01250046000802f002226740028015079a006c3e489691326216c59a8a8518562cac60f8d55086604ac03e8499124e113c4408dbb004a38ec78f806901d100960008011132625a44ce801b0f92216c5958c1f000a10cc0958927110200bc59a8a85002a01f41e68499089e297c5108d09044230ac043803301d6036c122802518a100be0008011133a001400a801b0f9225a44c9885b16560024000873702661224106820b0442061c28880cf04e205a414b801d04c900560008011133a0014017801b0f9225a44c9885b166a2a145958c1f1aaa28440048737086601f400a82770ec20884125804d057600e4155848107d20222026c12d04e6092439381710eea3b4201cc24b0576083410580f1052d00be0008011133a264c0048005005e017200dc001001200444c9899d12d200141028433025603bc01c801b12622cac59a8d55179e307c5428a45124e01f4045401b840a03bc002812b086621845958d55179e307c00d8926807300041318737091204cc026820b02d2030c1504011800a0044004803900970954035403980020014025801100121cdc02787c9131a218c5968963166a2a14110803b04ca01441e6802d089a014c2178498805b00041e68737164200ec01f8157005a02b43788bf703163fc401c89d50742077a016c0010cc22e4c46f89070059014e00083cd0f9226344318b35150a165c6158b2b179e113424084991e560d7c0f081dd0846070c0cc8d43061a0c1c14c8117057a01cc7e5403f800200fc10640518002004400280090e6e013c0258221007609943e4898d10c62cd4542859716563554125805101de10bc171823300aa042409680fb0e4e11340f9805305e50156000824b024a047c24040518002001400880090e6e013c0258221049600ec13287c9131a218c59a8a850b2e0144139815304920b1422681f309aa014e3d482a480a3000412587371642058c036812505562fdc3068481030e241c1f484490305013e13181cd004d012e0088009008e01261108004808f000439b848902660834590803f974a062c496403b800237fc37886f71c223d22013c00104c6383a008c001000a002439b8027007e09543b58769008200ec3e786cf0c4619841e68983086605d430586bf0d7a1a8c0dc80ef008a113424c81f914fe2a0402f8069179e258c0088290808b00045d288a08083000439b82550ed21224099883b0416059c0b482f10d7e030c0c8841b0fda245201fc0010f9600144c18931165a258c1e68b35150a00ec7798041165232546158b2b183e1cdc219812b0932248c684844d11e600fc60a820d114e042409a827311be00cc007866701b2036c64c82988077000401d4041800200144c189311656307c39b84890266083401fc001130610cc0958923044223cc5d240278002002439b802704aa2ed43b587690c46010402281750002188c1278bb50c161afc351828f049600fc0b4404580021cdc244813304161afc0ba404184aa093c0d3809f014204b401fc0fd04e5009e00480051306009c218802f007e00663e4885716562cd45088d55183e2a1403e80158862260c09580ef035e00544938195148a0b7c0f5801911021acc05d81e6807f0004002803b8e6e098c089876a805f00040028983091200a40038860804f00040028009040a1f244c1827710b62cb44b18027166a2a142cb8b2b183e2f3c13284330256249c49188f3007e0ec41e788d1049601042268481058a00ec017825909da2b62020c0010e6e2e94083403f800209dc132873709321134110809b05e230545d287a5041a0bcc096827304921c9a013c0010e6e260c2448133004e082c1e7867d11be229c4b38c151082106c365891480671f3c42d8b2d12c63bcc64f8b3518562cac5e78015033204a409d80330cce148c02240338f9e370c008403190b62cd46158b2b179e00540cc8129027605141228bc3004b01a414d401191be0614457818e8013084c0024007803a2caa002c00100062334002800700a60264064803300f6002411e80110459002600088cd012211d423782d3171e12da003c001000a2334001804701a21cdc00b8025003e0954132803104c5001600088cd008e1cdc00f8005006600f412a8003001201ec3e7800702d611ec1e8803f047a0564077820d19d205fc59a8a051856069424d80e303b634ea01fc001001211ec39b88cd000612d477a82d3087e0e7c037403d800211ec39b88cd0ba61dac5fb86510c9e03d2004c263001100ce000809507c5002600088cd00121bc437b8bab1c221daa002c001000e233400180470e6e11ec0b5801704aa098c4bf87c910b62cac59a8b2d1856327c4b1807700ce084400f802507a201ec77988df0f8619a44f080e31aba))) (q (ReplayFast.packedGroup 5 0x2a004c2130366001e000800d000a20540088007104209941428545001e004c004800301de005400b834f053d005e000800f0006001c0088005104200241328013102a0a142a2800d01de00541258275018e04140158216802b1f240ca400d8002003c0028007104209940098815002204d46f78003001a10cc00a400d801a048a00ac011000a001c4108009001e000c1328277079a02fc603801b166a11345ed4007800200440078005102a12240f98001002a03bc00780030022001440a8987002e00643e5800704ca0a142a28194800f000400380428033000400b800f0006261c00a801109120284014800710ad005e00080110e6e122400781330416001440a89990d3a03cc17886bf08362e1444c40158002004439b800f091204cc106820b000a01e4135850104e20a5a009c001132600ea008c10d001f0004002820f0e6e0884466801f10420994005c017007900260008005102a0994142844117c21aec34740058002001400780090016095400a400b800200240078005003200040058005001e012402b80090d3a110413187cd10be2cd45428b2b179e03cc367873701de023c0a7801308ce18e40c5801102e62f7401a87970a29004e0008d5501de29bc2178c1f130e00740658927148a296459b8da48023217c7bb818e80170004007899900121cdc0098255004208fc5da801108822f8402088790d1e20b4005878f0902121c1f580a280270004004800f000a004c00cc265002b16cc22040138002002400780050092015c1fa869d01e6092c7f881bd0d9e18bc5fb816d01de10bc30689870d4a21845958a111aaa307c00e81e7148a3b8463481ae80230fd405b400f800a0054004804b00020044002801300320d3c00787cf131a218c5968963001200544c98221007600b4029826480330004008800f00261f3c002898d10c62cb44b18c9f166a30ac00483cd002a264c023826b0cfa01ec5d7805911be16f410a8f0d161a22341cb8aab0be5004e00080090e6e004411f826d001e1f2442f8b2d193e2cd4542859716562f3c6aa8005131a090400a8993085e03bc1108e3b00fa291401d8b2104ca056401f80a500da11342408bf706be02b433080af0025005600080090e6e00144c1800f002210cc0958015079a1f3c00c899d04aa08bc118876b0ed22a74077862317a605d4440860b0d4a1afc35e86a3008a113424c81f914fe29f4540805f00d201cc6aa8c1f1872258c01b8e3b1e22237c45881aa8033003c0028011001200543e783cd025610cc4c1893104422cac59a8c1f18562a146848923124e12642008881089a00641a7807d14be36ec510801b0062) (q (ReplayFast.packedGroup 1 0x2001c003044600060008005102a001c4ce825500121cdc3b4876b001603045988f490d3a1af45dd895f091e21e40c6822e8017001c12a80090442) (ReplayFast.packedGroup 0 0x30452)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688759 : (runProg 6 (evenMask 217) (s688759,get4 s688759 0) p688759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  intro h14 h16 h24 h40 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s688759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u118 Z2777 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z769,Z3427,Z769,Z769⟩,(R u25 Z1460 25),(R u41 Z2085 41)⟩,⟨⟨Z165,Z2959,Z165,Z165⟩,⟨(R Z986 u81 81),Z3616,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1595,Z2246⟩,⟨⟨(R Z295 u78 78),(R Z3126 u57 57),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1167,Z3761,Z1167,Z1167⟩,(R Z1791 u33 33),(R Z2380 u78 78)⟩,⟨⟨Z520,Z3276,Z520,Z520⟩,⟨(R u89 Z1321 89),Z3896,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R (R Z1950 u40 40) u54 54),(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2797,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z3493,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,Z1502,Z2143⟩,⟨⟨Z187,(R Z2994 u121 121),Z187,Z187⟩,⟨Z1036,Z3654,Z1036,Z1036⟩,Z1637,Z2270⟩,⟨⟨Z321,Z3181,Z321,Z321⟩,⟨Z1194,Z3791,Z1194,Z1194⟩,Z1827,Z2404⟩,⟨⟨Z574,Z3300,Z574,Z574⟩,(R u89 Z1371 89),Z1988,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2828,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z902,Z3525,Z902,Z902⟩,Z1535,(R u41 Z2181 41)⟩,⟨⟨(R u65 Z221 65),Z3033,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1070,Z3680,Z1070,Z1070⟩,Z1726,(R u105 Z2313 105)⟩,⟨⟨Z346,Z3223,Z346,Z346⟩,⟨Z1241,Z3849,Z1241,Z1241⟩,(R Z1869 u116 116),Z2426⟩,⟨⟨(R u14 Z620 14),Z3319,(R u14 Z620 14),(R u14 Z620 14)⟩,Z1406,Z2017,Z2641⟩⟩,⟨⟨⟨Z147,(R (R (R Z2864 u24 24) u40 40) u54 54),Z147,Z147⟩,⟨Z945,Z3560,Z945,Z945⟩,Z1571,Z2223⟩,⟨⟨Z260,Z3078,Z260,Z260⟩,⟨(R Z1120 u54 54),Z3726,(R Z1120 u54 54),(R Z1120 u54 54)⟩,(R Z1759 u97 97),Z2343⟩,⟨⟨Z398,Z3259,Z398,Z398⟩,⟨(R u25 Z1289 25),Z3870,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1899,Z2478⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z3341,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,Z1430,Z2062,(R u118 (R u113 Z2714 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 Z2781 118),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z3445,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1471,(R u105 Z2102 105)⟩,⟨⟨Z175,Z2964,Z175,Z175⟩,⟨Z997,Z3632,Z997,Z997⟩,Z1599,Z2258⟩,⟨⟨Z300,Z3135,Z300,Z300⟩,⟨(R Z1171 u24 24),Z3765,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1800,Z2385⟩,⟨⟨Z544,Z3280,Z544,Z544⟩,⟨Z1340,Z3903,Z1340,Z1340⟩,(R u118 Z1958 118),(R Z2548 u54 54)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2805,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u16 (R u14 Z793 14) 16),Z3501,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,(R u14 Z1510 14),(R u105 Z2147 105)⟩,⟨⟨Z193,Z3004,Z193,Z193⟩,⟨(R Z1040 u116 116),Z3661,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1647,(R u41 Z2281 41)⟩,⟨⟨Z329,(R u118 Z3189 118),Z329,Z329⟩,⟨Z1199,Z3826,Z1199,Z1199⟩,(R Z1841 u40 40),Z2411⟩,⟨⟨Z594,Z3304,Z594,Z594⟩,(R u89 Z1381 89),(R Z1998 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z921,Z3531,Z921,Z921⟩,Z1544,Z2195⟩,⟨⟨(R u65 Z231 65),(R Z3048 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1082,Z3688,Z1082,Z1082⟩,Z1730,(R u105 Z2320 105)⟩,⟨⟨(R u16 Z355 16),Z3232,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1245,Z3856,Z1245,Z1245⟩,Z1874,Z2434⟩,⟨⟨(R Z644 u9 9),Z3324,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1410,Z2021,Z2645⟩⟩,⟨⟨⟨Z151,(R u118 Z2869 118),Z151,Z151⟩,⟨Z955,Z3577,Z955,Z955⟩,Z1576,Z2232⟩,⟨⟨(R u14 Z264 14),(R Z3100 u116 116),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u118 Z1131 118),Z3733,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1765,(R u14 Z2347 14)⟩,⟨⟨(R Z404 u80 80),Z3264,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u25 Z1293 25),Z3874,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1911,(R Z2485 u80 80)⟩,⟨⟨Z724,Z3357,Z724,Z724⟩,Z1434,Z2066,(R u118 Z2762 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u118 Z2785 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 (R u14 Z779 14) 16),Z3452,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,(R u89 Z1480 89),(R u41 Z2118 41)⟩,⟨⟨Z179,Z2984,Z179,Z179⟩,⟨Z1009,Z3641,Z1009,Z1009⟩,Z1607,Z2262⟩,⟨⟨Z307,(R Z3152 u121 121),Z307,Z307⟩,⟨Z1177,Z3773,Z1177,Z1177⟩,Z1810,Z2392⟩,⟨⟨Z548,Z3291,Z548,Z548⟩,⟨(R u25 Z1345 25),Z3909,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1965,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u16 Z797 16),Z3508,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1515,(R u105 Z2151 105)⟩,⟨⟨(R u1 Z201 1),Z3008,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1045,Z3668,Z1045,Z1045⟩,(R Z1655 u80 80),(R u41 Z2288 41)⟩,⟨⟨Z333,(R u118 Z3199 118),Z333,Z333⟩,⟨Z1232,Z3830,Z1232,Z1232⟩,Z1853,Z2415⟩,⟨⟨Z601,Z3308,Z601,Z601⟩,Z1394,(R Z2002 u40 40),(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2836,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z931 u81 81),Z3538,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1557,(R u105 Z2200 105)⟩,⟨⟨(R u65 Z238 65),Z3056,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1095,Z3703,Z1095,Z1095⟩,(R Z1737 u33 33),Z2331⟩,⟨⟨Z382,Z3236,Z382,Z382⟩,⟨Z1250,Z3860,Z1250,Z1250⟩,Z1881,Z2463⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3328,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,Z1414,Z2025,Z2681⟩⟩,⟨⟨⟨Z156,Z2876,Z156,Z156⟩,⟨Z967,Z3589,Z967,Z967⟩,Z1584,Z2237⟩,⟨⟨Z276,(R Z3104 u116 116),Z276,Z276⟩,⟨Z1142,Z3752,Z1142,Z1142⟩,Z1773,Z2358⟩,⟨⟨Z479,Z3268,Z479,Z479⟩,⟨(R u25 Z1298 25),Z3880,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1929,(R u49 Z2491 49)⟩,⟨⟨Z750,Z3392,Z750,Z750⟩,Z1438,Z2071,(R u118 Z2769 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2791,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 Z783 16),Z3467,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u89 Z1491 89),(R u41 Z2122 41)⟩,⟨⟨Z183,Z2988,Z183,Z183⟩,⟨(R Z1014 u24 24),Z3649,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R Z1628 u24 24),Z2266⟩,⟨⟨Z317,Z3158,Z317,Z317⟩,⟨Z1187,Z3780,Z1187,Z1187⟩,(R Z1817 u97 97),Z2399⟩,⟨⟨(R Z562 u73 73),Z3296,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1366,Z3915,Z1366,Z1366⟩,(R u118 Z1969 118),(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,Z3515,Z896,Z896⟩,(R u14 Z1519 14),Z2170⟩,⟨⟨(R u1 Z211 1),(R Z3025 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1057,Z3674,Z1057,Z1057⟩,Z1712,(R u105 Z2303 105)⟩,⟨⟨Z340,Z3207,Z340,Z340⟩,⟨Z1237,Z3843,Z1237,Z1237⟩,(R Z1865 u116 116),Z2422⟩,⟨⟨(R Z614 u80 80),Z3312,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1402,Z2013,Z2637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2840,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z3553,Z936,Z936⟩,Z1562,(R u105 Z2210 105)⟩,⟨⟨(R u14 Z255 14),Z3073,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1116 u24 24),Z3716,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1752,(R u14 Z2338 14)⟩,⟨⟨Z389,Z3253,Z389,Z389⟩,⟨(R u89 Z1273 89),Z3865,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R Z1893 u33 33),Z2469⟩,⟨⟨(R u14 Z679 14),Z3337,(R u14 Z679 14),(R u14 Z679 14)⟩,Z1426,Z2029,(R Z2705 u54 54)⟩⟩,⟨⟨⟨Z160,(R Z2891 u116 116),Z160,Z160⟩,⟨Z980,Z3611,Z980,Z980⟩,Z1588,Z2241⟩,⟨⟨Z286,Z3109,Z286,Z286⟩,⟨Z1162,Z3757,Z1162,Z1162⟩,Z1784,Z2369⟩,⟨⟨Z501,Z3272,Z501,Z501⟩,⟨(R u89 Z1317 89),Z3884,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R (R Z1945 u40 40) u54 54),(R u113 Z2511 113)⟩,⟨⟨Z765,Z3399,Z765,Z765⟩,Z1444,Z2075,(R u118 Z2773 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z2778 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z770,Z3428,Z770,Z770⟩,(R u25 Z1464 25),(R u41 Z2090 41)⟩,⟨⟨Z172,Z2960,Z172,Z172⟩,⟨(R Z988 u81 81),Z3617,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1596,Z2254⟩,⟨⟨(R Z297 u78 78),(R Z3130 u57 57),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1168,Z3762,Z1168,Z1168⟩,Z1796,(R Z2381 u78 78)⟩,⟨⟨(R Z533 u9 9),Z3277,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u89 Z1322 89),Z3898,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1951,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2802,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u16 (R u14 Z790 14) 16),Z3495,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,(R u14 Z1503 14),(R u105 Z2144 105)⟩,⟨⟨Z190,(R Z2996 u121 121),Z190,Z190⟩,⟨(R Z1037 u116 116),Z3656,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1641,Z2273⟩,⟨⟨Z322,(R Z3182 u54 54),Z322,Z322⟩,⟨Z1195,Z3801,Z1195,Z1195⟩,Z1833,Z2405⟩,⟨⟨(R u16 Z584 16),Z3301,(R u16 Z584 16),(R u16 Z584 16)⟩,(R u89 Z1378 89),Z1990,Z2600⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z907 u17 17),Z3527,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1537,(R u41 Z2182 41)⟩,⟨⟨(R u65 Z225 65),Z3034,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1071,Z3682,Z1071,Z1071⟩,Z1727,(R u105 Z2314 105)⟩,⟨⟨Z349,Z3224,Z349,Z349⟩,⟨Z1242,Z3852,Z1242,Z1242⟩,(R Z1870 u116 116),Z2427⟩,⟨⟨(R u14 Z621 14),Z3320,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1407,Z2018,Z2642⟩⟩,⟨⟨⟨Z148,(R (R Z2865 u24 24) u40 40),Z148,Z148⟩,⟨Z946,Z3561,Z946,Z946⟩,Z1572,Z2228⟩,⟨⟨(R u14 Z261 14),Z3091,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3729,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,(R Z1761 u97 97),(R u14 Z2344 14)⟩,⟨⟨(R Z400 u80 80),Z3260,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u25 Z1290 25),Z3871,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1900,Z2482⟩,⟨⟨(R u14 Z688 14),Z3351,(R u14 Z688 14),(R u14 Z688 14)⟩,Z1431,Z2063,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u118 Z2782 118),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z3446,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1474 89),(R u105 Z2106 105)⟩,⟨⟨Z176,(R Z2970 u57 57),Z176,Z176⟩,⟨Z1003,Z3635,Z1003,Z1003⟩,Z1601,Z2259⟩,⟨⟨Z303,Z3140,Z303,Z303⟩,⟨(R Z1172 u24 24),Z3767,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1801,Z2387⟩,⟨⟨Z545,Z3281,Z545,Z545⟩,⟨Z1341,Z3904,Z1341,Z1341⟩,Z1959,(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2807,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u16 Z794 16),Z3503,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1511,(R u105 Z2148 105)⟩,⟨⟨Z194,Z3005,Z194,Z194⟩,⟨(R Z1041 u116 116),Z3663,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1650,(R u41 Z2282 41)⟩,⟨⟨Z330,Z3190,Z330,Z330⟩,⟨Z1228,Z3827,Z1228,Z1228⟩,(R Z1843 u40 40),Z2412⟩,⟨⟨Z595,Z3305,Z595,Z595⟩,(R u89 Z1382 89),(R Z1999 u40 40),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z3533,Z922,Z922⟩,(R Z1551 u78 78),(R u105 Z2197 105)⟩,⟨⟨(R u65 Z232 65),(R Z3049 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1090 u81 81),Z3697,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1731,(R u105 Z2321 105)⟩,⟨⟨(R u16 Z358 16),Z3233,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1246,Z3857,Z1246,Z1246⟩,Z1875,Z2435⟩,⟨⟨Z658,Z3325,Z658,Z658⟩,Z1411,Z2022,Z2646⟩⟩,⟨⟨⟨Z153,(R u118 Z2870 118),Z153,Z153⟩,⟨Z956,Z3581,Z956,Z956⟩,Z1581,Z2233⟩,⟨⟨(R u14 Z265 14),Z3101,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u118 Z1136 118),Z3735,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1770,(R u14 Z2348 14)⟩,⟨⟨(R Z405 u80 80),Z3265,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u25 Z1295 25),Z3875,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1912,(R Z2486 u80 80)⟩,⟨⟨Z738,Z3361,Z738,Z738⟩,Z1435,Z2067,(R u118 Z2763 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u118 Z2786 118),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 (R u14 Z780 14) 16),Z3455,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,(R u89 Z1485 89),(R u41 Z2119 41)⟩,⟨⟨Z180,Z2985,Z180,Z180⟩,⟨(R Z1010 u24 24),Z3644,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u16 Z1609 16),Z2263⟩,⟨⟨Z310,(R Z3153 u121 121),Z310,Z310⟩,⟨Z1183,Z3774,Z1183,Z1183⟩,(R Z1813 u97 97),Z2396⟩,⟨⟨Z555,Z3293,Z555,Z555⟩,⟨(R u25 Z1352 25),Z3910,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R u118 Z1966 118),(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z87,Z2818,Z87,Z87⟩,⟨Z883,Z3509,Z883,Z883⟩,(R u14 Z1516 14),(R u105 Z2152 105)⟩,⟨⟨(R u1 Z205 1),Z3009,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1046,Z3670,Z1046,Z1046⟩,(R Z1656 u80 80),(R u41 Z2293 41)⟩,⟨⟨Z334,(R u118 Z3201 118),Z334,Z334⟩,⟨Z1233,Z3831,Z1233,Z1233⟩,Z1857,Z2416⟩,⟨⟨Z611,Z3309,Z611,Z611⟩,Z1399,Z2006,Z2634⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z932 u81 81),Z3539,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1558,(R u105 Z2207 105)⟩,⟨⟨Z244,Z3062,Z244,Z244⟩,⟨Z1100,Z3704,Z1100,Z1100⟩,Z1749,Z2332⟩,⟨⟨Z383,Z3237,Z383,Z383⟩,⟨(R u25 Z1256 25),Z3861,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1885,Z2464⟩,⟨⟨(R (R Z667 u73 73) u78 78),Z3331,(R (R Z667 u73 73) u78 78),(R (R Z667 u73 73) u78 78)⟩,Z1417,Z2026,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z157,(R u118 Z2880 118),Z157,Z157⟩,⟨Z968,Z3591,Z968,Z968⟩,Z1585,Z2238⟩,⟨⟨Z277,Z3105,Z277,Z277⟩,⟨Z1148,Z3753,Z1148,Z1148⟩,Z1774,Z2363⟩,⟨⟨(R Z483 u9 9),Z3269,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1314,Z3881,Z1314,Z1314⟩,Z1931,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z761,Z3393,Z761,Z761⟩,Z1439,Z2072,(R u118 Z2770 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 Z784 16),Z3488,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u89 Z1492 89),(R u41 Z2123 41)⟩,⟨⟨Z184,Z2989,Z184,Z184⟩,⟨(R Z1015 u24 24),Z3651,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1633,Z2267⟩,⟨⟨Z318,Z3164,Z318,Z318⟩,⟨Z1189,Z3783,Z1189,Z1189⟩,Z1818,Z2400⟩,⟨⟨(R Z564 u73 73),Z3297,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1368 89),Z3916,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u118 Z1970 118),(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2822,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z897,Z3521,Z897,Z897⟩,(R u14 Z1520 14),(R u41 Z2171 41)⟩,⟨⟨(R u1 Z212 1),Z3030,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1058,Z3675,Z1058,Z1058⟩,Z1723,(R u105 Z2307 105)⟩,⟨⟨Z341,Z3211,Z341,Z341⟩,⟨Z1238,Z3845,Z1238,Z1238⟩,Z1866,Z2423⟩,⟨⟨(R Z616 u80 80),Z3314,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1403,Z2014,Z2638⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2861 u40 40) u54 54),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,Z3555,Z941,Z941⟩,Z1563,(R u105 Z2211 105)⟩,⟨⟨(R u14 Z256 14),Z3074,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1117 u24 24) u54 54),Z3719,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1753,(R u14 Z2339 14)⟩,⟨⟨Z391,Z3256,Z391,Z391⟩,⟨(R u89 Z1277 89),Z3866,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1894 u33 33),Z2472⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3338,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,Z1427,Z2058,(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨⟨Z161,Z2946,Z161,Z161⟩,⟨Z981,Z3613,Z981,Z981⟩,Z1589,Z2242⟩,⟨⟨Z289,Z3113,Z289,Z289⟩,⟨Z1163,Z3758,Z1163,Z1163⟩,Z1785,Z2372⟩,⟨⟨(R (R Z507 u73 73) u78 78),Z3273,(R (R Z507 u73 73) u78 78),(R (R Z507 u73 73) u78 78)⟩,⟨(R u89 Z1318 89),Z3885,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1946 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z766,Z3412,Z766,Z766⟩,Z1447,Z2076,(R u118 Z2774 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u118 Z2779 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z771 u80 80),Z3439,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u25 Z1465 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z173,Z2961,Z173,Z173⟩,⟨Z989,Z3619,Z989,Z989⟩,Z1597,Z2255⟩,⟨⟨(R Z298 u78 78),(R Z3131 u57 57),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1169 u24 24),Z3763,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1797,Z2382⟩,⟨⟨(R Z536 u9 9),Z3278,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1323 89),Z3901,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1954,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2803,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z3496,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,(R u14 Z1508 14),(R u105 Z2145 105)⟩,⟨⟨Z191,(R Z2997 u121 121),Z191,Z191⟩,⟨(R Z1038 u116 116),Z3658,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1643,Z2276⟩,⟨⟨Z326,(R Z3183 u54 54),Z326,Z326⟩,⟨Z1196,Z3803,Z1196,Z1196⟩,(R Z1839 u40 40),Z2408⟩,⟨⟨Z589,Z3302,Z589,Z589⟩,(R u89 Z1379 89),Z1992,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z908 u17 17),Z3528,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1539,(R u41 Z2183 41)⟩,⟨⟨(R u65 Z226 65),Z3042,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1072,Z3684,Z1072,Z1072⟩,Z1728,(R u105 Z2315 105)⟩,⟨⟨Z352,Z3227,Z352,Z352⟩,⟨Z1243,Z3853,Z1243,Z1243⟩,Z1871,Z2428⟩,⟨⟨(R u14 Z622 14),Z3321,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1408,Z2019,Z2643⟩⟩,⟨⟨⟨Z149,(R (R (R Z2866 u24 24) u40 40) u54 54),Z149,Z149⟩,⟨Z953,Z3570,Z953,Z953⟩,Z1573,Z2229⟩,⟨⟨(R u14 Z262 14),Z3094,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u118 Z1125 118),Z3730,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1762 u97 97),(R u14 Z2345 14)⟩,⟨⟨(R Z401 u80 80),Z3261,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u25 Z1291 25),Z3872,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1901,(R Z2483 u80 80)⟩,⟨⟨(R u14 Z690 14),Z3352,(R u14 Z690 14),(R u14 Z690 14)⟩,Z1432,Z2064,(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u118 Z2783 118),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z775 u80 80),Z3447,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1478 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z177,(R Z2971 u57 57),Z177,Z177⟩,⟨Z1004,Z3637,Z1004,Z1004⟩,Z1605,Z2260⟩,⟨⟨Z304,Z3141,Z304,Z304⟩,⟨(R Z1173 u24 24),Z3769,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1808,Z2388⟩,⟨⟨Z546,Z3282,Z546,Z546⟩,⟨(R u25 Z1342 25),Z3907,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R u118 Z1960 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2815,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u16 Z795 16),Z3505,(R u16 Z795 16),(R u16 Z795 16)⟩,(R u14 Z1512 14),(R u105 Z2149 105)⟩,⟨⟨(R u1 Z195 1),Z3006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z3665,Z1042,Z1042⟩,(R Z1653 u80 80),(R u41 Z2283 41)⟩,⟨⟨Z331,Z3191,Z331,Z331⟩,⟨Z1229,Z3828,Z1229,Z1229⟩,(R Z1844 u40 40),Z2413⟩,⟨⟨Z599,Z3306,Z599,Z599⟩,(R u89 Z1383 89),(R Z2000 u40 40),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2834,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,Z3534,Z923,Z923⟩,Z1553,(R u105 Z2198 105)⟩,⟨⟨(R u65 Z233 65),(R Z3051 u121 121),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1093 u81 81),Z3699,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1732,Z2326⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3234,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1247,Z3858,Z1247,Z1247⟩,Z1879,(R u16 Z2442 16)⟩,⟨⟨Z659,Z3326,Z659,Z659⟩,Z1412,Z2023,Z2647⟩⟩,⟨⟨⟨Z154,Z2874,Z154,Z154⟩,⟨(R Z960 u17 17),Z3582,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1582,Z2234⟩,⟨⟨Z266,(R Z3102 u116 116),Z266,Z266⟩,⟨(R u118 Z1139 118),Z3738,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1771,(R u14 Z2349 14)⟩,⟨⟨Z459,Z3266,Z459,Z459⟩,⟨(R u25 Z1296 25),Z3877,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1922 u97 97),(R Z2487 u80 80)⟩,⟨⟨Z741,Z3384,Z741,Z741⟩,Z1436,Z2069,(R u118 Z2764 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u16 (R u14 Z781 14) 16),Z3456,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,(R u89 Z1486 89),(R u41 Z2120 41)⟩,⟨⟨Z181,Z2986,Z181,Z181⟩,⟨(R Z1011 u24 24),Z3645,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u16 Z1612 16),Z2264⟩,⟨⟨Z314,(R Z3156 u121 121),Z314,Z314⟩,⟨Z1184,Z3776,Z1184,Z1184⟩,(R Z1814 u97 97),Z2397⟩,⟨⟨Z556,Z3294,Z556,Z556⟩,⟨(R u25 Z1354 25),Z3911,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R u118 Z1967 118),(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z88,Z2819,Z88,Z88⟩,⟨Z894,Z3510,Z894,Z894⟩,(R u14 Z1517 14),(R u105 Z2153 105)⟩,⟨⟨(R u1 Z206 1),Z3016,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1050,Z3671,Z1050,Z1050⟩,(R Z1657 u80 80),(R u41 Z2295 41)⟩,⟨⟨Z335,(R u118 Z3202 118),Z335,Z335⟩,⟨Z1235,Z3832,Z1235,Z1235⟩,Z1859,Z2417⟩,⟨⟨(R Z612 u80 80),Z3310,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1400,Z2007,Z2635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2838,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z933 u81 81),Z3542,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1560,(R u105 Z2208 105)⟩,⟨⟨Z247,Z3064,Z247,Z247⟩,⟨Z1101,Z3706,Z1101,Z1101⟩,Z1750,(R u14 Z2333 14)⟩,⟨⟨Z385,Z3245,Z385,Z385⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3862,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1887,Z2466⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3333,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,Z1418,Z2027,(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z158,(R u118 Z2881 118),Z158,Z158⟩,⟨Z969,Z3608,Z969,Z969⟩,Z1586,Z2239⟩,⟨⟨Z283,Z3107,Z283,Z283⟩,⟨Z1159,Z3755,Z1159,Z1159⟩,Z1775,Z2366⟩,⟨⟨Z499,Z3270,Z499,Z499⟩,⟨(R u89 Z1315 89),Z3882,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1933,(R u113 Z2506 113)⟩,⟨⟨Z762,Z3394,Z762,Z762⟩,Z1440,Z2073,(R u118 Z2771 118)⟩⟩⟩,⟨⟨⟨⟨Z61,Z2795,Z61,Z61⟩,⟨(R u16 Z787 16),Z3489,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1497,(R u41 Z2125 41)⟩,⟨⟨Z185,Z2990,Z185,Z185⟩,⟨Z1023,Z3652,Z1023,Z1023⟩,Z1634,Z2268⟩,⟨⟨Z319,(R Z3179 u54 54),Z319,Z319⟩,⟨Z1191,Z3784,Z1191,Z1191⟩,Z1820,Z2401⟩,⟨⟨Z565,Z3298,Z565,Z565⟩,(R u89 Z1369 89),Z1972,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z899,Z3522,Z899,Z899⟩,Z1528,(R u41 Z2172 41)⟩,⟨⟨(R u1 Z213 1),Z3031,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1067 u17 17),Z3677,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1724,(R u105 Z2308 105)⟩,⟨⟨Z343,Z3214,Z343,Z343⟩,⟨Z1239,Z3847,Z1239,Z1239⟩,(R Z1867 u116 116),Z2424⟩,⟨⟨(R Z617 u80 80),Z3317,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1404,Z2015,Z2639⟩⟩,⟨⟨⟨Z139,(R (R Z2862 u24 24) u54 54),Z139,Z139⟩,⟨Z942,Z3557,Z942,Z942⟩,Z1568,(R u105 Z2212 105)⟩,⟨⟨Z257,Z3075,Z257,Z257⟩,⟨(R (R Z1118 u24 24) u54 54),Z3722,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1754,Z2341⟩,⟨⟨Z392,Z3257,Z392,Z392⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3868,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1896 u33 33),Z2473⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3339,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,Z1428,Z2060,(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨⟨Z162,Z2957,Z162,Z162⟩,⟨(R Z983 u81 81),Z3614,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1593,Z2243⟩,⟨⟨Z292,Z3114,Z292,Z292⟩,⟨Z1164,Z3759,Z1164,Z1164⟩,(R Z1787 u33 33),(R Z2377 u78 78)⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3274,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,⟨(R u89 Z1319 89),Z3886,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R (R Z1947 u40 40) u54 54),Z2522⟩,⟨⟨Z767,Z3417,Z767,Z767⟩,(R u25 Z1448 25),Z2077,(R u118 Z2775 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u118 Z2780 118),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z3441,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u25 Z1466 25),(R u105 Z2101 105)⟩,⟨⟨Z174,Z2963,Z174,Z174⟩,⟨Z992,Z3620,Z992,Z992⟩,Z1598,Z2256⟩,⟨⟨(R Z299 u78 78),Z3134,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1170 u24 24),Z3764,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1798,Z2384⟩,⟨⟨Z543,Z3279,Z543,Z543⟩,⟨(R u89 Z1324 89),Z3902,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R u118 Z1956 118),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2804,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u16 (R u14 Z792 14) 16),Z3500,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,Z1509,(R u105 Z2146 105)⟩,⟨⟨Z192,Z2999,Z192,Z192⟩,⟨(R Z1039 u116 116),Z3660,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1645,(R u41 Z2277 41)⟩,⟨⟨Z328,(R Z3184 u54 54),Z328,Z328⟩,⟨Z1198,Z3823,Z1198,Z1198⟩,(R Z1840 u40 40),Z2410⟩,⟨⟨Z593,Z3303,Z593,Z593⟩,(R u89 Z1380 89),Z1995,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z113,Z2831,Z113,Z113⟩,⟨Z920,Z3530,Z920,Z920⟩,Z1541,(R u41 Z2184 41)⟩,⟨⟨(R u65 Z227 65),Z3043,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,Z3686,Z1076,Z1076⟩,Z1729,(R u105 Z2319 105)⟩,⟨⟨Z353,Z3230,Z353,Z353⟩,⟨Z1244,Z3854,Z1244,Z1244⟩,Z1873,Z2429⟩,⟨⟨(R u14 Z626 14),Z3323,(R u14 Z626 14),(R u14 Z626 14)⟩,Z1409,Z2020,Z2644⟩⟩,⟨⟨⟨Z150,(R u118 Z2868 118),Z150,Z150⟩,⟨Z954,Z3575,Z954,Z954⟩,Z1574,Z2231⟩,⟨⟨Z263,(R Z3099 u116 116),Z263,Z263⟩,⟨Z1127,Z3732,Z1127,Z1127⟩,(R Z1763 u97 97),Z2346⟩,⟨⟨(R Z403 u80 80),Z3262,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u25 Z1292 25),Z3873,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1906,(R Z2484 u80 80)⟩,⟨⟨(R u14 Z696 14),Z3355,(R u14 Z696 14),(R u14 Z696 14)⟩,Z1433,Z2065,(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u118 Z2784 118),Z35,Z35⟩,⟨(R u16 (R u14 Z778 14) 16),Z3449,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,(R u89 Z1479 89),Z2117⟩,⟨⟨Z178,Z2983,Z178,Z178⟩,⟨Z1005,Z3639,Z1005,Z1005⟩,Z1606,Z2261⟩,⟨⟨Z306,Z3147,Z306,Z306⟩,⟨Z1174,Z3771,Z1174,Z1174⟩,Z1809,Z2390⟩,⟨⟨Z547,Z3284,Z547,Z547⟩,⟨(R u25 Z1343 25),Z3908,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R u118 Z1964 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u16 Z796 16),Z3506,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u14 Z1514 14),(R u105 Z2150 105)⟩,⟨⟨(R u1 Z200 1),Z3007,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1044,Z3666,Z1044,Z1044⟩,Z1654,(R u41 Z2287 41)⟩,⟨⟨Z332,(R u118 Z3192 118),Z332,Z332⟩,⟨Z1230,Z3829,Z1230,Z1230⟩,Z1848,Z2414⟩,⟨⟨Z600,Z3307,Z600,Z600⟩,Z1392,(R Z2001 u40 40),(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z925,Z3536,Z925,Z925⟩,Z1555,(R u105 Z2199 105)⟩,⟨⟨(R u65 Z237 65),Z3052,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1094 u81 81),Z3701,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1736 u33 33),Z2329⟩,⟨⟨Z380,Z3235,Z380,Z380⟩,⟨Z1249,Z3859,Z1249,Z1249⟩,Z1880,(R Z2456 u40 40)⟩,⟨⟨Z660,Z3327,Z660,Z660⟩,Z1413,Z2024,Z2648⟩⟩,⟨⟨⟨Z155,Z2875,Z155,Z155⟩,⟨(R Z962 u17 17),Z3586,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1583,Z2235⟩,⟨⟨(R u14 Z267 14),(R Z3103 u116 116),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u118 Z1141 118),Z3739,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z1772,Z2357⟩,⟨⟨(R u14 Z477 14),Z3267,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u25 Z1297 25),Z3879,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1924,(R u49 Z2490 49)⟩,⟨⟨Z743,Z3385,Z743,Z743⟩,Z1437,Z2070,(R u118 Z2768 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 Z782 16),Z3458,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u89 Z1490 89),(R u41 Z2121 41)⟩,⟨⟨Z182,Z2987,Z182,Z182⟩,⟨(R Z1012 u24 24),Z3647,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u16 Z1618 16),Z2265⟩,⟨⟨Z316,(R Z3157 u121 121),Z316,Z316⟩,⟨Z1186,Z3778,Z1186,Z1186⟩,(R Z1815 u97 97),Z2398⟩,⟨⟨(R Z559 u73 73),Z3295,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u25 Z1356 25),Z3914,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z1968,Z2575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2820,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z895,Z3512,Z895,Z895⟩,Z1518,Z2169⟩,⟨⟨(R u1 Z207 1),(R Z3023 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1052,Z3672,Z1052,Z1052⟩,(R Z1658 u80 80),Z2300⟩,⟨⟨Z336,(R u118 Z3204 118),Z336,Z336⟩,⟨Z1236,Z3842,Z1236,Z1236⟩,Z1862,Z2418⟩,⟨⟨(R Z613 u80 80),Z3311,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1401,Z2011,Z2636⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2839,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z934 u81 81),Z3543,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1561,(R u105 Z2209 105)⟩,⟨⟨(R u14 Z249 14),Z3068,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1112,Z3708,Z1112,Z1112⟩,Z1751,Z2337⟩,⟨⟨Z386,Z3246,Z386,Z386⟩,⟨(R u89 Z1272 89),Z3863,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1892 u33 33),Z2467⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z3335,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,Z1425,Z2028,(R u49 Z2700 49)⟩⟩,⟨⟨⟨Z159,(R u118 Z2882 118),Z159,Z159⟩,⟨Z971,Z3609,Z971,Z971⟩,Z1587,Z2240⟩,⟨⟨Z285,Z3108,Z285,Z285⟩,⟨Z1160,Z3756,Z1160,Z1160⟩,Z1782,Z2367⟩,⟨⟨Z500,Z3271,Z500,Z500⟩,⟨(R u89 Z1316 89),Z3883,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1942,(R u113 Z2507 113)⟩,⟨⟨Z763,Z3397,Z763,Z763⟩,Z1442,Z2074,(R u118 Z2772 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z2796,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z3491,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,Z1500,(R u41 Z2126 41)⟩,⟨⟨Z186,Z2991,Z186,Z186⟩,⟨Z1029,Z3653,Z1029,Z1029⟩,Z1636,Z2269⟩,⟨⟨Z320,(R Z3180 u54 54),Z320,Z320⟩,⟨Z1192,Z3787,Z1192,Z1192⟩,Z1822,Z2402⟩,⟨⟨Z573,Z3299,Z573,Z573⟩,(R u89 Z1370 89),Z1977,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z901,Z3524,Z901,Z901⟩,Z1530,(R u41 Z2173 41)⟩,⟨⟨Z218,Z3032,Z218,Z218⟩,⟨(R Z1068 u17 17),Z3679,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1725,(R u105 Z2309 105)⟩,⟨⟨Z344,Z3221,Z344,Z344⟩,⟨Z1240,Z3848,Z1240,Z1240⟩,(R Z1868 u116 116),Z2425⟩,⟨⟨Z618,Z3318,Z618,Z618⟩,Z1405,Z2016,Z2640⟩⟩,⟨⟨⟨Z141,(R (R (R Z2863 u24 24) u40 40) u54 54),Z141,Z141⟩,⟨Z943,Z3559,Z943,Z943⟩,Z1569,Z2221⟩,⟨⟨(R u14 Z258 14),Z3077,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1119 u24 24) u54 54),Z3725,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1756,(R u14 Z2342 14)⟩,⟨⟨Z395,Z3258,Z395,Z395⟩,⟨Z1288,Z3869,Z1288,Z1288⟩,(R Z1897 u33 33),Z2475⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z3340,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,Z1429,Z2061,(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨⟨Z163,Z2958,Z163,Z163⟩,⟨(R Z984 u81 81),Z3615,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1594,Z2245⟩,⟨⟨(R Z294 u78 78),Z3119,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1165,Z3760,Z1165,Z1165⟩,(R Z1789 u33 33),(R Z2379 u78 78)⟩,⟨⟨Z512,Z3275,Z512,Z512⟩,⟨(R u89 Z1320 89),Z3893,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R (R Z1948 u40 40) u54 54),(R u49 Z2524 49)⟩,⟨⟨Z768,Z3418,Z768,Z768⟩,(R u25 Z1458 25),Z2079,(R u118 Z2776 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688759 ok688759)
