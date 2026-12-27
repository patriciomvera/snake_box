import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s680450 : Store4 := (node (node (node (node (node (lf 141837671120900) (lf 62125695672361) (lf 14564384969) (lf 3260709)) (node (lf 10403045515) (lf 106115288703145) (lf 876645) (lf 3309923)) (node (lf 29139004497941) (lf 12027736550504854511622) (lf 140203907735759) (lf 29139004497941)) (node (lf 55528357404677) (lf 7583948873) (lf 16980541660) (lf 55528357404677))) (node (node (lf 13221666949) (lf 106114751766673) (lf 68725987057755) (lf 3162419)) (node (lf 42334217805837) (lf 68723570860061) (lf 7986815079) (lf 3252619)) (node (lf 5838675991) (lf 972888033719779464) (lf 2007157) (lf 5838675991)) (node (lf 57727112224777) (lf 185823505596500) (lf 70927023743041) (lf 57727112224777))) (node (node (lf 7305658333200028598407) (lf 3557072917) (lf 139103322218653) (lf 3506497)) (node (lf 7527046286980775231620) (lf 4228341807) (lf 7315742763) (lf 3383707)) (node (lf 972878684850667668) (lf 112713566560397) (lf 17114783959) (lf 972878684850667668)) (node (lf 1417261) (lf 16443416725) (lf 3424517) (lf 1417261))) (node (node (lf 84122371432581) (lf 16577405111) (lf 8523604055) (lf 3342675)) (node (lf 113811198713999) (lf 12953518256) (lf 69826572574827) (lf 1966192)) (node (lf 10478164998020038606860) (lf 122609439694991) (lf 69827243630683) (lf 10478164998020038606860)) (node (lf 91277957943850287122169894) (lf 16577650887) (lf 3424537) (lf 91277957943850287122169894)))) (node (node (node (lf 9262121092) (lf 62126769446929) (lf 15101272277) (lf 3457321)) (node (lf 7453250302387237781643) (lf 12953526441) (lf 15705358564) (lf 3391851)) (node (lf 29139004465157) (lf 118210990497927) (lf 131407411798191) (lf 29139004465157)) (node (lf 125905692565637) (lf 7583948817) (lf 69827243663455) (lf 125905692565637))) (node (node (lf 4764852231) (lf 132504104607913) (lf 53332555767885) (lf 3326259)) (node (lf 112710479093899) (lf 68723839311917) (lf 16040911047) (lf 3449251)) (node (lf 10256777044238889312262) (lf 12175328519691929477130) (lf 1675403389523623988) (lf 10256777044238889312262)) (node (lf 792726454291169416) (lf 7852466261) (lf 70926084087873) (lf 792726454291169416))) (node (node (lf 22541666164743) (lf 12416622757) (lf 1135030266232471756) (lf 3293511)) (node (lf 3154255887) (lf 8523341871) (lf 16040943787) (lf 3539327)) (node (lf 1269787) (lf 990904631520952460) (lf 16510779608) (lf 1269787)) (node (lf 90673421238059478307651596) (lf 6376054855) (lf 3358983) (lf 90673421238059478307651596))) (node (node (lf 110512261111941) (lf 16577388695) (lf 140202833862871) (lf 3318163)) (node (lf 1187857) (lf 11953940565910847266820) (lf 62129856700463) (lf 1187857)) (node (lf 120956816408716) (lf 131405532684431) (lf 140204713140459) (lf 120956816408716)) (node (lf 8781505959783715651726) (lf 1777753) (lf 3277083) (lf 8781505959783715651726)))) (node (node (node (lf 78582687194285503361908741) (lf 106114751783081) (lf 15101272265) (lf 3260715)) (node (lf 42334217674763) (lf 1531963) (lf 7852630117) (lf 3457393)) (node (lf 86321931657349) (lf 127007486173319) (lf 9372026984762366017710) (lf 86321931657349)) (node (lf 25841275035655) (lf 7584096333) (lf 115457138711701987074490430) (lf 25841275035655))) (node (node (lf 9597689991) (lf 8855301943827497320616) (lf 68725987057693) (lf 3424567)) (node (lf 112709673787525) (lf 68723570745373) (lf 1108016365720617126) (lf 3244411)) (node (lf 48929945346057) (lf 128656552321162) (lf 16443547861) (lf 48929945346057)) (node (lf 32438747504683) (lf 14832836821) (lf 3260675) (lf 32438747504683))) (node (node (lf 40134925950981) (lf 16443154581) (lf 69825498701915) (lf 3359055)) (node (lf 3154239495) (lf 1581121) (lf 62129722662957) (lf 1376296)) (node (lf 6107127819) (lf 1695823) (lf 16510550200) (lf 6107127819)) (node (lf 792728653582860428) (lf 7986667543) (lf 3408145) (lf 792728653582860428))) (node (node (lf 110512261243017) (lf 35737953542185) (lf 1843297) (lf 3473761)) (node (lf 97316510998665) (lf 125908377215173) (lf 61029808201775) (lf 97316510998665)) (node (lf 1288081174635429902) (lf 1071970524325265550) (lf 114852675792889672658419772) (lf 1288081174635429902)) (node (lf 26941189365777) (lf 53332287332425) (lf 3473693) (lf 26941189365777)))) (node (node (node (lf 13221568645) (lf 132504104607919) (lf 8255152219) (lf 3457325)) (node (lf 42334217707533) (lf 35738222026781) (lf 16443547845) (lf 3277173)) (node (lf 954862087519248516) (lf 119310502109321) (lf 111225898279995991999184944) (lf 954862087519248516)) (node (lf 1035927981128999046) (lf 6510157841) (lf 70927023841393) (lf 1035927981128999046))) (node (node (lf 10134610055) (lf 1532085) (lf 139103322218709) (lf 3375425)) (node (lf 112710479093893) (lf 4362592311) (lf 57731139051561) (lf 3416479)) (node (lf 10330573028832560988168) (lf 7315628109) (lf 69826975162423) (lf 10330573028832560988168)) (node (lf 10994736881380318601226) (lf 16443482325) (lf 3326211) (lf 10994736881380318601226))) (node (node (lf 92918464454791) (lf 7986405399) (lf 6510338127) (lf 3195219)) (node (lf 96216999387275) (lf 11806492703664705568816) (lf 68726792429613) (lf 1638472)) (node (lf 1286173) (lf 122609439695047) (lf 69827377979483) (lf 1286173)) (node (lf 1433647) (lf 14564384919) (lf 3293461) (lf 1433647))) (node (node (lf 2885804043) (lf 106115288719513) (lf 123709958095064) (lf 3162467)) (node (lf 96766755192968) (lf 125907840311429) (lf 132507192090799) (lf 96766755192968)) (node (lf 24741763391493) (lf 6510207053) (lf 114852675792886373586534460) (lf 24741763391493)) (node (lf 35737416622097) (lf 12691760790363645214744) (lf 3440927) (lf 35737416622097))))) (node (node (node (node (lf 1106053) (lf 62126769446957) (lf 119311441666201) (lf 3309861)) (node (lf 11476787339) (lf 106115288703129) (lf 194620672491620) (lf 3342691)) (node (lf 46731190542357) (lf 118211393167559) (lf 140203907735727) (lf 46731190542357)) (node (lf 10773348927599102173188) (lf 5302198289) (lf 2089087) (lf 10773348927599102173188))) (node (node (lf 1105927) (lf 132504104607917) (lf 53332555816989) (lf 3195187)) (node (lf 86321394720907) (lf 35738221977645) (lf 7986864231) (lf 3277175)) (node (lf 30238247673863) (lf 118760746303624) (lf 68727329300565) (lf 30238247673863)) (node (lf 89462576903014139050622984) (lf 1761493) (lf 70927023611969) (lf 89462576903014139050622984))) (node (node (lf 1122313) (lf 7852171301) (lf 139103053717709) (lf 3522881)) (node (lf 1171471) (lf 69823216705583) (lf 8255266859) (lf 3408255)) (node (lf 7969822186296669536392) (lf 121509793849485) (lf 17114783927) (lf 7969822186296669536392)) (node (lf 24741897609229) (lf 9003002018649834291348) (lf 3514795) (lf 24741897609229))) (node (node (lf 92918464454789) (lf 12819292327) (lf 8523604047) (lf 3424597)) (node (lf 113811198697611) (lf 1613893) (lf 69826572574823) (lf 2064508)) (node (lf 10478164998020038557708) (lf 131405532717199) (lf 69827243499579) (lf 10478164998020038557708)) (node (lf 91277957943850287122169870) (lf 14430036119) (lf 3473689) (lf 91277957943850287122169870)))) (node (node (node (lf 1089541) (lf 106114751783085) (lf 14564368585) (lf 3522857)) (node (lf 1155085) (lf 12953526425) (lf 1876069) (lf 3285391)) (node (lf 46731190509573) (lf 127007083520135) (lf 140203773452495) (lf 46731190509573)) (node (lf 1026919682362613892) (lf 6510190665) (lf 115457138711704186634747966) (lf 1026919682362613892))) (node (node (lf 2617434119) (lf 132503030800529) (lf 68725987057749) (lf 3391797)) (node (lf 112711552835723) (lf 68723839311901) (lf 16577781959) (lf 3187075)) (node (lf 117659959222406) (lf 12175328519692063694858) (lf 16980549861) (lf 117659959222406)) (node (lf 828759099802173576) (lf 5973385237) (lf 3187075) (lf 828759099802173576))) (node (node (lf 40134925950983) (lf 12416622741) (lf 1135030266232471708) (lf 3162443)) (node (lf 5301739535) (lf 106115691405487) (lf 68727060930667) (lf 1179664)) (node (lf 1946378251) (lf 112713499443340) (lf 16510779576) (lf 1946378251)) (node (lf 90673421238059478307602444) (lf 7986733143) (lf 3457287) (lf 90673421238059478307602444))) (node (node (lf 92919001391241) (lf 1515577) (lf 140202833862863) (lf 3375457)) (node (lf 10035244958226898321416) (lf 117111747322053) (lf 69826438324271) (lf 10035244958226898321416)) (node (lf 120956816359564) (lf 131406606491791) (lf 139654822969530) (lf 120956816359564)) (node (lf 1450033) (lf 53332287348809) (lf 3293467) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 97318524493969) (lf 123709622395033) (lf 3309867)) (node (lf 42332338626565) (lf 4094124059) (lf 7315693605) (lf 3482023)) (node (lf 117108525703317) (lf 1035945575865442438) (lf 9372022478413690945710) (lf 117108525703317)) (node (lf 56628003282983) (lf 6510190609) (lf 140204578889967) (lf 56628003282983))) (node (node (lf 10134560903) (lf 483381) (lf 68725718556701) (lf 3473719)) (node (lf 95118293082253) (lf 1564735) (lf 62129454243881) (lf 3277179)) (node (lf 48932092846103) (lf 128656686538890) (lf 1135041811574325428) (lf 48932092846103)) (node (lf 25841543503883) (lf 14564368581) (lf 3285391) (lf 25841543503883))) (node (node (lf 22541666230281) (lf 1499191) (lf 69825498701911) (lf 3178833)) (node (lf 5301723143) (lf 11806208975238779568176) (lf 68727060930637) (lf 1409068)) (node (lf 10404369013426366930954) (lf 5302181903) (lf 16376332472) (lf 10404369013426366930954)) (node (lf 792728653582860428) (lf 14967054551) (lf 3457297) (lf 792728653582860428))) (node (node (lf 6198790635083801870468) (lf 31339638497305) (lf 6510338137) (lf 3490145)) (node (lf 79724123619464) (lf 125907571875973) (lf 69826438094895) (lf 79724123619464)) (node (lf 1288081174635397134) (lf 1071978770998050958) (lf 114852675792889672658288700) (lf 1288081174635397134)) (node (lf 35737416622121) (lf 53332287332377) (lf 3490077) (lf 35737416622121)))) (node (node (node (lf 10000375941) (lf 132503030849681) (lf 8255135771) (lf 3359023)) (node (lf 24740957888517) (lf 68723839311931) (lf 16443547813) (lf 3309941)) (node (lf 1237015) (lf 118760746303684) (lf 1974510) (lf 1237015)) (node (lf 1035927981531652230) (lf 7583899665) (lf 70927023841377) (lf 1035927981531652230))) (node (node (lf 13355835527) (lf 1532087) (lf 123709890928797) (lf 3408193)) (node (lf 112711552835717) (lf 4362592303) (lf 62129453998121) (lf 3506557)) (node (lf 10330573028832560971784) (lf 6241755149) (lf 65427854778423) (lf 10330573028832560971784)) (node (lf 96218878664843) (lf 14832803989) (lf 3350935) (lf 96218878664843))) (node (node (lf 110510650499207) (lf 93696104730989123407757334) (lf 8523620447) (lf 3227987)) (node (lf 113809185431691) (lf 11806492703664571351088) (lf 59930162339885) (lf 1671244)) (node (lf 10478020865789331144716) (lf 131405532717255) (lf 69827377979451) (lf 10478020865789331144716)) (node (lf 61026049810471) (lf 14967038151) (lf 3293463) (lf 61026049810471))) (node (node (lf 2885902347) (lf 12953526455) (lf 15101313244) (lf 3195235)) (node (lf 96766755176584) (lf 1026937276964839556) (lf 140203907735783) (lf 96766755176584)) (node (lf 55528357437477) (lf 7583948877) (lf 16980590836) (lf 55528357437477)) (node (lf 62126769446959) (lf 123709622509769) (lf 3473695) (lf 62126769446959))))) (node (node (node (node (lf 1138821) (lf 62125695672337) (lf 14564384921) (lf 3408169)) (node (lf 13624270987) (lf 12953526453) (lf 1892581) (lf 3391845)) (node (lf 29138736029701) (lf 127007486189767) (lf 132507191861423) (lf 29138736029701)) (node (lf 95119098552453) (lf 7584096335) (lf 70927023726687) (lf 95119098552453))) (node (node (lf 2617319431) (lf 132503030833297) (lf 51133398229021) (lf 3277107)) (node (lf 95117487743115) (lf 68723839311925) (lf 7986798631) (lf 3309943)) (node (lf 3691175943) (lf 118760746287240) (lf 68727329300533) (lf 3691175943)) (node (lf 89464347826477860678582280) (lf 1753300) (lf 70926889525313) (lf 89464347826477860678582280))) (node (node (lf 13745036271623) (lf 7852171285) (lf 121510330736797) (lf 3547567)) (node (lf 1140973579) (lf 4228309039) (lf 109412288176133265261412394) (lf 3473791)) (node (lf 972878684850667656) (lf 121509793800333) (lf 16577781975) (lf 972878684850667656)) (node (lf 59927477723149) (lf 1761367) (lf 3522821) (lf 59927477723149))) (node (node (lf 110510650499205) (lf 12282290327) (lf 105785658228184424664186958) (lf 3211609)) (node (lf 113811198697607) (lf 42336097181701) (lf 69826572574799) (lf 2080894)) (node (lf 86321998758028) (lf 131406606491847) (lf 13946297033705294348346) (lf 86321998758028)) (node (lf 91277957943850287122137102) (lf 16577650839) (lf 3522841) (lf 91277957943850287122137102)))) (node (node (node (lf 2483134469) (lf 97318524526737) (lf 119311307448473) (lf 3195179)) (node (lf 42332338626571) (lf 12416524441) (lf 7852597349) (lf 3408241)) (node (lf 10182981059645284720644) (lf 127008023109831) (lf 131407143362735) (lf 10182981059645284720644)) (node (lf 1026919682631049348) (lf 7583932489) (lf 115457138711704186634616894) (lf 1026919682631049348))) (node (node (lf 4765048839) (lf 132504104607889) (lf 68725987057741) (lf 3424565)) (node (lf 86321394720901) (lf 33538661785629) (lf 16577781927) (lf 3195259)) (node (lf 1253401) (lf 129206509478091) (lf 16980549845) (lf 1253401)) (node (lf 828759099802157192) (lf 7852433429) (lf 3195139) (lf 828759099802157192))) (node (node (lf 22541129293829) (lf 16443187381) (lf 1135028616360984732) (lf 3293515)) (node (lf 3154239499) (lf 140200686117051) (lf 68726792478765) (lf 1245208)) (node (lf 3959660571) (lf 120960038027404) (lf 135256306548920) (lf 3959660571)) (node (lf 97318390292645) (lf 6376054807) (lf 3490055) (lf 97318390292645))) (node (node (lf 110511187435657) (lf 35737953558569) (lf 140202699579599) (lf 3408225)) (node (lf 97316511015053) (lf 125907840344261) (lf 61030076637231) (lf 97316511015053)) (node (lf 1288063580033433614) (lf 1071978770998051014) (lf 2072701) (lf 1288063580033433614)) (node (lf 26941189365801) (lf 53332287348761) (lf 3375389) (lf 26941189365801)))) (node (node (node (lf 10000343173) (lf 132503030849705) (lf 15101272217) (lf 3326251)) (node (lf 24740957921293) (lf 3959775259) (lf 7852564517) (lf 3178869)) (node (lf 117108257235077) (lf 7047159881) (lf 1974385) (lf 117108257235077)) (node (lf 96218610196615) (lf 7583932433) (lf 140204578889951) (lf 96218610196615))) (node (node (lf 11208302727) (lf 168229171806260) (lf 68725718491165) (lf 3506487)) (node (lf 112710479126669) (lf 4362592315) (lf 57731273269289) (lf 3342715)) (node (lf 10330428896601853558792) (lf 1679437) (lf 2023543) (lf 10330428896601853558792)) (node (lf 58827026571307) (lf 14564368533) (lf 3293443) (lf 58827026571307))) (node (node (lf 40134926082057) (lf 7986421815) (lf 6510338135) (lf 3244369)) (node (lf 43433863536647) (lf 96718788228421268288241712) (lf 68727060930605) (lf 1425454)) (node (lf 12483526811) (lf 6375989263) (lf 2056315) (lf 12483526811)) (node (lf 96768634470540) (lf 14564384967) (lf 3178773) (lf 96768634470540))) (node (node (lf 1138699) (lf 35737953443865) (lf 6510321753) (lf 3514795)) (node (lf 792713258540826760) (lf 125908377247941) (lf 140203907735787) (lf 792713258540826760)) (node (lf 1351717) (lf 1071978770998018190) (lf 114852675792889672121417788) (lf 1351717)) (node (lf 26941189333009) (lf 48933972287513) (lf 3359007) (lf 26941189333009)))) (node (node (node (lf 11074117765) (lf 97318390276241) (lf 1810525) (lf 3457327)) (node (lf 42333143932933) (lf 33539064438813) (lf 134155788124324) (lf 3342709)) (node (lf 1677910023) (lf 972888033719779464) (lf 16175186096) (lf 1677910023)) (node (lf 1384489) (lf 7584096273) (lf 70927023841345) (lf 1384489))) (node (node (lf 11208417415) (lf 12483739828) (lf 139103322218701) (lf 3440961)) (node (lf 112711552966797) (lf 69823350956079) (lf 13282128667113555558440) (lf 3539325)) (node (lf 828746454143238280) (lf 100344827939107644646129676) (lf 1684411688424226870) (lf 828746454143238280)) (node (lf 129204361732267) (lf 16443416773) (lf 3391749) (lf 129204361732267))) (node (node (lf 110511187370119) (lf 12416639143) (lf 69825364451407) (lf 3277139)) (node (lf 96216999387271) (lf 12953567416) (lf 68726792233005) (lf 1687630)) (node (lf 10478164980977407000588) (lf 113813078204559) (lf 68727732002875) (lf 10478164980977407000588)) (node (lf 61026049810447) (lf 16577716439) (lf 3326231) (lf 61026049810447))) (node (node (lf 9597722763) (lf 12416639145) (lf 15101313240) (lf 3228003)) (node (lf 1220629) (lf 1630279) (lf 132507192058063) (lf 1220629)) (node (lf 55528894308389) (lf 5302231057) (lf 139105000128732) (lf 55528894308389)) (node (lf 35737416605737) (lf 15101272279) (lf 3490079) (lf 35737416605737))))) (node (node (node (node (lf 1138823) (lf 62126769446953) (lf 123709622493385) (lf 3424553)) (node (lf 13624369291) (lf 12416622745) (lf 1925349) (lf 3211625)) (node (lf 46732801155093) (lf 113812943986823) (lf 140203773485263) (lf 46732801155093)) (node (lf 125905692598437) (lf 6510206993) (lf 70927023726655) (lf 125905692598437))) (node (node (lf 1543626759) (lf 106114751733905) (lf 68725718605853) (lf 3309875)) (node (lf 112709673787531) (lf 35738221912093) (lf 16577847527) (lf 3342711)) (node (lf 5838659591) (lf 1663051) (lf 68727329169461) (lf 5838659591)) (node (lf 89464347826477860678565896) (lf 1744981) (lf 70926889394241) (lf 89464347826477860678565896))) (node (node (lf 22541129293831) (lf 93091568025198314593222676) (lf 139103053652125) (lf 3227973)) (node (lf 1140973575) (lf 69823216672815) (lf 16040943819) (lf 3506559)) (node (lf 972878684850651272) (lf 120960038027460) (lf 1144050110474928310) (lf 972878684850651272)) (node (lf 90673421238059478307651620) (lf 7986683991) (lf 3547567) (lf 90673421238059478307651620))) (node (node (lf 110511187370117) (lf 16577388711) (lf 123710025162959) (lf 3244383)) (node (lf 927837190347636870) (lf 55530236715013) (lf 69826572574767) (lf 927837190347636870)) (node (lf 990878240020267148) (lf 122609439662223) (lf 13946306040904549089338) (lf 990878240020267148)) (node (lf 8781442908838841073806) (lf 9076798002144061472918) (lf 3244315) (lf 8781442908838841073806)))) (node (node (node (lf 2483200005) (lf 132503030849709) (lf 14564368537) (lf 3244331)) (node (lf 24740957888523) (lf 7084382990303170461848) (lf 7047258149) (lf 3441009)) (node (lf 10182981059645553156100) (lf 118211393151111) (lf 140203773255855) (lf 10182981059645553156100)) (node (lf 30239724216359) (lf 5167980561) (lf 115457138711704186097745982) (lf 30239724216359))) (node (node (lf 79187223900077411688054791) (lf 7084346957107568115856) (lf 53332555702301) (lf 3359031)) (node (lf 95117487743109) (lf 68723570810925) (lf 15503777959) (lf 3219847)) (node (lf 48929945346069) (lf 113813212455051) (lf 16980549813) (lf 48929945346069)) (node (lf 1400875) (lf 102762974726248130400518164) (lf 3227907) (lf 1400875))) (node (node (lf 40133852209157) (lf 16443154597) (lf 1826911) (lf 3391821)) (node (lf 5301723147) (lf 1144019321196298414) (lf 59930564993069) (lf 1277980)) (node (lf 6107144219) (lf 120960037978252) (lf 135256306548920) (lf 6107144219)) (node (lf 97318390243469) (lf 7986667591) (lf 3375377) (lf 97318390243469))) (node (node (lf 110512261177481) (lf 31339772715033) (lf 139652943757518) (lf 3440993)) (node (lf 97316511015049) (lf 112713432342661) (lf 69826438291503) (lf 97316511015049)) (node (lf 1288081174635429910) (lf 999912930287337614) (lf 114852675792889672658419804) (lf 1288081174635429910)) (node (lf 35737416622125) (lf 48934106505241) (lf 3391773) (lf 35737416622125)))) (node (node (node (lf 11074084997) (lf 106114751783057) (lf 14564270233) (lf 3391789)) (node (lf 42333143965709) (lf 8254873627) (lf 107598678076773038304034852) (lf 3228021)) (node (lf 954862087250813060) (lf 5973286921) (lf 7584194665) (lf 954862087250813060)) (node (lf 1035927981531660455) (lf 7584096329) (lf 1148555360443678942) (lf 1035927981531660455))) (node (node (lf 13355786375) (lf 1499317) (lf 123709890928845) (lf 3350935)) (node (lf 112711552868493) (lf 35738356211759) (lf 62129454227497) (lf 3391869)) (node (lf 10330573028832560988180) (lf 7315497029) (lf 69826975162455) (lf 10330573028832560988180)) (node (lf 10994736881380184383498) (lf 14832804037) (lf 3318163) (lf 10994736881380184383498))) (node (node (lf 84122371432583) (lf 3691307031) (lf 69825498701903) (lf 3162451)) (node (lf 5301985295) (lf 11806492703664705601584) (lf 62129722466349) (lf 1572928)) (node (lf 12483518602) (lf 100949364644899552838074382) (lf 69827377979499) (lf 12483518602)) (node (lf 96768634421388) (lf 16577667287) (lf 3277077) (lf 96768634421388))) (node (node (lf 1812045835) (lf 106115288719529) (lf 12987084341976450695256) (lf 3539297)) (node (lf 96766755192972) (lf 117111747289221) (lf 132507192090831) (lf 96766755192972)) (node (lf 29140078370853) (lf 5302231113) (lf 114852565098911132447113276) (lf 29140078370853)) (node (lf 62125695688745) (lf 53332287234073) (lf 3408159) (lf 62125695688745)))) (node (node (node (lf 13221601413) (lf 132503030833321) (lf 53332555817037) (lf 3522863)) (node (lf 42334217674757) (lf 68723570860077) (lf 1892455) (lf 3211639)) (node (lf 3691192343) (lf 110514207752328) (lf 1974448) (lf 3691192343)) (node (lf 57727112241189) (lf 12396716473472877395984) (lf 70927023743073) (lf 57727112241189))) (node (node (lf 13355901063) (lf 1482805) (lf 123709890863261) (lf 3473729)) (node (lf 6346382602072256233604) (lf 8523358271) (lf 8255283307) (lf 3359103)) (node (lf 972861642219094152) (lf 121509793849541) (lf 17114783975) (lf 972861642219094152)) (node (lf 102815948431499) (lf 14295802005) (lf 3416479) (lf 102815948431499))) (node (node (lf 110512261111943) (lf 12416639127) (lf 8523604059) (lf 3293523)) (node (lf 113809185431687) (lf 12953567408) (lf 1957999) (lf 1835104)) (node (lf 10478164998020038606868) (lf 131406606491851) (lf 68727731871803) (lf 10478164998020038606868)) (node (lf 91276186993368266130636814) (lf 14967038103) (lf 3375385) (lf 91276186993368266130636814))) (node (node (lf 13624254603) (lf 12416639129) (lf 15101296856) (lf 3260771)) (node (lf 15944596496389) (lf 47833655336967) (lf 132507192058031) (lf 15944596496389)) (node (lf 55528088969221) (lf 6510207049) (lf 16980590812) (lf 55528088969221)) (node (lf 26941055115281) (lf 123709622509721) (lf 3522847) (lf 26941055115281))))))
set_option maxRecDepth 524288 in
private def p680450 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b2a1b9c3730db90bee19a82fa8233056408c4117825a045a200c4010db10ff61fe86de816702cc36740b78db61b2c05b86d2843b1b4c368821d0d95088e36986d704461b82110c6d70d960884369420b8da61b5c10586d481771b4c05d86da815f1b2c05786d2841b1b4c365820d0da911be1a8858308dd039e0ec835101cd08be0ec82d1033a03a40e0822e81ef03dc36540f581ea1b2a07dc0fb0d9502e636d80b90d9d02ae36d80ab0da5029e36d80a70d9502c636d80b10d95102620486de888f111c367434386861b6a1a2c3450db510e636f84390dc5110636786e308821b7a28dc6e30e261b7a222c6db088a1b3a21bc6db086e1b7a21ec6db0dbe10f4371444b88e215b4225443f8db61b3c21f86de88db1b9423686dc88cf1b7423386de88d31b9423486de88ff11fc36f447988f21b7a23ec47d0dbd074e36a86cb03a61b4a286c51b0dc111362b68159066a113210cc6d50dae0864370421184221b5a10bc6d70d96085c36a42298dae1b8411486d0845b1b84365822d0dad1426284850d091102ce36580b30da51dbe29785528edb156c11a44478dc6111c36d42118da2084436a441388261b323b2c47d08fe119c38942418482043213dc28504f608f23b0c2b103ad187e0c981910b690dbe197836e8b8f171c30f431d868a02c4053800900b60c2418e475d86060dba38fc0eb02c6014c07e813f827e1b3232ec07d0eb9179621b83a487f70fec23e45bb8b7608d22ecc08300110a0e0e481cb036206d40bb817b0ea909e613c82828b7f0e4c1c5871f0d950a2e14586d68a3f171c2f24501829a052c2cb449d82421d92107c65d0741019628f80650db21c2421b86db044a0e3c36541cf857e1d8a032c709076e0ec43b08064839b05d40d340658e1210dc36d843b0d9e0194365809707461c4c37183b707620ee420e85d90dba147c28d82230dae0aac10786d503d6140439d86e50636127415e836906b607340e780170ec6002431d80890b7e05242f781608bb31c241d183b707620ee41a885d880e301c436640658e12016c03280090eda0e8c1d883b7077217623b6c0a5044a036c07b476b884e053c0b047698aae15643a74767857a163a3b2c3a10cba1a2c08e85b1000115f62be86e2869f0d3c36d461b8c36078a3b1c2ab0b3a0b5a16fc2df0dad01a6034805f0011079e0f386d48ec300dc18d467d823e04742cb45b38b6619f22dac4830b6a00023afc20f0dc11d7600980088e9f0e84241874f0cb9075e0eb86d2855f137415781ca858f063c16381e48cff06c416181e28cfb19fc24146298cfa120a2ecc3250636152401b84ab06250a0e141823c8887110c1d245b788b60afc0b8406780ba019c004451d8b6e1762065c0c901961b7436a8505041e14722ddc629074216ec330475b8a0a14723acc62504691ba61a7834d00321ba22cbc59704691d5e1a686818d020cbc1968401061517fe2e385fe8b7300042dd85b88a17142c3724755846a120c312874f8d1619fa340c32f065a0c2c20583a48c371d3c30d45978002165c31241e983d21b522dac5b50cd21a02376c6ed0db5050e20b85510646050c13483e5060e04aa0b5c16b0d9d112e0ac844a8a83150437246578cae04323a9c2350b7618a227fc4ff0219194636086508ea31b942a085508e9f1b0431c41bd837a1b523a6c36f0db91d2e135855080c30ec41dc855280af015c03047478e8e0502031c05900c51d260d780888e8f0ec41d246ed8dda1b723a2c7330b9d1d0e28f86e08bd719a42f547418c7217d636085f48e7f1a7c29e45e782a6179c1d0473d8322077a2d7c5af00011cee27b84fd0911043e0a98233021d1cd627d873487db0fb40a985e78cb61a842f3473984ea1c0e38186d08c43188411a46578bae17f62cb80008b87100418d42b98b8617f2092c2b9024a05ca27fc3a10baa1aac32b425f827e097c0a344f989fe13e4244407180e21b421f6c3ed07e60e82394c72905ad152e2a583d70aa51cde34985d28e531ca42e946438b8e190a304c6930c1116ae2d5865707411cd627a84888e671b0430d406380c60022224c3a308911a4634986908e631b7428086e0848b09142bc41418282051c019812a8e5f11dc32086738cea19ca396c2d70e571a44394c6930c7d1c9e09c87258c7a178635485e08c17171c30547238d821afa390c4090aa11c7e03686d88d6f1ae435b471d80ca1b62030c06100111c6e2c6858f094614f22b9c6b70d7218ea035c06b0da112462b98575092214a238cc2ef06491c5e2d282ab05ad1c5611c823b051d07460e886d28e2710e41d2471188821bba387c41106451c362358478827b04f436646f181fe040c00086f1074110261fe84088e170e541bd86cb01c21b72384c47b08fe0f4c204c40907491bf61c6837b0db21b74235850f0df91c1e06e80d900111c1610f851e8e0708ac28f47018be21866349861886170c9419182ed05de122418580088dff0f6c1d2464f8d72193a37ec30706e91aee2f986750d751bee28e86e08df31a0424146f78362078a37ac491092a072a379c0010b6e16d2378c65d0b2f1a2c2d842818b2e1b9213bc277050208f2203c6b90bdd0fee1fd840707491bbe208847e83a702940dd81d28ddb0cb41a646eb85de0db4374c32f00111b9e18182f107490cc6176834e810b0db41ba80850661) (q (ReplayFast.packedGroup 6 0x14c075477d82f612e430b477b8326069230bc61703951c7638e81e28ef310243bbc47f08fa10ec3bac4670749189e0e08324853f0a7c0d8c1b103910abe0bb82ae846b189c11a477386360c9401b8312850b0a1429947718202040c2944617834e185c35c86048edf09bc0d246218d56188229fc53f0a911d9e175831a8e3b07940da871c8957105c3af84ab0aa11d96208847e8ebf0c6c191801905f5181e35486068c3b1a4c30e475d81d6010c1cc83248eb710b421880bc8cfb02f40ea4289851206b232ec0310cb917be14482e08ba703ac2e885d30d721a4c2f785fb02c605840b9810101fe052c33e4757882e0c8a368c2850da1114622884768e8f0c1c1b8473b863e0c8c1d982fa8e731bbc1ba47358ab215d2398c1ef057a0b5a188c31109111c8635c86168e3b06cc30f471987be146a38ac4110aa51c4e0a48170817302e400447118b8e1b222c9c5930af51c3615382da8e170f4c04246e3814602b400446e189e61d9a36fc2bb05ad1b760d4824903551b6e057851489f313e437d46d983d61d0a36bc5030df505660ac857a8c471abc31182348dab100420583a48da70e441bc82cb8e0a143208bc2510782045a13bc2df05c20b2c13b45098dba142436a46d18ede1b8a365c6dd0dc61d9436f427b84f61b5a1b7c6db06de1b7218ec6cb0db60c7436c40658dc21b4c03286de89f31b8427c86d480d31b6403486d08e131b743ae86d88e0b1b7439d86e08dcb1b9439a86e08d9b1b8436987050da1019e36c80670d9909e636682790dad16fe2df86cc8bcb1b6c2f286de87f71b7c1fd86d88dd31d1c36640cb8da6032c37046cf8dba1ba436d40638d96018c36840578d96015c36646818db61b643ab86dc8b871b8436a875b0db915b636d86d90d021b72221c6db08861b8a0a1c6dd0db2050c366414182821b32238c5c30db1112637087390d950b4636d87190db1097e12f86cc833b1c8436f412d833a04b41688714866b11c419a856d0891142e28586dc89f71b8427d86e48a0f1b7428386e489ef1b7427b86e089eb1b9427a86e08ad31b8c2b486e48b27164c37245958b2a1b9229fc53f0dc914ae29586e28a87150c372452f8a5e1b8a08ac1150d99044636681110d9d044e36681130d9d0da61b486dc86cb0d9436e43058db20c1436e430d861a1b72287c6dd0daa143c372427d84fa1b4213fc27f0d990a1e14386cc851b1b4414686cc850b0a1436b428b85161b32383c6d90dc61b3c38886de882f1b6420b86cc8313062436941878da6061c36841a983521b420c2c6d3030a1b420d5c1ab0da109de36882770dad01ae366806b0d950a2636882890dad1c0e37087030d950d2e1a586da86130c2436c431186221b7237ec6df0dca1bf436a405b8db2016c365405d8db20174366435d86ba1b721b3c3670db90dae1b586dc81b31b5406c86ca81bb1b5406e86ca81bf1b7406f86ca81b71b7406d86ca81cb1b7407286d481c71b5407186dc88771b7c21d86ce8a5b14b4371440d8db21034366440f881e1b32235c6df0dca11ac36e43038dba0c0c36c432d8dba0cb436d435b86b61b721acc3590db90d7e1af86dc86c30d8436e436386c61b72373c6dd0dce1b62183c6d9060e1b72187c30f0db9038636e86d501c21b2a27ec6dd09fa1b82377c7310dc9141636e86e10a0a1b52281c6e50daa140c37040ef81de1b2a109c6d50da2084c36542258da61b2c11286e08b071b4c3af86d4842b1b5437082150da108ae37086d104561b2a10dc6d50dc2086c36542278dae1b2c11386d0843f1b4c370821f0da10d361a686da868f0d1c36d434986921b6a198c6d906621b6a2b5c6df0dca1c3436e45478dbe1bbc36c447b8e121b7a20ac47b0dbd104e36c84130dbd100e36684030db1101620286cc87ff1b7c1ff86cc86330c6436c44118dbe1054366440b88161b620e0c6d908221b7a05ec6cf0db602f436940b58d9e1b6c05a86ca814b1b4c05286ca815b1b3c05686ca81db03b436540a38d9e028c36540a98db602a4367418d8382063228ac6d50e0e1b2a288c70b0da90d462c1854686270d4418941d983b214542c185108a6715b4299437186e21b72185c6d906161b6a042c335010a1b72289c1d906a2160c28941598b0615aa0aac15902a905960b286ce82cf059c367416982d21b3a0dec1bd0da506ee36981bb0da906fe0df86d28af715ec37141958daa06543684199833a06620cdc1d903350b3e0ec8583059d065e0ce81d9032d0a3e09682d1033a0a3a166c6d7059a1b92165c6d505961b5a1b6c36d0db90dd61ba86dc85f30be436d42ed8db60bb436c46eb8db61b7437586d885eb0bd436d42eb8db60bac36c42f785ee1b6a177c6db05de1b62178c2f10db10bce17986d8835b06b43684147828e1b320a2c1450d990c8619086d8863f0c7c36c4325864a1b62191c3230db11c3e36c870f0dbd0c6e18d86d88b031604371457f8afe1b8a0eac1d50da50b8617086d685bb0b7436b405f8db2017c368406f8db21b2c03786d080db1b64365806d0d9903c638e86ca81d303c4365407180e21b6202cc6cb00b21b42039c19d025a03a40394231833a0b440ec81c10a2a08c20c5c19d03150cfe19f86da86830d0436d433386a20cca197c6db065e1b72060c1c102b20cd406040bf82b2070407480be81e703cc36540f981f2) (ReplayFast.packedGroup 6 0x174e17683188b9f032428684df0e8608a4111808b03d61bbc382859b08b60b2417685cf00a6174c05483070631174e15884310bda05342e945cf8516105c2a8875d0a6a1afc2e7425f827e097c095407f80fe0e9202ec05d0cca198a009c01300e5125e0bd8496899b06d426681c8898b13ac26245dd82f6072a032c065074913062ab84c10ae90d1e227847881730c0c17680b880ff0bd41a3834f00fe0cca091c5b902461d4a262c1b5099a155c262419b835206b412e819a8bab155c2ba403b807619ec33a42638c5e199a0ccc2630331165e164859083e3069c0d2817b0c3d05462d986f9041e0544379410d8c421754086409582f205dc2cb40258c7e1cdc26f80c9004a177430c862d011607fa012c1f10c721ccc0f2863f0e6e02540758025075518b638282ed00660d2c222835b08e1186630c862d0151042e317810b0b5d1ae6181835b08861ae2397c1e50d6318742fd45dd8e0a0bb433280a90f660d2c03385dc8ccb01741fc462d80be0fe230cc70505da1ecc1a580690bbb0d6c18f44a785da1ae41a784a7065e01a2170c28b05c1103e20783a48b57051c09e83d90255162607e81668923137c37d42f985f20022243c55b0aae1d52242c487090a144a229c6b10ac9114630c863e88471cbc16d43f9860e177203cc09b0f21013e02a83f7027604e421883f9009e0404081847708a61964107869b092216242ad823502460b1c0c785fd00f207821fcc42308a10eae218845b0c7618e432084070e4619cc3b581630b2211dc1d583c70c5a16ac33283f88f670cbc38287b185da0d2a3d7c0f50f5b0b4428a47ab8ab6163a3d4c0fb0f4f03dc07885148cbf07b438e45dd8cbe1c1212bc4f301ae0b2422d81ef0d8218e42fa87330e4616dc0b981e303ca19fc370859108360f4401581b504ae159409485dd0d69033e06787a5829605c21afc4670bca0d7a3d1c41506861d3239ac4270e69013e07f804f02751e660d9808f039116ae21882b102c2058c0a784ef82961bc21f5c431054e168c15f845b03de1b0431d86390c82101c39086b70e4619cc0b1816108ee053c0a6814b07ee0fac1f885ab041e0e842ea86950bfa090408481cb0ea6124426c876909de1e4e29c85908a9f14842a7477f8006001407346fd80ae03ea36ec1790395063636e818c8dd70aa415384468dbf03ec07b80d900c51b0615381ef0dbd0ffe23483ff08f91a2e018868a8d730bb41a34663860e198a05fc003000e02fa285c0b1014e0022283c50b0a0e1222357c6590d4a14f2008c0ff02f20042356c17102e61aae0a5814d023e165a354c0df01b60022350c6f30b721be42b083a08d070d3419783610cd201a434186748d2f150423682808d27102433cc47f0cf211f2345c01900111a2607b80fb01be036c342c0f1001100ce1a680330d01198607b80fb01b6018a1afc46706be0e941d98346894f0d6c33043e7867e0c621b0c34d00660d34376832f03820c2a18cc6d5063500ce1af835b098e0d3c36782ed05d60c640198489074a129c1f3407d881211f201dc36100761a0c1b683030bca0d341a3807d003e0022341c03b06ba07043758320807700ec387436188ce0d84341467b8cf60c1c181868300fe00240e082d08d0717943cc83468cf70dc41a0879282ff196410786f902fe17f233cc4670bc919d6334837506e60c1c181832f00121794177834e8cd3119c2f283a505d60d3a331c3710682105c19040bb815602ec004466186820c7a32fc2ed063d1036175840d0641196e0318009097603c231bc40b0ecd09de1c882768c2b18dc30a45dd8c6e177232cc6690cbd1936334864c8c9319a432445db8cd2176a300c68b0c01184634586108c531a84314462f8d4218ba2d7c6a10b5d191e35086968c8b1a8432346338d5e18ca316c6af0c59000635780008c6b1abc35646318d5618c2008c645002100be33a802e8be719d42f945c58d2617121d7c6a9075d173635485cc8b931aa42e445ad8d5216b2262c6b90989125e35c8496848f1ae412345bd8d7216f22e5c6c10b95170636085c0898b1a2426244978d0a125a241c683090518ce33d84828c6319e424143af8cc60eba1d0c661074118be32d83a08c5b19641d0425b8c6a096a315c63304b51736318825a8b9718bc12d42478c56091a2e4c62d048d00be2e6802e8b8b172c01745c18b9200ba008c5c5002116f62de80108b5b170400840018b5a0002255c48509550a0e0f682828a230e443bf42778a221bf2108c21104ed1c6e10e871a8db3081c36c47a18b061d0a201c2150e85074e10681d28483003c12040b988060c6a054c0a90171111622283a48f3f1044365479d88ce11f23cdc40d0ecd1e6617583a48eef07043bb41b1853a06c23cbc177034d1156090845502e506360c681a88f2b0f5418f460d8d5e18323c9c1c1064117b60b081710bea17b235fc6c10d7d1e4607f81628f1f11a41d2478d827204ec08f811d020203fc2cb46bf8d7e16423c5c0fb01ee036402b434980b603c418c8009014e0d22325c6ab0c951e2620887768f0f14d42c84711836a155c275858f0e22078a3c2c2ef063d1e0e0c9818f0ea91e0605780088edb029406d80f68cbf197c1d0471b81f203dc05280628c4b047c09c45b1823e047409080010b5a16c4357868b0d3e18943b6871a8eff0de42e141ff83fe))) (q (ReplayFast.packedGroup 6 0x11c42a4855105da09320cec3fd08fa0f740ce4117802617941fe8678817f104423e408f811e052c0b040b989be1432039c1a5034e064c0bd86f8809f0adc0c781e480271434009804f07d5004e009804f0179004e02780b90e8602fc115822504a601cc00981eb0a1a137c372848b06620bb420e844708861bac08b806d08920aec169863b0c72101c399807901ae1c7217ac06d082e0c9205cc0b90a19045e3ca832481730bd40398743017e08942d3822b04a6013c00981eb0dca13d419882ed088a0d2c1998005000e021c05c806d04ea0bdc1f485410a92045c0b242f788b20be217ac50d04a6013c00986e509f60cc4176844b07460ec43b942578dca143205fc38704a501ce1298743045a08a402780130a1a1b9427a84fb05da0d3c1a583330daa0f9c00280070ee60c941f08073017d094e30c804f8e86013c10d8387004a013e027837f05ee004c17a8253069a1d0c11682bd0b46013c22b81eb0a1a131c28984a9062e112412b82d8862f01b43ab42578c721c8c25386e084a70bdc3a182f5045a0af42d1822b044a013c279845703d6107422386eb0e620dfc31d86390c7a190436a84070bea1ccc39186730b2211dc29a85490aa21484297826b04ae01e4147825301aa035c0b880a702e61ab40a58095025e172206ac0d503220792188c1010de217f42b1875884af013c3a182f5045a168c11282f704ae111a17bc04f06fe0bdc02784f308ae1d0c17a822d0b460af411282a90e6218e439185910a6a1b842ac86410ce61944399822b002607ac2868331069a0d3c2638513064e0bac24f831107d215442a4824d849a14ca188c5a309e6115c23b842b01ae0d5c16383cf0d5d0bde02784f308ae1d0c17a822d0b460af411282a90e6218e439185910a6a1904339841d08ee0fa42a88549049a0ee429984850a190bd61c3804f8e86013c18b82f7045a089415482bd0456166c00981eb06b60d3c1a683270a1a137c38283630916126417a83a5078a152c188826b0856108416a86590c7618f426286070df212d40c981a5008603ca18bc013069e160424c82ca85ef013c009850d073200ca027c74305ee08b4112822b0b460af4375804f08861cc431c87230b46143426f84f70e0a14ac2a58159025a10142a4845b0f0d013e28682f706b61d0c11682250dd608ac20e81eb09be13f4382804f06230f1424582bd0b461cc431c863d0c821c8c303867308b611dc2c7859107d20fc418a83170a6a15443b4826b0ef5013e37585a3088a013c188435b8a1a004c38287b305da0d2c1ad831f07a3016c34242f787320bda188c3a500c20ec41dc827f06a2152217bc0130a1a1c14176834b06b60f9a161c2c3074a0bdc17a831100110c26184805b06450eae25c849686d7046c09f435f813616e2027c2bd0ec61904339863d0bc218e4399863b0d6e013a01bc26b05b100d6340834f0dda1b3c01b82eb05da122401a83a50a8a12c21a2c40106060c6c191833f0d160dc2187c32f06960c361db83a485f31074375842285870c3418782f90911097616187aa814f053416081708083151c1fd84690bc9004e2868013008210f423d40418082137c009808b0e8607ac0cb8463014e08b4112821b045602d4285859d05520afc0e780d700461c4431d86390e4217d4399872302e605c433f82c703ca16440a5809503260f440e5853d09b216cc351419788f61794076c46907fa11f2053c0410706029a05fc28b0aa10106009867900820ff41b585e50829029e00981c107f611fc2f2834507b611c203fc46903821dca020c67906be19e420a87a307aa1792009c0a70026142c3a180e9045603b410d850d017e1bbc37284f509f614ac03f85410a9615241ea83d9008209740cb407f888601fa05fc0a7002614343a18225045a02d410d83ab06fe0a9c02e86410ce618e439182bd0b46137c382852b08b6163c2c885550a6a15f42a4841d017d0eae3a18013043608b405a8225054e017432086730c721c8c2d180a701d2199422b86e10a06129a053c3ab014e14341f5c37f0ddd029e1d58013016a10c43a1822d0b4e0894153850b014e03a4115821b03d6143426f83f90dca13d4245830b07d2105c13a82db0c7618e432084070e6619cc03c847706aa0aec38e43ab802602d43a1822d0a16008c112821b01160fac1d5404f84ea013a1d5c7430026089411680b5054e022c10d805d057a169c28580230a1a137c1d54503883a110c05f831c817b140c2864013870e004c012c5050a19004e1cc80130e86009405e80a9045e017c286838707f1129e2aa857e804b0e1c012405d8b461cc2012c0130c32168c15e802500ba1b3415387310c7217d431d84070116143438284a7083a01e40b181010192116c065c173023a1ab202ec08b0e8607ac117827500a60b6431f8737019603aa012c01300ba1b3415380710cca168c39882bd004a143202ec013057a1d0c0f5822f015602ec033805d0196116c01c86650b46022c3ad82ab0ec618ec31f8641080e1cdc339871f017f0fa423b40b98a1a1b9427d82ed063e0c941ea831280270e1c1cc80b90b9e1d0c1148223002602fc316401380261996286870505da1ae418f4663880a1d4205cc3870b9e0e6405c462d888e1604286852b0e0902e628687050d7202e43cd83a48b9f0e642e746198dde14322e7c3870b9d) (q (ReplayFast.packedGroup 6 0x8a438282c70322064c04a848b09061c743a9804d055a042407585d10e4216f419b828287d710d426e857487cf10d40b143d9855a072a1e5c1c10d950ef61cd83ea87270e6c009839302b21dda114c2290e8509f604c82a90e5203aa029c1c10086014c1918627060a0c0c1d283bd0aa6152413e8350811b0234366439b872a0e741cd8159038219e21d9c4b70df10eae08181010b750e8e21e8546874311e4233877505d60c64126811707130c1408743618c661a1c25e40bb838202ec183863706460c6c3ba865d06821d321a2c4410ec900d61d1846e806700cc01a41d583aa0d8428485e506761ec20eac03503aa0d142f2437d884e10cc32c42f3823a05ca149c4cb09c214620eac0e30ce9025e04b801303aa022c149839b05e60fea19dc30307cd0c3e1f3874c85e70bcc0ac846685e711bc334429983820a2c23f819d0bc90a4e0ea809700260e6c020425785160b7211dc4cb0ba9088e181832283bf14ac2a441d5812e0e74009418986da0c1c181834b069a0bbc187800882cf09d4208415987120df4009415789a217720a8c3cb09461d3a049c32307660c7a046c0570e8501960048067060e0c8a02bc08d0c32143438284fd00ae019420b831b09321c542a4827f0f3a0d42032c30300ca0542046c223044a07ac00980570a1a137c377870509ee122c046859d0a5607042a9812d02b1023606482bd04ea014c16c86390c7e1ccc3918737058e078c0f280eb0322064c049808d0bfa187c35184c30b1e162c230853c82a30704373832480af0fac112402f84ea0b6a013c11d00920644068802e8017002c02b822b04360014013861880af002c078805701f20da437d400b87d60016286850502ae0324002870505e6054437782c90916015c26f83030016004c0b3806903ea019404c871d0e8a07fa0b3c50d0e0a0bcc31341578a1a1c1417980f10c4d054603384130649043e130835080ef15cc2ba402787e20aec01340578daa00661918019063500de1f880370cee17fc2e3864300ee015c16c82d704d609b413883eb0016055c1538299044a02bc0b8818903aa14040d7873c80af07ac013805707e101de01b86770c86009c1f8827505b207ac02bc1f30dad00de1f886d900260e4c02b83f1004e00dc13a807707ee0fa4078832505e6095a03bc01307e210a431e85e10c7217d40058003075611dc1c983310dc6107c19c833b01e20adc03b80c301ea086c06880cd0bfa175c2f4820f024205bc087813680ef18e42fa863b0e420a4c0b8405787e200dc31c85f50006004c1c985bf08620eac23b842b083a030c3898166806f004c03b86d905b209d401b402787e2168c01385f50c72015c13a86d905b1015e1f885a308b6009c2fa86390cd601dc009803787260444002800300ae1b8c01b841d02d500de23b83e90db200dc0a3407780260e4c36c82b7054e0b5a013c45b07e2168c009802702e60e4c36c82b700ee028421782a705ae18ec32084070ce6058c1d583e9025e108203bc01307e2009c2db83930292000c371823b00260fc400585a308b6009c2db81730726110c10d82b70db209d422a811d05b218ec31c86410e421ccc339842908460e841ec85b903be078c03b819309d60a4c26d81508847004c1f885a308b60cc4211444380260fc42d1845b004e0e4c00186e306620de407886d9000a03d437e80e104ea0b6431c86410e6619cc21484430847107c2118476885310a41f9847688870fc422a85b707b212440f142b7844a1d0a11dc11102c9059e00186e30222059a013c0270885055e08880050006015c37185ab02ca08ec0ab42998186002c00282a705321d6415b8057044a02bc07a44438662105c210443187d21082215c6e301e5108600985bf06621082013c3f10b4609d419886d905b21904339802707e209d419885a30db20b6431e85e10c8219cc22d816f0292116c1f885a30006004c1c98423075611dc09b86e3083a1622013c0c308b60fc42d1800b0006004c0138121072603c421183ab08ee1b8c214841f01ea0e8410d80cd0b71108e009839301e20fa4210c32505e61b4a0c4c1d7031213e2205c11f0242188c39f440181660752149c17308aa047c14942a38d5203ca149c3d90cb2072414982a304690ff615786f50a510fe611a80950de6027c0e543f187320fae1c9801287c309bc31243d980f60a542f342b7818e0ada14ec14d053900c607d80f70062005c2ec405b81f203dc02d86e2876b1a24371805b01be03e21d5c42f08ed04e629e811f04aa04e214ec29d02c10e661168742872f035c32f438b8e5e05ca1c3c08b01e50e0e208801308fe11341bfc4110eca1c6423e4363887a1d921adc411071a0e0433c416d82da1d0438b434f814a1e0209ec13d028a0ed420283a486630e2c193c39700250be6295857c85ef0aec06b817085cf17cc32042b7818a17f2133c51b08f1094e13384ad07ba0d42126c40b0a5a154a08bc40b0a5a152202fc30700be0c8a009c01308f6004c0cb8013087e1d0c129822d0bca0f1421e821b057608ac11281eb0b3a093408b81cf09e6035c231863b0c721c442fa87330e4605c406a82c703ca16440a7814b032614f4357869f0c66000426c82e70a460eaa126c013049a0fea129c253002611ea129c013022e17941fe847d0706093600985e507ba0f6c1fe8437087a) (ReplayFast.packedGroup 6 0xb626a82a90e5a1462014c02906020f241e78590805300b401481e4825f053c20c8160820f0aec0fd87168163098c232400d8d260c9c00640938e561462046c213035100360588269001a0c1c1b483650a160d340a1834a811309d401787250275006632c869b041e1844100855b0aae1da425981b90a321a3439086b7038e15e412185288023130c2b3400d84d20044354800d01261d9c1d88348802303c43c2400d874a09a43a687750446113c05884df00260f1423683d307ba167c18d832306120bb4021806f07a2142c28481f700ea0b2400884c90dda02240a4808d07e61d2c006816f020e17ec2fc82b9031e096c30485e10d8e0e2c29c81a5034604d42c780d105c100363ba822307e611b405883d306360bb428482c900260c8c03781f70612142c1e880430032167c1e2844f09be04bc00684b303260694303868f0c7a146416c813108961354110822e8263052420e801303ee111c36881550262062c0df41078592004c0fb816f0bf617e415c86090bc21b1c09a8107027102363a5841d0026167c23b86770c16147c191806f03ee010c09d808d020f12cc3bd408d8cd61c8c191806f07a2004c0fb82c90cee0b74021831b05c6041c09c401184d21d3423680b107a60c6c176850905920c24285832307a201bc02182e300261dd41ee83c50446113c26f81d9093e0b3c083818904aa00340b78149011206bc05885090026076424f81f70eea167c111844f09be00443a5813480230b242f185df0c3a1c8c0f085970b1e063c20d86ae801b107423680b107a60c6c176850905920c8c1e88075002601bc0fb83090a1600643ba859f07ba0f14111844f09be047c08e800d0be21b1431f86710b2e163c23b81330a7a1abc16c869f0ab2106c00084470da205740c58551013606fc13d400d883a02c41e9831b05da1424191806f0086004c3ba846d0b3e0f14111844f09be182400684770cd61c8c046400d8c12088c08e846d01620f4c18d82ed0a120b24009832300de07dc184850b07a2010c17180190eea167c1ee83c5089e137c099808d0d861b2420386b70c860b640068011088e05fc26a82210d11004608e811f083a01d422580110da21274379818b0aa2053c13d815f052206fc156823482ff1074223822d0add00462258010801b01d4009800d096e1da4350844700231b440c5855104f606fc04d8010801b1824348841d002614640d38493097e1da4350817f088e003420d815c811b047c16481f70b2e02342c7425583b2127c164832300de07dc021859f09be17ec2fc82b90c12178436385970b1e1d2c09a811f011b14f4357869f0ac2158c319808d0815062611180b109be09a43a6844f0eea0f1423683d307ba0c6c1718323008601bc1e883090a160bb4284801303b2127c1678107083a0b2403a81f70b3e09742cb858f0272095408f818f05ba19dc23b838b01a206240b785fb0c12068c0d282e1801e12dc350425d81fa107423680b107a60c6c176850905920c8c1e8807500260c2428587750b3e0f14111844f0d921b1c2ff867308ee04bc0b78173029203440b2814f0de1062620d8297031104e616480130b3e165c2c7853d0d5e1a7c2ac8563088e04043114107883a0b2400981f70b3e0fcc23b86770cd619bc28f82dd0e46165c20e81390d4e041c09d83af04d6153a083c103020e111c12e8752859f09a43a683d306120b3a16ec5c70bfe047c0c7816f03c205243a441bf844206fc0e841898de20fb2046c4b7011902c6134818901620dc418382cf8a160d32134c32f07a215b20c4c0b1059e062413486d506360d641a5418981620dd41b98303065a0cbc1d283d107620c2a058c6a901e202c4177831f06ce0d740c442cf8162142c1a186a90e8d08660bc809b043201e20e2c61d03c104c6164859f05ba05bc0b880cd059e11dc0998131034a181430384070d1e071216ec5f70bf6101c34881c5838a1462167c66d0cee19c433584070bfe1a44391816f0a32163c08f811d038a03fc18841c582be07140ae427d8c5e14dc314422380da105c13e82eb04460e9213ec06d064909a6175833f074a0c0c1b8414385d60cfc0a14251841a038407a42398326063c29e422d8a421522060c2e1045a0a2c11c827d082e01b412881450aa20f94134812b000600fc01c80c1072203cc206811901690306145841700da05142a883e504d204ac01c800700060b8411082cf05320304079427d866209f2167c41102fa11fa13ec2e106b608b211cc28b04720b72128c28b082e01b40a34239846e08e4170821705160b3c0a041f983f2051a117c4d509a619f2114c1250cad06ee2028550815706ec05581d084331c040e541ff837218542414141828207e6202840e8283154c33185510a8605041e083a483eb11ac23e417d88760e920a1c7090749042610c8742819305e417285ac811b09cc0be81a680a70e6c1c78012800b0e6c009838f000901363798612800b0e6c00281f903ea08a2002c39b02b202340ac839b07260ef40e08005009a014c038828d0286154c1e082510231014e1cd83bd009a08a40e0815900260b2406486cb00a609f2026c393077a0e6c0ac8097019208bc08480b903fe1d14026422f845e1d0a13ec59d04f90426145876500c21dd41fd404d859203240f181b3036a19fc0f2815907360e4c04b80130a1a)))) (q (q (ReplayFast.packedGroup 6 0x1d640b18259013605cc06985b8834f030408a418d8b4a073c15f846309ca1afc31c40d983d6003400980f7022a03ec06c868b04020d2c0e881bd0665030600980c1080e18ec0d381f1040a06320f8c43f018217c439b80970bca10dc02981c102b20c0c0cd80430eea03ac061830e834f10fc21e80130412073c0d340c1887e025c21e81490bca0f1421b841d00260304104803d02b2069c0e0830303361dd40e780430c7e1cdc07580c3018e0dbc0b58066834f17942348013007a0564181850f06760db20cdc30300760c840c9c2ed0a1103060a4809702c2052c3b58163025a03040b58103018e011410786590c221a6c0c68205035603ac2e887210d6e07240dc84c309021dc42bb418d8416075a0b5c16102c61dac277414985620aac1058760828f069c1b8413388d6003423e84150266146c0a383d70ad20a02099c3b1089a0032096c2a1029a058204fc081007a070203bc2070111019615584350b4a1c5c269807680a3027c028400b80160192001c003030a04cc0cd412380de084c08f82d101ea0bb42858195031900e60408038804f02040098379004d03a627481e280bb1c6c28a80af0229015e2838696804f009c1fb808100ad009e04083e907ee07c4116802700ba0c8c3a183bd01d1047e037832480bb087c1f483f7021e10b40f8805d0aa6047c2a4405d855206ac29085790c32143435e85050c86017208fc3f7060a0c0c11b4027843e07c41fb83e9077a02042398027023e07bc091810f86060c1430c82cb0326043c0ef41238892002c354831b05760b6431c8723024614b429582fa8247152429a857b0aaa16342ca8738804f0ef41fb808108e611d4117821f03e20fcc1f481ab055208ec03783d104ea07f401780750c7618e431e86410e421adc2fa85790aea14842a98549025a14d4130823d047e092c013831b023e0aec09180a102d60cd4186411f81020ef410d8510804f14d403781fd04ea0f4415482fd06060c141a886ef0df6086c15d81ab048601d409180a102ca05240b78027023e12742af83f8824706ac1218607053e0ff40e584cd02121a5434e819f0c42048c2e64243813e1b7211dc1f1055206ac1de83f70102002c354847507d20c8c07a8303060a07ac115802f0c761adc2bc85210aa6152411bc26106a21862117c3f700860ef4040800b054508b62d185a90c31087e040801283770e6c00941a786820c6200ac0150785069625983b2821306ec0d38109034907e61cc8081073200340fc821f07f507e623583fa8263027c04886f2803b01bc11381f9045a0074098422d80de089c144422380de061c0d6421f87221dd4233854703820ee41db831b0a920e2403041f98d5203e20fbc4b3096e120a0f8c08107e1076605a80fa838b089c2f741bf85821bda0ddc2730f2d04260bd878281db11ec076817c8183042406041418372185435a40c5818e03143794109877a05040028109072a014c14c414184ae0b3413c814083631e0c0d241ab89ba1354009404d809a06e20cec29d02c2058c0a783aa832714ac2a9416d855a09c40fe82db08a205b20c8c21b0e85015e3a18057043d062e295859303bd00662cc80188313194c1cf41698caa0e7a088c03d022103260f681f0805b1694016407383da01ca028c051019101fe03f846a80970344025415785620faa0a3c3d50e1504f627380b8813302641c3412b8402055a02bc0570b05046e2cc823a82331664149404f83e6013a08ac2130dbd02061ce808082270a94122411186ee004a083c2b700430084036803d86620e341c0869280730de40094021856e00e4145803d040e020420881110b4a045400684d302360464083863f0d22008428c84e703e9008608a800d007a02041c6841102261c3c1838303069e03cc12f80210d51041e083828a823302043c481158102104423f8081022a0dec21f41158236045401c828b02220aac2d28081007a081c13582bd05aa18e42fa837b086e02dc0798411050e0a2c231877f00d604641b541158102045208dc20d0f161b6c07c411586f6065a088c081082211f401c8081082209fc0888003022a04fc1ef812a822b044404081150eea0dec1b141138976189a088c0390102046c09e8111022504f601c811b01020a1c08c834482370204208837f027d0446143811907761d92073c52b0af5020e2b385b30d6500e601c82b701030e141c8800c80d70aec06b8172807300e42088145028e01ac23f83bb070501ae208814701fa051408d80c1007200f4103837f00d6020423d819707761132040c2ab0b4a0afc0e7863b0c7218fc20385f50d22020404583e7016d020607980fb018608340b984e708c61464269800c80d712ec17a831700420efc01f83e3023208dc0954039810602cc079806b041a089405986a9070a1aa420881450072039c0408169033a05f2035c0b301ea01ac01c813c80d701ac041c11103f101ae05980f50012020c200403d843a01ac14681ab027a00f4132812b07ca06ea0bfc4090d950576162818f038a05720b8c1b10e020a7208ec04901a204740c885c082030ab4080816282db05dc1ec415d858a09bc08f818f0c55055610681d682770fd4081813a828709d402a802f07de04843934127828605b2025c04b0322049c17f85c482870f340b8413981c2084c07c4133895e06a2098c2270cc1) (q (ReplayFast.packedGroup 6 0x61e00283988303001432d4179800a1aa208ac005022905de002868882df00143c5416b800a1db206fc00501bd037600280dc815b001405640b3800a02ca0adc00504390566002822680b3001402c406d800a01b2037c00500dd03be00280ee82af00143714063800a018a0aac0050425054e002822a81e7001407940f7800a03da0a6c0050a29036e00280da8293001410d4147800a08920a0c0050e05038600280e08147001405140f9800a03e2057c005015d03d600280f481f7001407d40d9800a074a00cc03d003102960158519096612dc3b4846101b10066002820d003100d625085968033001409480a500320d3a018c03107e20204018c005044200d405984010062075a098c005038900d600282210e8600f400281f9038211fc23e80350135031e002806f0352061c0634129800a1ea2078c1ab01e1049e154859d005d048e25a85b282330114155816a80a71be424186590ea60fbc1f0400580a60012087c1ab0552185c3be82d502ee18ec31e87210c0e133414f81b0812f025c32c40ab83be045c37f80aa80af0704286818b0dc900ee0e0846b04ce0c0c2a081df0a0e015c2b4803a80670934019407d821e0c8a002c3bd07360014286807d0dca13ec3c782f100fd0016002815907360092078c2a9039503ae0be8478817713040dc83ad0176191c30740e9842a170a072c5570ab20caa008c1ab008a101c39086b70ed6023c09681c9018a03c40084065800600ca000c0650001034e098800080a3014400040cf84860002063c73b000103160ab800081770ff400040b787f2000204cc099000102d6157800081571d7c00040a989560002053c5bf0001028613b8000813b1b4c000409b889a000204bc4250001024604880008127027400040858142000203cc37b000101c6216800080d3133c000405d89ae0002026c3390001011e19e8000808b10d4000403b810a0002019c2fb000100ae26980008043117420d858e80330f440a0401789c6146200ac14d02960132009c76b0d761cd2000c21f0002065a006c61b05ad000600a821f0bca0004049807d07ba0f6c21b843d03820c6c2a8854905da0a12004c06f0e1d000600a841d0012004c27381fb057a005c00680d708c6087c2f2843f087a0f14155818d039e18ec31c84070d6e17d4399811b00d6033c05380e903ca096401584a50a7a1a7c352860d0002176c0db80790251005e002800983760024049821f0382151c2f2831d002e006200ac21f0126151a004c21f032e024c10f83a30012008405a801480430024010803303560aa40098203001a139423185a1057e024c0e7802d0c7618e439086b70bea194439187350b1e155c2ad81a503ee193430a80cf037200ec0e481c705fa0d4c04d817701960c5a01dc615065206e41ab81c901a60d7a00ac009004200cc0d582a90026080c00684e508c6168415f8093043e07040a480e3005a18ec31c84b30e4217d4391858f0b22155c2ad8559034a07dc2f58615002a0f4403a8153037205bc0e381770815005604980148067024c10f81c100de048a010c0090026024c10f81c10042017401982ab0026168415f800d09ca118c10380e30c721c8c2c7855b0aae164431f86910c7a181c2f0863b0d6e09d410680930076010c1e880750f1a0f1c0228519094212dc0d2876906fa0ea42bc40458026145c0e680aa8077083405b80930f5d00ce10680b701261e9c0ec400982b2024c10f81c1001210f41d040098176004c10485a1057e0aa40d582d70c7618fc39086b70e6e0024019808b039604ac0bb8179007602a402284b3034203ac062869b0df2155c08d8571086614a2022c1ab04120afc2d082a905ae18ec39081cb02f204ac31f86910e6e18e42fa8407005a046427184830df2031407580470b72052c047812706f900ee049830701ca051c2e985088067004c1048093043e011401940098026082415f85a101760aa416b863f0e6e18e439185f50c761adc39084070356024c10f81c10336025c39a81cb03920554004802d091e00ec034865d00ea0cbc03884790e121792038c44f0eea163c2c883a70aae156c13e860f037100ee049821f0c4e064c01d4009843e066c04b80930026137c27084e30076010c03880690cba03ac03a8009018e113c0c0860f037208cc0a6816f02b603fc2d841818b5e0604314403b812600ea0aac21f008a05520cdc0930382017c21f80a902ab024c34140bb82b2024c10f80bb03a9048e3d68122829302d4049841700da00563d680f28013024c0e0837306ea0cb42b6832f06060c1418382c30bca0e9424480090a6200520a0c0dd01f103c6261814081c709d416c40d9878e1642060c0a70d6206fa049c03d0025019e0c7876e802f085c00b4045887a10dc00c8067087e004c022800d032e06342048092802f03dc07d80170a29024e29a854880cf093c24d8532808b10fc21e85e5078a10dc20e80450822004c01e815903360c0c3ba806701c60dba022c0970556065c0e7863b0c7e101c39b816b018e01140754041812600ba00cc0c10032003410b80f701f6145408880f08033030406c800d087e10f42f2841d034e006408880408033004c0068149078a055427285a5057e118c0e786390e46163c2ac855b0c761adc08d85f5080e06340d5802d011e15e40fb84b3096e00642d983ad0a4e) (ReplayFast.packedGroup 6 0x3c0c880d703e6038c31c85f50e661c8c17b84f300d6078c0f285910b1e008414b8121098608e42b286350d3d003e03c8004800f001403c8186800b003c1988001000a001c20b806d00f9001e0018007002a07f40078017057a09d416c86410ce618e4391802708b611dc20e813d0002001c00b82bd001e163c2aa82f90139005e0028190802b003c04081a8801f001c0018001057e003c00a81fd0f3e09d407180550c7618e431e84070e4217d439185e10c0e00f43bc802502760a9c04281430036005c0338073012e067200bc0850036000c25c84b5002e1be422f8658803706d403481c8802f000c0098009002e02e42c74017896a12e4042812f0d421bc40284015801e00f40d4400f80020f2a003c187000b0004040817e80070504040803d000600043834003800e139c09881fb0002000c02e8085054e1b04040863b0c7218fc03c803d013e1c843918691000a072c0e485190606123c0da826706c2113c01a4003800e003c22d8463007a0704001400f8002003c135803d02b601bc0dc81ad030a02040198626801f04c400384e703f60b2400082d90c721c8c2cb858f0a6a1554040803d001d004e06687a4801f01bc0ad870f0c4e039c08b8064801303441794007800e00e40aa80090b85002e042810080130204003c40300120004108800700ba080c03c803d001e01bc153808505ae18ec39081cb02ea027c0028303011a099c12980aa8013100c0aa8079007a01bc0d381b1015e065418380c6800f0acc0aa82bf05bd000600080390002001c20e81110a8d001e00081110012004c00381ef057a000427982a90356006c00f863b0c7218f439086b70e661c8c30380cf001615d42bc80d50aae156c0118017011607bc15e826d031e0b1c0f080c30029008e000800709e6004c15e800903de03540d582a90016033c37980b50dea02dc32f86f906aa1e4a00fc0090026001c0f782bd0552000416a826b04ea059c0368765031a0514030847d01520f6c01f83128037000403c8140802f02dc2928396802b070c07980430345001e0008111000d003e0aa81150146055c03180dd01f1001e0008039002a003c0a48007002e01b4209816f01f2053406e801b003e097c09f83e30641005e0228009010a004c0fe82a90356049c31d84070e421adc0b08163039215e414a807b017500560aa800f0e85004e0c3800f80f20002005c09103660722003c12900b602b40a64001801200a4154800f03fa0004040833100e206ac22d82bf006e0b5c0bc863b0c72190420387210d6e17d433980cf0aea15e423b85570ab60fa401383a9014e02640e480b50dea004c0c980070015004e047816302c2043432b801501a20492000c0170ef200a415f8001007a0024154800f03fa06ac04281cf0c7618f431f801302da101c39086b70bc2023c0b18161025a033c0e481cb0af20eb4260817b002a008c27f804b0cad008e0fe827500aa014c25a810e802b06bc0a480e10a0a00540ff81e903ce008c24f81988003000400bc0450ef10006014800102d219140c4864b0ef20024154800f03fa06ac04281cf0c76101c390864f0d6e023c0b180cf039603142bc80e5075a05ec17480468003003c004802903fa0afc00084e7005a00c400780290012000411884e7002e062c036817701f2007c0bc4001800200c60228776800300a400780010eed005e25b84b3057e002415481fd0356038c31d86390c7e1c8435b87230d2215d42bc811b034a005c052800903560aa415f81fd01c618ec35b85750c7a17841f080890226121a00bc1fd0092068406980f080030afc00482a903fa06ac04281cf0c7618fc00084070e421a442ab855b011e04ac0e481ff0966005a014c1bb003b00f40c3400f801e0074198808102a6066a00ec031007a1dda007c0450012021401481ab00b200740f786c10c76101c39086b702c603c42bc8113075a003c24a81830c06180428e86990ee2090200ec01d02b200f43a1405981d200f403781388063054c018805900c6055c06d80f6806303ec07c80df02ad00a600482a9026100260d48081035201e4018810700be02cc07a82750012139c0fd802b057a038c31d86390c7e1adc39987230d2200f428c81c1096612dc0758043032e01d404380ef0aae156c0d281f70c92185401481b7023a0784379819f0f0604141238077014b0ea405240ef8aea163c20e8346810f002401881fb00be02cc07a802b020e0af4071863f0d2200f40e084e70a3203ac0cb8075033603bc02184b7096618f42f086390e461ccc13a82a50536021c2ab81f70f0618540db81e0810f07042c7858b089e102c23c813502fa03f4384808702c903ae19180f306060d9c07540f582b605ac03180fa80bf0024273803103f600ac15e81070556011438b80010c7618e431f8557007a01e404f84070d6e1ccc39186910af214642468003096606942d986490d3200a43b8815f02c6024c00cc11d02961bca001c15b00de001402f8003036205e407a400980321e82002c005001104ce0028132837700140fc411f800a047a00ec005003906460028190837300141114139800a04e20d8c005069d06a600282b6820f00140834189800a06220b4c00502d1069e0028250811b0014046405b800a016a0cdc0050769065e00283d083270014215418d800a0c5a0c5c00505e9))) (q (q (ReplayFast.packedGroup 5 0xa7c067879902c605ec30f81030cbe127406881190de602dc37c853b0b99002600080050352000c00882a7010a003c0fe800908221d94006847d083a06ac22784690f1e0e9c1dc83bb00260aec06b85ed0296005c13582d30c7618e420387210e66058c06780b501aa195a00bc0010a9a150c37440138002001405e4009800200140d4800300220a9c042800f03fa09d400480570322015415d80d705a618ec31c863d0e421ccc30380170036004c0df84b90211004600080ec801306a415481ab04ea07f402280850432064415d80d705a618ec31c84070e66002c0b080d5009e1402002c001000a104403c81f4800b0004007800300f21de400e8005007a00ea002c001054e021413a82070b4a0114004870d002212cc25b863b080e1c8435b80050ed6006c04180c4803b01e4007800302fe000413a82070b4a00ac1558045005e027c31d863d0c7e101c35b85e10d2215e42ba85190a4212cc25b85490aa614d42a1828f047e092400e80210d2a1dc4294816302be0ea400f8093026e012435540218c62130c2ae815d0c41007e155804500561694103802f0c761adc2bc8103075201da00ec001014203640d88181034d004e15d8396801f050400780790ef1003e000803d0382047c03c803b001e15aa008c085054e0ad414e82e705a5003e1db809a800b080c002400d80021d9421c878f017d0026103805d054e0102003c76507fe05f2002c001055202140084003803a000423d81c108fa1e3c1dc83b70002070429f807e80030004002800709be16142c3800f0b42167437d8191028e054c27987790796000c3cf4007800e0444004400384ea07cc153808505a618ec31c863d0e4217d430380170036000a004c001001e16740e080090eca063423e83db0a35002600f8001001e16742d080070322035c00681f30e0e118c0608085054e0afc13a82d30c7618e420387210bea1ccc009800902e60b1c04a8121039601340ce401f8002003c2d081a8801f061c03c8006801b00040068130800f0004002800f000e16842ce87790f3e00940d482a7010a09d40f982bd05a618ec31c863d0e4217d42f0860700360f2c02a813b002e000c230845f0cb2083c03984b90245000e02a80130012000c064401781fe014200ac05503e60f8418a8066801f0004003800d8b420502003c0050002061c2cc817e800b00042d180010b3e061a001c4b9096a16d2000c005007200142318007057e000c0008015020e07f4007876503221074220851b09e6035c15380850d820f14060800d0bda18ec31c807b036a053c20387330e46058c06a858f0216114a00ac001000a118c00382bf0006) (ReplayFast.packedGroup 3 0x2c0b1808f003607240e58103093a076c0ee817b02e6054405883c90b9a004c11a401f808a06ac15881ed0432021406b84f109da0aec13a82d30c7618e420387210bea1dac0058163011e07240e582830196040c24e81db02f605442e5401d8012001426f81490df5006600481a8802b000423580be8027058c0b080ff003100260088001000a137c03c8132800b0004004846b017e000400180050012009415d846b035200441538085001e07f413a82d30c7618f420385e10c0e004c01d8015081211e420e851b078a0672009c1fd054e021413a82bb05a618ec390801b0c721ccc203863d035601143b580f1016a)) (q (ReplayFast.packedGroup 2 0x5423e84f101ae113c234878f0bda0e9c1dc83bb0296005c13582d30c7618e420387210bea058c05a80cf04520a0a003c001000d0026004800b02fd002600080090016044402b400b8022000400c8003055206ac00e81ef057600140428045001e05c410c801f04ea0b4c31d86390c7a101c39085f50ed6) (ReplayFast.packedGroup 1 0x2001430c80390005001604080038002003c00c8009000e0214001801d03de003415481ab05761d9420e80050822)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok680450 : (runProg 5 (evenMask 217) (s680450,get4 s680450 0) p680450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  intro h15 h16 h40 h60 h80 h94 h109 h116 h118 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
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
  have good : Claims4 f s680450 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z1214,(R u124 Z2257 124),Z3493⟩,⟨(R u65 Z231 65),Z1431,(R u49 Z2491 49),Z3773⟩,⟨Z471,(R Z1791 u33 33),Z2821,Z471⟩,⟨Z902,(R u40 Z2036 40),(R (R (R Z3210 u94 94) u118 118) u128 128),Z902⟩⟩,⟨⟨(R u65 Z70 65),Z1241,Z2332,Z3553⟩,⟨Z267,Z1510,(R u49 Z2577 49),Z3854⟩,⟨(R u15 Z519 15),(R Z1868 u116 116),Z2946,(R u15 Z519 15)⟩,⟨Z1005,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3273,Z1005⟩⟩,⟨⟨Z139,(R u25 Z1296 25),Z2371,Z3618⟩,⟨Z298,(R u15 Z1567 15),(R u49 Z2688 49),Z3881⟩,⟨(R Z614 u80 80),Z1957,(R u124 Z3031 124),(R Z614 u80 80)⟩,⟨Z1095,(R u105 Z2153 105),Z3332,Z1095⟩⟩,⟨⟨Z178,(R u89 Z1371 89),(R u15 Z2401 15),Z3706⟩,⟨Z336,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2789,Z3911⟩,⟨(R Z695 u16 16),Z2018,Z3119,(R Z695 u16 16)⟩,⟨Z1170,(R u105 Z2210 105),Z3434,Z1170⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z1221,(R u124 Z2261 124),Z3512⟩,⟨Z244,(R u124 Z1438 124),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3803⟩,⟨Z476,Z1800,Z2829,Z476⟩,⟨Z928,(R u40 Z2040 40),Z3225,Z928⟩⟩,⟨⟨(R u1 Z101 1),Z1245,Z2340,Z3561⟩,⟨Z282,Z1515,(R u113 Z2613 113),Z3861⟩,⟨(R Z536 u9 9),(R Z1896 u33 33),(R (R Z2970 u57 57) u60 60),(R Z536 u9 9)⟩,⟨(R Z1038 u116 116),(R u41 Z2120 41),Z3284,(R Z1038 u116 116)⟩⟩,⟨⟨Z149,(R u89 Z1316 89),(R Z2376 u109 109),Z3649⟩,⟨(R u15 Z308 15),(R u15 Z1573 15),(R u113 Z2720 113),Z3886⟩,⟨Z618,(R Z1972 u104 104),(R (R u124 (R Z3099 u116 116) 124) u128 128),Z618⟩,⟨Z1119,(R u41 Z2181 41),Z3340,Z1119⟩⟩,⟨⟨Z183,(R u89 Z1383 89),Z2414,Z3756⟩,⟨Z353,(R Z1736 u33 33),Z2797,Z353⟩,⟨(R (R Z721 u80 80) u94 94),Z2022,Z3133,(R (R Z721 u80 80) u94 94)⟩,⟨Z1198,Z2223,Z3446,Z1198⟩⟩⟩,⟨⟨⟨Z61,Z1232,(R u124 Z2266 124),Z3522⟩,⟨Z257,Z1447,(R u49 Z2527 49),Z3829⟩,⟨Z496,Z1810,Z2835,Z496⟩,⟨Z942,(R u40 Z2044 40),Z3236,Z942⟩⟩,⟨⟨(R u65 Z115 65),Z1249,Z2345,Z3575⟩,⟨Z286,Z1520,(R Z2626 u116 116),Z3869⟩,⟨Z574,(R (R Z1922 u97 97) u109 109),(R u124 Z2986 124),Z574⟩,⟨Z1044,(R u105 Z2144 105),Z3323,Z1044⟩⟩,⟨⟨Z157,(R u89 Z1324 89),Z2385,Z3680⟩,⟨(R u15 Z317 15),Z1606,Z2747,Z3901⟩,⟨(R u15 Z633 15),Z1977,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R u15 Z633 15)⟩,⟨(R Z1142 u94 94),(R u41 Z2186 41),Z3393,(R Z1142 u94 94)⟩⟩,⟨⟨Z187,Z1405,Z2435,Z3761⟩,⟨Z391,Z1752,Z2806,Z391⟩,⟨(R (R u15 Z748 15) u16 16),(R Z2026 u104 104),Z3180,(R (R u15 Z748 15) u16 16)⟩,⟨Z1204,Z2234,Z3455,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1236,(R u41 Z2282 41),Z3531⟩,⟨Z263,Z1503,(R u113 Z2556 113),Z3847⟩,⟨(R Z510 u73 73),Z1859,Z2862,(R Z510 u73 73)⟩,⟨(R Z986 u81 81),(R u40 Z2048 40),Z3266,(R Z986 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),(R u89 Z1273 89),Z2367,Z3614⟩,⟨Z291,(R u15 Z1559 15),Z2644,Z3875⟩,⟨(R Z590 u16 16),(R u40 Z1938 40),Z3017,(R Z590 u16 16)⟩,⟨(R Z1068 u17 17),(R u105 Z2149 105),Z3327,(R Z1068 u17 17)⟩⟩,⟨⟨Z173,(R u25 Z1357 25),(R u15 Z2391 15),Z3699⟩,⟨Z329,(R Z1631 u16 16),Z2752,Z3907⟩,⟨Z671,Z2014,Z3108,Z671⟩,⟨Z1148,(R u105 Z2200 105),Z3418,Z1148⟩⟩,⟨⟨(R u1 Z206 1),Z1426,(R (R Z2482 u104 104) u128 128),Z3765⟩,⟨(R (R Z404 u80 80) u104 104),Z1757,Z2817,(R (R Z404 u80 80) u104 104)⟩,⟨Z895,(R u40 Z2032 40),Z3184,Z895⟩,⟨Z1209,(R Z2247 u60 60),Z3463,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2258,Z3495⟩,⟨(R u65 Z232 65),Z1432,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3774⟩,⟨Z472,Z1796,Z2822,Z472⟩,⟨(R Z907 u17 17),(R u40 Z2037 40),Z3211,(R Z907 u17 17)⟩⟩,⟨⟨Z88,Z1242,Z2333,Z3555⟩,⟨Z275,Z1511,(R u49 Z2586 49),Z3855⟩,⟨Z520,(R (R Z1869 u104 104) u116 116),Z2963,Z520⟩,⟨Z1010,(R u105 Z2101 105),Z3274,Z1010⟩⟩,⟨⟨Z141,(R u25 Z1297 25),Z2372,Z3619⟩,⟨Z300,Z1568,(R u49 Z2699 49),Z3882⟩,⟨Z615,Z1959,(R u124 Z3032 124),Z615⟩,⟨Z1101,Z2169,Z3337,Z1101⟩⟩,⟨⟨Z179,(R u89 Z1378 89),(R u15 Z2402 15),Z3710⟩,⟨Z342,Z1712,Z2792,Z3915⟩,⟨(R Z697 u16 16),Z2019,Z3121,(R Z697 u16 16)⟩,⟨Z1172,(R u105 Z2211 105),Z3436,Z1172⟩⟩⟩,⟨⟨⟨Z35,Z1229,(R u124 Z2263 124),Z3515⟩,⟨Z247,(R u124 Z1439 124),Z2522,Z3823⟩,⟨Z477,Z1801,Z2830,Z477⟩,⟨(R Z933 u81 81),(R u40 Z2041 40),Z3233,(R Z933 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1246,Z2341,Z3564⟩,⟨Z283,Z1516,(R u113 Z2615 113),Z3866⟩,⟨(R (R Z564 u73 73) u79 79),(R Z1897 u33 33),(R u124 Z2983 124),(R (R Z564 u73 73) u79 79)⟩,⟨(R Z1040 u116 116),(R u41 Z2121 41),Z3318,(R Z1040 u116 116)⟩⟩,⟨⟨Z151,(R u89 Z1317 89),(R Z2378 u109 109),Z3661⟩,⟨(R u15 Z309 15),Z1581,Z2736,Z3893⟩,⟨(R u15 Z620 15),(R (R Z1973 u104 104) u118 118),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R u15 Z620 15)⟩,⟨Z1121,(R u41 Z2182 41),Z3345,Z1121⟩⟩,⟨⟨Z184,Z1394,Z2416,Z3758⟩,⟨(R Z374 u16 16),Z1749,Z2802,(R Z374 u16 16)⟩,⟨(R (R Z723 u80 80) u94 94),Z2023,(R (R Z3157 u109 109) u121 121),(R (R Z723 u80 80) u94 94)⟩,⟨Z1201,Z2228,Z3447,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1233,Z2267,Z3524⟩,⟨Z260,(R u25 Z1453 25),(R u49 Z2529 49),Z3830⟩,⟨Z498,(R Z1817 u97 97),Z2839,Z498⟩,⟨Z943,(R u40 Z2045 40),Z3248,Z943⟩⟩,⟨⟨(R u65 Z116 65),(R u25 Z1257 25),Z2348,Z3577⟩,⟨Z287,Z1553,Z2635,Z3870⟩,⟨Z575,(R (R Z1923 u97 97) u109 109),(R Z2997 u121 121),Z575⟩,⟨Z1045,(R u105 Z2145 105),Z3324,Z1045⟩⟩,⟨⟨Z158,Z1341,Z2388,Z3689⟩,⟨(R u15 Z318 15),(R Z1627 u16 16),Z2748,Z3902⟩,⟨(R Z643 u9 9),(R u40 Z1984 40),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z643 u9 9)⟩,⟨(R Z1144 u118 118),(R u105 Z2197 105),Z3395,(R Z1144 u118 118)⟩⟩,⟨⟨Z188,Z1408,(R u40 Z2440 40),Z3762⟩,⟨(R (R Z401 u80 80) u104 104),Z1754,Z2807,(R (R Z401 u80 80) u104 104)⟩,⟨(R (R u15 Z749 15) u16 16),(R Z2027 u104 104),Z3181,(R (R u15 Z749 15) u16 16)⟩,⟨Z1206,Z2236,Z3456,Z1206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1237,(R u41 Z2295 41),Z3536⟩,⟨Z264,Z1504,(R u113 Z2557 113),Z3848⟩,⟨Z512,(R (R Z1865 u104 104) u116 116),(R (R (R (R Z2887 u104 104) u116 116) u118 118) u128 128),Z512⟩,⟨(R Z988 u81 81),(R u40 Z2049 40),Z3267,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R u89 Z1277 89),Z2368,Z3615⟩,⟨Z292,(R u15 Z1561 15),Z2647,Z3878⟩,⟨(R Z591 u16 16),(R u40 Z1939 40),Z3019,(R Z591 u16 16)⟩,⟨Z1071,(R u105 Z2150 105),Z3328,Z1071⟩⟩,⟨⟨Z174,Z1366,(R u15 Z2392 15),Z3701⟩,⟨Z330,(R Z1632 u16 16),Z2753,Z3908⟩,⟨(R Z692 u16 16),Z2015,Z3109,(R Z692 u16 16)⟩,⟨Z1161,(R u105 Z2207 105),Z3428,Z1161⟩⟩,⟨⟨(R u1 Z211 1),(R u124 Z1427 124),(R (R (R Z2485 u80 80) u104 104) u128 128),Z3767⟩,⟨(R (R Z405 u80 80) u104 104),(R Z1763 u97 97),Z2818,(R (R Z405 u80 80) u104 104)⟩,⟨Z896,(R u40 Z2033 40),(R (R (R Z3206 u94 94) u118 118) u128 128),Z896⟩,⟨Z1210,Z2254,Z3464,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1217,(R u124 Z2259 124),Z3509⟩,⟨(R u65 Z233 65),(R u124 Z1433 124),(R u113 Z2506 113),Z3776⟩,⟨Z473,Z1797,Z2823,Z473⟩,⟨Z921,(R u40 Z2038 40),Z3219,Z921⟩⟩,⟨⟨(R u1 Z91 1),Z1243,Z2338,Z3559⟩,⟨Z276,Z1513,(R u49 Z2590 49),Z3856⟩,⟨(R u15 Z529 15),(R (R Z1870 u104 104) u116 116),Z2964,(R u15 Z529 15)⟩,⟨Z1014,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3279,Z1014⟩⟩,⟨⟨Z146,(R u25 Z1298 25),Z2373,Z3620⟩,⟨(R u15 Z302 15),(R u15 Z1570 15),Z2705,Z3884⟩,⟨(R Z616 u80 80),Z1968,(R u124 Z3033 124),(R Z616 u80 80)⟩,⟨Z1115,Z2170,Z3338,Z1115⟩⟩,⟨⟨Z180,(R u89 Z1381 89),Z2403,Z3726⟩,⟨Z345,Z1725,Z2795,Z3916⟩,⟨(R (R Z718 u80 80) u94 94),Z2020,(R Z3130 u57 57),(R (R Z718 u80 80) u94 94)⟩,⟨Z1173,(R u105 Z2212 105),Z3439,Z1173⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1230,Z2264,Z3519⟩,⟨Z251,(R u124 Z1440 124),(R u49 Z2524 49),Z3827⟩,⟨(R Z483 u9 9),Z1808,Z2832,(R Z483 u9 9)⟩,⟨(R Z934 u81 81),(R u40 Z2042 40),Z3234,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),Z1247,Z2343,Z3566⟩,⟨Z284,Z1517,(R u113 Z2616 113),Z3867⟩,⟨Z565,Z1900,(R u124 Z2984 124),Z565⟩,⟨(R Z1041 u116 116),(R u41 Z2127 41),Z3319,(R Z1041 u116 116)⟩⟩,⟨⟨Z153,(R u89 Z1318 89),(R Z2380 u109 109),Z3668⟩,⟨(R u15 Z314 15),Z1583,Z2743,Z3896⟩,⟨(R u15 Z621 15),(R (R Z1974 u104 104) u118 118),(R (R u124 Z3101 124) u128 128),(R u15 Z621 15)⟩,⟨Z1122,(R u41 Z2183 41),Z3347,Z1122⟩⟩,⟨⟨Z185,Z1399,Z2425,Z3759⟩,⟨Z382,Z1750,Z2803,Z382⟩,⟨(R (R u15 Z745 15) u16 16),(R Z2024 u104 104),Z3158,(R (R u15 Z745 15) u16 16)⟩,⟨Z1202,Z2230,Z3451,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1234,(R u124 Z2268 124),Z3525⟩,⟨Z261,(R u25 Z1464 25),(R u49 Z2531 49),Z3842⟩,⟨Z500,(R u40 Z1835 40),Z2840,Z500⟩,⟨Z968,(R u40 Z2046 40),Z3249,Z968⟩⟩,⟨⟨(R u65 Z117 65),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2349,Z3578⟩,⟨Z288,(R u15 Z1556 15),Z2638,Z3872⟩,⟨(R Z586 u16 16),Z1924,Z2999,(R Z586 u16 16)⟩,⟨Z1046,(R u105 Z2147 105),Z3325,Z1046⟩⟩,⟨⟨Z161,(R u25 Z1345 25),(R u15 Z2389 15),Z3691⟩,⟨Z319,Z1628,Z2749,Z3903⟩,⟨(R (R (R Z667 u73 73) u79 79) u109 109),(R u40 Z1986 40),Z3105,(R (R (R Z667 u73 73) u79 79) u109 109)⟩,⟨(R (R Z1145 u94 94) u118 118),(R u105 Z2198 105),Z3412,(R (R Z1145 u94 94) u118 118)⟩⟩,⟨⟨Z194,Z1411,(R u40 Z2446 40),Z3763⟩,⟨(R Z402 u104 104),Z1755,Z2815,(R Z402 u104 104)⟩,⟨Z883,(R Z2028 u104 104),Z3182,Z883⟩,⟨Z1207,Z2238,Z3460,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1239,Z2329,Z3540⟩,⟨Z265,Z1508,(R (R Z2574 u116 116) u118 118),Z3849⟩,⟨(R u15 Z517 15),(R Z1866 u104 104),(R (R (R Z2890 u104 104) u118 118) u128 128),(R u15 Z517 15)⟩,⟨Z989,(R u40 Z2050 40),Z3268,Z989⟩⟩,⟨⟨(R u65 Z128 65),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2369,Z3616⟩,⟨Z293,Z1562,(R Z2652 u60 60),Z3879⟩,⟨(R Z612 u80 80),Z1949,(R (R Z3023 u57 57) u60 60),(R Z612 u80 80)⟩,⟨Z1072,(R u105 Z2151 105),Z3330,Z1072⟩⟩,⟨⟨Z176,(R u89 Z1369 89),Z2396,Z3703⟩,⟨Z332,(R (R (R Z1655 u80 80) u94 94) u128 128),Z2754,Z3909⟩,⟨(R Z693 u16 16),Z2016,Z3114,(R Z693 u16 16)⟩,⟨Z1164,(R u105 Z2208 105),Z3430,Z1164⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z1429 124),(R (R (R Z2486 u80 80) u104 104) u128 128),Z3769⟩,⟨Z459,Z1765,Z2819,Z459⟩,⟨Z898,(R u40 Z2034 40),(R (R Z3207 u94 94) u128 128),Z898⟩,⟨Z1212,(R u124 Z2255 124),Z3465,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1219,Z2260,Z3510⟩,⟨(R u65 Z238 65),(R u124 Z1436 124),(R u113 Z2507 113),Z3794⟩,⟨Z475,Z1798,Z2827,Z475⟩,⟨Z922,(R u40 Z2039 40),Z3220,Z922⟩⟩,⟨⟨(R u1 Z99 1),Z1244,Z2339,Z3560⟩,⟨Z277,Z1514,(R u113 Z2612 113),Z3857⟩,⟨(R u15 Z530 15),Z1871,Z2965,(R u15 Z530 15)⟩,⟨Z1015,Z2117,Z3280,Z1015⟩⟩,⟨⟨Z147,Z1314,Z2375,Z3635⟩,⟨(R u15 Z305 15),Z1571,(R u113 Z2719 113),Z3885⟩,⟨(R Z617 u80 80),(R (R Z1971 u104 104) u118 118),(R Z3051 u121 121),(R Z617 u80 80)⟩,⟨Z1117,(R u41 Z2173 41),Z3339,Z1117⟩⟩,⟨⟨Z182,(R u89 Z1382 89),Z2413,Z3753⟩,⟨(R Z352 u79 79),Z1728,Z2796,(R Z352 u79 79)⟩,⟨(R Z719 u80 80),Z2021,(R Z3131 u57 57),(R Z719 u80 80)⟩,⟨Z1197,Z2221,Z3445,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1231,(R u124 Z2265 124),Z3521⟩,⟨Z255,Z1441,(R u49 Z2526 49),Z3828⟩,⟨(R Z484 u9 9),Z1809,Z2833,(R Z484 u9 9)⟩,⟨Z941,(R u40 Z2043 40),Z3235,Z941⟩⟩,⟨⟨Z113,Z1248,Z2344,Z3572⟩,⟨Z285,Z1518,(R u113 Z2617 113),Z3868⟩,⟨Z569,Z1901,(R u124 Z2985 124),Z569⟩,⟨Z1042,Z2143,Z3321,Z1042⟩⟩,⟨⟨Z156,(R u89 Z1323 89),Z2382,Z3672⟩,⟨(R u15 Z315 15),(R Z1605 u79 79),Z2744,Z3897⟩,⟨(R u15 Z622 15),(R (R Z1976 u104 104) u118 118),(R u124 (R Z3102 u116 116) 124),(R u15 Z622 15)⟩,⟨Z1133,(R u41 Z2184 41),Z3392,Z1133⟩⟩,⟨⟨Z186,Z1402,(R (R Z2434 u79 79) u109 109),Z3760⟩,⟨Z385,Z1751,Z2805,Z385⟩,⟨(R (R u15 Z747 15) u16 16),(R Z2025 u104 104),Z3179,(R (R u15 Z747 15) u16 16)⟩,⟨Z1203,Z2232,Z3452,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,(R u124 Z2269 124),Z3528⟩,⟨Z262,(R u25 Z1466 25),Z2548,Z3845⟩,⟨(R Z509 u73 73),(R u40 Z1836 40),(R u40 Z2852 40),(R Z509 u73 73)⟩,⟨(R Z984 u81 81),(R u40 Z2047 40),(R Z3258 u128 128),(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R u89 Z1272 89),Z2366,Z3613⟩,⟨Z289,Z1558,Z2641,Z3874⟩,⟨(R Z588 u16 16),(R u40 Z1936 40),Z3016,(R Z588 u16 16)⟩,⟨(R Z1067 u17 17),(R u105 Z2148 105),Z3326,(R Z1067 u17 17)⟩⟩,⟨⟨Z172,(R u25 Z1355 25),Z2390,Z3697⟩,⟨(R u15 Z320 15),(R Z1630 u16 16),Z2750,Z3904⟩,⟨(R (R (R Z670 u73 73) u79 79) u109 109),Z2003,Z3107,(R (R (R Z670 u73 73) u79 79) u109 109)⟩,⟨(R (R Z1147 u94 94) u118 118),(R u105 Z2199 105),Z3417,(R (R Z1147 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z1425,(R Z2458 u16 16),Z3764⟩,⟨(R (R Z403 u80 80) u104 104),Z1756,Z2816,(R (R Z403 u80 80) u104 104)⟩,⟨Z894,(R u40 Z2031 40),Z3183,Z894⟩,⟨Z1208,Z2241,Z3462,Z1208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1240,Z2331,Z3543⟩,⟨Z266,Z1509,Z2575,Z3852⟩,⟨(R u15 Z518 15),(R (R Z1867 u104 104) u116 116),(R (R (R (R Z2892 u104 104) u116 116) u118 118) u128 128),(R u15 Z518 15)⟩,⟨Z993,(R u40 Z2055 40),Z3272,Z993⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2370,Z3617⟩,⟨Z294,(R u15 Z1563 15),(R u49 Z2686 49),Z3880⟩,⟨(R Z613 u80 80),Z1955,(R u124 Z3030 124),(R Z613 u80 80)⟩,⟨Z1076,(R u105 Z2152 105),Z3331,Z1076⟩⟩,⟨⟨Z177,(R u89 Z1370 89),(R u15 Z2398 15),Z3704⟩,⟨Z333,(R (R (R Z1656 u80 80) u94 94) u128 128),Z2787,Z3910⟩,⟨(R Z694 u16 16),Z2017,Z3115,(R Z694 u16 16)⟩,⟨Z1169,(R u105 Z2209 105),Z3432,Z1169⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z1430 124),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3771⟩,⟨Z470,Z1774,Z2820,Z470⟩,⟨Z899,(R u40 Z2035 40),(R (R (R Z3208 u94 94) u118 118) u128 128),Z899⟩,⟨Z1213,Z2256,Z3467,Z1213⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p680450 ok680450)
