import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s699265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68726792233005) (lf 57349) (lf 57349)) (node (lf 17044376608779) (lf 3244331) (lf 17044376608779) (lf 17044376608779)) (lf 4094074901) (lf 12322920480632667160590)) (node (node (lf 40134926016521) (lf 8523800663) (lf 40134926016521) (lf 40134926016521)) (node (lf 999886538786652302) (lf 3539273) (lf 999886538786652302) (lf 999886538786652302)) (lf 8254890043) (lf 5839052823)) (node (node (lf 112709673787531) (lf 69827243532351) (lf 112709673787531) (lf 112709673787531)) (node (lf 10920940896786378440712) (lf 3244397) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 105015911243935) (lf 53332690034767)) (node (node (lf 9731956877) (lf 3326217) (lf 9731956877) (lf 9731956877)) (lf 34637770743847) (lf 118210990497927) (lf 7047274567))) (node (node (node (lf 4630683653) (lf 69826438291503) (lf 4630683653) (lf 4630683653)) (node (lf 1286173) (lf 3162419) (lf 1286173) (lf 1286173)) (lf 3825655831) (lf 13893181585)) (node (node (lf 110512261243017) (lf 958521) (lf 110512261243017) (lf 110512261243017)) (node (lf 10773348927599370608644) (lf 3490127) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 35738222026781) (lf 794697)) (node (node (lf 7527046286980976582794) (lf 140204578824415) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 3211639) (lf 1400875) (lf 1400875)) (lf 175926223028284) (lf 105785658228184424664186910)) (node (node (lf 46732801122309) (lf 3277077) (lf 46732801122309) (lf 46732801122309)) (lf 96218744414351) (lf 58829174317131) (lf 62129454243913))) (node (node (node (lf 1543577607) (lf 131407143362735) (lf 1543577607) (lf 1543577607)) (node (lf 121506572230797) (lf 3244349) (lf 121506572230797) (lf 121506572230797)) (lf 16577388711) (lf 1080987069697294480)) (node (node (lf 80396297311661228071944203) (lf 140204578791611) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 30239724216359) (lf 3244381) (lf 30239724216359) (lf 30239724216359)) (lf 95509714830349899919687708) (lf 1810525)) (node (node (lf 43432789794823) (lf 141304224555201) (lf 43432789794823) (lf 43432789794823)) (node (lf 129205167038635) (lf 3277179) (lf 129205167038635) (lf 129205167038635)) (lf 42336097181701) (lf 6510338141)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 59928551710789) (lf 7449976939))) (node (node (node (lf 13355835527) (lf 140753663541424) (lf 13355835527) (lf 13355835527)) (node (lf 10551816850382935736334) (lf 3547567) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 4362543129) (lf 14832804037)) (node (node (lf 42333143932939) (lf 14020088513050675347516) (lf 42333143932939) (lf 42333143932939)) (node (lf 127005875314855) (lf 3260771) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 68725718491165)) (node (node (lf 96217938911367) (lf 3326211) (lf 96217938911367) (lf 96217938911367)) (node (lf 59927477723149) (lf 1179664) (lf 59927477723149) (lf 59927477723149)) (lf 954875284611965060) (lf 7315726437)) (node (node (lf 963870386419851398) (lf 3227941) (lf 963870386419851398) (lf 963870386419851398)) (lf 8855301943827497320616) (lf 14832738445) (lf 1126030764498567338)))) (node (node (node (node (lf 1106053) (lf 62129856929871) (lf 1106053) (lf 1106053)) (node (lf 50029859659787) (lf 3375405) (lf 50029859659787) (lf 50029859659787)) (lf 7852171285) (lf 13893197967)) (node (node (lf 92918464454791) (lf 140204310323415) (lf 92918464454791) (lf 92918464454791)) (node (lf 8191210140077751713934) (lf 3260747) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 3959775259) (lf 16577650887)) (node (node (lf 86321394720901) (lf 14093884496544902529118) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 3375473) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 69825498701911)) (node (node (lf 9731940489) (lf 3178765) (lf 9731940489) (lf 9731940489)) (lf 61026049810447) (lf 4899528773) (lf 7449927719))) (node (node (node (lf 10000343173) (lf 140203907735787) (lf 10000343173) (lf 10000343173)) (node (lf 33537050976269) (lf 3309875) (lf 33537050976269) (lf 33537050976269)) (lf 7986470967) (lf 16174915785)) (node (node (lf 7379454317793767399556) (lf 69827377979499) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 99517145063557) (lf 3227987) (lf 99517145063557) (lf 99517145063557)) (lf 68723570860061) (lf 12691792315561036808216)) (node (node (lf 25839664226315) (lf 9445881521099733975230) (lf 25839664226315) (lf 25839664226315)) (node (lf 58827831877675) (lf 3309943) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 140202833862863)) (node (node (lf 86321931657349) (lf 3227927) (lf 86321931657349) (lf 86321931657349)) (lf 105015105872015) (lf 50033081278475) (lf 57731273269289))) (node (node (node (lf 2617368583) (lf 9372022478413690945710) (lf 2617368583) (lf 2617368583)) (node (lf 120956816408724) (lf 3211583) (lf 120956816408724) (lf 120956816408724)) (lf 35737953558569) (lf 185823505596500)) (node (node (lf 10403045515) (lf 2072701) (lf 10403045515) (lf 10403045515)) (node (lf 56628540153895) (lf 3318163) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 68725718605901)) (node (node (lf 87420906365067) (lf 1157564759124213952) (lf 87420906365067) (lf 87420906365067)) (node (lf 1053937981860438154) (lf 3391869) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 55530505150469) (lf 17248821471)) (node (node (lf 47832447049751) (lf 3391773) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 59929625468997) (lf 8255299691))) (node (node (node (lf 1122313) (lf 8389566517) (lf 1122313) (lf 1122313)) (node (lf 10551960982613777367054) (lf 3260741) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 101717107875993) (lf 14295802005)) (node (node (lf 42332338626565) (lf 141304224768245) (lf 42332338626565) (lf 42332338626565)) (node (lf 127005338427527) (lf 3424613) (lf 127005338427527) (lf 127005338427527)) (lf 96114251527134608856891438) (lf 123709890928797)) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11068532865973856059404) (lf 1376296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1630279) (lf 7315693637)) (node (node (lf 1677893641) (lf 3162407) (lf 1677893641) (lf 1677893641)) (lf 483381) (lf 52232104534087) (lf 68726792478797)))) (node (node (node (node (lf 1089541) (lf 62129856897071) (lf 1089541) (lf 1089541)) (node (lf 10404369013426501148682) (lf 3506477) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16443187381) (lf 16040714383)) (node (node (lf 84122371432581) (lf 139654554370230) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357437477) (lf 3391821) (lf 55528357437477) (lf 55528357437477)) (lf 12819325099) (lf 6510272585)) (node (node (lf 112710479126669) (lf 14093884494345342271550) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121808009) (lf 3482023) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751548574) (lf 69825364451407)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (lf 11142328842320922066958) (lf 4899512329) (lf 108203214782563847118569510))) (node (node (node (lf 11074117765) (lf 132507192058063) (lf 11074117765) (lf 11074117765)) (node (lf 10478020865789331144716) (lf 3522869) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12819308727) (lf 16175079625)) (node (node (lf 2885787659) (lf 68727731871803) (lf 2885787659) (lf 2885787659)) (node (lf 125906229502117) (lf 3178841) (lf 125906229502117) (lf 125906229502117)) (lf 35738221912093) (lf 6241869851)) (node (node (lf 43431850270727) (lf 141304359002353) (lf 43431850270727) (lf 43431850270727)) (node (lf 10994736881380318609451) (lf 3424633) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1153027620231119024) (lf 122609976598687)) (node (node (lf 117108257235077) (lf 3375385) (lf 117108257235077) (lf 117108257235077)) (lf 8781442908838841073806) (lf 12175328519692063694858) (lf 7047258185))) (node (node (node (lf 4765048839) (lf 1657386792662171752) (lf 4765048839) (lf 4765048839)) (node (lf 34636696870935) (lf 3326271) (lf 34636696870935) (lf 34636696870935)) (lf 3825655833) (lf 761941)) (node (node (lf 13624369291) (lf 68727732019293) (lf 13624369291) (lf 13624369291)) (node (lf 56628540137479) (lf 3440993) (lf 56628540137479) (lf 56628540137479)) (lf 69823350956087) (lf 68725987057749)) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538124898341) (lf 3506557) (lf 33538124898341) (lf 33538124898341)) (lf 11953940565911115702276) (lf 876645)) (node (node (lf 100615985504407) (lf 3522845) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 12249052438445024641036) (lf 8255266859))) (node (node (node (lf 22541666164743) (lf 139104664461525) (lf 22541666164743) (lf 22541666164743)) (node (lf 122606218076311) (lf 3227975) (lf 122606218076311) (lf 122606218076311)) (lf 106115288604825) (lf 778327)) (node (node (lf 24740957888517) (lf 140754468946140) (lf 24740957888517) (lf 24740957888517)) (node (lf 22542605918217) (lf 3424615) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 139103053717709)) (node (node (lf 9346855575561) (lf 3547567) (lf 9346855575561) (lf 9346855575561)) (node (lf 95119232770189) (lf 1638472) (lf 95119232770189) (lf 95119232770189)) (lf 56630687899719) (lf 6778560549)) (node (node (lf 101715094462601) (lf 3309863) (lf 101715094462601) (lf 101715094462601)) (lf 1532085) (lf 52232104534031) (lf 62129722662989)))) (node (node (node (node (lf 4630585349) (lf 69826438324303) (lf 4630585349) (lf 4630585349)) (node (lf 102815008776331) (lf 3440943) (lf 102815008776331) (lf 102815008776331)) (lf 1098979476296204436) (lf 16174932173)) (node (node (lf 110512261111941) (lf 974953) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528894341157) (lf 3539277) (lf 55528894341157) (lf 55528894341157)) (lf 16845856939) (lf 6510256201)) (node (node (lf 112711552835717) (lf 141304358985919) (lf 112711552835717) (lf 112711552835717)) (node (lf 792726454291169416) (lf 3228021) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738356260921) (lf 52232641437727)) (node (node (lf 46730922074117) (lf 3457297) (lf 46730922074117) (lf 46730922074117)) (lf 97318524510351) (lf 13490495625) (lf 16577781959))) (node (node (node (lf 13221798021) (lf 132507191861423) (lf 13221798021) (lf 13221798021)) (node (lf 85837127663780156267462668) (lf 3506487) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12819292327) (lf 1080987069697327304)) (node (node (lf 5033287691) (lf 13946306040904549089338) (lf 5033287691) (lf 5033287691)) (node (lf 1026915284316102788) (lf 3359067) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 68723570810925) (lf 8255135819)) (node (node (lf 25840603750411) (lf 141304358904001) (lf 25840603750411) (lf 25840603750411)) (node (lf 102816082665643) (lf 3162491) (lf 102816082665643) (lf 102816082665643)) (lf 140750441873584) (lf 1008928926440472734)) (node (node (lf 954862087250813060) (lf 3490073) (lf 954862087250813060) (lf 954862087250813060)) (lf 97318524526761) (lf 128656552321162) (lf 7584161833))) (node (node (node (lf 11208302727) (lf 202317723697256) (lf 11208302727) (lf 11208302727)) (node (lf 52231030431771) (lf 3440961) (lf 52231030431771) (lf 52231030431771)) (lf 3825639465) (lf 6241820741)) (node (node (lf 15944059559947) (lf 68727329366077) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617059377319) (lf 3539297) (lf 100617059377319) (lf 100617059377319)) (lf 34638576082975) (lf 68725987057693)) (node (node (lf 113811198713999) (lf 3260675) (lf 113811198713999) (lf 113811198713999)) (node (lf 59927477723179) (lf 3408255) (lf 59927477723179) (lf 59927477723179)) (lf 125908377215173) (lf 1925349)) (node (node (lf 100615985488007) (lf 3473695) (lf 100615985488007) (lf 100615985488007)) (lf 106114751733905) (lf 13758980293) (lf 16040943787))) (node (node (node (lf 40133315338245) (lf 138554908508340) (lf 40133315338245) (lf 40133315338245)) (node (lf 122606218043535) (lf 3375433) (lf 122606218043535) (lf 122606218043535)) (lf 1531963) (lf 6376054807)) (node (node (lf 80999653353768227677749252) (lf 69827243729007) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 3359083) (lf 57727112224777) (lf 57727112224777)) (lf 140200686117047) (lf 1135030266232471756)) (node (node (lf 149534722342924) (lf 3490055) (lf 149534722342924) (lf 149534722342924)) (node (lf 96768634470540) (lf 1966192) (lf 96768634470540) (lf 96768634470540)) (lf 12027736550504451858438) (lf 15369543845)) (node (node (lf 101165338640532) (lf 3424553) (lf 101165338640532) (lf 101165338640532)) (lf 4094107701) (lf 61028197523471) (lf 62129722466349))))) (node (node (node (node (node (lf 90117) (lf 110016824868412175078228012) (lf 90117) (lf 90117)) (node (lf 32437673631771) (lf 3260715) (lf 32437673631771) (lf 32437673631771)) (lf 7852236853) (lf 12322920488879339945998)) (node (node (lf 79791760533807327459983364) (lf 8523800631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 999903581552459926) (lf 3162443) (lf 999903581552459926) (lf 999903581552459926)) (lf 4228341803) (lf 14967038151)) (node (node (lf 95118293049483) (lf 69826975227967) (lf 95118293049483) (lf 95118293049483)) (node (lf 10920940896786378424328) (lf 3260781) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 140200551866543) (lf 69825498701915)) (node (node (lf 97316511015049) (lf 3358987) (lf 97316511015049) (lf 97316511015049)) (lf 25841409253391) (lf 127007486173319) (lf 7047274535))) (node (node (node (lf 4630814725) (lf 61029808201775) (lf 4630814725) (lf 4630814725)) (node (lf 15944730714125) (lf 3195187) (lf 15944730714125) (lf 15944730714125)) (lf 7986421815) (lf 16175079631)) (node (node (lf 7379382255801213173892) (lf 860217) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413531813) (lf 3539279) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311931) (lf 6510157849)) (node (node (lf 7527046286980976582788) (lf 140204578693311) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 32438747504683) (lf 3228023) (lf 32438747504683) (lf 32438747504683)) (lf 175926223028280) (lf 105785658223678075989245982)) (node (node (lf 10182981046451145187332) (lf 3293461) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 131403384971431) (lf 43435877294091) (lf 62129454243881))) (node (node (node (lf 2617319431) (lf 140203773255855) (lf 2617319431) (lf 2617319431)) (node (lf 121506572181645) (lf 3277117) (lf 121506572181645) (lf 121506572181645)) (lf 16577388695) (lf 712789)) (node (node (lf 9597722763) (lf 139654890217706) (lf 9597722763) (lf 9597722763)) (node (lf 25841275035655) (lf 3211615) (lf 25841275035655) (lf 25841275035655)) (lf 95509714816837451367415836) (lf 53332555817037)) (node (node (lf 43433863536647) (lf 141303419248833) (lf 43433863536647) (lf 43433863536647)) (node (lf 102816082649227) (lf 3309947) (lf 102816082649227) (lf 102816082649227)) (lf 55531042054213) (lf 193520556818524)) (node (node (lf 47830836387863) (lf 3293467) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 42336231399437) (lf 8255283307))) (node (node (node (lf 11208417415) (lf 2007157) (lf 11208417415) (lf 11208417415)) (node (lf 10551960965571011592206) (lf 3178821) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 3825541145) (lf 16443482325)) (node (node (lf 42334217674763) (lf 14020088513050675216444) (lf 42334217674763) (lf 42334217674763)) (node (lf 127004935774343) (lf 3309923) (lf 127004935774343) (lf 127004935774343)) (lf 69823216672799) (lf 105181121517887267174711324)) (node (node (lf 113810124955783) (lf 3350935) (lf 113810124955783) (lf 113810124955783)) (node (lf 11068316684945203691532) (lf 1245208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1026932878649892996) (lf 7047258181)) (node (node (lf 1253401) (lf 3260709) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 121509793800333) (lf 68727060930667)))) (node (node (node (node (lf 1138821) (lf 62129856929839) (lf 1138821) (lf 1138821)) (node (lf 10404368998033204142090) (lf 3391789) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 93091568025198314593222676) (lf 13893165199)) (node (node (lf 92919001325703) (lf 140204310323383) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351717) (lf 3293515) (lf 1351717) (lf 1351717)) (lf 8254873643) (lf 14430036119)) (node (node (lf 95117487743109) (lf 14093884496544902529086) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716705222823) (lf 3408241) (lf 101716705222823) (lf 101716705222823)) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 11879456909) (lf 3293453) (lf 11879456909) (lf 11879456909)) (lf 61027123585039) (lf 57729259987013) (lf 7986798663))) (node (node (node (lf 11074084997) (lf 132507192090831) (lf 11074084997) (lf 11074084997)) (node (lf 51129237020685) (lf 3326259) (lf 51129237020685) (lf 51129237020685)) (lf 3691307031) (lf 13758963857)) (node (node (lf 1138699) (lf 69827377979483) (lf 1138699) (lf 1138699)) (node (lf 125906229469349) (lf 3277139) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 6376104027)) (node (node (lf 43431850270731) (lf 9445881521099197104318) (lf 43431850270731) (lf 43431850270731)) (node (lf 58826892337163) (lf 3342711) (lf 58826892337163) (lf 58826892337163)) (lf 141300197744817) (lf 123710025097375)) (node (node (lf 99516339658901) (lf 3277079) (lf 99516339658901) (lf 99516339658901)) (lf 131403384938639) (lf 58829174300683) (lf 7584161893))) (node (node (node (lf 4764852231) (lf 1974385) (lf 4764852231) (lf 4764852231)) (node (lf 120956816408716) (lf 3244351) (lf 120956816408716) (lf 120956816408716)) (lf 35737953558553) (lf 1761493)) (node (node (lf 11476787339) (lf 68727732084845) (lf 11476787339) (lf 11476787339)) (node (lf 56627600613383) (lf 3342687) (lf 56627600613383) (lf 56627600613383)) (lf 69823350956091) (lf 51133398229021)) (node (node (lf 96216999387275) (lf 1157564758318907584) (lf 96216999387275) (lf 96216999387275)) (node (lf 1053944578930204810) (lf 3416479) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55531042021381) (lf 17248821469)) (node (node (lf 10256777044238889312262) (lf 3440925) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 132503030849681) (lf 51132458639373) (lf 7449960523))) (node (node (node (lf 13745036271623) (lf 7852564565) (lf 13745036271623) (lf 13745036271623)) (node (lf 86441664369572064459407374) (lf 3293509) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115288703145) (lf 16443416725)) (node (node (lf 24740957921293) (lf 141304224768221) (lf 24740957921293) (lf 24740957921293)) (node (lf 1035927981128999046) (lf 3506533) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 96114251527134608856891422) (lf 139103322218701)) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11068532865973856010252) (lf 1409068) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 47834058006599) (lf 7315693605)) (node (node (lf 10330428896601853558792) (lf 3211559) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 483383) (lf 61028197556295) (lf 68726792478765)))) (node (node (node (node (lf 872488965) (lf 69826572574799) (lf 872488965) (lf 872488965)) (node (lf 87421711769739) (lf 3522861) (lf 87421711769739) (lf 87421711769739)) (lf 12148056213) (lf 8781650092016033906830)) (node (node (lf 92918464454789) (lf 135805122822326) (lf 92918464454789) (lf 92918464454789)) (node (lf 29139809902597) (lf 3440973) (lf 29139809902597) (lf 29139809902597)) (lf 12819325083) (lf 794711)) (node (node (lf 112711552868493) (lf 141304358985975) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168319113) (lf 3506545) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588751483038) (lf 52232909873183)) (node (node (lf 15944596496389) (lf 3375377) (lf 15944596496389) (lf 15944596496389)) (lf 11142328850567594852366) (lf 12101532526851584983048) (lf 16577847527))) (node (node (node (lf 13221601413) (lf 132507192058031) (lf 13221601413) (lf 13221601413)) (node (lf 10478164980977407000588) (lf 3359031) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12416639143) (lf 15101141137)) (node (node (lf 5033271307) (lf 69827243630683) (lf 5033271307) (lf 5033271307)) (node (lf 125905692565637) (lf 3211609) (lf 125905692565637) (lf 125905692565637)) (lf 68723839311917) (lf 6376087627)) (node (node (lf 25840603766799) (lf 141304359002337) (lf 25840603766799) (lf 25840603766799)) (node (lf 10994736874783114616842) (lf 3449251) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 140750441922744) (lf 140202699579551)) (node (node (lf 117110136316053) (lf 3408153) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651726) (lf 113813212455051) (lf 7047258153))) (node (node (node (lf 79187223900077411688054791) (lf 1657386792662171752) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 52228882915351) (lf 3350935) (lf 52228882915351) (lf 52228882915351)) (lf 35737953542185) (lf 696389)) (node (node (lf 13624500363) (lf 68727732019261) (lf 13624500363) (lf 13624500363)) (node (lf 10846928735012546469894) (lf 3473761) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 35738356146207) (lf 53332555767837)) (node (node (lf 113809185431687) (lf 3195139) (lf 113809185431687) (lf 113809185431687)) (node (lf 24741897609229) (lf 3539325) (lf 24741897609229) (lf 24741897609229)) (lf 117111747322053) (lf 876647)) (node (node (lf 118208171548823) (lf 3359007) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 12249124496039062568972) (lf 7181262891))) (node (node (node (lf 40134925950983) (lf 139104664461493) (lf 40134925950983) (lf 40134925950983)) (node (lf 105014032031887) (lf 3260743) (lf 105014032031887) (lf 105014032031887)) (lf 864792845495992488) (lf 712775)) (node (node (lf 42333143932933) (lf 139105000128732) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112241189) (lf 3457383) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117051) (lf 121510330736797)) (node (node (lf 1224988445433233416) (lf 3358983) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 792728653582860428) (lf 1671244) (lf 792728653582860428) (lf 792728653582860428)) (lf 47833655336967) (lf 107598678076773038304034852)) (node (node (lf 101715094446217) (lf 3326247) (lf 101715094446217) (lf 101715094446217)) (lf 1532087) (lf 61028197556239) (lf 62129722662957)))) (node (node (node (node (lf 2483134469) (lf 69826438324271) (lf 2483134469) (lf 2483134469)) (node (lf 86871888846986) (lf 3457327) (lf 86871888846986) (lf 86871888846986)) (lf 1499191) (lf 13893214353)) (node (node (lf 92919001391241) (lf 7986815033) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357404677) (lf 3359055) (lf 55528357404677) (lf 55528357404677)) (lf 16845856923) (lf 794709)) (node (node (lf 112711552966797) (lf 141304358887647) (lf 112711552966797) (lf 112711552966797)) (node (lf 828755251310133384) (lf 3277173) (lf 828755251310133384) (lf 828755251310133384)) (lf 1441187619047702584) (lf 69825364418591)) (node (node (lf 29139004465157) (lf 3490065) (lf 29139004465157) (lf 29139004465157)) (lf 97318524477583) (lf 110514207752328) (lf 15503777959))) (node (node (node (lf 7231862348606289805445) (lf 140203773485231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10478164998020038557708) (lf 3473723) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12819292311) (lf 1008919579920498832)) (node (node (lf 2885902347) (lf 140204713140459) (lf 2885902347) (lf 2885902347)) (node (lf 1026919682362613892) (lf 3391835) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 68723570810909) (lf 6107521051)) (node (node (lf 43432789794827) (lf 141304358772929) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218878664843) (lf 3187075) (lf 96218878664843) (lf 96218878664843)) (lf 1613893) (lf 1144037465621381278)) (node (node (lf 954862087519248516) (lf 3522841) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751783085) (lf 128656686538890) (lf 62129453998121))) (node (node (node (lf 13355786375) (lf 17248952559) (lf 13355786375) (lf 13355786375)) (node (lf 34636696838159) (lf 3473729) (lf 34636696838159) (lf 34636696838159)) (lf 3825639449) (lf 7852433477)) (node (node (lf 24740152582155) (lf 68727329235005) (lf 24740152582155) (lf 24740152582155)) (node (lf 96218610196615) (lf 3162467) (lf 96218610196615) (lf 96218610196615)) (lf 69823216705583) (lf 68725718556749)) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403964941) (lf 3473791) (lf 59926403964941) (lf 59926403964941)) (lf 117111478853765) (lf 1925351)) (node (node (lf 118208171532423) (lf 3490079) (lf 118208171532423) (lf 118208171532423)) (lf 132504104607913) (lf 14832738507) (lf 16846250187))) (node (node (node (lf 40134925950981) (lf 134705476960436) (lf 40134925950981) (lf 40134925950981)) (node (lf 122608365592727) (lf 3408201) (lf 122608365592727) (lf 122608365592727)) (lf 4228358203) (lf 7986733143)) (node (node (lf 81000834017453136196747268) (lf 69827243728959) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10920724715757726105608) (lf 3391851) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691307167) (lf 1008927826794610844)) (node (node (lf 149534722342920) (lf 3178761) (lf 149534722342920) (lf 149534722342920)) (node (lf 95119165653132) (lf 2064508) (lf 95119165653132) (lf 95119165653132)) (lf 12027736550504854511622) (lf 134155788124324)) (node (node (lf 101165338640520) (lf 3457321) (lf 101165338640520) (lf 101165338640520)) (lf 3825639461) (lf 61029271330831) (lf 68726792429645))))) (node (node (node (node (node (lf 90119) (lf 1957999) (lf 90119) (lf 90119)) (node (lf 50029859676187) (lf 3309867) (lf 50029859676187) (lf 50029859676187)) (lf 3557072917) (lf 12322920488879339913230)) (node (node (lf 79791760605869319544422404) (lf 7986798647) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 999903581552459918) (lf 3195211) (lf 999903581552459918) (lf 999903581552459918)) (lf 4228341787) (lf 16577716439)) (node (node (lf 112710479093899) (lf 69826975096895) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318121824421) (lf 3244399) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 53332690034719)) (node (node (lf 9731956873) (lf 3391755) (lf 9731956873) (lf 9731956873)) (lf 34637770743823) (lf 1035945575865442438) (lf 7986864231))) (node (node (node (lf 78582687194285503361908741) (lf 69826438094895) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 33537051025421) (lf 3227955) (lf 33537051025421) (lf 33537051025421)) (lf 4228309031) (lf 15101190289)) (node (node (lf 7379454313395251101828) (lf 1693418338862825528) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95119098552453) (lf 3162451) (lf 95119098552453) (lf 95119098552453)) (lf 33539064438813) (lf 794649)) (node (node (lf 1171471) (lf 9445881521099734106334) (lf 1171471) (lf 1171471)) (node (lf 25841543503883) (lf 3252619) (lf 25841543503883) (lf 25841543503883)) (lf 175926223011896) (lf 140202833862871)) (node (node (lf 10182981059645553180693) (lf 3326229) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 131404458746027) (lf 58829979623499) (lf 7047274569))) (node (node (node (lf 4764803079) (lf 9372026984762366017742) (lf 4764803079) (lf 4764803079)) (node (lf 86321998758028) (lf 3309885) (lf 86321998758028) (lf 86321998758028)) (lf 9076653869361651826838) (lf 745557)) (node (node (lf 10403029131) (lf 138555311341754) (lf 10403029131) (lf 10403029131)) (node (lf 56628003282983) (lf 3244383) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 68725987057755)) (node (node (lf 43433863667727) (lf 1157564759124345056) (lf 43433863667727) (lf 43433863667727)) (node (lf 129205167055019) (lf 3342715) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715013) (lf 15101321437)) (node (node (lf 30238650327047) (lf 3326235) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 51132458688525) (lf 7315742795))) (node (node (node (lf 13356032135) (lf 8389566565) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613777399830) (lf 3195205) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115288719529) (lf 14832803989)) (node (node (lf 15944059559941) (lf 14020088513050138345532) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617059360903) (lf 3342691) (lf 100617059360903) (lf 100617059360903)) (lf 69823216607263) (lf 123709890928845)) (node (node (lf 113811198697607) (lf 3416479) (lf 113811198697607) (lf 113811198697607)) (node (lf 11068532865973856059428) (lf 1277980) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1026937276696404100) (lf 7047258149)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (lf 8855301943827497287824) (lf 990904631520952460) (lf 62129722712141)))) (node (node (node (node (lf 1138823) (lf 69826572574823) (lf 1138823) (lf 1138823)) (node (lf 10404369013426501156891) (lf 3440941) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416622757) (lf 16040845519)) (node (node (lf 110511187370119) (lf 140204310192311) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140078370853) (lf 3342667) (lf 29140078370853) (lf 29140078370853)) (lf 8254873627) (lf 16577650839)) (node (node (lf 112709673787525) (lf 14093884496544902398014) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121824393) (lf 3441009) (lf 97318121824393) (lf 97318121824393)) (lf 140200551768223) (lf 53332689936415)) (node (node (lf 11879456905) (lf 3326221) (lf 11879456905) (lf 11879456905)) (lf 11142112669538808283150) (lf 40136939708425) (lf 7986798631))) (node (node (node (lf 13221568645) (lf 132507192090799) (lf 13221568645) (lf 13221568645)) (node (lf 51131384569877) (lf 3391797) (lf 51131384569877) (lf 51131384569877)) (lf 7986405415) (lf 16175079629)) (node (node (lf 1006739467) (lf 69827377979451) (lf 1006739467) (lf 1006739467)) (node (lf 125905424130181) (lf 3293523) (lf 125905424130181) (lf 125905424130181)) (lf 35738221977629) (lf 6241869899)) (node (node (lf 17043571204103) (lf 9445881518900173848766) (lf 17043571204103) (lf 17043571204103)) (node (lf 32438747488267) (lf 3375481) (lf 32438747488267) (lf 32438747488267)) (lf 141300197695665) (lf 140202833862815)) (node (node (lf 117108525703317) (lf 3293463) (lf 117108525703317) (lf 117108525703317)) (lf 7010555477762724118670) (lf 12175328513094859710474) (lf 62129454227529))) (node (node (node (lf 2617434119) (lf 62129856946281) (lf 2617434119) (lf 2617434119)) (node (lf 120956816359564) (lf 3277119) (lf 120956816359564) (lf 120956816359564)) (lf 4362543159) (lf 1753300)) (node (node (lf 13624270987) (lf 68727732084829) (lf 13624270987) (lf 13624270987)) (node (lf 56628540203047) (lf 3375457) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 68725718605853)) (node (node (lf 113809185431691) (lf 1157563658807279808) (lf 113809185431691) (lf 113809185431691)) (node (lf 1053944579064422538) (lf 3441021) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 11953868503918762827780) (lf 140752589668572)) (node (node (lf 10256777044239291965446) (lf 3473693) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 106114751766697) (lf 59929625468941) (lf 7449960491))) (node (node (node (lf 22541129293831) (lf 68727329169461) (lf 22541129293831) (lf 22541129293831)) (node (lf 87421577519247) (lf 3342661) (lf 87421577519247) (lf 87421577519247)) (lf 106115288703129) (lf 1098999269653250196)) (node (node (lf 42333143965709) (lf 140754468946164) (lf 42333143965709) (lf 42333143965709)) (node (lf 1035927981531652230) (lf 3539301) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 96114251522628260181950494) (lf 123709890863261)) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390292645) (lf 1425454) (lf 97318390292645) (lf 97318390292645)) (lf 56630151028807) (lf 7852564549)) (node (node (lf 84122774184073) (lf 3227943) (lf 84122774184073) (lf 84122774184073)) (lf 168229171806260) (lf 43435743043599) (lf 59930564993069)))) (node (node (node (node (lf 1409359877) (lf 69826572574767) (lf 1409359877) (lf 1409359877)) (node (lf 102815008792731) (lf 3359023) (lf 102815008792731) (lf 102815008792731)) (lf 16443154597) (lf 13893214409)) (node (node (lf 92919001325701) (lf 974965) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894308389) (lf 3457357) (lf 55528894308389) (lf 55528894308389)) (lf 16845889723) (lf 712777)) (node (node (lf 95118293049477) (lf 141304358985967) (lf 95118293049477) (lf 95118293049477)) (node (lf 6789194545579406164104) (lf 3539313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 29139004497941) (lf 3408145) (lf 29139004497941) (lf 29139004497941)) (lf 11142328850567594819598) (lf 13490512069) (lf 16040911047))) (node (node (node (lf 11074183301) (lf 140203907735759) (lf 11074183301) (lf 11074183301)) (node (lf 10478164998020038606868) (lf 3424567) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12416639127) (lf 16174882961)) (node (node (lf 1812062219) (lf 13946306041455445884986) (lf 1812062219) (lf 1812062219)) (node (lf 810742502202318980) (lf 3277145) (lf 810742502202318980) (lf 810742502202318980)) (lf 68723839311901) (lf 8255168603)) (node (node (lf 43432789811215) (lf 141304359002305) (lf 43432789811215) (lf 43432789811215)) (node (lf 10994736881380184383498) (lf 3473785) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140750441922736) (lf 140202699514015)) (node (node (lf 117108525670533) (lf 3424537) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715618958) (lf 129206375243915) (lf 57731139051561))) (node (node (node (lf 9597689991) (lf 202317723713644) (lf 9597689991) (lf 9597689991)) (node (lf 34636696870927) (lf 3375425) (lf 34636696870927) (lf 34636696870927)) (lf 35737953542169) (lf 958549)) (node (node (lf 7453250302387237781643) (lf 68727731888189) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10847144912192706764806) (lf 3490145) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823350956079) (lf 68725987057741)) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403964965) (lf 3359103) (lf 59926403964965) (lf 59926403964965)) (lf 125907840344261) (lf 194620672491620)) (node (node (lf 118207768879239) (lf 3408159) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607917) (lf 12249124504285601153036) (lf 109412288176133265261412394))) (node (node (node (lf 13745036271621) (lf 139104664330421) (lf 13745036271621) (lf 13745036271621)) (node (lf 122606218076303) (lf 3293511) (lf 122606218076303) (lf 122606218076303)) (lf 864792845495992472) (lf 974935)) (node (node (lf 42334217674757) (lf 140754468896988) (lf 42334217674757) (lf 42334217674757)) (node (lf 57727112241161) (lf 3506535) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372719) (lf 139103053717661)) (node (node (lf 1224988445433233416) (lf 3383707) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 96768634470564) (lf 1687630) (lf 96768634470564) (lf 96768634470564)) (lf 56630687948871) (lf 16443547845)) (node (node (lf 828746454143238280) (lf 3375401) (lf 828746454143238280) (lf 828746454143238280)) (lf 12483739828) (lf 61029271330887) (lf 68727060930637)))) (node (node (node (node (lf 4630618117) (lf 61030076637231) (lf 4630618117) (lf 4630618117)) (node (lf 102265051635850) (lf 3506479) (lf 102265051635850) (lf 102265051635850)) (lf 4228325431) (lf 15101190345)) (node (node (lf 110511187435657) (lf 974905) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348923201055662084) (lf 3408207) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1126004372998013082) (lf 696393)) (node (node (lf 7526974222789667537028) (lf 140204578889967) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 828759099802173576) (lf 3309941) (lf 828759099802173576) (lf 828759099802173576)) (lf 1441187619047702584) (lf 69825364353055)) (node (node (lf 46731190509573) (lf 3522833) (lf 46731190509573) (lf 46731190509573)) (lf 131403519221903) (lf 1663051) (lf 1108016365720617126))) (node (node (node (lf 1105927) (lf 131407411798191) (lf 1105927) (lf 1105927)) (node (lf 86322065875085) (lf 3506491) (lf 86322065875085) (lf 86322065875085)) (lf 16577454263) (lf 1080977173958426768)) (node (node (lf 5033385995) (lf 140204713140411) (lf 5033385995) (lf 5033385995)) (node (lf 1026919682631049348) (lf 3473755) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 68723570745373) (lf 8255135771)) (node (node (lf 43433863536651) (lf 141304224686305) (lf 43433863536651) (lf 43433863536651)) (node (lf 129204361732267) (lf 3219847) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 1144036915261587614)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (lf 97318524526737) (lf 1679437) (lf 7047028777))) (node (node (node (lf 10134610055) (lf 16175194289) (lf 10134610055) (lf 10134610055)) (node (lf 52231030431767) (lf 3506497) (lf 52231030431767) (lf 52231030431767)) (lf 35737953443865) (lf 5704818709)) (node (node (lf 42332338626571) (lf 68726792364093) (lf 42332338626571) (lf 42332338626571)) (node (lf 127005338443943) (lf 3195235) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 51132995575837)) (node (node (lf 113810124955787) (lf 3293443) (lf 113810124955787) (lf 113810124955787)) (node (lf 59927477723173) (lf 3506559) (lf 59927477723173) (lf 59927477723173)) (lf 117111747289221) (lf 15705358564)) (node (node (lf 963857191877664902) (lf 3522847) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030800529) (lf 14832738501) (lf 16846250155))) (node (node (node (lf 22541666230281) (lf 2023543) (lf 22541666230281) (lf 22541666230281)) (node (lf 122608365592719) (lf 3424585) (lf 122608365592719) (lf 122608365592719)) (lf 4094124075) (lf 6376054807)) (node (node (lf 86321394720907) (lf 69827243663455) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940896786378440740) (lf 3457387) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 140200686117039) (lf 1135028616360984732)) (node (node (lf 149534722326536) (lf 3260681) (lf 149534722326536) (lf 149534722326536)) (node (lf 96768634421388) (lf 2080894) (lf 96768634421388) (lf 96768634421388)) (lf 118211393167559) (lf 1892455)) (node (node (lf 101165338624136) (lf 3506473) (lf 101165338624136) (lf 101165338624136)) (lf 3825639445) (lf 12322920488879339946054) (lf 68726792429613))))) (node (node (node (node (node (lf 141837671120900) (lf 69826572574827) (lf 141837671120900) (lf 141837671120900)) (node (lf 50031738724379) (lf 3326251) (lf 50031738724379) (lf 50031738724379)) (lf 7852171301) (lf 13893198023)) (node (node (lf 84122371432583) (lf 13798732086115580952630) (lf 84122371432583) (lf 84122371432583)) (node (lf 999903581552427150) (lf 3244363) (lf 999903581552427150) (lf 999903581552427150)) (lf 8254906427) (lf 14967038103)) (node (node (lf 112711552835723) (lf 69826438225983) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168335525) (lf 3285391) (lf 101716168335525) (lf 101716168335525)) (lf 105015642808479) (lf 53332690001999)) (node (node (lf 11879456911) (lf 3522827) (lf 11879456911) (lf 11879456911)) (lf 61027123585067) (lf 1646665) (lf 7449927751))) (node (node (node (lf 9463472261) (lf 110621361574202983892762670) (lf 9463472261) (lf 9463472261)) (node (lf 51129237069837) (lf 3277107) (lf 51129237069837) (lf 51129237069837)) (lf 4228309015) (lf 15101173961)) (node (node (lf 7379454317793767399558) (lf 2056315) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 125905692598437) (lf 3195219) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 598041)) (node (node (lf 17043571204107) (lf 9445881521099734106302) (lf 17043571204107) (lf 17043571204107)) (node (lf 58827026571307) (lf 3277175) (lf 58827026571307) (lf 58827026571307)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 10182981059645284720644) (lf 3211543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 131403384971407) (lf 58829040082955) (lf 7047274537))) (node (node (node (lf 1543626759) (lf 8855513644349823500462) (lf 1543626759) (lf 1543626759)) (node (lf 990878240020267148) (lf 3326269) (lf 990878240020267148) (lf 990878240020267148)) (lf 1515577) (lf 745559)) (node (node (lf 11476770955) (lf 139654822969530) (lf 11476770955) (lf 11476770955)) (node (lf 30239321546759) (lf 3293535) (lf 30239321546759) (lf 30239321546759)) (lf 35738356244527) (lf 53332555816989)) (node (node (lf 81605370723245044522893318) (lf 1157564759124345024) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 129204361715851) (lf 3375485) (lf 129204361715851) (lf 129204361715851)) (lf 55531042086981) (lf 141302345490653)) (node (node (lf 47830836371463) (lf 3375389) (lf 47830836371463) (lf 47830836371463)) (lf 106114751783057) (lf 59928551710733) (lf 7315742763))) (node (node (node (lf 7305658333200028598407) (lf 8389566549) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551960982613777399822) (lf 3227973) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115288719513) (lf 16443416773)) (node (node (lf 24740152582149) (lf 14020088509751603462204) (lf 24740152582149) (lf 24740152582149)) (node (lf 127005875364007) (lf 3391845) (lf 127005875364007) (lf 127005875364007)) (lf 96111964126363120197550110) (lf 139103322218709)) (node (node (lf 113811198828687) (lf 3424517) (lf 113811198828687) (lf 113811198828687)) (node (lf 11068532857727317475340) (lf 1294366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1026937276964839556) (lf 7852630117)) (node (node (lf 3825410071) (lf 3326245) (lf 3825410071) (lf 3825410071)) (lf 450613) (lf 1695823) (lf 62129722712109)))) (node (node (node (node (lf 9262121092) (lf 62129856897103) (lf 9262121092) (lf 9262121092)) (node (lf 10404369013426366930954) (lf 3457325) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12416622741) (lf 14966972559)) (node (node (lf 110512261111943) (lf 139654554501334) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741763391493) (lf 3375437) (lf 24741763391493) (lf 24741763391493)) (lf 94905178124558541550600218) (lf 1108007568553853078)) (node (node (lf 95118293082253) (lf 14093884496544365527102) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716705222821) (lf 3457393) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548590) (lf 69825498701855)) (node (node (lf 792713258540826760) (lf 3211535) (lf 792713258540826760) (lf 792713258540826760)) (lf 11142328850567594852390) (lf 4899528713) (lf 6912794663))) (node (node (node (lf 10000375941) (lf 140203907735783) (lf 10000375941) (lf 10000375941)) (node (lf 51131384569869) (lf 3506485) (lf 51131384569869) (lf 51131384569869)) (lf 93696104730989123407757334) (lf 15101173905)) (node (node (lf 1812045835) (lf 68727732002907) (lf 1812045835) (lf 1812045835)) (node (lf 99517413499013) (lf 3342675) (lf 99517413499013) (lf 99517413499013)) (lf 68723839311925) (lf 8255152219)) (node (node (lf 25839664226311) (lf 9408965512754617893054) (lf 25839664226311) (lf 25839664226311)) (node (lf 10994520702001000833034) (lf 3408249) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 106115624272048) (lf 140202699579599)) (node (node (lf 99516071190661) (lf 3326231) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715651750) (lf 12175328519691929477130) (lf 62129454227497))) (node (node (node (lf 4764917767) (lf 1657386792662171752) (lf 4764917767) (lf 4764917767)) (node (lf 1302559) (lf 3309887) (lf 1302559) (lf 1302559)) (lf 3825655849) (lf 1744981)) (node (node (lf 11476885643) (lf 68727732084797) (lf 11476885643) (lf 11476885643)) (node (lf 56628003266567) (lf 3408225) (lf 56628003266567) (lf 56628003266567)) (lf 35738356211743) (lf 53332555767885)) (node (node (lf 87420906365063) (lf 3162371) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417261) (lf 3473789) (lf 1417261) (lf 1417261)) (lf 11953940565910847266820) (lf 843877)) (node (node (lf 87421443301511) (lf 3490077) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 12249124504285601153092) (lf 8255266891))) (node (node (node (lf 40133315338247) (lf 13724936101521842143284) (lf 40133315338247) (lf 40133315338247)) (node (lf 105014032031895) (lf 3211591) (lf 105014032031895) (lf 105014032031895)) (lf 101716973658265) (lf 1761367)) (node (node (lf 42334217707533) (lf 1153060609606975708) (lf 42334217707533) (lf 42334217707533)) (node (lf 1384489) (lf 3359079) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 139103322218653)) (node (node (lf 1187857) (lf 3522821) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1572928) (lf 97318390292621) (lf 97318390292621)) (lf 43435608825863) (lf 7852564517)) (node (node (lf 101715094462613) (lf 3260711) (lf 101715094462613) (lf 101715094462613)) (lf 1499317) (lf 61029271330891) (lf 68727060930661)))) (node (node (node (node (lf 2483101701) (lf 62129856700463) (lf 2483101701) (lf 2483101701)) (node (lf 102814874558603) (lf 3408175) (lf 102814874558603) (lf 102814874558603)) (lf 16443154581) (lf 15101190349)) (node (node (lf 110511187370117) (lf 7986913337) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528088969221) (lf 3490125) (lf 55528088969221) (lf 55528088969221)) (lf 12550758555) (lf 712729)) (node (node (lf 112710479093893) (lf 141304358985951) (lf 112710479093893) (lf 112710479093893)) (node (lf 828759099802173604) (lf 3178869) (lf 828759099802173604) (lf 828759099802173604)) (lf 1581121) (lf 69825364418639)) (node (node (lf 46731190542357) (lf 3440913) (lf 46731190542357) (lf 46731190542357)) (lf 91277957943849737030778894) (lf 13490512009) (lf 16040911015))) (node (node (node (lf 13221666949) (lf 140203907735727) (lf 13221666949) (lf 13221666949)) (node (lf 10478164998020038606860) (lf 3473719) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16577405111) (lf 16175079569)) (node (node (lf 2885804043) (lf 13946297033705294348346) (lf 2885804043) (lf 2885804043)) (node (lf 1026919682631073957) (lf 3342681) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33538661785629) (lf 6376087579)) (node (node (lf 43433863553039) (lf 141304358904033) (lf 43433863553039) (lf 43433863553039)) (node (lf 10994736881380318601226) (lf 3539321) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1153027620231119024) (lf 1144037465621446862)) (node (node (lf 117110136283269) (lf 3473689) (lf 117110136283269) (lf 117110136283269)) (lf 8781505959233624260750) (lf 128656686547147) (lf 7584161865))) (node (node (node (lf 10134560903) (lf 202317723713640) (lf 10134560903) (lf 10134560903)) (node (lf 52228882915343) (lf 3408193) (lf 52228882915343) (lf 52228882915343)) (lf 4362543157) (lf 696341)) (node (node (lf 1155085) (lf 68727329366109) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 3514795) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 69823350956063) (lf 53332555702301)) (node (node (lf 113810124972175) (lf 3227907) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538124898317) (lf 3383707) (lf 33538124898317) (lf 33538124898317)) (lf 112713432342661) (lf 1892581)) (node (node (lf 118209782161559) (lf 3440927) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833297) (lf 12249124504285601103884) (lf 16846282987))) (node (node (node (lf 22541129293829) (lf 138554908639412) (lf 22541129293829) (lf 22541129293829)) (node (lf 122608365592731) (lf 3342663) (lf 122608365592731) (lf 122608365592731)) (lf 833265998702641304) (lf 712727)) (node (node (lf 42334217805837) (lf 2089087) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999397) (lf 3539303) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372703) (lf 139103053652125)) (node (node (lf 1224988445433233416) (lf 3424519) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 792728653582860428) (lf 1835104) (lf 792728653582860428) (lf 792728653582860428)) (lf 56630151012359) (lf 16443547813)) (node (node (lf 84122707067016) (lf 3408169) (lf 84122707067016) (lf 84122707067016)) (lf 1482805) (lf 52232104501263) (lf 68727060930605)))) (node (node (node (node (lf 2483200005) (lf 69826438291535) (lf 2483200005) (lf 2483200005)) (node (lf 102265185853578) (lf 3522863) (lf 102265185853578) (lf 102265185853578)) (lf 3825655847) (lf 16174932169)) (node (node (lf 110512261177481) (lf 958569) (lf 110512261177481) (lf 110512261177481)) (node (lf 10773348927599102173188) (lf 3457359) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 35738222026797) (lf 696345)) (node (node (lf 7527046280383705464964) (lf 140204578889919) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828759099802157192) (lf 3342709) (lf 828759099802157192) (lf 828759099802157192)) (lf 1441187619047702584) (lf 105784551419033653416149022)) (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (lf 105015105904807) (lf 50033081294923) (lf 7584161895))) (node (node (node (lf 1006706695) (lf 140203773452463) (lf 1006706695) (lf 1006706695)) (node (lf 121506572230805) (lf 3178813) (lf 121506572230805) (lf 121506572230805)) (lf 12282290327) (lf 1080987069697327248)) (node (node (lf 5033517067) (lf 139105067163835) (lf 5033517067) (lf 5033517067)) (node (lf 1368103) (lf 3490139) (lf 1368103) (lf 1368103)) (lf 95507501207548606221221916) (lf 104576584825608357357895706)) (node (node (lf 25840603750407) (lf 141304224686273) (lf 25840603750407) (lf 25840603750407)) (node (lf 102815948431499) (lf 3244411) (lf 102815948431499) (lf 102815948431499)) (lf 55530505183301) (lf 1843297)) (node (node (lf 17044108140551) (lf 3244315) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849709) (lf 51132458688581) (lf 1925227))) (node (node (node (lf 11208351879) (lf 17248952497) (lf 11208351879) (lf 11208351879)) (node (lf 52231030431759) (lf 3522881) (lf 52231030431759) (lf 52231030431759)) (lf 4362543145) (lf 7852433429)) (node (node (lf 24740957888523) (lf 14020088513050675347548) (lf 24740957888523) (lf 24740957888523)) (node (lf 100616656707719) (lf 3228003) (lf 100616656707719) (lf 100616656707719)) (lf 34638307647519) (lf 68725718556701)) (node (node (lf 113811198697611) (lf 3318163) (lf 113811198697611) (lf 113811198697611)) (node (lf 59926403915789) (lf 3539327) (lf 59926403915789) (lf 59926403915789)) (lf 125908377182341) (lf 1876069)) (node (node (lf 963870386017198214) (lf 3178789) (lf 963870386017198214) (lf 963870386017198214)) (lf 132504104607889) (lf 13758931085) (lf 15772246187))) (node (node (node (lf 40133852274697) (lf 8523800679) (lf 40133852274697) (lf 40133852274697)) (node (lf 855771350710796430) (lf 3457353) (lf 855771350710796430) (lf 855771350710796430)) (lf 4094124059) (lf 7986667591)) (node (node (lf 95117487743115) (lf 69827243663423) (lf 95117487743115) (lf 95117487743115)) (node (lf 10920940888539839889416) (lf 3178861) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 140200686117023) (lf 1826911)) (node (node (lf 79724190736521) (lf 3293449) (lf 79724190736521) (lf 79724190736521)) (lf 1433647) (lf 127008023060679) (lf 7449944167)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (lf 4094074917) (lf 12322848423038629232654) (lf 59930162339885))))))
set_option maxRecDepth 524288 in
private def p699265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342e0be8997133225a44b589f91662296c1808303114a148c292878d09aa132c1ff82d707da27ac59e8a229a1307e40fe80571a0f009c0074d05888e117c2308b6916c607f4681c08b012a003a680c8f716ce18dc3118b6116ea1cf438e81350e9a250c5b784d702f2264c4cc897512d6274c52d82690a4606f4223846119ff07e45b14cfd8b3e1684652c6490eaa32945554cfb8a7616fc336886311cd24ae396892a99f3205c4294cf792562df267ac4b50a4930be4cd8c2f0a4533ce06b80ef19e30df45b54cef896223c45b587dd06e933b640084b906d533ae16084e1072933a619184db0725339e388859f0c0533965e188bb11121d72671cb6919c314e429a84f11731337e570875499bb2b7c3aa472b8e562dd266dc56b0c09336623683f499af13c410a828299ab167c2d18bba8a6f13dc29b4cd383f200a40d681b3014a003402a8cce99a313c42994ccf843a0fd427b827e999b1bc43264ccb8e1e135c1334cc988c22dba663c08d012e003a662c95f1345330e2bd800714de2cf44a94cc1832232fe0fe8b62997b193c3264cbb810205ea515ca2b0c92258c5574cb9944e0fb265bc007028e254c59e898e996b0f1461f4c7d96d22d8c0508c7c99430f4419d882d10663282496c92d16f932ce5cd83ec996320144098c8b0a1a2df2657c2190939024e0a48092995b20f45b649dd92e227724b0c00712c62582655c95514dd32a628383f4994f0fb43aa8a27194b2c1c5704ba39746288253fc96b14fd328e2868735050d2e6e0038b9b144d0ece1d98b6c99431d7415383768887110c0ef4c9f8426091a64ec81710ad326e04d8ae38786324a493c92716f925764ae8ac915c52546003894f12a2267c32b81a69723135c2698b909933276464bcb11153d32563868266992705540c74c3b91c630ec4734c91966629f2647c0d7191b09345b24c7b96de118463d4c8b87720ed41d982d906720fd2644c00718c6298a643c2a70eb931ee5bb844703222d8c63d8c7d014207f2642c06f190704c40bd4c81898e132c5c8cb9116d9186630c8b7498ff1c2c4884c7d8d422dc263dcb6f08be2da263ccbe114a931de0bd8c7598261d0a615cc2b034d31ce623899298e30fb4637c963145531b61328267008e001c4a7895312a225544cf89a7034e190c0e54c6b8cae1a4c5524c6988f20fd2552caa5034d319e5ab8a9a98cb001c4c48c639676253a33cc6790395317638784d718ba1d0a630cbdd10a9317e4098856867b0cf45b64c5d972609925ebc08717ad2e2640a88548127053c00740898112024a494c92912561e4c5c44c5b872a215462cca1516ae2c2262bc3c707be0f645b68b7916d2205462ac7b910a1314e3c782d498a305ec1c98c4f97f6264a4dccad71371313656489c2989704d40bd4c498c622dc2623cb5713a531164ba8992986b083c61a864898872da416c8b6c906b201441a860316e93106161838c92af255c0034c3f906e218261ec17b17ca146a27cc4f309f20fd261dc7c3117130ce003820f1866255a61cc82b10621d724e2c96313892b0651f84c28dc72b043714c37964a2aa2414c82f105130d65548c33964a26fa59ccb3b167130c63a18beb0a4530be56b8a5c8c6b18d45b84c2d94420fb25eacbd50a4930ae4d089db9736001a4b6c96d13b530a626781c504d12a96324899f16762a92613c1f7086a07f2612c833105a1d72611c0a116d12b0e59e8ac298432f942904c1f8a4a30765f38858983723dc39b4c198a42305e5f2817a982b1a34342828298272b4c608cb111331303e0bd8c0d8a4a2f965f2899898172b642908a5f92e2297a4fdcb1113f530264a88aa50c91301e43483ec980b1fe4601c85518032f743a1482990521d725ffc97516aa243a5fec393159a2fee5ab8a148127024c0074bf9937e2c945124bf78c961be25fac74317ba21625f9cb11161d2fc65ba883516f12fbe20488e697ab2f544734bed83f207f402b81e097d7297456acad715a92fa62908be7961e2f965888a5a936b2ccc4da422384462d940ff819101ae09124ffc97113fd2f8e5a38be196ae2d525efcb4b16912f765878b1115a52f6e4948b7c97b31bfc385828502ae2dd25ebc091001d2f565a48b4b14ad2f4e04d8b6897a315bc2ff49bd937a2cec4cf4bcf896a08c25e6c7bb10b12f2e25a8520979310dc2188928978f0dcc5b54bb9900a204c5dc83b28a13140c2844bc5970216ec06983b697871b9c3264bc18e52210c4954bbf89622edc1508a211676277a5dec503117a24a20f2c1bd032207940fac1f516c5142628483f4832f064c0cb8b9c9777150429e8b9d800e2e743244bb982b22dd25dbc4ad09420fb20a5c1510296003a41fc83b107e1d725dac003002e0dac1b187e7066d2ece1b48bb1939a283e5888a0e975f00ec00744fd89fa2db25d6c5d7159e2eae5a58a9097530c841b44ba795c61d525d2c32307252e8e59d8b1697431d9c3b7836a973f001c4af895c973b2aac5cdcb0712b124964928b7c9733119423583f4972f20b45b64b95969627225c9c9d316ae2b325c8c83716f92e3e36386d30c912e3607f833b06ed2e2e133804703952e2622181d311252e1e335841710f52e1617082a307e90b765b482dd16d90c6e18d8b688c0f181c2f24b8396d22dac153837c970303342dd46098c1217925bfc7f910b1) (q (ReplayFast.packedGroup 6 0x2d945b080ed07a201a45b18ac306fa0a9c4308c251a5e2db25e7c1d103f219ac47a453788ca14da561c027179e0472390c6490e422b0c5534ccf8ff632a629f85d6988b11846854bcf801a028a13ec63104fa18dc05349598c922aac58381bf12b2001a4e9c56d0ad625a467e8a9d175617524b4c6031a3a18121dac27904f60ed24afc53908da13e429a43bf8b46167c2b58b9c84fb18dc5b0827716ca18b45b980ed0c462dd43a686ff16e22da4327806913a62d9c3968b7d04fa2dbc0be899312ea285454d8969077e2db409b882519d61814301856b0b3e1924556895f14522edc22f8d3692d32d840348b6501da2dbc0be899912d6296c4cb896913f226544b289c916e231146698ccf032219ac0f68ca903fe126c5e788ef91de2dea667c5891a1207e40e78ccf0149334e5b0806916ca03b40be899912d6296c2c4821d1952073c0f680a51a12333e015837c99532da40fc8029014a015422f827f098a148a622cb6f16d2111c67a8b7b11ea104423987bd07e60c0c292828b19de231c478427d8b120f5429a827d04f613c4667846d19a5274e5b080ed0c962dd437f8b710c9e01a412781350e7a30fc4e98b6f07aa21824e9cb6116e22da4327806913a530fe40288290ebe348a4e9c6ff0f7a274c5b683bf187d2b865158bb6953f12d453ec45f0a49274e09a817b132e25a44fc899312ea274c2698d1104d2081433b8649155a257c514845f187a0c041608bb6929f0ed45b645f7929e001a2c4c00b001a029213bc6231aae162413b85f7047a19b24f9cb6d12ab140465445f78c622dc46aa824884ef2dd431885890bee23d45bd8d570236009c31b8d3f0c9e19a42b1875f0ef227cc13b8249043e125c1ba42778bee355c08d80270c62158c32786370b1223d45bd8b750cd21d7c4f988610eb21d5c3a6872d10920dfc124827712aa29ee29a8b6e92ab16242fb88f516f61d343968b7d0dfe355c08d80270c62158c32786370cd21d7c4f98861100a1de429d8b7316e234fc0078057007a035c0ff8375064229ec6958d1f00d2340c0fc8b69088e1a544aa864894f72d840348a9e93e72d8408d8b7316e2035c03483d5077e2dbc5b681370e9a09240bb86ff03fe264c4ba89d31a222d9c3968b7d104a344a4adc51f17ca05d22fbc93716fa24f45bd8d3f1aae009c0078057007a046c5b980d71a8e16243278069190e06b40468d03049219b45b88b6903fe14ec2b187790c462dd434a85f71a66347c32445f78ebe1ef431b8b6112862dbc12481ff1a0a24dc5be893d16f6193c3258aab12b62b843a4885f1a020a1c4f98375098a0dfc1908c451a5a05dc2f885f70b2629ec53e896512d22a4452c85d30ba2237428e4d2d932a265c4b28969152229f42c9856d0bd21d543f485d2988b2aac4ad8ae11a82349c4aa8b5f180f05dc596c97113392a7e6898c4502ed25563de8aab155a256c4af8ae1145225546938b5516b22d6c4ba896512d629e457d8a9f165a164a4aac4d10996301c4aa4c878c6234b2596c5ed165920b61e883b1105a20cc64383749aaf18c45b8824d1aab06b46954d538a0e2db26a8c137181d353e2698c2f1895026604c808f001d35361f783f30862322c1a64d4b87622db26a4ca5b0a4933264a18cc8876f0edc5b64d1395362ae4302856d0ad6344a1bbc377074e21826a3cd3f00aa003c0148027049934fe0818d3f0495351643288e69a87003400580a308d2029269fc62d001a002c2c48d3f0cda06b43188637014534fe081800d001618c431b8563014a0a9c69f4d419032207c3aa4d3f8016003406780a507a20dda66fc95b19bd02a66398266814f02a400480a68b131624335824c9a7b19244d38d3b967a2a9a689ccfd0c06344c40c8ca492bb1d544ae80069a73147c63c8d269a6f04dc26a8c3c9a6b1b2445588e29a671c4438b864899f7170467d4d31826a1c746914d2f96fa118426a8d0a90ef1ddc20a893d10ed27d620a82ba8b1316240138103001e043c4fa808f1a5b2dc4695c6a716c527ce3ac8375092e0d324b1c96313e534a65118b3d134d349e4878911115222ac692c88110fe3292691c175132625d454d86050c0615b468ec56b19f9346e19c83ac9a1730bc0be49f58c6202a22c4c0270206003c0878b6102362dcc06b866b00d2022c0468b711a1210442238b69001e00f44318589128624dc5b7847316fa1ef420d8d0a8b1319ac12481ff08222da4007803d10c61d3431186ff16ea16241ea83bf02fa2dbc5b68993026e25d44e989f5042a2d9c688c4d304cd27d622383f5043e106c3968b7d0f7a342a2c4c74d0dfe188c335824903fe1044223800f007a27d410f872d0b1127d620883f3092614d4239458987ea106c5b4858910ee0aec47883750fba231a2c4cb7d16ea218c32787570eb21d7c688877716f621841ba880510920c841bf89550b12168c68e49558f7a1a5468f8649154e2aac4aa895b13d62b844fa897515362be45968cfd10fe15b44528d1b0b252cb62fe856d0eaa22a43f487d493eb27d459683011a4322943c682d69a3f167c3648d130ba22ae45ab8a8e9a3b1a542c4859f1775346e53f8b348b1316246898d170256346634a8bba9a2f180c68ac177188a2a6a689c8ab0d921afa2c4cabb12ca2a742c485fc9a2321c449e88f49a1f0fb419a8a25164a2802686c3bf16f1) (ReplayFast.packedGroup 6 0x1bc65b986f116f51b965b986e516ed1d1e3a38b768e971d2c5bb45e18bc22dca375cb7316ee1bac5bd46fb844216f439f86fa8ddb2dcc5b286ed16ed1be6464873f0b7a1be2397cb7d0e5e2dd2392cb7d0e4a2dda399cb7d0e662d9a3a2c74516ed1ce639f824f0bce1ce239dc5e70e7e23dc127873a92931cfc2f38c1a8e632d9c3988b748e6b2dd45be873516cd09e613c8b668e5b2ddc5be872d16cd1cae5bb872b16cd1c9e5b3872716ed251e5b68b61171a2daa430c86116f11bf646482210b7a1bf2420c8c90a2e23dc4258946907b232447b85170e7e25221e4cb6d16de0f245bc43c187822dba1e3cb6f16c20f1c5b643db96de2de41ed8b6887bf2de45b083df16dd1cde41e88410eb9093639b8286821f2d840878b6a83ef06ac1f886f510ea0924126866d018a156c663800f043e073c0fb4b3196662cc26b2c7f70ff21bde5bd86f716e50a0e14181fb050e03246634d6382fa05e403e813707832da41e08b6c9ac322f40bf85329abf10140d34d5d826a05e26adc13719d1345668a86049ab3220443f8d3b8af2192469d8a6e85b3074416c8469088907f623781ab03f9355e43388651a49272611a81eb13922d2c4d94d55858a0b0c4ae4d4790a2259458a8ceb12e325c450f4d4589ae350e09a871d04d135060fb8b629a7f215c69bc1791a672c4c698cad7133534be11b823501ca03640ca8cb29693347c452845b0d3e28aa4b2c851161625945a48d2d91ca239c695c8ad1156347e43388691455341e0618d069a3b1b94326427f9a36018c13f4a2b94560fb268dc27f050a1a1c0ef4cd9826613946284c878daa1d0a4b5c3f5092214ba424cc59072518de19c84ef075d18c602a80cb001d188e18e831700560af229ac36906d60c8c193828d0522329a21fc45f0a450dce22f8d0a83f331d40be417f88ce3362053c27f16cd026e325806901362f0c37286e90cca2dec5b98b650c6218dc311874b16c205fc2c480a7087e0dcc015800f00ae016402a81f9088e103461f87570eb2218429a8b6f096a2f3a29ac95f08ce21241fa84ef1a3510fe31b817f16d2026c3728b730dd22d945b080ed0c962f0c5bd806907aa2dbc25a837782fa26644b58a5b14f90dce04d86e50dd218dc318817f0b120df4053874b16ca192c5e18b7b06ee12d41b98b6f0a72119c236853509220fd21bec02702390dde318863702fe029c2c4809b0dca2dcc3748b6516c21d2c332806906ee34241be4377888e2f3c5b7846708da0fd429a849106e905fe31b863107a2321c681817f1a860c4c23783f5067e0dd20bfc09b0cc61d2c6438d030dd22d9431b8b6107a21b945b980ed0c9618c43118b7516e21d145e18b7b0cca01a40fc853916de12d467d817f054e10fc0e883f51a022db41bb8b7d1052218221fc6c10c9e2d9c09a8175132a25945a4827710c220144148d3116f905fe04d86630cca1d2c6438cfb0c962f0c5bd83d10a722dbc3748b65096a07e4681863716c21d14372817f17da10fc18b417f96e62d94076806903a20fd410c833f06e605fc1428d13898a25d2680c15b043214041424cfb85461062677c4c509a6338668d8b6c99a714e45cc84f30a6926ee4b889ba92b3080c1008cb28387070c4ac4aab9556192261fc40d05750a061408b6698470a0c5b34c0d89ae2f2a13ecc2316c509de3fd8d44813718b413e894316de026c5b4845f04ee2d9449e8b7b096a01a45b98bcf17f318dc5b04bcf81da2b0e606817c82ff009c061817f023925d6610817c92ab2cb40be48778d9a081411b409b81361cf63118b74887b10f43ce409b8136321a283c8e507632a545888b4e814322a44558ca4813709dc5b2827d127a2dec3168b7307a2250c5b784b5126e2df403480a11a06026c04a8b6101da0ddc5b6833b10b6141c0ba812507620c241ba450786762dcc5b2893d16f61b841e8894316de12d44ca8965139208ec0c8850706e9158e1f68bf90421141e43b82a70ac619b21bbc4d5026e30840ba427d84ee2d9413e863116e20f44327864b00d218dc311862d16c22dd45b980ed0e9a1bfc1bb8b670e7a04d461f886086ef09dc5b2827d07a218dc5b0874d0dfe18b45b980ed0c462dd43188b7100d21cb45be837719c22dbc2838cd31a0602ac5e78175132625d45aa895516f62b0c47883f5114e12641ba83790612030c43083ad100a2db454dc4d5121d25560768175132a25945a489c9132625d454d864f0dc212d411d819119de14ec67d866d0bfe218c2b7856b12a933be0ba899512ca2a442eb87fb1a4620144304bcf824a04dc5b6833b06ea0c241d649559a6a2eea283c3d119c22dbc13d8b7316ca2d8407680690a0e2db44aa8cd308de06cc0fc4ac390ea23d2283c517098a0dfc09b850f02ea12544cc88f112d62dec52d8bca86ef1d343968b7d04ee2d9413e863716c21bfc3168b7301da188c5ba863116e20bbc327806908360ddc262850716da04dc41281751a46345c4c9874f0b3e25d450a8a9b072a18142b7856b05aa14de3248d3b13d50dde13e83d10a6e2dbc1f9874d0e5a09dc5b2863716c218b45b980ed0c6201a45e7831308d210d46a18b6315860874697827f06ee2db25e7c27d07a214dc5b7874d0e5a09dc5b2863716c218b45b980ed0c6201a466981d1179e07e45bd81910dc212d411d89c912ca26540be4cd396e6))) (q (ReplayFast.packedGroup 6 0x59e5ba8b6d02ce2d9a0abcb7516c2055c5b3483796fa2db441b8b78830f061c5b0418383062d821e1cb6d16d20f0c5b043d796d62d841eb8b78879b2dac5b783cd16d12fe65b58d0d16d90f165b68b79078a2da21eecb7916d20f745b043cb96da2de41e58b6087b32dbc5b083d916d10f465b58b7907a22da2296c52d16dd1d363a68b7682372d945b9811b16d504465b28b7302222d820c0c18116c10dc61b88b6a82072dac0818b6481ff2dac07f8b608487090c5b2424184822d920c5c18b16c108f611e8b6482132d940848b6081fb2d9407e8b60820b2dcc0828b648c17182c5ba485d90ba2de2310cb7116c218845ba461d96ee2dd430e8b708b2f165c5b8460d8c1a2dd2307c60f16e918565b98b710c2a2dd2313cb7316ee189c5b8463396ee2dc43198b60929b2ddc6248b788c3f2de45b8861f16e918665bc861916e51cf65bc873d16ed217e5bc8bf916ed18d65bc863516c1212e42f8b788c7f1cfc0b785bd0bce212c31f4917922e2df248cc91916f91d263a48b7690b7216c5bc48eb91d62dea48ac91516f9246e48d8b7c92672df45bb893316f524d65b78b7d126a2dea498cb7916fa24c45bd493f96f22dec49f8b6e92732de45be893916dd24de5bc8b7d126e2dda49ecb7916ee24f45bd494196de2dec4a08b7692872dbc5bb894316f124ee5b78b7712762df2447c8f7111d211e464884b0a2e1cfc4a642b585de0d3c15a42bd869e0af2091c34f044205bc2de8122823b08842de816f0239052e5b6814b16c10486110834f0b7a05bc09048458bce212c47b88448b0b179c2c2437f86fe212c2f38846907f2df441f8b6c856f0bbc1a782b6875f0ebc5b648c591922312461c8c911ee230a5c0c5e71701231e47b88c6925f24bc5be4bc196fa2db45ba8bc116ed0876110821c8437093c110821a849309245b24245848a2d92123c24716c9092e1258b64868b0d145b6434b869e0d2a1a0c34116d50cf619e8b6a874f0e9c5b6436d86da2daa1d2c3a516d90e661cc8b6c86772dac19d8b6c86870d0c5b64347868e2db219fc33f16d50d261bf834f06910d361bf834c91e723cc5bd48ed91da2dea1d5c3ab16d90e861d08b6c87470e8c5b6439f873e2db2183c30716d10c261848b6885b72db416d8b6885d70bbc1754305860a2da21cdc39b16d90ba61748b6c970b2da45c28b6a85c70b8c5b442ed86fe0bb2173c2e716d90b861708b6885bf0b7c5b442e585ca2db2186c30d16d10c2e1858b688a2b0dfc12788f70a29078612781e083bf078c0ef450996fa14245b64879919221e223ac1e30a2e11d223bc2ef03c611da239c2ef0a2e11ca19ccb6d06722daa5decb7d16f62ef45b645278a4e2dba281cb7d0a062db2288c51711ee093c28844f396de13cc5be43a987522db2277cb6d09de2dba27acb6f09ea2db2289c37f049e23dc28b851284f709ec5b3427384e62d9a295c52b16dd14a62948b6e8a1f0dfc28b88f70a1d14365be8b670a1a2db25e2cd5316cd14165be850516cd14065b3850116d913fe5b78b6709fe2df227ecb6f09fa2df227dcb6f16ce13ec5b644f796de13dc5b344f196de13c45b346138c262dd2312cb7716c218945ba455596e615545b845958b2a2dc22a9cb730aa62dc22aec55d16e5177e2ef8b728ab7156c5b8455796e6155c5b845598ab22dc22b0c5bd0b0e15822ccc59916e12516464873f11ee212c4a2494b90961cfc47b851712952ee65b08bb916d90c7e18f8b6883f707ec5b1452f8a5e2dba2cdc59b16e10dd61ba8b6a86f70dec5b548f591ea2dea478c8f116f50de61bc8b6a8a7314e45b745338a662dba298c53116dd18f62f3884b0b0e16f40b7863c8c731cfc2f385bd1096161c31c46418e7e05bc2f3884b0b0e190231dc73f02de16f42c385e70c75023e5b8808f16d1027e5b88b61013e2da20c4c18916c106160c28b6086270c4c5b4409796e2025c5b141f383e62d8a04ecb7116c202745b1409196c202445b1409596d202545b1431186222da213ec27d16e106360c68b60814705bc0f1858701450f8e1bf884b02de0bbc1a783e287c30bbc28b837f069e212c1f042bb85de0aea15cc2ef069e0ae22dac5b516e516e62de85b89787179c5e28b6c8b77179c2dd45b78bce16f42db45b396e616cc5ba45d98bb22dca052c16f0b0e0bbc05241dd83c6093c0ee411f869e16f40b7811e82d3179c0b7824f02d105ae1bf85e702de05aa0c7c18f16c10a161428b6685130a245b34287850e2d9a2b3c5bd0acd06ee11081ba8373078c0dc45658b0e15920edc1db16cd074e5b381d316c50dbe1b78b6a822b2dac08a8b64821f043c5b2411396e62d840898b6a879f2dac5b483cf16c10ee65b68b6b07722da21eacb6b16de0f545bc43d396de2d841e98b6a87772dac5b783bb16d904665b5811916e5042e5b0810b16d50ef65b58b61077a2db20b6c37f0bce093c0b643e586fe0bbc0b7884b0a2e0f9208bcb73022e2d9230dcb7316c2186c5ba461796e62ddc30b8b74820f2dcc0838b6a82032dcc0808b60821b2dcc0868b608c572dc45b0862b16e518be5b98b770c5e2d82314cb7916e218a45b9462d96e62de43168b768bbb17745b945db8bb62dca37bc6f716c9178e2f18b728dcf2ddc3738b7a8deb2dec37a8b648ddf2d945bd86ef16ed2e365bd8bc316ed1bce5b986f316c9) (q (ReplayFast.packedGroup 6 0xb42b0483391ea21cc68145e39066178c39e882509aa0fc450a82a319f60dd443080c70fb20d3250acd4d0e7a04dc31680ef1ada26644c98b1116ae296c50a85210a460e542588461057e1bbc0d58cef191a09240628ca29adb1cf46b5c13702f120ce6b58d6d106621826b6c3f116021d726b5cb9710c1354e608817890570a8c6a945e38bc60fc4430822110562c026b4c6f50c99178e38586a10bc626645888ad30d4a1d0c13e846f0d820c7c20a88f48bc735341f888610c52178c0778179026e16f45cb8b0190e62dda2f1c3f1054633ec1ba8b01018e1f641a685e29acf20144304b9b82fa0fb4098812b00f22e6a6b2c411082a0c5a6b1c4b10a49358607e8109001d354e19e83749a9b18d4350885e9537209454d4d2985460dd268ec4d30a41346e2378d0d835607d2684c9710729340e41488609a03084c1424cfb854633c25f5cbeb0a4933be18c840d06392c061518b0119e23396063837499c70a8c18f4b0181320c7a56fc75516022c9456f4cd790fe2442579cb1115e61e42664c93118c720dc4304b0f90de001c6318b1695232b3c5698b4b16222a445878b7a96cb175c29e8b64987f2e6c5db4b7b8fca213c3e585d4952b2c4454a4a27944e2eda2f1c3f1082210341ba8cf1018e2dec1f7833d16fa30e418c80270132003c02d8055187e23b4479893d19921dec33085610bc533262de875d0f3a178444886850c7616e43094c3f87e2231a61cc2dd05b61d7400780330ef52df60858089001e0b6c18c4b7b926223b445d834d19252de606b818e96ef231c4764b7583221062511cb3d14460fb25b8c1cb1a520fb25b6c413063d2d9e155831e96cb175c2ea853f19f92d8e4988c9291ef105c33581b88e7f035c07780eb0dee092a39bca7b0a7213bc5cc45e796ea1cdc5b6424d91ee179c39f824d16cd07de5b88b6516c607dc5bd4b6f9aca2d92141cb7116c60a0c5b34b699ac62dba4facb6f16fa2dec6b08b6285b32d8c5b48b6d05b22d9a0fecb6516c607f45b442ef85de27d25b5c2ef187d026e5bc8b6b01362dda612cb7919922dda2decb79184a2db204ccb7101322da21becb6516de335c5b3422196ea30e45bc416f844205bc2de837c90532df44148b7899c334245b141e383c6346c5b3427f83c609fc5b349f393e62d9a669cb6919f62daa657ccaf16cd18de5b68b6f0c6e2daa668cce116d520b65bc8b6d16d220b45b54ccd96de2df46698b68998f2dac6a68b6892572d9c5bb892b16f925ae4b58b6e876b2d9c1da8b6c996b2db46808b6699632dbc6718b668c472dc46638b62869f0d3c3118b68995b2dbc6688b6682ff2d8c0bf8b6e99472d8c6818b6892bf2dbc5be895f16c532866778b6a96e72dcc68e8b768b132dec5bb8ce516f9161e177858702de162264fcb6b16da2de46508b6899172dac5b68c8b16d12e465c88b7896c32dd45be8b6d19462d9a044cb6101122da25ebcb6117ae2d8a640cb67193e2d9263dcc8116f1145e39f851718f524a65be8b6312522d9a221c1e30885326e5b18b6d16d22d8464d8b6699272de45b68b7d196a2da2571cb6916da2d845718b6698af2d845b68c9316cd31265b58b6916ce32c45b64c2796de315c5b04bed96e633345bd409396c2024c5b3424f96c6093c5f644f996de13e45be4c15982a2d9a41acb7d106a2de25fbcc2716c52f265e48b7c97b32d845ec8b6691931cfc2de88c917ed20be5bc882f16f920ce5bc883316d9306e6568b7490772db441d8b7c972f2e5c5bc482b96ea20ac5bc48c191822df245fc8bf16f524864908b7c91772dec45d8b7c847f08fc5b241b5836a2d9248ec91d16f922264448b7c923f247c5be488b91162df2489c91316f908565b2821516cd21c64388b7a90e721cc5bd48e991d22dea136c26d16cd09c61388b6684df09bc5b343ad875a2db2446c88d16f907660ec8b6690eb21d45bd421f849e087a0d8c1b116c506a65b181a916c906b65b181ad16c906ae5b281ab16c506ce0d98b62835f06bc5b141d783ae2d8a0e7cb63039e2d9a0f6c1ed16c507465b181d116cd11a65b4846916c515fe2bf8b7090872dd45b6884316f9248e4918b7c917b2df445e8b7a8a172df42858b6688cf2dbc2338b6288e32d8c5b7847116d111b65b1846d16dd11be5b1846f16d107c60f88b6283df07bc5b142b385662daa153cb6b054e2da2156c2ad16d10ac61588b6a85570aac5b442af855e2daa187c30f16d10c5e18b8b6886330c645b44315862a2da2151cb6905462daa152cb6b054a2da218ec31d16d10aa61548b6888d72da42358b6e88cb2dbc2328b6897332da45cc8b6e97a72d8c5e98b608bcb17945b945818b022dc20eac1d516c5160e2c18b74811b2dc40468b6281172d8c0458b68810f2d8c0438b60842f085c5b2421984322d9a109cb6504262d9a1cec39d16d909d613a8b668c132dd43048b7282a32db40a88b6082a72dd40a98b60829b2dd40a68b608c2318445ba416596ea05945b6415f96da057c5ba414996c205245b3415b96da056c5b3416196da05845b3414f96c2053c5b3416396ea058c5b3415d96ce05745ba415596ce2db40aa8b608dd32ddc3748b64912323dc448472996ee2df43948b748afb2dd42be8b708c0f2dd43038b7282b32dd45b6815916c120c65ba883116f12fc65f88b7c90732dd45bc883916d9) (ReplayFast.packedGroup 6 0x29ea707ce090a5d383619c83789c1706a41224e09867205fa703c7430e1a3816350861e9bf314e46fc817e9b7b0f5429c8a7b02fe13bc24881331b7a05e2701c4710639361e10a8b989347361c4d14e018baa175c2d085a30a7e15044ae48918ee222426ffc5b11bfb22a446f4dfb86720eca6fcc4ef14f537de5ca89949387084419b89c3159228126faca99142729845094df386d237c66bf89949bdf0a443da8a0a9bdb0b141804a0b94160daa51fca3f072537ae393864c9bd3167c2d18c349bcb1aec35982629bbf129c6dfc32306d133b61468cec945328a41f64dab92c22a326d3c0ef18ea34f26d2cc751af9368e0d58cfe9afb03bc0be4d4d924a24b424a88c493a7274c3024a0b8606282c5a589f6985b2cec61641e580d207922fbcb3b0bed30de3248c37150d34f609981789a0b0c9c2d84a3f872a0c9c6be4a2199fe06ec50fc1fb005233fa50dc1bb03e927e627884f707e926662ea85d719fa0a44448c763060520c638784e50266099a3bcc24b049200bc47b42218d420882314c447063918661818a590b732ccc4fc4373932605e2110c373044234f436085b901ae031c6ea88f11262368c30f45b98b721b5c31445b986e6088436085b911e2369c6ea45b986e608841908d3d1262135430f8629026e20941c98c51143e29846a643738daa18641b98da50db21b5411086c10b721d643ef85e519e200e46d545b99b4a1b5411086c1106216e42f2877919e120c61b98da50db21b5411086c119e220c46ef85bb0bc920c66788ddf00720d342b284970cd2091a2dcc0d30b75160e3bc856486e71b5431442e39622286a16fc28b178d088669e86c106ea0de401880d71b4a088417788f51262368c26a83730c3d08861bc8da501ae0dd469e86c105460a9c68184d5106223cc1108da30c32187c36b81031b9e0b8c16f8a211a16111c2308ca306390b8e36b8dcf0206035c6d184d51b4a0fd423c88bf13321d742dc812502660b8c2c1879d0c261cc4448483186f20dd4151883107ea34f46d282a71a06135406b8da3147d340e4988d02947f0a9c5c38a3e971f07440fa4a3f81ae186430f86d70206373c16f8a211a0a342a510c06900fe11a418e483186ea0a9c1bc8da501ae34f43608479106224c45c384d51b46266409986190dae085412449999b4a035c0bc89991622296c290852307f211341f68a2114522cec5648a3f155a130c3498b8e9b47135409b88251b45088626a8805044204dc6d1c70b02f226645888b5b14b6244444e8522906334f436088f1114e22fc45e875d10c220c409b870b02f22a6c4cc8b1116b534f63608d3d127e23d46d1837506f200c41778dbf06ea1b0449f88f506f200c41778de1973224fc29c4da38d8234f449f88f111ea368c6ea800b018e0bbc6784d3d8d821b5436c8da506f233c46d18da11bbe0d343ac87df0bca00e469e4ddf8016034c06785e5048e18a43bc86690ac936fe6d186c106f2369449f88f1092a29ea6d2c6d50db2046a6d1cda310b6368c3ec8dbf0daa1b6408d86c11b4a124453d4dbf8d8224fc47a88f11baa002c06380d31bbe33c436b82a71b7d368e6f08de50d821b5436c8dc7023633c41518da29bcf087c1234de59bc21b5436c8de382360de26f0c93f10c1377e6ea80cf0206092a1d2c33d05b60ce41d28b99062e0a8c15383f51b3a1d726eec4150eee0af26edc4ef09ea0fd26ecc0990631375e06583789bab1f7424c834c9ba70cf41bc4dd19ba20a946e4800e9ba333c46e7c103022a003a6e5c2db1b95373619c837117320c526e5cb99063937260818db49b8f04546d84dc58ace166a6e1c21d014d37061d783ad0b7a0a9c5e383191a0f0154683434f869e1ddc18b4a5194a629426dfc5e50c52199e33385649b7b035c1bc4dbb973213d4298405b85b616f43ae805b00aa018418e8cc7886e1e7202dcd4b198e016c1b883169b730cf43ae4db7820e36d619d83789b6704646d8c2a519e136be5cc831685df1ddc1774d3d8576104c646443d9a7a072a02dccf106f20a8c15282a706720cf419d83f5001e1d74621831d0c62016c21e4dad970616f26d2cda70699368e1538da31b4a18a46d3834d0fbe17946d5c5651b5319a46464da7819e092a6d2c3f312d5368e5cc8da1892e092a6cfc31d062e00ac3184d0d837a3432318c3af0c62253a6cec793063a366e02b84449b3304d43014d97835a07d26cac6171b271fd442a437381020dca6c8c50d076d254600a89509b1f1e5c1754d8d80fa362e3dc8d8982fa31be6998856976f31bc5db4d87959227925dcc81517712e8e1f68ba310dd36163fd876d11cd360e45588e49b0313542904d7f9696282a6bec3251aa935ee0e98c229af3074c1414c17982e10fa6bbc873055615543bd4d718d4218a208bc117001d17762ee893d1ae21a946bac46f1ae70c7c2098cbe9ae3177448e893c9adb01a4622827c933b04dc530899d02f135365af8ad91546187c3858825026e1d0c30289110d9e1b0c0228d58933725c45af492193360dac56b8a10923b1a84419c6a504f920be64680c50491178e10982488bbb35b42f18d4d07de324c4308bf1105220bc419887305561dec47685dd0cc2248448e863b0c9a16642ca8cef0d1e35be03182ec9adb178c41985e3129a1a9c37386eb08de2534430882910e60aac3bd831f142b)))) (q (q (ReplayFast.packedGroup 6 0x5844a74ecd842a0fd2765c28709260a02764c0db173d3b1e3ed8ec5970e23ca761ccb913c60a7a6f9c12901b60c946f981789d831484292841d098e3afe22b8a289d7b001c4f54ebb8672127275cc1ab07e93ade2b58ca48b6b16d40074eb5824e036c0bc4eb3941e296a74ac90f1d2a2442758c4fb14f53abe4f789aa9d5b20141c94eab892e0d2a754c81f19ad3a9e21581ca9d4b22b44874e959a4a1f4474a4e839d0607ea751c6a501393a86107857914e6270274fc13b1d3b08041334d838d9a360a74dc32501be0da274cc8670dbe239a74bca6b16393a563e183689d270a3c1b54e3d99de38f2748ce6b178d3a3e26484cf165731c459588869d1b134c21f4e8b896612c437b4e898f922392743c4b11a393a1614783029d07350423681ba9d0329a465c4e7f8fee215273ec93b199939ee0408d889cf32a2c5024e7792c22a342d74e7595b615dc4ab4e738f72317a738c94f074a0eb2737c05f00ba11126cdc0591b3500b602a802c9cdb0eb41d98797108939ae3ef85ba9cd320444058ba69ccf22f44784e658da61b1c3244101821a04040074dbb82ca0b6c4a74d4d90a614d466eca1316292df613382690402080c0e08cb295fb0e5418085b91431054e3f9829115f905360a9814d001d2d5e3a18bdd10ad2c165cf8961174e22cc3244827904e2b6c5824b4b8e1e1d0a59ec7ad0f42337a59dc7e71667202c42a4b2582fa05ec06d80e7025a276a10bcc8d049606ac10b83f4805b00b40074b2382662c6642b8b119a6605ea583cd1f16922ab459b8a2908b612ec0ca840a96071fbc4328afd90a228f45864afb851600d41818447197d123e26e848e95f31edc42c448f8406123a57bc86511bd123e25488ad091d2bd65568aab174e0a5c4ed4af1820e046400745838072160a577c00f035232fa576c1b30c992bae36c87f701d612f40be89951a622f7c58988e7113e2162574ccfb19152b9e19c8b990a5d0b9e17482e7001e0abc1fa405b87a2016a1d2c3bb07492b963ad8d4c959303fc5be4a53878236ea523ca53148d26465298990931b294c4c6498194a626024d2ca531349279e52989e6940f294c50349af94a626ba556cac915592b1e5648ac695172b245454a75959229d2535cac914d5262e564898a92ff2b244bf49ad959226b256ecb0716052a265838a8894e72c1c53949e3960e278a4becb0712f9280e5838a0293df2c1c4f74adb964a3372518cb2514610fb659283ec92af2c944ab4ad7964a2c8a542cb25163129c65928a7094cf2c9453349e1964a27824f6cb2513d928ee59e8a3a945f2cf45174007967a001a532cb3d1509298659e8a6494732cec51c49e9967627a2205ca610815030653080c0804b298401249d194c2274235fcad70d7d014e56b8052952f2b5c54b4aa195ae2a824e7cad7139d2afe5888abe95732ccc55c4a3d966628f24c3cb33130d25be599896e92a72ccc4a947d596961f523b9cb4b0ee528de5a58a3693072d2c4c14977969625da55ecb5715792abe5ab8aae94672d5c519498596ae26124b9cb5712e5259e5ab89668fab2bec3ea4abf95fa1f5255ecaf90fa91e4657a879095772bdc3c84ab995e21e42557caef0f211dce573877295532bac3b94aa795da1dca51ecae90ee51d56572875494772b743aa4a3995b61d5235fcabf0d7d28de55d86be946b2af435f4a3395721afa324caaf0c9128c65548648945f2a9c324448f947a123a516ca3b091d10be51c842e944b28dc2174987946a10ba4c2ca33085d102e518840a930728b42054979945e102a1f6ca2507d903064c380c092ef2614060497393060302029c97900a525be4bb805292cf25cc029402592de00924a9c9670049001e4a980069bc30f441f885dd1bc138ee71d84fe9c6724cc4fa405b801a016a6e0c7fb1c652ed60098bb49b3b0f146e042e185c236726adc8251ab536566ca873c96fb0f0c5be4c49902e31226d5c0b91b552de60778b7897b31c3c5ec482b877220aa1a7cd65069d36ee1f98dba9cc72fe46e44d1182663442635c6a518d52efe1ff8bbe9cc324d44af4e5f926a333239bc3c10e6d25461dd8df883d307a44a84bc5879a333216ccbc505b139761e68cb096c3059c5b04637877618da4a3c3bd128d357e00f8d5e88871a342214e5b89f60eca72ac46709ee39526bdc7331af539660b0800e822f041408b4e57835a193272ac1d10889394e24d824a9ca31bcc3264e4f991a092c0d48213001d39360d58c8c9c9705740074e498c9a06d46464e3b898a13e413381ab1c75391e45083029c8b0b041804d4d8e4a22246a64e43950e16ba720c8bd11dd36fe2528dbe9c7f253c065834a9c7b0af418c4e3b83fe092271cc4710a7138de2ce85d49c6b07fc11b49c7846e099c62389c69c6714fc13b83b10bad2d565ab8b549c631c943264cd58baa33542eb4b5596aa2442717c87d0ad21a3a716c1350e1a38a24d4cb2513512a0e59d8a8282bf057c0074e2b81160b6c18e4e298daa389e3a18c13982605e2712c3271152206c487899b072532ae3aa857919562b72711c57905aa29d456489f09c430b141608ca69c3f13f41d74a69960e29a270ecceb0a693226644854e9b5704d40968dab0b61386e03e817c9c33042c0074e1795921a74556caad0c91385643488e69c2717542d185a112b9384629c817f09e2) (q (ReplayFast.packedGroup 6 0x41fe3818709155941f6153837520f70e8c18c50798062047283bc1d3202141d603b806d14ae296c52e8b9518222b5411b81790e8602d4381870920e71a6c5ce4e5982b6396280cc15d20313a8641281370e1613943a18ad915a62b344ee8c9717c2350c1338d990c0a136c4888681009e167c2d1887f1d4141c60618fd90012047a4cdcd2713362d7c03b8c06a0df01dc1478f0f02ed41b60368b9ea0d70b0444184e105fa41a64fd8a24a0c7418c51450679c8a4022832c8671559418e535854ea0c3188c65f505f9b9e09124c3c44f0582220c4c3505d88ba0c0a82dc28b06f5037e06f8201046d416616a820f189a27c282bc05d001d3ce65cf84d11e7141566ea837aa0a71a341444e4b82c6392a0b9c17306060364072876b1aa928de3668715146d3fb62868feca0a3197c2048aa4a09f2cb40bd504d804230aa825c4cd05820e52824c4ab1971411e446864ca08b036c4b04fb78e663eda821c1cf18451e76444879ca083099c0ff824aa07f208c66f503d81b2258473287430e0240ee34d8648a073188c6a0503783a6308c7988f1ca06b08fc6a0503383fa3c74611503199ee1a14493501582860b0c1ca418383064052817c29105f940b624f8a28a05705fc29950299ca6231a813c215049540967c48f50a04732bc1fa502180de407e097817aa03b0a44181501b83a62f5c80cc2130501405e5458ba6a02b35040d48092a02706f46a050118352350251bc8ab040a28da807c70f026631da806c4b101d630822dac57f0b0216d43ae4fc58126073c14041db83b60a1a752c8ad115628aa3fec8650ffa3f1226dc4db1d49402e1a98390a0130c0c18082c31ea9401e10184d904cd40162b68d14a00721fc44182d6a00322a44704fff80f22e7a7fec46115853fee43288e09ff30a3422c83029fef349c487891119ae1b7c45688830eaa08ec0cf8c709feb04bc7f9c12913b53fc60ed80669fdf238c452887f01412df613481bf16f93fb6399892c9c8b113c7224fe79fce14ca7f5c49b04393fa622384c50a653f9e733817e9fcb38ec2994fe38e6619327f0c823058a180c1c880bf0b5d3f7e6a08bf703c13f760538fdb847a35027ecc0c302d53f5e4f782d69fab135c0bc8be5087d3f4e0468fd182c2073c7e64fcf8d2639927e6cd41049a06ac4f94f9189663e427e5c56b110218144888fc995422d726b8cd7114513f1e0e78d409f8b1ecc14887729f8701e44ed4fc193be0a7a7dfcd1b1e393ef645c88e28fd70c9c3f583689f3f206c7cf4fbb8ebe1d727dcc29106d535c61928b9e8c5b35c43164c178102305a7dbc64d035a32327dacc2d058e17da7d9cca305b60a9c18c4fb1826630827d7cd5314b53eb603f8ac29f5704ac6594d659aca21e27a0c8251e813ea645487c711c93e9e0d68d4104e2091a7d2ca5f0a393e8e09a84d7184330840bc4fa1801e328c156831e9f3f0c9c3f588a90fa93e7622b844d11363b5c48542ed86320c7c21982ec9f37064467f4f9991522392640c08d0c46045c6404f9784fa0c727cac8ab0d6223927c9c95718520fb275ecebd05a93e4653e8a5b14ba304456a8f891ea21c1c7c5c69b1f153e267c78f8900da01dc4b04f8f81b63e3609581789f173d4438086489f1305f40bd80db01ce3e1e0988960958b1c8c5188ac497d71b047458beb0e853e163498b9c9f071b0463b4f818766017c1d74f7f973e3cea7bec45d00fa2b0a7bdc46d035610627bcc4c50a5209a40de81fa9eef34944524f75913a24427b9c281050e124c10e4f71826e035c0bc4f6f84fa380a7b6c4e512213dae66f8f69039232e27b4ccdf014232e4441890c933728fc4cd8d269ecf0c0c18082911aa93d9647f8f63997221a44714f6192da2d727afc869194d3d76616899f034d3d6e3498f598d362aaa7abc8e310ce2aaa7aac28f051a32ca7a9c8650ffa239a7a8c7430d261b427a7c4c70a413d36092813513e60eca7a5c9f319153d2626885229e8f049409a89f3129d3d160728b9e9e870c841bc4f4186f20c841c94f3f9156360c3b388e29e7b045c7274f3b8a4a148422984491e73132c5144f3781d612c45614f35938a2a32799c9f302b60eca22ac4cb08a93cc60d5824495df328c5774f2f8426035222ac455145130de61b85ae83cb079411d4f2d86e20c620f2c51f04d2111c0f24f2b8676328a794ccd107e93c9e4f983ac9e4b0c0c1458cf09e47001c5cf89a71452072c456888112193c866d98db7001d3c7e22684cd0a453c76282850b07e9372e6d98db706f2003c19c8dca9e370a8c18a4f198166319278bcdc919e2371c1bc82a7001e0cf419c8f1580b60fd2632cc6501f53c4e6b386049d5f3abc0e54f119d7a0b5a787c3031e1b16e44cb4f0b93ce29b2784c00f19460a9418f4f0792722182782ccb91e071134780c4cf0a453bfe292852108ae113477ec4c919713bee30285ff0f9639da77cc7571a053bde0d48ef58a5e091410a817e9de706a46464d0d84d234341fa4ef188e214ba1bbc08106ed3bbe6388e649dc713ec0e78ee29ddb0c9c66f4eeb9ca2092a774c1d30e620a1a773c1cf001d3b96398864c9dc7058405382151dc305fc2974edf927e384276ec9391c213b6e15383169db321a476bc8ad1152329a368c6d10d8a192276ac93f19613b4e49c8ccc9da3297c5968ec102f204a45cf4ecf85b6) (ReplayFast.packedGroup 6 0x6d60db84fb128214cc02c83c10dde42540da843508ee104447a41b5836e1bbc27d805907820f1c4a08533212a06d464680d70ef2084c10a807d088e1ee457390a7001e00f40b082870e5a37ac3958e730c9e2c545868b2d13fe2cc40bb9023060204ac146828f2149429e0db86ef09f601641e083c7128214cc84a81b5191a035c3bc821500fa111c3dc8ae700221d343968deb0e5639cc3278b15161a2cb44ff8b3102ee408c180804902560a34852c291173e27c458e9003213b21bc45241b58ef20854377840f08ee10dc21a909d036a37ac3268287073a3fb447888c721471d64850cb8711e9427647b88f48ef31bbc3bc88f4a12b13ec0bf8ef5842a0924660c1a903de39640534bbd82b6003a0dbcae700b20f041e386a509f606dc299817f212a1ee46608215177a09247f381ef0d0a029a5dec2150dea19340e98c15014e1a145de4cc195ce01641e083c70d4a13ec0db8cc10d821b5c7f390a321353306573805907820f1c35284fb036e14cc0bf87b91982428c45e8ef50dfe2d5c3a1880f10122b645698b2d17e63e2484887549deb33dc494839d050d3306573805907820f1c35284fb036e14cc233846d02fe42543dc81671dd2330437f8287050a32d40e781f103de07fc24d8497001e24a4326801121421a8477a855b0c2a0bac0908757056e00ea660cae700b20f043dc86a10e862b4c5f9885904ff1fe430a41b795ce01641e383c10d4a42543dc84fb126a14b40db86852146330414286ff04fe2d5c3a18807101a2b3c56c8ad3213a2e545968bf3197e05f40bc9091032201b403b8ba7046602d45cf427f8d4209fc851c7b91ce6204c3858b1516ae2cb47c48fcea143215c5858b9504662d5c11b8703096e31aa660c1ff0f724274350861519821fe436b88590466427e4e88b14a13b1ee4034817d1a622c4c42c87f921371a8430a509980d207ea342c12502ce204c69f41b780b214b457383c70d4a13ec0db86f50c9a074c342823f19fd1a160e980a702c2056c50f800e836f13ec3429099036e092401781ad023e056c14280a70d0e19320dbc215042608f408f8027006207d40e981d10c9a06dc1fa50998d0a13ec082811702c2425e0e780a7047a3382342c4fb0d0a092a84ac4fb01ae03ac077873f0dee1a1610a8e4f191a39340b081cf035a0fd4143864d05ca1a1472a509390c623d2232c2bf210a1cfc299843308c942463f9908f8f5e2162846c8070fce2152829c72b05093bde31e872b0e993bd6402881302ce0eda770c68520a53aae342868d050d2ef67f18bbc99a71bfc3a143b587e60fc4006815b06863ccc6c783ac8483198c43d41b790ea06dc20c41e380d601d45cf405989f6422429781e304820ed402c8287086a1a940bf81cf092e0eb46c78e5a88cb035c07580ef042a1bdc1fa840f191901661da824103c613ec53d89350a5e422413884fb0d4a05fc2338497075a396c6c7800900b2334c325824d0c190ed627d9089076a1a9477043b589f6090414280a70d0e14bc21a805715ce1cfc0f18a7b126a42241f88477039e07c40f789491dca0ed437a8248876b3b943dc84fb076a201472d894f06860bac007879b0d42156c2cd43b58dfe2d5c73d827f8dae1852120c4fb14f6078c3dc893515ce015c844812502ce05840ad8813001e1a9412081a91dea18fc08b424181d634fa0f1c4fb0a5e4224086c6a508e1015e27d908915ce05542978a7b126a09045cc8057014e0a1c24b8219075a396c04482db031e003c08680330c1a093431c86830b35015e23284711732055427d8057092e08641d6808905b6063c0ef800f00661a2c351859a80af055414281e304fe0ed40048057075a1f6430688450eae38f2120c4fb14f624d4297815521122b9c77b8241129e1f647558285014e10d4846834b1dc200340f1508d886a13ec0aa894f0fb20fc41a1847717ae073c306818f001e211408680330f2a18e42cd42419dee13ec573852f02aa4224219824105d61d6c3cd8eab03c6029c0bf81f10686063c00780330d42166a755c0cf1d550906219800d00c60164053818f092e0d2c1fa821d0fba090277bc4fb14f624d4297815521120eb472d84330f2e0bac004800d00c601640538287031e1834736824d0fae192c66983f5043a0906208824099a70fc410a84771d052b9e77b83bb19a6396c40284fb15ce0eb43dc8857162a27fc15f852f088e0bf41458374a10b118c03e90850601334e19c83bb09f6334a811c44702fe01f41814cd38a5e29ec0bf86a51281090612088f295cf3bdc1dd84fb15ce334c1dd84fb075a396c62182dd05b6003c6e6875d0fae20ac8114dcd854e0dd2669c3bb054a0dd427d82a5210e009c6e68c43211a00bc19c833d07460fd43ae887319a537361dd8dcd0759421e1dd8cf09def05840ad800f1dee421a846c2dd07760c62845c0690631421e15283bb19e20dd401383a11b993bde0aa8167024a0eec27d908702aa056c0b0800f02ce04941dd84fb07e60fc4008852f14f6250449a87b908ee317c58a8b13165a2b5477b817b02f201b4349903c9def373c77b5087a10e2c545968ee100fa05ea844c94114f5421e739893514f5334e7a58b9919a542164fe8d3102f9420e26b843e96e31c3c099883104d211fc5b84ff3a04203b4250817d02f201e47f98cb8a103308c82181ef20bd))) (q (ReplayFast.packedGroup 6 0x2b644ee82691c5306f467f4da78792318a686c10d0792445487f862d1b4e3ab449f8c8715b22774783806900fa38a406b80ef06f20ce40bf852f098a13d46864f078daa31da756c10d07923a863528df89b4f0f243878f06821b1a940864c3580fa43ea086d0ff0c5a0434077911501ae0f541bc913321ee30d449f86a11d42187a61aca7b0a7210c48914bf18496091441ac1ad0df10436349869b0219094e1ed8530821b1a8487f86a5021a34f46088ad31326311c1298bf1098a20d25f8c9390c5a42bc3a186c10daa3f9a41ac2670e82381a40dc30105f61d941468ca684a7094c0ff810d1272445487f862d0d4a1a8469e8993188e2fec633895f103605fc29384791b4e30d445e90a704b235a48188bf11bd220d26d3d0ff0c5a38b430f481b927214cc26290af04d1094e086911521fe18b4129825110361a946d390f699b314cc0d584f8986b398449c817f0a4e22f4853849d1ad20c847569030903718b436181790c9230d44c989af17f60e34215804d0d4a072a086d0ff0e1e139434d810d02f226544c98c111afe311c569883104d206f489886a50d261d0c84c881a986b02ec2448c349037445487f862d0d862aac32489c52266206c24480bb041d206e66c881b1042337c89ac2910ffe0d9a899c3d5044144c687f81791326311c41884e50d361c3c87f862d02f2264c623826918222b4c5f091150d4a1a4c0bf8743215238a423c86c10d86271449f88f1041e229c002890d110610f2086c4e50e1e44c44c98c4704d2043435081bd0d4a44ba898cd3d21fd44be13e81faa25b04d430f512b8dae389a87cc4e321f12da60968b68a25308dc11984011855449e5018336a24b20846525123892214520fcc0ed0dae07e2890c33b06e9447e0378174a23b104c0dd43418682127288dc069063d442e48e910aa233000c0029110a15702fc8555117935e072c638820304c1445687f86a12227187c09a862d01da1b5c0bc8c1115a6381a888c9a512c2080411b8233096e069a887c70d0e8544363828742894b080c25250af8e1a187a783d0af1e0d442e430831f054e20a2884c3db1cbd441e119820515593b4e1ed8ed2a20b23b447886630df5090647688f1082a1ddc1205103900212f476c5057997e07ec061802f20ad2afe45487e9157d440687e875511522afe2d08819157d3b6613b88e51db2239a76bc8831dad43fe3508634a1fb1fec3f48754894b129411b50dd846e437411d50fb826605ea87cc4dd145143de1ea893912bd43d66168cb9133e276c2d180e10ba214f42c681a70bfe02d411c50efa1de052a879d0e507e943c63f98ba6a1df06bc65f50ed973e39a2875c43b03f543a62238532a1ab1fe486a50e78b3a0352872c1ab197d438e2998e4d09f1438627f8532a1bf35fc5858858a1bb0ff44ac4c59872a316442b50db87be14e286cc3c71bf1435e36d8b9ca1ab03dc67c8cdd06d5434e3708964a15b07440e790aca1a3003c10d81cea19f074c3264eb39d660daa84fd09f10b1433637087f510b21754865ca971625432626b84d502a9431e1de8c569c3303fc70c50c5839e09b4007810b031d430e5ca8bab0476174429e81a6a183055462b80a701fe042c7734c0b8e16302c3a14fc59ac204247e24d71864635c285fc10f049542f6269814504cd42ee6fa8366a173239485bca0f169d42d64d68aad03961c1413250b3846a42c629089cf14b92e4e5c98742a15f1c3c3868bf0a15b0fd40078479015632ca0edc73303b542ae3e985b11cf20cda854c70f0d261d0c3618648a14f24c473350a58bc6338284ac931105223d4438864ca0471edc5bf4feb965a297c0be81791dfe01bc03c8b69824e276a582c7f910a92b9e26b8974924f2c2c6bf83688d0b249c818889289cf0494076839d9a6e21620efc8151026059a0dbc321018e034c1b487f90bc906d627d81df073a06d472c8286836b077c02c83c715ce06d407581b709f62504299844707821ee437f872d0e4e37ac39588131ce62e3458a8b09165a27fc5f08b6902fe11e422180691a8219ac47a444382ee0c0c180804902563d54212888312210e760ef8059078e2b9c0da80eb036e13ec4a08533088e0f043dc8011073a1cb46f5872b102639cc3278b1516122cb44ff8be116d205fc0d884791a8201a404b817706060c0434a804902560a447aa82c9084a220c582890a873b002c0ef8059078e2b9c0da80eb036e13ec4a083c10f720a1c611839d0d0a110a232c65b1149110e7f5892a83bf01641e38ae7036a03ac0db84fb128214cc1e087b9086a1194004800b09ce157423b81df08860fc410e8285073a1a147f6455d83a62e343a644e7801210d407584470f721cb43938deb0e562e340ef81b118be05fc23681f1162a2c3423c8b2d13fe2cc427380810c7a05dc18183010aba01240958f550cda220c3bcc8631149139e00586270ab60484336803b10e20ada232c059078e2b9c0da80eb036e13ec4a08533088e0f043dc84650dfe1cb439582711026317c58a8b09165a27fc5f08b6902fe073c23c800f068612744538909121e220c2738a491496288c4f6828d06060bf4036900288cb06dc27d89410a6606d402c83c10f720f1c573877902b632d4142817f019e01f43a686eb0ff235f42328d31076e2c4c40288528ef310d40078161039e0a1423b83f10439) (q (ReplayFast.packedGroup 6 0x1a8c1dc8e0d1e4233ec1bc83f5007a106c5cf87c3074a36ba3e1c4a1095a28a2351c1e7044a08bc8c886a3172634420f3d19103ce04cc35184d30a42295452e8c4715aa099c11387428d4704cc076862d01d62ba4340919101ae0f341bc83211cbe20542728393143a25b456a86a304cd079e07680eb0d02035c1dc8db31ce236cc4028ae9232203b431680e501d603640f38135025a46742f385f709ae1d7c57f852114aa296c5f08bf3121e21543e1880283cf079c26b852114ba25b456a8ccb0d47089c5a541e79b661a0407583b901ae383467d83f5188620fc1538bc706761a8c84581e69b67035c075868101da0ee467d919101ca36bc6d984c50a12148452a8a5d188e2b545a586d3044e1b1c6e5cccb04ca2da433b8aaa9b67035c0758681077238341fa8c43075e0cec351831d0d4a11a20f3d19102f631dc4c98c11044e311c52d82630a4a06f422381e703f51a8e65186a3013136be1dc8cfb233e372c6d98ddb0c612ba6076919115d218b43f786d90e862b4c5f98d9f8f562162574c0ed0c5a464436c874315a62fcc56c89dd165a2b3c5ef80e501b22ba4099900702f6367c42a88151cd2202c4088b9f19be01045a08263040a089445c88e49b3f03b406c80eb01ca18b48c88ae902661b643a18ad9165a05ec4ee9007159e2f7c3f18d9f102a39a44088b9f19be01045a0826304d2081411284df11723d8a6cfc62d0fc61b643a18ad916ae367c3cf87549b3f281c4b0804323292ba607691910db21d0c56c8a5f165a1a0407583b915d212d45e58c0d0a4a13142238d9f107e210c153911b1895367e1dc919f1b3d2ba6076868115d236bc3164e719ce238345cc4e71877233ec6ed919f1ce20de276dc7e31f31390e73a8e429ce30ee41d3833b1db60a94738800e9db70ee418b4daf928a1cda574c68101d60ee407680d715d220fc153919f178e0ce46d74ae989fa1a0407583b901da035c5748cfb233e387c31b833d17323b6c8cf863707ea2e641dc84fd111639bc790519f87720b6c7904edb9db61d72574c3b915d1109e133842704c53a263e08e88a3370e845e34eef877233ea340d19101da18b407280eb01b2467c34086d9234a1d0c56c8ad3165a27fc5f98eef1df641b48d185f712c2277c8c48807101a1d528c4c62d1df6462404087b910b21f043aa880f0c29462627e83bb02f604944a782bf0f72450e18082ff07f60a82836ce6920da43ea77dc7af0fde2162777c6d90e862b6452f84b51796149426784c908a628a465c8b9f16d24682340c0ed2136036407280ed0c5a46448cd80eb01ae04d44098681102e1a9449a9189077638340bf85308d0304d48c880ed01ca036477789610d0227646238c97159a1d0c3638e650ce63bea340c0e501b23bbc00389a713b6258409a80ed232246a403e86811cca1d0c56c8a5f2356072c26791428d03191c8d3874315b22b4c52f8c971df61a048d5c26904c6133c4ac822508a614928d3c227234d46a609a919118ee089c8d38e649ddf04d48c8806d189631dc4c98c11044e08bc6238a5b04ce098c2928c29099219dc2298eeea287450c13351a78cee098a8d2c6d90e862d5c56987a30f5e2fcc42a87e30eaa25848d1c12d234301b463b519f81b20394076862d232220148cd519d826a04cc421519b8f72215c5ab8b150d2639945968961025a4666036817aa32f1f4c19a519593ba25c480383910f8e0cd28c9c267084e072a8c8c0ed0d4246328c7c17b132e34c42dc8b1305fe0c0442c83fb0ed60a82661c78f00a2330a8c6c70d0c29462e1e68cfaa31313fc27e88170e1a1ee427e84f907ee13fc262885716ae316458a86930d820b0416189dd1c76445c732518789fa46161dd8a7aa307204c38e86049f2f205c1ca8857057e1edc7cb51818cba0084552517f8e32072a8bec7e71012214a7dcc7f31f7145ee396874c9d6f15b475b51798e1e1c3442145598ab2166a8bbd0cf050d45d61378d69049142e645684a72172377a15bc00b056e048401d51739dca45c613d81b319fd45be32681ad048945b636a88010bad45ae19082de9a0303b425a897482bb0574680516983da09128b3c45d0a46296c6088c34a2cb220433e8910a2c711742924e498012373c6b48e48a05b12ac816516188c2148a8afc3db1da945765558a690a9d456e13682449f63134c7d84053837e01c4161813f00a545665568b42a2af3a6c6df8210a2ab1ddc47a4f359e6a16c28a9c54f14ce26fa8a8c4bd11cd453e67a893ca29b0b0c17e514b8d262aaa8a0c10d0c5a099c8a08268a29312c42905147801235840d48246a28b1b0c5555141a2822b645968a5f227e450e29185210892114c23f8cb8a2831d0c33b86cf0d862ab4555913f1822296c29185210892114c23f8a28a27f05e40bd80dd00da276a89ec62d021a10fc52d8a5d18222b540bc817b01ba01b434d8961215144ee4b08ad5215244e63678742a26f06a40058bd7197d44ce25a9131821e0de2891c5fd0c06012c2bc51158eb20cf46e9837502160aea783c4ab1451381e52e8ad51c0d3ab65148f55173e03d41b54ea1895e28a2659c4af1965343606e8b9e88d701dc074817c821b43fc08681351c09043608683c908d624fc750446b821a34341e4846b1bb61a94778446b8d4a04341e48d0d222a11ac31681ab1da614bc3878c87098a) (ReplayFast.packedGroup 6 0x137487c8d2f10d2273c5a888e2845722ac10287150c5a04d47cc825b16b2243c403880d0b5a2e9c5198b471e7d06560f391b112760714132826309ba43e40b8842f032a27220e1c22713aa079c8d8893b0a9a035c07680eb0072014c0e2862d01ca03640e18aad15562da44ed806b08a208ac5a989d1137608d40f58203085d08ae55589db155a28144f281c31db60ccc247842f03d626e411584e321f234b468f87ef053a25e2228c223032a43e4130442f88a2116c514422b937626e476d822b1a5a239c472888308a210bc43282d1014108ae3f78ba7101a1e7c465422793aa079c8d8893b01da18b406b80eb0072014c0e280e501b21b34113822b03862ab455589e516d2276c5e0826300d6138c48084dd21f2347c22d81eb13662f7c4c188e10fde0a724eac1e7236224ec07680d701d600e40e280e501b2275434f91b31f332f7c3168135025a2da47cc8aab0d9a3b6a8d9c0ed03ce2764608817b00fe189a8d8c0ed01ae03ac0f3803900a6153439b51af837e09a26d9c7ab109d123e26e82031b66123a697c251037e070c3668d2e960f0e4c1ca833514022b6c167895691972cdc5af8d270e2a2ab469289e512160a7446588ad160e11444524e1f92223d841344e0396b62fcc42a4bc18d9a089c36f81c304c1153607681e701ae03ac01c80530a9a189a529c66f1a591536099862d079a153449d87b709ca205462c8857057e2c5459690fb00d201fc701454d879a1a9c71c43a58fc621520b9c7b7193900e63758941074a00e2029c0ed0c5a07140f380e501d603643dc8a53235e46cc029854d02e523160df819503d5153603e8857186a3bec40889970b7215320b9c62d0f7246cc231807d077613f48d889970b720c0415f817310ae3bec402880f0eaa387c4a78961067600f40b4417380fa118c18082bf077613f4421893b02e5014e231807d12762c5459689ff18960c0415f8053077613f442181739782387c31b833d1189014e231807d162a1a5c5968c4b13fe0c04661830316162f7c589869f0266014c1628d5502e62bd443286cd11cd46ce49d862d0c2e254409a881710ae2c545968564a35f03b431687e303ce1ee48d78851162a2cb430b86270102312a8d7c62d1012185a529ca53162a2cb407681e7235e46c27ccc95712c22a1c7cc8648a363312c30b51af81da079c0408626a35b1f8c4038850a00716e45988301200622928d5c7552353203442b4a5381da079c5294f998b5a28da637c2a113ce1d52529c62d1ce6185a4dbcc911363164c32985508d03204c6378c4a8ccf0eec19c8bc68a9b28e46aa89df228508a63f1895c838b079c07680e501d6035c11282290cce153452991a90776071427e893b14f507168d48039095212ec31681bf00d604b43dc8463038a07ac6168cb9136e26c44ef8bf313f6311c7cc826104c6241c42844158f72347c45240398d02105401c51a9837e01ac61a8997136a118c0f54a538cce035c07680eb01ca079c112854d037e01ac096803d04520f348d4817b1326265c62389b504c207ac26284e5088e294a8d4c3cd1e4146960bd91959a6621622a6c03d0a9a0f3479083cd08e214e449d852f0c5a2e4c8ca91a5234f01bc59151a584fa07ec21d8515234312441bc51958c5a38a63db86268a9b04b4316806d0a9a185c4a88817058643ec4c9899717f616e41ca84c50a66111c3dc83008a9b01b4096803d0c5a250449d84a909761ee40e28c2d1972277c531854d064246544ec8e2917260b0c1c8897114322c542dc8f9910a138a61dd833b0672003c0bf852f098a376c13081af1c51465660885649f331fbc3f191430596337a2a6c62d0f7224ec4a0806d025a3e644ec854d13f61fbc1bc914305860eea7ccc12d00da3e6431687b904c201348c74abb90fe2aea7ccc93b09ca25aa2a6c62d0f7227544ec8c1117e632ec4288807101a205466f83bb10ca2f1c14587730ca615320e2c1c5058e113c2718883085e36ce4b682608ccf08940f380ed01ca03ac06c80d712ae2e7c5008667007212a43518db31f3225aa8c8c3bb08e20a8c88dcddb0a5d3e660998b931f32287469885651ec53e6626f8e5f07260b04215842d066a0f3423882610fa214e44b6893b16ba242a6d9c0d901ca2e7c06b80ed01d6079c33380390d4612a44ab8a01044a07046d9813309be09844ec82e31cbe0b047b1c3cd06f139c640b88549cbf0e341ca87cd066936ce06b80eb0cce25ae1dd83788ccf035c07680eb03ce03640728b9f0cce2584114841512d61a8a6d7c8a515d31dbc150496b882a18b43138ae912d60eec19e833919e20fd414582a305621edc22780810eba0c0c3be85b9161a3bec42b88590f821d524b5c3210266137c5c98c5101020f3467d896a972718b440b861695d3111c574807f038207ac4db8c1121f60eec19c8cf1081a0fd2574c47102fe1eec040833921f63c347224a53927614c22b2ccbb0c4d1056375894111ea23c424c83f5082a21d44398cf10776375400580d30bca1594313466788361a8c37589410d020e9647a88f10072375400580d30bca189c3ba86668073250437588f111ea0de41bd83cd05de002c01c85e50fb60e92340c3bb0d020de2351c4a9097628a2340c33d06760eec375894119e223d452982ef007217941d2c5bb0c2d079e07280eb01b203b406b868103ce))))) (q (q (q (ReplayFast.packedGroup 6 0x255c00389bf134e215c58a8b09165a27745f0817900a61d848b28ea6923306b465f476184c21d8413449158d4e10be0dc857d0c4d0dce50e8d3102f10706058813303820dca166c42f174e0b343c68a2910d222920e0c0bf037215f463381e10c2d06fe4a088f48373144c40a84e5026606e40bc89931a62311c5fd8b1307260e5442b88550f3e1ee43d587e50ff228ec3aa89eb122a001405d891905a906e6289857d102a1394099805301ba03bc0df81b910aa2c545848b2d13ba25c45f090fb072a010c5cf8957000e28144df89a7072607041f5848b0912242c48782610cf6072a0e0c3350fa2242c487867b085a1c540e5820f04c106e607780530fea1bbc0dc41bf81ba144c40a84e5026607040df916114b630445f990fb10ae2154035879f0f561f944ae41c1872631445fd806b16122e7c42b88550f3e1eac3f28ba6837f0c8407780dd01ae144c40a84e5026606fc0e089931a62311c5fd8b1304c2215c42a84890f561f9458341bf81de037406b81330382264c6988bfb16260e5442b88550fca06fa0e0cc351ec506fe3c181bf03822e7c75e87af174d26ce2a785d0923310ac1304915872a0e4c4b08b07009a1224130424f87de06cc12749138f6e215a465c855118334cc0bb488f90aa432c2eb47618e2a083a289c81509ca04cc36689931a62311c5fd8b1307260e54289826110aa1f1c215800110ae1e0c3b08a3b13d61ee416a45138a261c7440a813309ca1b344c98bfb072a0e4c6988b13000615f4244885710aa1e0c3b087c715b6280419a87f90c2d1b963e983351cf216c2289c81502661394366899317f60e541c98d3116262f8462380030a26099a309c0d70ba9144e244890f10ae215428986bd0fa21d8466f8adb1682280445b87f7066915f640a84e50e1e184c2be86cd132634c45f08b131222226442b46cd826605e400990fa8c271c3c40a84e5026602a41c98a1d1a6225b40bc80af106102a605880bb015205e22bec13309ca205438786cd0afa144c30982c3000e25844d386e50726223c42b8b15165a277461a82690cee072a447c2f50f5e43ec3aa8d310f8e2c4c42a46e5943a2fec6988b0921f60bd442b46cd8e1e2054272813318b20e541718b5b11322442309c70f102a139409985130afa3af4021804d21f631cc134457d885a10ac70f45138f061e3442b8911088b2f84584430f8e1e135c6e541dd90b21fc473441b98d9a0a2c069805301ae092c64684130b3200d447a88f30936230410f83f506f2034406481dd088a06e432681d7061e1ee415d8759118e24d448b89151232117c1f283b7057e0bf44fe85b915aa2c3442c85cd0e861a84386857d0c25111635281ac861f0f3418783051296244c48c844483bb126c10f800d08260fd401a89411266231c3ac875b05760c3c1dc8311060a144c372864b035a077444784448dcb06e4372864c8d9b035c1bd86cd0eef125c46046cd80a616ca320caa10c09034e02980d70dee034c3208da106f5190637b86410d9a23ca320c6f71ca516663bb8b8681a7034c02986f701ae190410f800b01a2033c2f2837b0b32154c2aa864d191a104c1fa81b9057611a4372c1d703f5190602986f70b67035c12545838eb23b1a069c0530dee035c37285830bca034c46588f511e61f6c46389330c8216cc4d940d381ae014c37b85830bca1b941bd80d31367087c125497980ce003a465c777170e091c068821e8b07014c37b80d711960dec6d485829197014c37b86e501ae092c460c0cf043d1b9606b80530dee092c02986f701ae126c24b88f306f61b363bb8b87191918662b7856d1e2117d63e3895c83c3204c0f045ad97ce2152247c7c5202e16ba228c5f712f602120f3c3b91e41065646087e080a7014c07681e701ae036407580e5032a189a199c4c9099e32e20f0c71d1b310656353862d0f6e07840ca833315022c5442b88590f821144096817b1822296c2478add10061da42c9856f0c2d153600782a5044d123e7818a271dfd11463e0862d0f6e17dc00389db15fe269c53788030e9e1da42c9869d0d2a15ec5558135189617d41028993188e464c1314333965a297c0bd812d16d22e7c199419580de2e7c4ed8195162a297c199ceff1e061f0a0cac08100d218b43db8333044e065462f8616866718b412dcc9d0c2d089e1dc8cfb1c1a0fd462184690629078631687b7044e12d419983b903c2096c67843338f6e117c53e808114b2296c2dc8c1117e60c0465d8efb10ae21643c4812d0451096e25a862d0f6e0a2c0ca845f14fa020430c41e1896a135c6068a5b17e6215c42c91ad101a1fbc5d38b9f025a01bc60c419587720a9415182a70a1220fc115800f067606541d7858318860c1c184864b0cd207840fa422b8a1220fc64583b91f020cf419c875d07ea222c2348e6e832b0a8c28482a7107e322c1528195019a06ec37285e4844f12d409984d31796306452d806f17e62e7c42b88590fde39a20cac2a3054e14241dc883f06760ebc1838309197d014e0f380ed01d6035c01c80530a9a467c0ca8471079a46445e38f2b062907163db8f6e83871b3436f8aac832b1a5c34f89d503ce46c449d80e501b2070c38a8205032a2e7c09681bf04c5065606b80ed01d6079c01c91b11276070c45582050e2a089c4ea81c501ca03640ca81bf0382255c543822b04ce) (q (ReplayFast.packedGroup 6 0x3dde08689429e7f3cfc08688309e7f0f04238852f078211c46ed8f3f0fee37e44a0891d1ae53cfe6ed83c108e235cc795c06904fa1edc790d19502f93c4e1e0852e9d8f04d44608c5e9d5f201c5d34ea7877611c48c8852f1bb607f48908ca29ca70eec7294e6f87761bb408d8e53849639346ed852f02fe125c1bc4e398fee2162714d19502ed336649d8cd9197d387e0038a6f0ce615e270ec0e900ee05da6f4c8130e3a21fc2ba8911098a138c26e8da9088e10526e5c0ef02ee33b403b806d000e2e7c53790f9085e244443f85789b7b0f0423881fd223536a61dd852e9b4334c45898e729ab7250c40988549a871ba43264d2f9a66215238ac4530ff203bc60e817908d635f4093812d01022e7c4b08c3516262b5438a4d098102187238ac61d0e2a2d2a61ac859211a42443d18ba6983b34c45898aff8f722162573c5d30baa19642a74a438f72307421f445388a6043439e445381de135c39e870f08a6127c610852115ce049c0968a5d00ee44ea38ac6cf2151114e26b84530e790c3e61a830f026a03bc4a6808102ee26544c98b2d1afe2eac633891315fe34245d387151002380436d86c90d2a2ab238ac0ef0e2a02a4187894d026a02040bb8b2d132a35fc5d589131326319c6848ba715fe0f2438e8a43051e2e7c2d18d671b31290e0778135010205dc59689951afe2eac48983c91ace2b6c5008cdf14862e9c0778135010205dc4c98c67132a35fc4cb89691b32168c19b8b9f06c61a44200819d0981342638e88190b423662489c7b50a7e0a443ff8aa70bae244c1b54c35861e1c7409a80ef103e25345e0c08120092bfe187813501de02a4036817713261c544a683c918ce1c742b78f1292a70b1c4b34715826a03bc7ea4691851e15044a9430f821a0c3c8414453887e0c3e38780ef14aa296c52e8c4718222b540bc846b0e86049c5b486cf0dae1b0c4e0820f061d066632d854e815306e4229837301021a4439e81b90c5a04cc272845306e60204348819901521c7438a4199982e250a054cbc108a60dcc04081b90c5a04cc0bd899318ce2fec623899709ca1c744128d43202a3664302826718a202a4675859f0b4215ac2448bbb066a28044d48a3107da255c0e58199052603a44a94715904a020407781771a2e34544ca8993132e2cb42d1859f0b4215bc2b5856d1afe2eac5fd8c671776356c6758f550e2a1ed43ff8e1d16ca2a9c489c6c110c6236c47a4715947e25a43aa8953034231c21b9c3730d42114a1b9c1b91a5e0dca320ce1714510dce0dc8aff0e2a244c39e845300de01e40dc862d09ca04cc41280a9173e190450289d91822325c17181791b320e4c07785a108fa0cd2054c133015203741b983928e2b244c57f81b909ca04cc38a873d0e3a209461a81791326311c5fd82670c8202ec1c94c35904a1c74489845315fe01bc03f8079037218b4272813301ba03bc32089d9188e304464b82e314aa36f430283950a3615b420f8ebc8c83114c037807913b627044d588250e3a01fc0dc862d09ca04cc6a182670c82083c323859f039636642158d09154519061f5848903960e4c2b5864114391c56229806f00fe01e40dc862d09ca04cc49e89431842148406e80ef14ae29544ed8bdf188e2fec5f08c350e361c5455586db10ce09dc47388e30fd223f44568b06986b276c4e089ab173e2814272826704d230d472f820f0856191c0e54c3587d60fa4791491388a62bfc0378079037213940998053122605e44c98c4717f6319c697826704d208045cf89f1186a209430283950ada10ac16a4c35837230d2697c71d0e7930366978a2895ff06e457f8913181a1cf2372c0bf0dc934be5458aad0dba14f42eb85d10f8a16c2639c53f0ffe174a606c13309ca114c0bd8993188e2fec4128d43072a1a9c2158c0c986b244c39e4c0d88a604cc0bd899318ce2fec62384e50e3a20946a18605072a013c2b682d50ad63aba5fec299080e3dda418c94307b638e2104c2090d621aec5cf85410ba11a460dc862d08a604cc0bd8c1114b6264c62384e5021a1c3c80788310a46148413486990d221b0c23f83f9084228aa57fcaff178306e42298b718d421cf25a3c6bd121d2c8e3c1878f0b252bfe0dc862d08a604cc0bd899318ce2fec62384e50e3a20946a18d990c0a099c62883950b46167c2b7856d091210ac82c4add973e28120cbc197002a1142513c6e1100223924eac6e12205272603a8b7c937312dc1b5445388a606e4489894c93130b146aa875500ee3fe4638491380a606e431681330e1e44aa229c1b909ca04cc489810d0e1e26248b389b902f230844c98c11188e296c8a082690a460004210867708a62dc24dcc989122606e431684e5026603a489e49898372244c086862d0e1e1394099861f104a25740bc8fa3132630446238c6715a620c41348d990e8619dc367847f1bd1257631680d701de0f4411083790e860c845fe4913837225323b0c6c10dda1fd42ea457d83f632fc0d681a90c9a0754007451388e22bbc0fd8cbf03aa395a217c8810e3624420dcc81509ca04cc0dc839317f62c24489842e86471eac3f988508383395c7ef41b9837215f471481c10372144c40a81330ec20c8c21791a710ae17dc58a8989165a05e402980fa922b06440348cbe8ec32054272813318b224540e08513102a13940998b230086) (ReplayFast.packedGroup 6 0x295452d8b951afe2eac6238bf3046e0dac2eb85d510aa080400f865d0bde17cc5be8c2918553b0e01084050ee23b0a8e8c6d70cae08ec4e68a950ca6175a8e7c6c30b3e17528dfc5a1103a180a8dcc387070a180a856c2c307213b46266851a833f08ec11b82110ac626fc0cf8a30967b2cf465c4e3f8676041c5e34c3f9c7e0eba2afc07f010201a4768855f08e2235a5fec3fb17f9157e768807f00d2157c46bd1c7237a193465f81fb03620744868821907e9157e39e807f1da2020423483f5042a126c24984470abe07fc856872b00de01e403487b7237e30fc8dc892b125e3504499887d032212d42928a5714b2296c5ca8b3117e608d445288d710b146fe03f80811da211a41fa849b0926111c2af90ad0e5601bc03c812502520a1c5cf91bf102a0e2c734892b0a4624cc52d87ef17e6403a768c55f0e5601fc040806f00f21cf48e78ed1088e11c43db91d12372049414284c51e3a148c40a91c2a37301fc04087b708e2111c2af872b00de01e461f91b91822296c29284b512661572768c07f00d23b4465f4c3f89aa30fa8e8cc230502131478e89f9024a30fe40a8857162a2cb452f81790a423c7c06c8c3ea39f01a403f91d10e56473c8e081ef1da1474639581d3239f0a048e6d0111c95472e54c8a9514be2d3c28e844d1db146ee4a1847113f2094a8dcc6171fe703b40bc4ed180fe01a48de891900d201fc8de855f0e5601bc03c91bb0e7a2e343db861701da1d344a08933102a215c8dc8b15089a115c5968ff31da146ee034807f237a157c0fd81d107ea193439581b11c960a1439e8f1d102a472a856c72b00fe01a440291bb237a42b48e3864d03f632fc0d881d1039e392c1fa800f04320a148e5cd9517ce472a6fbcdf702f1472e2628bcb09e1471e8de891992321932856c07f2376471c0e883f5215a47264a08caca15b01fc3958069237646f439e91c70abe2e34402806f00f21edc42b8b1514be3c7c3268cbf0e9a06c48dc84572159471e03f8069237607ea308c72b13f2184414351c5895a3fca8e1cbe710ad46f60e981faa377020403f846907ea1844395807f1d9607bc2af807f010211c4402872b00d235040e991bf238246f48dd51c19a8609228dec471088e20148de51bf888e1cac10a91bb237b12d42928a5b17e636528ddc4470aba46e6499893d09aa1edc8dbc857236b2f9c291455f8e5601fc040806902ce46d44f98ecd1dd20a1c14281d1039e0fd465a8497001e19340d88cbf088e11c48db88051072179c3db855f10ae2c5452f8cf5171a21c433651b787660c2c1db51b580fe0204034846f03f601fc0e9808108de01a48d9caed197d46b665f81fb035e3b9a766c9f3050e0a140e88ecca35711347a451919f86039c4ed4fc382f205f401f8fc2a28b06ac0d689f31dca45da132c70f01522b645698b2d17e6423487891b1174e099409690b502f6131426b806d00d63b262388f1284cb09940738ec8a1e3203487c50b593ba2cb4096817b008209a2132c6a504ca05e40be8373007e049c426c077173d099638780a909ae46441328acf15b22b4c5668d7f165a297c5f98be102f23c0c290908d024e127c2558cb918e2280c5b48337002e0d9c3f9884d235509968c884d70d4a1c3c5a586930d3646b48a2817917e600fc84682650a4629546238be1216a2ab48788911101a2e9c8d8c7f31b3d43c684688991a4a1fcc42c50b5a11a1a6c38786af0d62243c486880d1132220c42c90b521e109968a28bf3211a135c22688a3113a216442b87f3101a2e9c4d68aad03961abc358890d1ec209928a2c4d716b645128d6c4d7132630445f0914594b63c0c2908523093e12ac44e91451451464626b870f02fa342c4ba89931822113422b849f17c22b4c5148b4b0d261a6c44e9145955a1abc48644458ff2111479087b92322135c4518d0a888b1fe422287b900ee216458a8b13165a2b540bc8b4b0d262da434d9144888b1fe4352870f2322111456c8b1516961a4c5bf908d10aa1a6c361877f0f563292222c4d701522cb45098a5f02f23c0c290803f024e127c25584511972005c5018367066e1f343e8908d088a243a8d3c10d1299467e35686bb0465464e484887f110215e28c8c6a506e5459e3db807f1e4145061b3836907fe0a7a12bc4bd15d61fdc36c900517261a4c34d8aab225605e45b48257002e44f611b913b97620daa895c7f7132a34c45ef8b131fbe216280bcd3d182234c45698b13200a1a4c34d8aad201e1fbc3f18e6921f22e9a6d5cdab0b62152480b4b3b8da61b1c59d484d909a1e7c488911b8eaa440e4418c709fcb0cdc50387549fab1d0c34d86c7155534a6004800d02392e4e36c874286e734a41b98b931da5268e4d181a6972734a41b98fd51a7a34c45898fe51726215c42a87b70ff2189a5c9cb93102e1fe442c87b70c393f96694813306e63f54238810d1a7a264c6088d31188e2b4c58986930d362cec38290050e8624d436086c71fc92cee59d8aab155a403c3f98e6919be43e63cf8856a01f21648078854a0b31fdc73f8859201f1eac73450058d8a44327efc4bd0db2227c4734fd5978a24ec1e684710a5e13e4151891d063d34a6694847107823e662978471078235cc6ed4f3f88e20f048c8831e9a5311c479f8da919460cec1e08d291bb515ee3db8a75173e15042c986950af5))) (q (ReplayFast.packedGroup 6 0xa146118125230a14c292ac069180e308c053872d024a495413e81771a621edc5898c5ea4ab01a48c2cda102ed301e0f8853295bb2b7419b42539286094a298c27d00d211c48dd81d30c7a2dcc8c287f7180e14c440b81371195301e3a48d5b050a2c540928c06a3770f34297515387ea086465188d6a1cf073c79e4f35897a2e546bf8bab04721fac74d85d51e6a455a33fc61d0c4e11c40fd81d124aa461465f8ce3039e46f433f81b70e9a250c49d88131cfe2c2c5ca8d7f17562f7c32688010322193c0d981ad03620fd425e86e1001e32d411c8d830bae09dc8a99156836f20040e78deb0e5a09c413c81b3035a19a40d891bb097a0484370800f102621545858d7f175606dc87385d4a30b25043a6827b0a6519fe92a8ce310024614298874d129a205c33f8854a30b338c40089431276204c73f8b0b162a35fc5d58b2d230a005c01181770bae04dc3708dbca4ab11c465f91bd24a719943264ce388e20f34671518588e246f43fb836b097a246233fc0e9162a2cb4395867f1ad62c544ff895109f614c42998077088e3a12298c4fb078211c42984e858f723a1233fc9ff165a01d40bb813709f61cdc23187b906060a3c8c244778e5625042788a7b1bd61b9c327872d0dfe06fc438866b11e222fc3ae877d08ee18b41e483d5129a323c09b8825010205dc68a8d17132a2cb42b58d7f122633f223bcdeb0dce250439584f114f632b41f983f108ee23c4453864f0e5a1bfc0da88131ce604dc1f18b1516122cb46338be10c0a180c484867f24a200e431380d7010205da928c63d0b3e2ac63548c09156106fe6f586e7037d493e43a89f8a49b06d43fc8815180544464468bda9b57308c14380c904391d8e07584a504761d8c4ca8d7f06d626e41478f5c8ec7037c075823b094a35f40bc846b010201b47ae91111eaa26e453687631422153c54b874f0ea236ac2ea524b849220bc91252498ba20d842e7524783a6073c6b48d611c9d491616287a70601490e3608e32a4831fb42d085d4a47f15bc039896692d325a438c8713155948f638087428d3305ec34c923b9fea2aaa91ccd431bd61d3291bc82518fd48d610a81ad1a820914919c1cf1b9d48c662183f482472fe46ce831906760262090c1210016048a7fbc4b51fed351e3dc8d469fc31d4c7f049139532244a6d5c1351b553f2e38b8fca95f700ac57d522f97f2218212bc0eb04ad2c0658083f4a27f387489f4fe788da4392719c9351fcd247e48f8e32a40f0024903469180f61a423b0c7610ddd356e6ad893aa22b0ef488a514fa29e250a81bc733206d48b61b78f2c9f6700347d94b038f562c0a57ccaf91285484e40b9212a457205c5954a27897a289a899c1352305093e325824e991f03b464750eb896644ca0e2c7b90389261e270898680af0f1c02b508b80fa422a218c43121d53d1e09b8f469e9b04dc7a64e8f89ae3a3a914c4b314f935760298d5ca3c703fc8f1514582ce451282bcd0720ad034e069862c876b14041da52279276257a463c49b118d447601a911ca44b126c10f4bef895e2fba911c21322d2029a910c805102e487e19d83b2a2d725c44ff82ff22d60e3a90ec321178d486e42c88570fea205c30d52198dfe2d5c40a88170e69485e0e88213014d485614383b3075a07446c75213900a204c9094e2f828a1c748c18e2f1c05484e28483b2a423024c053520f9b1e0eca906c4d51861482e5958632a413204c8db51b5a36a2162903c64b03aa06ec6a04bd9914e126c24a8bd9121d2cce3f28b32a40b134c2914e898fc63a2442a52038f46203c42b520189a6051413451ff8fea213a8fec23b046a02bc10851fba19e07ea634cc6918e147e62d68520a3ef0a8c1154ce38a5e338c4fc51f58f1619fc6524ca98fe232a28f9c70f1c0720547018f6c976336fc5d884a485e71fe436b84b105e526e614689b89ff71fbc7fd51f190de0a844f38b1ea3df1d6c17651ed90ca3d4c8f5c8e123d31abc45c51db9d7a0e323d6c7ad23b52fa63fb84b317d22142025c05100960e52776c39507260b1477651e7840a1abc11b4c6f86020c0c1628405003e31ba8f2c3c3063137b63d18deca3c70f4c19f8bc697c723945f1890899bb202c4088ca686473ee466e8322a3c308143638236a3b71e845d343f98e1e135c4098855162a2c245898a5f17c22b54290852318fe243c5a583f9084619d4357848123b5477e1e191dd97a6063a8edc6511455476642a88571df61f8c3d18754a3af1a6432451d5827e0b0c62c4c6198c2321a8e9c7d3064a16ba6fac7f70fea044c1bc4b7d90aa2f745c94b2b8f76215a3b2c1450c051d8e1b58df50bad11760d681ab1e3a45da1fec2c1058a2caa17bc86f155a2c72179c0f705e608ec4e68b95152a283c5f98a570bae17541b5836910aa216429085250ee21f4c1fd84830efe133c65342f381ee0bcc1f584cf16fa148452b8a5b172a35fc5d58bf3046e0dac1b485d70baa215410282010f9a1dc485585b1151639a2179c0f705e62a645d589d114262c2c252836b06d2215442c84050f9a1d943bf8ca685e703dc2eb85d50cba008417985210a4a13241fe8c711eba1174761836b1afe2c2c42a88590f961d8c3bf875485e7295c52c8a5b172a35fc2dc8bf3094a0dac1b488591d861f4c17982f90f460bdc40d4b7d81ee0f9c267852114ae) (q (ReplayFast.packedGroup 6 0x100636c885516162c545ef8b2d13fe239446f817b02f212ec036807701b217dc4ed89df19720b0422787b910ca0a8417e436d85ea373c1228835204d0bd60e98e5121cd0bbe36c8b9316ae31dc56c8ad30f461ebc036807705ea2cb44b88bf302f20e4442a80d90be900de1e683d50f7200da083c7f518c100de1ea83bb24320db40058037005a12641e683f307e21b0430486a10db21b5c45e810706f61004177852d11e918266e782168803288436b840086db0eec1e683d506da1b043dc92188ab3373c705436d806e0db46e7902686db0f341ea87b9006e00b427882f906da074c1dd83d50d42486436c86d7080222f21b6c3bb014e05ac3074037805a1bfc1dd83cd07aa0be4278803d039e029c0928163102e1ee442b8b1516122c4c5968c6717c22b543028603006e0db40bc869301ca40f21b6c6ff114e409c12480d7023606b40bb8e1d0b46193404089611af629dc8c940378dfe1b045ab402d87760f341ea82f909e212741b7833f06da14b42ac802d048a06a400781cf014e01542be402d85f213c41f8802d0c12308c0e986a1006d182e305859a8c1348643dd8a21006f494c830402d85f213c43dc9219050a410c092800f02d600b407681791a622c4c42b8859102a1fd449a402d8c1200b401b8cbe8ab30be427883f10d82092c36c86d7126a1ee440a8857162a2cb42ac8285208604940b58cbb0c29156649a86a1144210064a4861486db0be4278849d06de0db4360926f04950db627882f9093a0cfc1b6836f07aa0f343dc85330776486483582851846410c92e8857024a07c40f7800f0d422c5401d8b2d1fe6155a17cc4f108f20fcc1f881ff042a126c10c84970d42188c7419059088e11c429682f90ab20f541dd926f2432322484f840101ae0364072906b16ae215c58a8b2d0d361a4c8768703220b2aac7fa919913b543b667b892917b635043c988930c9644741bd506b900a205467b4401880227346088bf302fa05e442b8efb00da01dc09490ec8803188c0ff8233046e06442008d41037a074c0e790d11252193457880110ab6193c7ae803b051641aa84fc0ed0fea3c8442c806d00ee2c2c58a869b24e9322688288f104822fb41bd920715e115661f8821504321a8482c84711d06156436c86d724ca18b22acc21501d607fc24d82190d423a0c1f8905908e20be42ac9265097a1fdc84f82368ab3085407583f104321a8482c8e830a5a11c4311849b03fe13c41e485590c9a074c6a081910466273460881791ad6049477445598c5a03ac31181ff0c9e1564868800f1a8200f40c886650cd608cc47789cd139e12f43fb8c11152a2d4413b8df308d632242eb45598c9618b400481b10ab60adc3ab85590b0a187a17cc7b90c5a0f5436b82f8a0b3188c8308a2103f619340d890d085f30be493288018c5a24fc88242f981d612f411b89cd182205f417c913d0fef20043fb862c9d0708643508215092e07fc278852f14f611c49398e830f7218b449c893f20f2187c36b8801097a1c2c89e82f91b493a0e2788215092e29ec297847124e607fc741927124ee12f411b89cd172a30445f98acf02fa05e43a1806d00ee049434d86930dfe0a1c0e7921502523fd45cf8aab20b21c0c49c52779cc224fc02c88151b122d5c42b80770e061c245858b95046608dc32b84b7154949c636c86d30d8e398449f8059102a362442b8077162a2cb40bc8ff522953a0e278852f08e2125c24d82151d061b0436c86d706f20dd4479811905dd3a0e10a8219092e3a0c83cc62d06f241e41ba4e8389e214bc349869b042a125c53d847124e63a0c4a28059102a36245ab885700ee1c0c9388b149d0713c410a849714f614bc238927303fe24d474187f51e422164036807716162c5493acb9517562cb489485d5017205e2741c4f107e2085424b86a10432188c297847106f20dd408c8af121a20aec74185590c2a018490982870dfe2d5a939c0d701d60de2938cb2d15563fd40bc526f8d821b64478526d8d42188a935cca30c464344934c0a500aa0a1a930c02724c1499e575926587c606d2931c49704320fc406b83bb11ae185c92f828721a24986015837aa4bf01540b54a218c96074c51049659c220f544a888150e9a1b04223817f0a4e1ee442b8b1513fe259406b925d01da2dcc31381d30102308c181849720b549760bf82152101259640a87b910ae2c346488b1513fe2cb40bf8479088e496c30e861701021a543fa81771c8a49141818965025204bc2bd83ff1451496e40a87b910ae2c345988b1512e22cb45858bab02fe11e4223813702ee33ac03680770102189c3fa85d50bae168c4b08b9f156e28a432986a910d2220445252599282254470883d507a6205423b9255230a05fc293846d0aba0df43dc8c23050e0864092864d10ae2c54596817700d2020430e9257a40e05aa8c2c47712821d345c686ef03a646f450f91850c3a392c2c38f72a30b01a409b9184a4ab1b9c3a64477928237ac373847702fe493e47a924f0a6545468a88941036a0f8c29c515190261fdc603c85512ab255458a45319d2a2204241890911520cda129c531129a301c61180a71bd61d1404d915108e2094a8a8c0551a0e049431680690b0e02940b5802d036205dc1e4866d048e265476f886317be1b844009150980f14c44a18c068a6301a492a893b0e92) (ReplayFast.packedGroup 6 0x29a47108cdf0a9e21fc41085d7152e1e4260dce2106012006238852f0a6625141ed45a5805a1bfc69980590e6a381427882f902ce029c0e7803707e6159c326864f0daa1fdc077847910021ee442c8b0b16121a4c3508d7f17562f8467685d70baa38dc17585a5064212741db8c1b118516961b39135051e153c5318c2d1812220c2d286b91212203451c4e378fee1df43ad88c3093a0c841b39135051e153c5318c090b4a28e2699c03705f213c401680590ace252431f877587923b72398c0c70939159e5f881d30e622324053824920e2330482b4059806e00b407782f909e211e46f186ff1c92457c76f893f079214cc6998e83035a06a40f98ee51c6e092c3608d690cde35ec341882500b226544c98bab18ce2f8492086050c06167c350869b155a2d0c2cd88b70ace24243af91f480b305dc70e806d0102166c29d85670ebe1dd447688a71d762a3c02c85d09d7720946338be1237e1814484887f19553a0e7418de29c9313c417c802d006e378c0da8e491d0709141248d6903a61cc483880a69c9334cc3fc8de30dfe03bc0d68ee5102e21545858b1516122eac5968c6702ee181430180451c6e092c3608d690bae19bc00c80589c6f41c486780a69bc70a1461181d31ad2092412581a90186047a699c125026e0a147748ee51ad21ffe0d68248806f00b407782f909e21b5c3ff87f9006e06d46698d6b02f2049414286ff249a1cd2669c995182234c45d58ad3162617543a1900f0d662eb6349869b1559041e4538a26806f00b43ff80ef05f213c401b912b02f2049414286ff100235ac39a8815020d200623884f11e251ffe36b802d01de13c43ff8bad05f23b7c27883c900160024350861f1ad605ac608828515a6334a3ffc6d7005a03bc17c84f108f2378c76f893f07b60f242998447100234cc3ff87ed1c6e049472581790e1631d271bc6d7050a029c37f81bd039e1d0c6d2800f15b22b440368077015627fc4c389611aaa3d543aa87a705f920066f188bd100134ce2788de31dbe0f6c01681210dae03bc17c84791c6e05e40928d330932200271bc6d7132a30445ca8d7f17562b4c4dc85d70baa1d0c37f86b30d261a6c1428a312302392c4df82330b4608426f1c4f1175b2eb423883db0a5d34ce14280a70dfe073c3a1800f159e03545d58e3699131fdc25e8995132e2e546bf8bdf166208ec1b4836b1fbe3ea474c8d8317fa007c6354bad805a0be427880378dae03bc01b833f02f2058c0928a11050a2b5437f90250e690cfe3fb84bd132a30445ca8d7f17be2b4c11d823706d6239c3a186b7051e1a4c82840378fee12f436b80ef006e33b41b5828f02c626545ca8bdf0476360c6354163897a03bc3fb836b05220a3c1b486d702fa05e40368081024a02dc14289610dfe29b47a891d10a9e2eb201bc6d71422283c69889cf169e11ac11d8d8311ce1024635402d85f213c4016852f14f611c401b862d127e43dc36a816301da34cc19f8c8906f10cfe694833e9a6718b4076800b20f2322619c86a10c3e1c2c63a8d6a867f0fc4007833f093a0dd415d8c618eb2230a0b1c2f9006e18b4278802d14f624fc297908117e2373c0e780a700c20494771803d01ae1bfc36a90f708e2058c3de87b30f4e187c0468825191238746304c899326319c30291bf0d2632aa0b1c4f1005a14bc17c90810dfe29ec01b893f0c5a43dc238844708f2035c6e7803d039e3b8c05381251a0e01840b188251912264c4cb8bfb18ce2cc467586050c061a4c2cf86a10d36347c6ac88a49913209431686d51c3a05dc0408c618c5a1a4c34d859b0a7617d42e886030f5f319c54745f58b3e168c5ce40598b3e168c839403789e200b453d852f08e20be43dc8037128a35ec02c9081122e1cd424e864d067206b409b8c9d048a2c5406b8b2d02ee01a491a405989e200b42978a7b006e251423887b905f21b643d7828509e200b429782f914f611c43dc8037128a1b643d78c2303e2049441a86a10bea215c6998058906b03b43fa839c8f5f245c90c8eba8beb2014278852f08e20fcc8218615102e056c19c83af001e0bac3cd85570b350166092817901da05ec03b806d19761b643dc885716ae2c4c56a8671207a185201bc4f1005a14bc23887b914f60be47308059102a215c58a8b2d006e0db41429043024a10040bc80d701da0de430a833f02d50db63dc8857162a2cb490c92710d8e1b4c34980d901ca441201bc2f909e20fcc01b80a703a6073c6b48e490c12003a01bc4f1005a14bc17c90810dfe11c43dc80591cc2205442b8b0917c2319c58a8971165a11e40928037093a0c841c882c306da092c37b8d690c7e1cc21b6c12501ae373c08d817702c6387404086050c0646fc2cf85a312ae001c59f8a6f116e464a01bc02d09320de46f18dcf0c7e058a016c2f909e20f541e683bb005a00dc1428c232086074c1b688bd117e20543dc8857162a2cb42fa8dcf1ad2409a2fac125080205e432680d701da2fb42a985e517021852200ccbb1a662caa1b6c2f909e200dc6118285024a0f541dd83cd06da205c20085f50f76465465d45f583a6193472580970ab6182a200c7f521350db617c802d09e200dc611904306da0a1409283d5114e0eec1e6847908021fbc3f185f5162a183e3dc88568beb2cb44b8817b02f201b403b80d91aaa255c1c88a010669)))) (q (q (ReplayFast.packedGroup 6 0xdc02b84f1005a11e41f88e610a5e205422384710f72215c5858b15161235fc4ff897118ce040440a87b910ae2c245f08c670d361a84310862b0e1601641618383070218143018c7f0b3e356202cc6a10c421ee442b8b0918ce2c544b889ff06020bf400b8059202a316404180b7021501661c291b90c0a011402c410182020e4418082fd007e005c3508621010604f4085c5f712f5040616182c5058204045148a750d361a4c350907f155a15e4310862b0b3e17f2080c1010d420274310818f01ae042c70c828d096e0d8a085c1cf240e0932080c1250126055c008870b0c06016634d86930d4217d4315403780ae13c4016847900b2049404981570022205c080852f14f6111c23889450f72486c58a8b0d12e22cc401b83930722109416284eb1492292c5118ad710d222943498886806f1ee490d8b0917c2319c58a89ff16162f7c6bf8b9500221b641908df5006e042c5e3828b06060bf416182c1073a1a8c4bf86a101050e7647388e510d221943e88e20806f205c25e80368203205c1e98e7f097a2c2c5848b951afe2f7c6338be1006d016602b802d08f204041ec83d30f7212f43fb921b16162c245ca8d7f17562f7c6338be100b20c841b480f101ee186c34988170739016636c84f1005a04041e987f7097a015c1ec87b924362c2c5ef88e5114e239c4348e991ea62c544ff8d7f172a2c341f8849d195e0164350905880b300b42788caf17ae12741e9805707b21ee423c84470a5a01641b480f706a71a8431540599d36419c0ff83271c420bf41a9828f00b208e402081911eba261c6a082711251040636c805709e200b423c852f14f6111c23889450f72486c5858b15172a35fc5d58bdf13fe0ed46fa85a5097a3d4c74d856711ce239474c9067064e21a445380691c4212740c782fd03fe035c11c80591abe00f4039899f0202188459c91cf117116962d2837901ae1b640898e190bae175401e81cf03b60a1c39a864d0d26473c3278aad0bea1a8c00c8e448b4b1b6447388e510d2229c24e8caf03fe2f5c862818f050e035c08987350472473c2eb86932301159e25e8e9b06d2419c06b8069031d0ed61908497014e159c0e7818f1c32035c25e87f706d1015e278802d02aa0f1c02b852f14f611c44a287b9076a2f5c62b80d70b4a0c8419c84bd0fee437c1b445a589e20fcc72d83ad1236363c0e78286873b1a8436c8f530fee239474c8e9b006e050c4ed8961155629b435c854f0b9e18aa01bc7f70db2239c4348e990d2600dc3808a3118d626fc8fe40378fee1b6447388691ea6239474c8e9b0c0618143e786b91c8631ac1ce80368acf02440f89210873b03dc3fb83691d32360c4128e9509c20e1468f89d50aea1812082c1911e6901661b589b904720a3c615403791722cfc5a08b4314622a246268673042217f411c80f70b5d00b6016810501d60e7402c80370c5a159c0da8137102e1ee469f45678fee1ee489588591f122c4c3498ad51f150be6385881316f904161ce8059006e18b401682f909e204141a4894505ea029c31685331c220f8c0b08cc1022e09121a4cd7b1ca21ffc326410589e20bd4053812518461bfc3168479036a499437b873f102e14bc730824904961ee42238e73020a045c8378b0b162a2c2401e8d7f165a25c46338be102ee33ac302860301020d2424e88a71212464c43f8a6f1446001c14683250b560d9c3f98a3a869312641a4439d806e0be42788471073a0bd405385670dee415c125434986921d647624567873a0be4238803705ea13c40538c2303f611c42998ca3019612744008916873b11c402c80370c5a00b41f8856715d624541ce4567805a03ac2388059006e18b40da8cad1ad624d46088d310e161a4c5698b1316761d0a1cec0eb097a1fdc36c823b139a30445078bf31ad605e41b4885507820494190921280b3426c01bc02d05f213c423c803700b2159c1428c23208606f41ce816702ba392c00881a9048a341c01987310b4a111c4488e111332212c49c860b0ee9266609287f701de1ee442c8b15165a05dc305c0810c152246278802d006e0be42b38285073a059c821815d0e620f8c702484b8f7a187a3bace831d763b722d2c52f0b4a14ca398c47115dd0e7617c84f10ace308c0e98285006e00b41ce84710a5e0f04838916e873b0be427885672086308c1428037005a0e740d481ef001e14bc299815b0b4b0f8c425439d806e0be4122802d09e2159c14280c3023e00cc00890431fb2341c61181d3037a049402c86d50fee03bc82b8447073a1dd465e85a502ee26544c98997175616e42eb85d50d26224467e85f5059615dc4b345a58e161b543fb80ef00da3b7a1cec0ef0f720e722b3c059006e00b417c84f108f21bfc5f885671cae0924326864f0cc2169472489490e62266423847318a66338448b8730933304dc36a87f701de2664034806d00ee3b7e040859b0ad23b7c34985f49dbf17543d7c7af0bfd266609b86d50fee03bc0bb8995132e35fc5d585b919da473c349864918e2113c92289989c93016439a8e491c2225147024edd81de3b72724c4f1005a016436a86ff0b4a1cd440083e31c92369276ec3011ff240241818129052205dc71089950b4e3e7a75dc0ef13ee27f46bf8d3119da05dc7fa8cb89d070b0444184e120d23912724c0810c3d38de85b88e69a67) (q (ReplayFast.packedGroup 6 0x6f4019802d128600bc004805909e211e41f887b902321cac8298219092e235c8689215088e004440a885716162c545868d7f13fe261c09e80eb097a1fdc1b48e9b1372419c0368d70827b20543dc8857162a27fc6848afb06e90466080802d128600bc004805909e239cc58a89ff023203b429784470c4e03ac06b87b901023c9208cce731612319c58a8b2d16162eac40981cf0e920a1424b9215026e04f2080c02d001213c40804033805a0024278803302031d24143403389e207c4297402f805a00bc3a4803281071a543244033806600b4017872d001201642788083014e07fc10c8bd71c2235041e98191097a1fdc613862f16161b8407b8b950471020e2788a7b005e06f4019802d0e561cb402c83df07a61fdc25e83c707b21ee46138b0d130e204c319862f0d2a434a019c02d005e37ac327872b0e5a016423c8941239243640df8e11088e11c441288630cd618cc1e983df031a18bc3de80f70ff221546a08b0b161a06f46bf8bab0d2a2cc44c389b9114a31c443f86490d962d92017c009005a13c414381d30c9a00bc4a09254805f13c40048285005a0fc410c8bd711ae11c442f87b9050e074c317864d039e003c0d88059005e38443a683d3078e19840c58625097a00ec14590d4805f13c40048285005a0fc410c8bd711ae217c02c810b08e21ee4223828703a618bc32681cf001e06c43278497127614b45dc90c5031e1d2c5bc84bd0c66482c019866d06462c2c586886317be1a545988fee8013016401681250106086424b826d00120554049815717ae040450f8d410c9a4474238802f0cde217c40b8119037625042968149178d06ee0c38e10829312f43fb810b1a8d046649d818712bd042e370862e801300b4041826d04ea0864092805909e200244a1893b1282077c1be810b08e203ac3fb81488217002427880590106086413a826d005a0df429689431276077c4a08497024a094c0dd839d1a82046472583791ce6035c0854119823200d45e3439d84ea341c935802b178d0df650f926b03f5094e23891ba83771fd4076814990aa042e5858b1502162c22004c02d010609b413a82190936049402c84f107e214cc3a68471001205244a881bb01da0df45c692591256184492f9256837700b40a4895109e2020c299847104ea1d3424b8219093601641f986170dd6178492f896521d90526278853308e200243dc802d1c22049402c80eb24ca05243fb862710b202044604009810609d4016874d1c2209b410c805907e21cf41e4925f02d6350400486650375052670884f10a6611c4092837d24c9042e5d58b2d18ce04f2041c02d09e2020c6f5872b04f20404085853308e205246a0825300aa016401680eb01da2544313858702d5052601680830e5a37ac13c810109e2042c299847108ee111c708872b0c9e1bfc0928059036219a43328149001e00f40b08825073a39cc5858b1516122eac5968c670c0604f42ce80d701da17921cec62d129a0f5407687bd010241bc68b83bf1a29052606180cd0196056c24e8825114e230c3ac8b6b0bca0dec37080ed097a1fdc1f18a2717c625345a7887f11022a545b2410b805a1d2404141018292024c5eb81b11a81020e0928059005a13c461181bd010604043a68943127625040ef810b02aa05240ab8bd7197e11c490586330c5e2c2458686950dc21fd463389871a8e1a743518ce71559042e01684f102021d344a1893b03be25040419043024a0164085852f088e11c43dc885716162c545848bab165a27fc633813d01ae03ac07686170c4e0204181828b178e199c065816a827b05dc04086270c3a1b843fa85d70baa194c92886730e2e1812085c02d128624ec0ef894109e2049402c852d197e01a4085817704a634c45898d94821703ac07691bb0776185c313858724bd040604184f11846074c821812500b200b423c8b8d16e604f4076810b020214cc223847106fa1cf44a683d507921ef4040816b02ee02ac4cb85b920cd0df62388059049b1ee441a410196e62e340928943127604043fa81df00d2232a085c02d09e2042a09ec02d09e2061c085c74b14f504062968cbe810713c461181d324a600b42788c2303de14cc49d894320ae472429781ed03a6410c0c38083036219a4725800f019a032c24e88c30eb616142f2863d0b35020e27890cf1845016601684f1042a00dc1be828503a6350c8e0824b03de415a01bcdeb0e4e06b48e0402d89e200b401b821500ae48440e792471ac22fc417a40578212382a01bc02d21fe015c278802d08f200dc02c83d907a61ee4041885716162c5434d86930d4235fc5d589ff013a040408583f1088e288465f81fb039e19340d88093001e086414241018202016401683d90f72015c01b808310ae2c245f08b0b17561a4c34d83d308f20fc437f813d088e1164227889d144228a46388909155a399435c89490c3603dc3fc85d4827b00b402b803701061a8402c83d90f72215c58a89ff16162eac6bf86930d360f4c23c810b8c42042c3154101805a015c01b80830d4201641ec87b909e2215c58a89ff16162eac6bf86930d360f4c23c8935117a14cc22381010e661cd40858bed1c65042e3dc86d701ee1fe42ea91cf1372175c2d18aad1812419c5148a6300320b04817854e820324a40c38286810713c440a8817126a22f439a906a80b3) (ReplayFast.packedGroup 6 0x6ce01686a1007224fc0da8935102a00240bf852f098a06cc13a8137165a06fc0ab81d1001205fc1fa81d3236506ce0ab81d1001205fc1fa8039127e06d449a8815162a215c3dc87b704fa35ca0abc039127e06d449a8815001205fc0ab84c513f214ac0d9825303be049413a8b1510ae1edc0f84275965a25c40bc82738726035c0758f4283e31ee40f84253805a06cc01c81570a5627e449f81b5126a2054004817f0d420db40f8c27d16da07d20efc1b30072055c29589f9127e06d449a8815001205fc1408cff03f6104c0348f73018a033c5e380eb1b1206de3dc87b704f906ce0ab89f9001205fc6d14157807224fc0da800902fe055c1438c23019206cc50f8e4a8367497c0fd4157807224fc0da8935102a00b4004817f036606dc0ab81370d4207ec0dfc06902fa03b430a41b3836609d4004817f042606ee67f81fb143e06b40d5800f0c9a0fd47558d9a836700240bf802d007224fc0da8935102a029c09281b2836f00e449f81b5126a2054016800902fe06ce0ab909902f5055e6988b1310ae1a843dc912e807300240bf80390a65052636b80ed102a21545858b1516262eac5968ad50bae05f40bc87430032194c384923a807327e4004817f007206ac67f813d83a645d2013c027023d040609b81768073384401c84fb13f213fc004817f020219340d98875249e1bc465f841901da01a40158311027a0f5440a8d8a827b13dc27f82b90eb22c02080c02d1c2200e408084fb13f213fc004817f0c96074c67f81fb143e105c209806911ea1b0437d862d0232392c7b98281018a033c1bd926718f90466385813718ed040670884fb13f200e4016800902fe09ec37f8cff03f645cc20b8069026e3e0c47a4039801205fc29983d307b200240bf84ff13f200e40d98875083232fc04882b90eb22dda01cc00902fe00b48fd802f8d420272016c02d12823842016c00902fe00b4017818d23f500be4a0800902fe00ba016c941001205fc0168deb005f1b9c927402d928200240bf802d1cba14cc4fc803901ae03bc01786eb1c9900e60168033128200240bf853313f20fdc65883c107b613fc40a84c51cba1d3436086ef0dd62e343fc866f237a01a43db885316162c545848d7f17562cb45f08dbf0baa175c0bb853d0a823fd465c8aab11061acc35c890c806709f433f402d928200240bf90e1005a2504004817f0a6627e427d803304e600e48c28cff082e06bc08091bd00aa02944a64101971a23d201cc0d7005e3cc2016c941001205fc01689f909f600cc1408039230a035c01786ef1c9900e692a864d237a33fc4a68587043a06aa019c9410ab900be06b80eb01da00e2016d02b001313c40168009005e00cc4a091c908e211dc02cc55d050d00ce01681010e9200bc02c8479005a00cc08089430a5a04640a4813d077620540ab81371ce62c2c5d58bdf162a2cb44b88ceb036e03b400484f124c60a120dbc17700da020403b862703631b843fa85d50b46276c5cf8cb90d4638520abc02d020200cc09e852d0012016427883f10e56414c1438219092e235c93090d0827b046401981010a5a00b44a18149005e002402c84f108f20fc407584bd0fee0f8c09e872b20a632d482c8af9161635fc5d58bdf06d2360c85586170dc2175209ec13d023200bc02c80eb006605240168101128614b41f888d700d2454209ec02d0202002427887490509046601981010a5a00b44a18149005e002402c84f107e60fc48dd83c122a603ac25e87f7102a414c14280a7026e1bfc3a38d5b16162c545848d7f17be2cb46338e9b06d61fac6c181770c0a180c0348017008a32fc0db8e7682030524019802f0012016401684f108f214cc223847102ae1bfc3958101014e07fc08c8951079203ac25e87b9102639cc5858b1516122e5459689ff17c2110c03480811a82189c0c886e10471046627880090202029c0ff802f005a055c3958deb0c9e1bfc2998471088e00cc0a4805908f204dc41281190c5a0f5407686e1097a04f45a98b2d13a2284c4b88e1d047233b46758f5c827b1fdc25e86e101da209409b8a271ea6239c454899b10d2138465c8ea513aa1e9c5e0857520de34ca08cc02d02ae1cac0a4802f026e13c4299847102320162080c02f005a055c39586ff09e214cc2388447006605240048059037a073c0f881ef04e206c409b810107aa04667398b15165a159423880ed0dc2496a080c825026e13c423c80eb097a1fdc09e81190dc2175492085a302020c841b48a09141a283c5fd85b9130e2d3c1c889d504ee1e0c4c4410187e212746308100836300bc01681570e561bfc278853308e2111c0a4803300b211e44a883c901d612f43fb87b9102639cc5858b15161235fc5ef8b2d13fe2f841b484430642020424e81070c4d055e278853308e20524019802f001201640168479050e0a143a681bd03a607c40f781ff04321b045b9896521a219340768121097a1fdc008864f0cc200ec145836b141a28446bf8a0f139e2c2c5a7823911ce21a47ae81a7130e331461a83c88293002401684f10e5a24ec1438285093624a2019c02d244e13c40198a7a827b209409b862d0c4e1ee40408bc11d063532080c7f70dc2040208cc0eb15322a4c5968a13130e05dc1b58e9b00da3d52080c12101d617542eb859d0a76035415b800e806713c47788101039e))) (q (q (ReplayFast.packedGroup 6 0x1a457580eb097a1fdc1ea81b710b22c2c58a8b0d1afe2f7c5968b3106d60da43f58177070a049409b872b073a13fc49d82870c2e041c494439d897a1fdc5ef8e991b062ff41ce861687ab00240bf84fb1e250c460038961173e263c3aa8e69101e051a17ac7f501da38a215cc15b06760eb213cd1ed053d07b606c8f448377196443388e682c72204752402b820a04640b1802d0fee00240bf83b500d200ac26284ff13f213ec40a81ab19fe074c17a826f01de092412291c110aa1b040138b0b162a2c240558d7f17562f7c59689ff17c2175c2ea817704a604dc09781bb0516008c7bd896110c62a346ff41bb80d20d9c19383830b622a1c4ab85410a9209f456d87a305fd00ae004817f076a058c08c81050376074c0e881cf05ea07b41fa852f0a661934015800b042620bc1ea82450cc609e40638f7b06220f8c15c87590eae0bac1db891b108a1832015c163020a009c0078e4f005611da1eac213048a030c14241bb801205fc1da8cff143e06ac1fa81bb001e485c06183d483770ed400681ba87ab00240bf852f03560fd40d6816302320414727800f047e485c326815b182a0f8c1868e54835f33fc1438c2320ae015411f8e4e82c70414004817f02c614bc1e683d5076a06bc1918cff143e06b46f58497a4d20a0a191c1d3039e0c8a1eac00902fe058c2998119005a25140d783d51c9e125c00782131af62fc47284497801205fc0b181af1c9e0ed450f802b03a6074432683f508ef198c7bd43d5876a00340e781bb80aa06ea0d7c1031b9e415c84b4163801205fc23b41198c5a00b4004817f02c60f5429c89430daa43dc08284970a5e27e427d81af197e01a435081190c3d06be0d7841306ea33c4063811c892f00240bf816307aa14bc23bc9f9035633fc221c1cf04de417a0b1c00902fe058c27d83c90a5d058e004817f02c613fc49c853283bf2d1445c416382c6077c41843bf825e447a1cec0ef0dc237043fb8d7f17562f7c74d836b0fd6175c2ea8e991b06008c14f89df150628e42fb8c090b6220840978fca83bf041431680ef005a00240bf86d503be32240be833f80d2055a13dcb9517562f7c11d85d71d32239c204904c83bf058c004817f123a0ed20abc15703f5058e1ce81df020a18b4016800902fe0cfc37f8c871b4a2b3c56c80691afe2cb40fd83b504f609c40b1433f805a041431681df073a00240bf86930d361a8407787f721720efc3a187030e1641fc5558419132a265c19f8d7f076a33b43118a29203206f44c3441982f211ac7fa43bf81de1fdc5678ad9172a35fc5d58b2d19da17540bc817d08d604bc0948ff500d207a4555919f076b32fc0fd81ab03a20fd21cec1050c5a00b407787f703be42e439e8137104a25340408177132a264c6bf8bab17f6319c67685d70baa333c675853d0b3e274c51487171559077e082862d01de00b436086d50d921b6c4a1873d0e9a253409b88250dfe02040bb8d171a2a265459685a11afe244c75b418da302175a082c18d005e09d4016818d0daa077c3fa8105001205fc299852f128a0f641e983c70f72486c5858d7f17562f7c1ce84bd01ee3a645138dbf0fd6175435c88b9167e1a4c518439d83be06340168105001205fc2998945073a0744879439d83ea06b40d4864d01260df63999176831b0414004817f0a5e06340ef802d04ea1fd4004817f07b20f4c1e3837d1276309c40a8b0b162a2c245868b951afe2f7c4b88be1238e1b8407b84bd1d3636fc74c89b906d6360c147839d130e13846759165008e2e721cec5631eba08e21bec00902fe041429943239a86393a15bcbdf0d2a34b20c6c105001205fc0c6852e820b041413ac3530c5d041615b83d309f6077c27f8815005a39fc5848be116162f7c6bf87f7031a0f644fc84c5001205fc13a86d506fa03dc25e8d8306461fac1b588e71d323494145886318fe041420c437d93f200240bf90e484eb0adc1e984fb03be13fc40a802d1cfe2c245f08b1512e22c2c5ef8bab161a0f643dc818b031a27e4262800902fe18cc31291bd202a09d46a18e4c84eb1fdc07b86e104ea33548b28986856f00240bf89f9056e27e41fb84fb03be13fc40a84c5005a01a404e8bd3036e2cac58a8b0913fe2f84722837d0c3618bc3858c7f121e136c44088ab18e2475a1bec1df036e2f4c03484fb09fe2054016809d16562c544ff8e4516162f7c586818913f20df41ce82751c221d2c726439d97a613ec0ef84ff102a1314016809d16562c544b8837d0c4a40543fa81b700d227fc7228b0b17be2eac5eb80ab0312021c27b800902fe14e43a5916b0c12042c1628e011db203cc5cf86a286fb13fc01681df128a38421b6c69b1d490ade8de91b284eb12f43fb86e113aa34b443f82c50ae22ae20efd0ff001205fc4a190da80732f4c0fd402d801205fc0168039005e077c0fd42538e061ae448741f18f9e22da0efc039005a00240e883f503a600bc0bf91b2837f07448d683f483671a4c324415783a607448d983f4807300240ab81d303a20fd45768038827b319c301403982ae06cc09e81d100120fd40e781d3007224fc0da8935102a05fc3268875083232fc03481b700560c446c480a501da154c5f6866c8367074400483f5039e074c0d58d690c9a178c7278875001e00c47bd413d82ae074400483f502fe14bc0d981ab0279) (ReplayFast.packedGroup 6 0x41e00481350102014c0ba8d31162624ec0b98009026a02040298175132a2eac6bf8b95165a264c31690f70dc2244c3fb84bd094a490467685d71be621dc11d8e210a8214f46158105038e48fa016c6c1001204d4040805302ea265c2dc899317f626545d58d7f172a2cb449d802d1cc22e34375863d10ba43dc48984a52482029426284f907ee1ef47228c7119721d544118eec814b1c9449d9031123e24b2016c6c1001204d4040805302ea34c4589899517562e54052802d09be05cc31690f70fee12f42eb88770a7a1d8a016c009026a020402981751a622c4c4c98c47132a2eac6bf8b95005a099c11987190e2605cc082402d801204d4040805302ea34c458989970b72080c100802d088e1ef40b9906721ed041631690f70fee33b40c640a5801204d4040805302ea34c458984f309f205fc12781730dfa18b2015c0810012185c01590fb1a622c4c39e803300ab24ec394873d0f761d34360805509f20fdc279817f098a0204004802b21f6265c2dc8993188e26545d58b950266185c5c686ef0cde391402980a5040608041028c0c814b098411981bd1f3501560408009005643ec6988b13132e16e44ca8bab172a24ec30b87290e9a1b0439e87bb0066398437783e300a614cc654844702fe0c041818479117a41ac42987e518de38841ff823a80671fd45e6402b9276185c040895101de05f46988b130e7a1fe45e64009801205fc083802b09fe00b649d8532805700240bf833f020e00cc0158105001205fc01681d3237a1c9c50f8497014a161c02a8f72805b0464141802d020e0414019802b05de0bd413980ed102a1fd46034273898a20545b9874d0a56185c7398137162a2cb44b8827302ed0bd6004847703a20fd41fb8107023204141778283102a00b4019802b08260a140ff849716562c2c58a8b9517562cb44ff82f50c2e04dc20042f58f761fd407686e105ea333c2eb83bf0252150429e85f7173e30ac4ef8239097a1a8c1609142892f041c0828283092e04dc30e4497820e04640828283102a00b424b802a8827041c08c810505062054016802b024a104c24bc62701da23046c94413801205fc82b812508ee07441418033039e0fd40838119020a2054016802b0f762cac17a8b15165a05dc30b80eb02d6161c0658cbf08260dea23bc10505de00cc004817f143e07ec24b800902fe33fc57689f885df041c004817f1bd60bbc8b889f885df041c004817f0e9214ca141c00902fe13ec0ab80691b52041401580eb005a1fdc1778b15165a05dc0198105005603ac01687f7097a0bbc5858d7f06d60a3c1b480b705050bbe08c8aff00650a0e27d84b7024a0a140ff800905de05fc14181d107ea041c08c8105005603ac01684bd0fee00cc5858b09172a35fc5ef8be106d63ee46c1828b1d3211dc3fb8369102604c44b08b9f0c92281438b853085df13ec08c802d020e0414019802b001205fc04087bb05de0fd46d487f7097a03ac42c8b0b162a2e546bf8bdf165a0dac1b4817705160a3c05b8125096e0a140ff8d831d3213ac23bc47711ce08e44318b7489d71a540988b9c896f041401580eb020e00cc08c800902fe454439542ef80660414004817f03a213dc2c381fa820f1a842b2800b0056041427580e501b204640168033096e15c408381251c96205c17786710e021ee434d8aab193a276c58a806d209d041e004817f020e00b40828119005600cc27580d901ca12dc2b885a51af203b436c8287050a07440ff83f50c9a0fdc8d9864f00d21ee42b3885716162c545ca8b2d13fe05ec722812f173e30ac35182348b4b1bfc39a881705dd15c60838565001a041401584eb01d600cc1dd89510676056c72d891b242912de083802b020a13ac07680eb00660464016800902fe12dc2b88da885df0bbc5c9812f15a625845f991d8820f041401584eb01da03ac01686d9023200cc27f84fb096e041c2b8c615026e1c2c177410781021eec0834565801205fc2b244f7801205fc0df802b09ee074450f800f00aa370a275c00902fe13ac0558565a4da06fe0df81fa89d70464016802b0db2041401984eb02fa304456987430ce234c45898efb132a2e54575800902fe169425484bb0ae2159400082330cae2a940d38703134a331427f91d90a5e39a41dd45a5823200b401586d9020a00cc275817d18222b4c3a186711a622c4c77d89970b7226545ef8b95047608dc74486570d6e15943248aab091a269466f88e31abe1e8c72345718056041408c803309d605f46988b13132a2e5401686d9001205fc25484bb0aca08cc0c88657197e33fc61581cf002202943078119005a00ac36c8105006613ac575800902fe12dc27f852f07761ee484f8567902e18522b2c02d00561b6408284eb02fa304456984f18e8619c435b8211137e1a6c51844eb801205fc19f44b7823200240bf8815073b13ec6d44107902a2d5c42b8d890e061c2458a80e5165a1a62019c39d123a00cc06b810709e20f568c589f8806704641ea8107079a489c40a839d194602ac0348105005600b401987b710ae2c2c58a8b0917562cb45f083bf02ee04dc23b84b7199e13c43fa85d50bae13142a084eb12c22b2a278c107001205fc8dd44eb8a7a205469386b30ce21c7a25bc10507aa04dc30b44778dc2185a1cecce3020f00240bf8157020a09f40158119005a)) (q (ReplayFast.packedGroup 6 0x216442b80d301ba1fc4836419d926a0bd40044173801200ac0868693014a070c73083cd0f7204cc350869b02e6264c6988c471626216442b819d0e0a2ab473487f1231906760e1802b0e861b0471d8e3282e704cc69e80d3227e2aac38286c30e8502960e1802b001204340eb87b90d361a4c10b8859162a2c4c5968ad5014a39841f18172814b40143248aab033a2da40528b2482e7070c27e8009005604340eb87b9042e21645898ad5126a14cc0bf88bd02e61b046b4874322f240c210bc009005604343fb8b6f1cc238cc1f184fc83af075c48e802a83af00241b980ef01ae11c4015810d1b7a32fc28981fb035a19340eb82170d822dbc84d821f8e1a205c60141c38056002408680a9043e070c48e8dbc8387070c13286a11696194434982ef0c29070e35081c285df1ee462f8b1516122cb46338f8903c21ab4324421f843e0024054802b021a36a41dd817f08e20ce43dc8283162a2c4c5968ad516961b043288e5301ae373c08d8179007a11ac854812712c10a0e42b880506f23e046e7421f801202a4015810d1bb613bc236828304ca0eec10f4283835611b4015800916961b04139ce4d105e338210fc1ab0152372410f8ce10489070e0778444814b02940bc419d8fee1ee442c869b162a2aac03b8b2d1649041e51886e2820b13f46d440a580da4112016c94f01960eba015c009005611c41b980d700a600b4054893b178a03bc37690e2805b0024015837300a6035c6de8ca3005a13d410b86ed01de3a9a016cec9005700ac30e802b0c4e002409a8105005a09348d3402d820a00b4015893b0c4e00247308d5d1a622c4c0ce817f0a4e11b445e894d0f72070c5c686e70e8a02945ed88050f26214c08388ed06fe1d6443d41c3927623c20cec009005a24ec0828d5d1a622c4c4c98bfb188e04d401586270a66131427e84f907ee25343dc881719f240541ca87f10fca0b141608e210eaa445c38c9006820b0414016818c820b00ac016894d0f72002409a893b0c4e1fd442c8b0b162a2c245868b2d12e2319c598817b02f2387489f806900da03bc06e800712ae2ad466c895114de2804223817f102e11e408287530b4246fc30087190af1041619a839105e2355443287730a8e229433a86a8805b00ac00480a9234e00b44a08105026a204c38e8e7316162c545848b0d1afe2cb46338be1166205ec0bc81e1226601dc03680b3000e29bc8c988a90d72387c73b8dcb1bd10416015861c805b00ac3138009005602a48d3861d026a25440778da102f100ae004802b015200b47bb82ee805b002401580a901021eec0ce8107005a25440778f20805b002401580a9033a041c0828135024a1eec040871515f23c841dd8b1501ae27fc01684470a5205fc18082bf19a100b60168009005602a46d48ddb09de06ac1228cbf0b0e087a0cec009020a04d430b41058f7600b4004802b0152020465d89971a6216e4589810501ae067473786ed1c9a376c0e187f706be250487483028387214c4098616833b002465d802b0152041c60e410580121eec01580a90102041479081078fea1fe44a08950820b185c3dd800900560204763402d801200ac054808100a600b44a08df912a20f243dd81051d8e185a082c7bb00a6020402ac7f91e4100b600480530056020401687bb02fa3c8473d8995132e1fbc3f1880d172a16e45988cdf0eaa2e9c082810700aa08ec11b812d024e080c4b0801f03360bfc181841f1971041e34a81c2820b12a425d88d91972113c44188a480ab1eec04080531e421f8c3f78e7b101a337c0be899517be2e5443b823b046e080c100810500aa138c7b241058e3623f47ab40558f7602040298f210fde1f8c73d880d1472277c3aa817d13262f8462387f704d201540ce819b1ed501563dd8081231e01344b0402d8012014c01580a90c5a3ddc370895108a612f418781350e3a080c26e89c6805702040048283015600ac0298055005a18b487b86e1097a05f43fb899513262e546bf8bab094a21dc11d8ced0bae0414010865d1856071c7ae812d0ae6254a016c055001200ac029808102fa34c4589802d0066185a016c081001200ac029817d1a622c4c4cb8c91132a35fc5ca8055127600b44a884bd0fee0dac1b48fb9051e09ca02ac02b020e0152015c93b005600220c6c6ef03190a0e49d8009050600ae01586ef05eb23c471988f52496105c27c417389fa38ca015c7bd001200ac09a893b05ea32ec6988b1302e638e44a842f5801204d4040862d21ee03bc0be87f7132a264c4cb8b2d1afe2eac2dc891319da0bbc6ef82f5067e0d441938e2105fd0cfe3fb8ddf19da2fec1b3833f058a0b041618e211c023d5440e85a711aa2af219fc38d1fd20c0217ac0ef010200240be89951afe1fdc6ef8ced132e16e44c98bfb026a0dac14787eb1be638847b382f5098a28fc41185350eaa108491f896085eb43a47b342ef879237e2141c009005604d449d808100a605d44ca89971a622e546bf8c91162600b44a884fd020e1fdc25e836b06d20a3c148832104e620dc1e483b31f0205a2139c4bd10ee1fdc3dd917d10a6203c51c8adb14c6280413984a501be0cda139c6e10dbe3adc2a88592820f00b473083c912760464392810682331d3431e86ea820f00b427e8b8d1c6500b649d802d020e04620c6c93b023323c471989230e99) (ReplayFast.packedGroup 6 0x5fc23c8447128218cc31290d91026051491584e5162a2c244ff897118ce0e4c8c183250b1e419a0a6c00900560436086885e822321fc4418a2914ea2d942bc40638056189202bc02b00c635a402b8d61048607546a040578012018c377810d005611c402b87b916de21645848be118ce2c544b889ff13ba0634387869b0d4235a433786f702fe11e42238111078e149c272881517b205340a28620829b0e4c190849d03fe08fc11641118c42063c40981252306180c2cf85a1145e28c45378b3f116e243c484919309c621fc02280511035015e23880090056018c377810d0f7206341e9810f031e0494088805706f2052c0a6832109ca20544248c5e822300ac1e980090eee0de2031c02b001204443bb81f30a5a44c400481f31eee00ac4a080630ff20d4a031c00903e63ddc4a081110eee00ac0c6817f092614b45dc84710f72215c5848c6708f2111c031802b001232340c781a9035a07bc0a5814d0c9a1cec71740638eee2ee40ff80d71ac2042411e803d043e052c1d680631a81087e3dc8857162a27fc4ee8b0b1afe1c3c27291f31106087c116d01304d5087e09c8f5505fa0e0c1b341f382fe044424d88f0822305fc0888529092a23c2088c02b049635840888249035a42fc8a381f3043e062c53d421f82fe126445f88a708e211b415a818d001200ac7bb89410a5a23a43dc87f90e1e2ee442c8b0917c2243c272814b1f0239b431085e70ac21dea0f9c02b02fe092c08880d7217e11e42388447031a0024478849d1eee250419087b90ff221645858b0d1afe2cc41b3913506d20a342608a41150a0fb4441819d914a1a6c437418d805639841ef818d043e0f1c49a819d1ad21bd437b822d035606a411f84f90a6605fc0f988bd093a40c43ec825d17b61cbc341837f0c721d5c6e2425d805622241bf824f8d421882116c02b1cc20f7c1ec87b9043e0f4c0ce8b6f10b22c544ff83c7045a350467f806917ae111c0bf80ab08f2419a116c21f033a35a449a86870d1a08b44fa8bda845b087c015818d09f200bc7f3419d843e06720c6c18d043f00ac730821f07be00241ec87b9078e0f4c49a822d24aa1d34326862f0c661894360866f01ee1fe40a2881719f22c2c58a8b09175625c46338cd50bae32a416190150ca6274c12e923e843f00ac1ef800907b21ee41e383d30d421a6c34982f101ee1b5c3fc824f1762087c42c870516162c545568a310c922e546bf8bab12e22a1c88c89b90baa16c4514832710160b0426f838e85e3186c3868145102e215c5ab8b1516121b1c4b88c67146228bc3018605150e29bc7f091d3215a15e2116c02b1cc20f7c1ec87b907a61bfc116827f8d4218ac127c6d70ff22fd2116c6ff005639841ef800907b21ee41e383d30e521c940a288170c5e18cc32680f70ff2193c4298b0b162a2c246bf8bab18ce180c8df86050b3e168c2b5856f0ada3adc5dd8cd50bea2bd47dc807b045a00920ebcb1516262cb456a80a504ad070e193880b072502960bc817d00ee2da2015c009005602940298373049e05e40be812d024e01dc4b08fcf00120294029802b021a0dcc127817902fa01dc1268b69010235743dc81d70386095c5698bf310b2215c3e0827f12a224d48788ba70fe2185213fc00900560434052805306e61ee4127817902fa01dc5b4825715a62fcc42c80811aba09fa12bc6930e861c147ac424f801200ac08680a500a60dcc1278d31162630445698e7316961b5c84d424f801200ac08680a500a60dcc3dc8d31162621646088ad303ae070c73083bb0ff20bc40e181d709fa490a126c12d024e2e7a0ebc00900560434052805306e6075c5698bf315b22cb40be807702f204b4093896123b220142fb89df13fe070c3dc88590fee1fd44a889452311075e01580a50db2070c004805306e604345a58b9309fa1c348bc81d707761a84127817f06720ecc092824d0c29093e0158009014a1b645a581c3020a075e004802b021a095c05241c380120294029802b021a405c0e18009005602940eb810d00a634f46988b1318222b4c05483730a6605fc45e87b924de1d0c42b86ff20d5070e004802b014a070c0ebc0a900a6043480b89348387002405484f909e605fc12784c50056043405280531a7a304456989970b72264c623813306e6070c34981d711ea1b0437d82f18d420bbe8c6874283af1ee41fb8873170e32fc67f8069037a391413482610e0a080c638903a8387014c80b41738f4646a2052c02b0012070c052817309fa04144a883bb02fe24d419c81d701ae373c08d8e2d10863e020ebc33912d505ce05281c3001200ac086817303ae0bc41b980d705dd0bc609987b910b22c545898b2d13ba2b5469e90fb0d9a32ec349900500da0bc489f8f5885e31a4c0998c65015e46347a88263084e26bc0e541d782e60024015810d026602940e187ef0fc61fd408d82ef03ae4014350918d0e860bc43608e4c85e31a4c3dc811b0e861a8434d86c1155a28c41258c8d1cd22e9c54387770352215c162837b162a2c2414582bb13fe25c463382ff0aaa3f8403486070b350bbe23883cd2316085e27c852e83af2b6459686cd21f634f45698bf313ba1fd43f781330f7232ec036885718ca39a4057918d135a098c2138693039505ce004802b021a02940e18e61079a1ee40b98ad915a62cb45f98d3d0d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e018802b010e054c4a889450c5e00240158031010e054c4a889450c661edc3a5806310261c743fa884f16162c245868bab18ce32440c481a101ae3864087803d0dc21a5466a41a180560f4c0c781250296181430180110ade15ac0d041899756002438e8031005601a45eb81890156394c37081c50282087c2fe85930b3e346210fc1410dc22eac2f6856b146e2eec2e741c58c0a180c2b7856b19aa03cc0d0c69d0be9054e031881300121c74018802b09ca06844878b5b17e6054c0e287f5109e1edc31941c5805618ba0a9c063006200240158087021611c41e98152834300ac004803100c6021c0858471028a0f4c409871d03422d6c64b8603038a168c0a9862e838b0024015803100c6204c0d08b5b17e6070c38e8145192e180c3028b5f12e222ac45488ad09ca021c1e9821f03e60e5c15f878f038a2e9c4278a8b0485087e5008a0515b62a2c3c091ff0b5d068601888a9115a00240158063010e042c0a284e510261c747b6842f10fe220c0d08aa318ce27744b88b090386337c3aa89ab12c6281c10f81cb05aa09ac1cb80bb0669087e01888a9001200ac03188130e3a3db443f81a118ce2c240e18755140e337c4e08acd154625c44ee88ab115a021c0a284e507a6001419a8397057e01340e2826b109e083c3fa8b930c5d0686004802b00c6204c38e80311eda220c43f84e5085e22ac45488ad010e042c0a286050c0608b44d7821f143a2fec4b68b090342070c65581cb174e1edc1358a8b109e02f4121c7f50b5d08b601888ab001200ac454806310261c747b68d5710fe1394217808702162f4c23883d314ee1d5432487ef0f56070c58581a10af2150c3b9828b063d087e4b18a0703e60e5c02882d483e702fc19a41c38fde36ca0d0c02b001200c40318087021611c41e9856f0c66054e4a285388217051427288130e3a1ee48ea8c5924360b141608b15161225c46338be10726181430184db085e243c3e780bf066a280453883ed12ae2b6c2bc82930a8a2c0a043c0631026002438e80310fee042c272814510aa380c7128b0b162a2c24440887f110635fc4b88c6717c20e4c1ca8ce90c0a180c487804b0d7234ac0d0808702a633b425c85c51a8d068615f8325006200ac23883d917a60c5416a8ebd051627ac5328a3b23a61524581410b80560f1c018806300120684085817f08f2070c4a28df88387204c3fb87b9109e2c245f08c6716262c2c38e86330c5e1a5434e818d1a4e07cc27184b918e23a9432486c90b3e180c12a86be8217018c0188009005606841e381c3128a18cc3a5862f021614bc6ed81ab04e507ce40987b9109e2c245f08b0b17be1c740f98911085e349c441821e83e7204c3dc884f16162f7c38e84dd09c607cc321821f8db634b20f9c8130f72213c5868b3116122f845858bdf03e61b2410f890911c2220468f421f919a23ec45284590d2a3a920f9c8130f7206c642782b71615042e40987f70f72213c585818d16122f846338bdf175635fc38e84bd021603dc5138d831d32175c4568e9513a6150427181410361070e01590d883431cdc0158bd300621fdc0318813128a18cc3178dbd0f6e03dc37084bd109e2c2c5848bab17be1a545b28cd51a5a15b443f82d1155d063629f87fc82a71fd43dc881510a22c544b88b0b07260e5467581c3058638846b885490ff9021e1928f5523a639dc54383ed146212e422c81a1081500c6004802b031a021c0f9803107a60f7c03181450e3a1ee440a84e523aa215c62c8b1516120b144b88c6717c20e4c0e18ce90c0610bc48783250d72054a031c02b049e018a0a9c7b9116e2cfc4ab8adb146221ac2a58152806307cc0c68009010e1394018802b043e14e47bb8941102a1ee4387885723aa2c5458489dd12e2319c5f08f6d085e220c12784e50e1e243c0a283930c0602fc245825303e22cfc5a189a9189a072c107826a843f07cc0438031031a0024015821f0a723ddc4a088150f721c3c42b8b57162a1a8436b89dd013a186c0a28f78843f00c429741f3806200ac1ec852f00562f4c01881fb03e600c40158009226e0f6410f86a117a6021c0c6843b0a2a0c7c1f8849122620af47b787571add07ce043818d001200ac5e983d9006200e421d8515092a0c7c0f98cbe843f00ac1ec8031128214e20f9c599223a1994479414d88720c72043c02b010e2f4c1e380311f31021e004818d005643644a08f77078e00c43dc852f098a376c1fb8087013a18ac877818f01ae18840a681ab01fa41820a6c8130e1e1b5c3a18a91159e2b4c5668b9517e62f844278c7f121e1fc443f88830eaa31c41018481046d021e01590d90d422502018c02b02fe11c4233803101222f5c043814d078e13bc0a58343241e0eb20a6c02b00622f5c0558471013a1ef4034817f08f2111c0c6814d102a2cac58a89ff20ce0c0c14591e2806300ac004810d03e605fc23c8471031a00243dc80311282018c4a8871d102613940a28c5f162a2c244b88c6717c20e4c301890f0fa202fc35c81f1066a015e5038b44806300ac1278009031a1c3c02b847100561ee40f9817f08da204c01884e5028a475462f8b5718b22c5436386d30d260b044ee843d04d100c61e984ef06720dd41bc91150062052c73641f380ae11c40c68009005605343dc81f30e1e09fa0f9c471029a002401587b9031a) (q (ReplayFast.packedGroup 6 0x320a23bc80f08e3202466f4467975617542e7846708db2eac5ef85cf0eda237a233c0e90a9d11661cb844508ab128c750445390561d72227c8b7121511161cb852108aa149221dc3b91ba110e61dc8b830bcd109e6168ac088430fbc175882a882f231c479441386763cba205c049060110062f38d4a87c71e8c180878910ad0f7e66f8a391556298c35989b287a71e8c4088856878f1fc484743bf877a36d21cbc44b1e910e0e07a8e9286e7295c52d8bab1822175c2e981790d8602e45ce435389aa20542d68522867f02e43598b9c864f13548db415394d62ab40a9854e861f1b5c60242f58d82369437b405581de0152178c8130e162d5a162c0b30b5d0af64078809174d0ade40981351622215215ac7010d8a1d0a13fc70b190d09ce8e7915d0bad09760958cd50d922eea129c81f0d5a34943d2856d155a28c45a18a870b5e17142df82430b262a0453c8a7f165a27fc5f08aaf166a094c080825d04d704c40bb425d955a27c42fa82d308be387418188a50be20a4c17b8d2b1211094e35683eb09a2113448588a5119a07c2121c06f00f217d2116c06f1ffd087e22b8fc31971086e2fe8a9d175634642e941c58b421a5445487f709662eec2e98a8f152a2f8455e8b4f1a4e0ca447084d11a3d068668a8d170b423ada0c4c0f501c62e7a0b6c73502b9054e0c9919e821b0e542418390820b2a84589402f805e021e352800880c713645d240318b3e1c4c301402f8c6600ae3538009801200ac0868031001200ac043802f0fee041425e806302a6205c0b6862f0dc203dc6c98b0b161a35fc5d58bdf1d360dac6df87eb0baa175c74c8a2704ee239c011859f10d222e459f89e114ce255c56d8e7507da0a7c2a782c30f42221455c416d8e1a2df20a9c02b00c60414018802f0fee021c004815310b21edc315863300ae2b3c0e2415396162c4c56a8057038a18ba02bcbdf175635fc25e87f70dc203dc1b485d52482289c05f848b0b3e22e402b8336820b05b4043802b020a0f1c6fc893b02a618e40c441538062002401581a10f7200bc3fb810510b22c4c56a8b1513fe2c2c5d5821b02a604ec0a08087078e37e449d870d024a13f404e862b031e1b5489c80d70a5e1a4c32485d7088e258400c8e8484370414043802b078e37e449d8031005e1fdc004816d03421ee442c8b0b17561a8404e862b239e035c0c78151029607040d488c919190686043810509fa3b220a9c15302db021c0158105078e37e4127893a82a70414043802b078e37e449d84fd006200bc3fb80090e1a054c0c486d51d921ee442c8b0b16122c4c5ef8c6715aa1a4c89c8a31167e05b440485a10c05054e0a981898056021c08283c70341054e015803110ce21940438105078e37e449d84fd005e1fdc36a86391d921ee442c8b0b17561a4c604815314c617542e780f50a9d054e0158087020a0f1c6fc893b0c720274018800910ce2194386802f0fee33f43cf880f109e2c5458489ff18ce18142bb878f114217d46de828f05f90416018802f0fee021c004802b00c6205c0a2885516162c245898bdf18ce2b540a9862b0c661b5438691390c0a180c34991bf0b3e28c459f816d10ca33f40c4889f0209062626f84d91a3d05b63fb88df11ce129c45c4153805e00c43fb800900c6205c42a8b0918ce2c2c5ef8145010e062410b816d09be136468f81530dfe1c3449d869d0e9a19243608c710972239a0a9c6a100c600240a28817005e00c43fb802b10aa2c2463386050ada180c10b8b0b010e24ec3178153031a1a7467e42178e32336a0c4c02b00121c4c301859f02ff1a84317416d805e00c43fb80090056018c40b8855162a25c45858145010e1a8434e893b0c5e2aac0a9818d1dd9054e01583d919990416408878f18b102463e786b9194900be043802b07a6489c1a98091010e00ac1e99227006200bc0a9921b020a205c127415380560f4c04387b908e20c7c1518216820b0024048802b020a18840a2808707a6489c386802f00622c545848b1312e2319c56a91bf0c0a180c3499139038a167c3248a2f021e281c537818f02a605b401e805d0af207ec3c7817f08f207cc1c841538056043c1e98dd6820b021c01583d30d42489a017c08700560f4c01792268123021c01583d3244e13f410d8105012202745eb814b244218e40a94105843e021c01583d3244e00c40048105021e044c3fa8189109e2f740e2421b89fa210c10d410580560f4c082818e843f1ee40db8f3e838b2e4c350870d0c4104160e28105031200c43fa808700560f4c9138009030a05643868b931e7e2b4c3dc8bf3109d041604381048313021c082802b010e0f4c91381c509fa201410d8639013a002438680310daa1fd40c48b93024a17cc567818f1756184a10dc02b07a6056470783b283130024043802b07a6489c0188b93159e2f7c0e286d50fea13f440788090312219446f88a70a5e05fc2368339093a484c064821a83130024043802b07a6489c0188b9315b227745678bdf17561b543fa8cdf168229340c48205040622e447288df044a219c2ea869319f9062604380310012099c21384e9095206220e2c08700560f4c0d0c353244d062647388e510d2219466f8cb90406121c1334153810e054c082c02b07a60414704913082a700c401583d30c56186c043922700121edc38686d916ad) (ReplayFast.packedGroup 6 0xac31680810d7e0bfc1148513093a128c25786a11972007430b81351012203c0bd86570ea91afe015862d0d7e08a2369c11b0d5508a6040845f0f760ddc53e8a5914b616e46088bf306060c0465d8aff1df60f8c00d8049015a08a235fc081005618b43dd84b3096a046c35086ed0d4e1aac27786168d57323472781ad03560584351cdeb1d991a6656f88028d23135c4098687a386148233fcb2d14be05f427c80d30956127c5928cb88c0f11fc3588a2a89f3133c27c436186c2034a289d0fb0266134c6988c1916261274303401d93de02043dd88571cf62c545868b2d13fe007465d42ff81021eec26784490a46342c52c8a5b0b7230445f98303060232ec42c8efb07c6006c1638127045100760968b690036007417f851305ad0c9e40a83268c330c0c180851d051e109430c40f1973e3d54078836a8cd302dc05683688ccb02cc05f83688cc71eec40988571cf62c5406c80e5165a297c6428f7e8cbf40dc775465981b604ac0bb46579a622c4c77d46558aa2045a328c93b0e6d18e63db8feb162a2162317c8131a5e357230dcc23050e07fc0928df7046d184e23087b7183d184684690f123621d52278c807101a337a168c50d22ed088e35b8562834f1b642928a5d15aa1d0c33886a514b62fcc6088a5717be2e541118235046e195c07280ed0c5a3a2416886b511c610240d342d194622a948288b3f07d2238c48088b8844719c412c86b7090a13c411180d905a247f42b18901137e238c4368a3089e305e405a819e808f1b642928a5d15aa1d0c3388a5b17e6304452b8bdf172a0f9c1f5804709a2069c35b82d102f208ec0be80b5007e07a2168c0ed044618b48fe8e89137e27145188b450caa3ef20d3c6d90a4a297456a87430ce21a9452b8b95046a08dc32b80e501da2a94380909a808f0fac1f386d90a4a297456a87430ce21a9452d8bf31822295c5ef8b9514aa13c411a82370cae039407680d9034e2a943168c2b13421ad474488e311ca1d9c44a8cdf05a22614020804702f513c652d8c1109e2036405a817889e31b6452e8ad509e1183e3f887f9054101c616180710601183640b861c8937308c24d8daa8c17080c11b46099cd2202c1268129025e0c42303cefb07a61d5440591d88bc305e40be8129025e21322d7c51909a2132c18183ff1971064e5ca8d7f04620dac0c9829e8b571c6430145a78fee03dc3708b951afe2f7c11d823706d6289c47386bd0cbe455c4de8d5e8b4b0e3c2f9838c8b1728a42b18cc50b46430a05dc4890176158a2a2c4d5246d108e31680ef0fee1b54259845b0d4a37cc21184b30fee26546088d7f17be296c5698ddf11ce239429087430caa1ad420e86711455108e6be8179025e117c35088a108a2005c2a2436d8d4a0db4211800908be0f44223910a8ae7392c22e441f89463d3a1b6c00908b613541b684a3083e15cc56c4587a04213742bbc17902fa04a41164573965a11345148cb91406162c2c3441f84fe38121b6c00909aa1b5422d8c0b0a42295c52a8a5d17562f7c5fd8be115aa1d0c3388703083e0db4220c8a111c5108e00486d508b615cc2bb85a5107a110220fc67107d6107c21185a7115223f41ca838f025204bc3728335140228c44ab865301d217422d3c8e311ca242c32a87670fd24492220c7430ce21bfc223845f089a1a8434d891d11420f4418e831f05460a9c78e88290b4e148452b8bdf11c6229c35a892f0c92110463445a7898e31c47c5861e8b4b002422d8447159e2b645698bdf165a297c64b8521098a131c26684d5145232e422f827707a2162c0bd817900d2035c07480dd01da2e7c01e8045063e0a94007816d0b4a1bfc8df903f0c0916961098dd70509162e09b81291fea03a47e1861e8aef00242b984b5088e117c48e81fb076a074c91a864c8ae71b5422d84d3026611342b984a3093a28a465c8a030aee2b642c3cb2d12e205ec0bc80e901ba2e7c0218e5e8aef4014349903a8ae7381c68e4571877238ac78445678e3a1d922b2c14b23bd150e3fb80ef0a85116e22b845a8ac31b8411d45518116073c0fd454b9d9a15260b0815b15dd151e0b388391e95151636a87f701de38dc1b5445b88b600222a1c36b1be205e229cc1670e563b32299c53f0ee514c68d5849d0a5b148429284cb0a57115c63843558c5a03bc0bb89970b72264c63389951756167c68b86010d561c4435b852b0ade15b42c592410baa24dc2a0875512c625844bb835519260c0c17f844905ad14ae2cf86ab0ba114a640d875505ae14fc3da85278ade164a28ac9f31de9144e64885b90f522c8c17f44ff81ea1a4227ecb95175608dc2e886bb042113e6224852289ef1b543fb84b301de05e401f84f515322b648b685d5190e194c00c8671067d13d601f8a1314be0dac1b485250a420fec00b80b71e710566092817902b1130609580050c0618142d480b3145e05e45378d310af22c4c26044f38a4630c452a86af17fd13be09b8b11193913a626a8c7e888b13546178d6a872f0e5c816844489bf204c58244dd81d2343226cc2db011e0c721d2c809074913063c088568977205c1c9444b88963c0225cca23149213b225bc509191512a670c8ac905b60dc41d644a7892605f40bc8075094b04ac5cf449d894612bc63844998eaa203c8ec447190b221543bf8470892f0a945de449380d6))) (q (ReplayFast.packedGroup 6 0x3ea3f7c01d04fa00243168327088e1cea3eccc9d020a18023e8cc670bfd1f0625987f723f11c5650083368d7f09340bd4617816617fa24cc7e30fde1c3446e84a3095e1d0c56c8ad314be2fcc27c8c7109310ae615c80988acf3e3c0bc813108a1145e00a8017227608ea26dcb951afe08ec11883630d8e12244e14401a02206a48ad4361803a185214ec0870387250439b401d803a00aa0bfcdbb0875007600e817e8347080c28b823482af135c4098911121e3aa40e18ed6815f1c742b384db03e500760ab81a3003a02bc52f86911a3902be31687b7162a0a7200ec6a702ae068c00e8fb100a6034c35080af0c2d0076316815703461edc00e80d31a7a34c4589829c803b055c0d184d3026618b400e84b5094612bc1b08b15165a25c452f90211a7a1b347818c65197202c44f78393071a204416a43618c5a068c3db829d993a1afa0d1c40102ae068c1b08b15165a297c7f58eff01ce036c14e43618346100431687b702ae46c442b88590f821afc09a880f057a337c77f8a5b18223e3c116817a834710040d1862d0f6e055c255849f0d222c548d8885710b21f041b086bf026a203c0bc8cdf18221bb665c8a5b1e051a4624f84ab165a297c7818cb914522c9475a822c8b5309340bc44018d4e068c0ab80d3003a0ee431687b703ce0b6c0458165026a05e46988b1310ae317c407835f10b21f04115875f0d310d7e2378f1a82cb0b6c1dc816506be1b7c19c8dcd0801068e31687b702ae1a9c0d184b30fee18e442c80e701b62c545968a5f1dfe0a764ed806f1649068e31681570dda1afc09a80af00a6357431c8c2118221fbc3f184cf0992296c2d440af82ae04d431687b7015e18e442c8b1516122cb46338c8502f601e463280b3034620242c786008347055c31687b710b22c5452f8f030a421324292845718e22d145858bdf0d2216a44328ffb23d2239a057c157026a18b43db801d0fde1f8c05784cf099216a452b8a5b18222fcc0bd88570f9e01e44078cc519be1d5465c89e710d2115c14e89830d3a068a2d4c157026a18b43db8eff0a4a2a2466f8457101e15b45148857162a2c245968feb18ce05ec300822d0b520b12057c62d0f6e055c09a85211832308452a8a5b00de01e46238bf318ca1f3c05782670e261c6470b46ed803a12d408d86bf0e2a1a843768c8d03561eee1dc81e719e20a9c115471582ae04d431687b709ae1c7462f8715162a1bb44ee90408f6b1d3c75e471f899214820cac83f0772142411581690676033401682dd18861d740ca83f48e3714241d9894f068648c238ac70d07f21a4440988dd16ad055e0ab817e8dd710a465c8a2319be292443f84ec84b71134768415780561a8438a871f0c5a1edc0ab86d3162a096a369cb2d14be15dc76041578d42055c375862d0e2a1c7c30b86570bdb1edc3da41578d4e18b43db86a10e3e1eec30b81570e361fdc42c8b0b162a35fc5968a5f06d21b4c29085250906293422684ec82af1a843dd86170c5a1edc38a871f01b203940ab87d116162c545868bdf165a297c6488c8502f6148429281ed0bee11345278a6309da121c2418ffb057a26c42b685ed174e1f8c3ea47d181ca18b442c87cf0fde29ac0f68c850ade26dc4cb41578e2a036435087bb0c2e18b43db871f00d208b452787cf162a297c2908525088e1134276847902ad1f3e42b8859074a203c3f78ba68f7718b43db87150d421c7c30b87b598be2c545968a5f190a148429291ab0996115c65c8a2903da05e40958fc28aef40840f6857687f7107442a885906d20dac3e6848307f62cf23d1c7a310a91ea666886df06391e8e3c98b148f4302d4188449787723d2c24b8cf08f272cb427a81788a171cb423481d10a1606bc8e347818e5a11723bfcf3d0116073c68d86d90eeb08543b9c6df07691d963968fdb20651d8e1ca851d057e111c18a473b8aa207ec08b8e4f03a63942398c6a70e0b092c1098ca30e091a1e26a88150d0d1c7e38f817e8e5f04dc40b8d3e8e3f00ac31687150f6e1afc353871f09de327458a8b2d14be35ac78f80d9045a1f0a38fc4b10e3700740f386fb82c20b6c1dc86fb1c551c5635386a10dda18b400e86171e7a022c0e78d1b0f6e1bf464e8b15165a3dc4382c6e308d2471a37ec1cf0d563f6c36c46fb88de1b7c4f98cd08dcf0ee4372cecf08751b8e1258c8d042a3ae236fc46908de0fd236cc9f302c2029a32fc11b0cbd1b4e6428f8f23210d7e1dc8e2a815b202c4088754803b05fc36980ad003a00ac22f862d0f7602041bb852501a6296452d85b917e60c0c1af88588da705fc056801d0056117c31687bb010219fc58a885710b21f041b0817d1a16265c26784c90b720c0c1f183ff0ed6329a056c0ad02fd0b9617280668cc706b47f14513902a13542898b2a815b18b405686bf0c3302043dd84ee815b1a9c00e86a10dd6195c31687bb0056117c04080ad0d7e1a8400e86631ce62c545868b2d13fe297c64883030602147421284cb0da63fe47428659052231c430c8a6d13611b4e37586d28d7f1a8430b40ad803a18b435086eb0c2e02b452d8bf31ce6195a056c62d0056007435086170dd6117c32b8e73162a2cb44ff80810f760c0c40985231b12321465d85af003602b44ed4657926645ea289cfa516290bfe47388e50d72347a114c155218e488c5eb401d82fe) (q (ReplayFast.packedGroup 6 0x176e1b087010e0e1a6c3248a510e161bfc31680090f72117c1778b2d14be05ec0bc843f0a4a01a403b806d08f6258427680d90836197c17586e3047e076e1368d408037002422f862d0f720d8400e81db10ae2d5c58a8b090d261a6c4ff8c670c0a17f426081310d5a19244b080771b12006c18141db86c218b4409880f101200243dc845f05de1a4c34d81db024a04ac098854d0e861b042ed8b1510b217a43b586171faa276c03b80e51e1e05f230bcfb705d517a63168361101e202415e8699056a2ab22edc6c10012117c4ff8a5f087e149423d858507fe2bd425c86c708361b8a2c2c2fd0606109403b84ed13b629322a6c3610c5a204c407880908be1ee456c8ad315a227fc52f8bf3166210fc292885909321dac2478303164201dc003449988f61a6446c84af0dd622920edc69b0d260d843168813101e2024004845f0f720fbc3a186c103b62a8c58a8b370bfe1ab45558a2f186e11dc59080b302f2265c2dc8859091f1dac3b388a5110e10b417e41db8c5a0d8400487b908be0bbc596817b02f201dc036903d1c9e32340b081db1cad0fbe1b08ad915a607b45968c9702f605e42ff807700da3c62113c6a506c218b41138817058b004c3cf87ab05a20b1456c8b1510aa0fbc209c3610bd21f143a18ba70d321b145d643ef8c5a0d8440b82d1058a2c5442a8aa300261eac3cf8137003a180c38387011eb229cc66f85790f8e0114028817b189e0e42168c62d06c2205c16883ef0e0e1c043c143ef8c5a205c4188aa318ce2cb45848acd1ad61d0c05986ad091d0bae1be845d19190b1631688170012007452f8f1f021b04dc59689711ad60bac0bd401386c204dc3168817001200742778c9d162a2c24596897114be319c6b58f1f00260bac16886050d6602cc2288043072204343e981f31cf20b12175c013008a114404280b112f60e444f48c52844f007413e8eef1e96056c0b0854c81a3134c8db400b84ea034431682270f72002c2ce856906c200748c681350d4a17fc0048aa318ce117c5968a5f161205e429288590932034a068c62d06c215a4005859d044e1ee416c86a501a10b6640b81370fb10a2619d821c81a318b41b082270f72002422f82ef0016176c16c80d10512018417585850eb62e02175c59d0ad20d8431686890d062f0c3ed892f1296185c4784289876e0cec73540d1873601943cd82eb0b0a0fcc1f781d10d063b3414480d104390b66005862d06c2089c3dc800908be0bbc16c894f075e1f7c5c042ef898a482428642d9803a165c032879b05d616141f98433171e192c1da911d1c7e3a42113c6a5003a18ac17785690016167416883b9003a09f41b082271c1a33ec15382a507ea3d2c2da82d900c2104a30bc62d0e16204c2fe8aa318ce297c56685311ea10bbe005859d0ad20d8400e918d026a17fc5518c67165a2b346ae817b02f21a4c00980d31f1626044c68085000a03ea168c62d00120d8400e8817026e18045518c67165a25c452f8b091ad605ec78f8c9d10aa004c3cf87ab02d61a643e383910086021416a89e912f505ae78f862d0fc6107c3aa8c71093a003622b8524801700742ca85e502d61b0400586a50d8218b400e862b0f7215a41b0800d102e04dc2778c9d16ae01dc0368b1516122c4c3838b2d18ce2b546b58601207a3c62006c0090c5a0d843dc801d0c561b0417885970ad2003428682d1024a0184007840103da1d0c37f82ef108e24b434484138f321612177c50d17da1a247f688eb125d07b622f862d0f722b645698b2d13fe297c5f9817b02f210fc292885710b201b40f682bd0f861dac21282fc801b0d8400e918d026a0bbc0068ad915a62cb464b861702f10b46004862d06c21ee436082f10a1a0df416884b514fa296c52e8bf315aa1f3c15a8bac85a32fb437882d086fb3944379837c85a31ccc168400b8d4a02ac316816b003a18ac3dc83610016205c2778b5700ee01b4383870120e5002e055862d06c205ac3dc801d0c560bc42cb800d02b6002a006c361003a463409a91a305de31dc56c8077165a05e46ae8c6480170cec006800b1b22104c3cd858505d6192c34583ef0866286a0b5c6a5003a165431588030ad20d842f286c10f761c34383870110022074030816b03cd2076316800906c2206c415813710921e0e09b862d0012208400280b3017e05e44c98c111a622fec52d8b1307223c7c42b878305aa1a6c29b48018c5a00241b080ab10020494064815b102e20843008aa318ce297c5848f1f10ae228c34d8525155a1f0c32f4801815618b40048361103a200409b8821109318045518c6714be2c2478f885711461a6c2928aad0c921f0c24e86f6904304dc00e848f162a2cb44b88d6b02f6004c34d8451186e010c3e98390891f18b442b88550f3e1eac24747bb8c5a0d843a18ad3192e2084418857108de1eea418c817026e181240dc81b096d20ae40b881b189120863168821024a032c302881707720de2410c62d104204d4302881710030ee4400871a9043207430281370772143490f481d902e0ee46da48038d4a0074315859506c218b43858569100620746338acd0e861b042f2481d902644cc3028125026e3d2c40dc46f0ae1200e00e862b0b2a15a41b0862d10261c2c2f286c10e862b4c64b91330c0a049409b83b91e9620061518e3e8fff1e1441340fb8026) (ReplayFast.packedGroup 6 0x120c0cb847710ae362469f8b0b025604c45ca80fa832f001c31691b10fe6249a08dc50d022e073c0b08fdc8027004c13a40eb800e09d4075805106c20654004801d159e2b645ca8b2d14be05f42b385250a4200542268457023612e2028c007032a0d84009862d10261c2c00e827d00121a4c34d81970f3e1eac451889900a214942b48a5518ce2f842fe80911211065e349862d00120bc462f8b1514be05ac2928e65088e19520cac00909623a2c3bf416ba35614b200fc4cb18e1004e31680130f560d840038009003a1a4c34d88a302d6007c25880eb02273cdc2928a5714b635fc6088f8f0ace005400b836306d61f1c26d401f8a1a18b4003801d04fa007c08986ff0e02296c0698aab17e6019423b8b6f10a905ae00988a30d2618b43d5879f06c2001c004870b10262fac3bf84b101d63cdc29287a314ba1f9c56a8cdf1fa903ee0cb823080270d84003862d0012004c42b8b15165a3e3c52f8b0b172a03ec08984b101d61494290817902fa113422b84b9026207a408dc4850461044e286801d04fa0024003801f0dfe034c22380651d16149207dc6930c5a001c004801310ae2c4c56a8b1514be2cb45858d7f06c2007438582f10d821dfc25880eb22923f540be84cb14062ed42b340d383fa152a032c6df042a3304123401386c218b40038009003a09f4349869b00261bfc38085fb155611dc8d88b15165a297c0bc80eb03fa152c22386df0a4a0854259873e80271a6c34983610c5a204c4078809000e002400e801f096203ac00991b10fe62c2c58a8f211afe2cb42b3801706d5007e0038009003a09f40fe801f02b605840078aef202206a4223826d17d6091a00fc50d06fa3b347d38fe2803709c46a0401399be18b47ea8aab159e2b643638b95165a08ec11b817902fa005405a803f0621001e1b080070226046c009801b0e1a1a9409a8d5d001207b4349869b1822117c3a18a5b0d8e13e45708524803718b41b0800701ae044c00987b90e5e1a94009800908be18b400381130f722bc401e811b01ae0d8400d88571b1246dc58a8b0d00ee2cb44ff8a5f166205e4292812b094212b44ed8b9f197227948d584291b5e161200dc0130012117c316800702261ee406b83611012203c409801b0e0e17ec0bc8997182234c45988a5b162610fc29280d910b212643b388a480370d843168813100a002400380130f72117c1778af102c20074046801b0ebe007c1b78d9100ca014600e85df0b35007e4a783b305d236e200dc6930c5a0d8423b880f1012004c0038af1007a044c08d801d19563f541f7812b0a99004e043800715e200f4089811b06c2004c38686a5026a3574349869b132630446238a5b15a63c0c3a186c71cca2ab421e87c304d21494264852a802718b4003811315e200f406b8361003a006c40b81371ad61a944c98c111a620b440098bfb18ce296c5698b130f3e1eac78f885502d6104c34c86030f8e1c1c711839080372bc400e808f05b60ee40b08cef00170ee44f98f2d0759001e0438275001620141b0862d00361ee442b8b15165a014400384ef1ad601dc036801e80a30d84386869300a1006e00583610c5a006c40286a50589006e1dc800b003a33c41bc8db71ba6079c15182a707460e9c19c809909b21d741fa8795086a019a005c01d0c560d84316801d0036463409a800b0f721a94004845f0d261a6c0288ad9162a2cdc739920310ae216464e85e90ed63bec0698179132e30442dc8a5b091e0bf418184f9164e010c7eb400b8d4a0d8400d8135003a463431680090d26002c028881700262a8c56c8b150c0a366442a879f0f56104a005c01d04fa002400d918d00160d84316869300a22d7c07d88990b36155477780e51026135c48840fb803600748c680090d26014458a8ad90d3618b41b0885718be21642f48eef0ebe03960ca84b680a318b41b08135165a297c6ae817b02f2034c0588a771ea21b445698bf300a20e94059c79f0f561d52028c3610c5a00745ab8051101e01142bc40b19e061274006849d0e3e31c2028c3610c5a325c5f985ff0f9e02cc4c580fa80370d8431682270f72006c40b8137193a2c6458a807700da2cb46b5801f8c5a0d8464e8b1315aa2c246338b1512e204dc40b801d0d261a6c81e8c65016602c426082d907221c043c78d3a8037089c003c6a5003e006c004845f0c5a1ee41b086930d36001c56c8b15166e39cc42b920310b217a43b58767114a036452c85b9091e0bf4593842d00a23f5a06cc45f087e1494214847b09da221c56b8a4a800f1a6c349801f003618b41b080090f72117c177801d165a27fc52f843f0a4a11ec06c885716ae2c245868b130d82319c5988ad509820394092813103b615e45378a73000e3f5403b85af0c2d076e3a7878f0f160bf418088a507fe01dc46d8b0e81cb18b43dc8b1902f201dc036822f18c90366004862d003a203c40985f902f605e4034807700da15e45378a77000e294405580d909da197c2be841b08e61b8c20781db06f9007e316800908be1ee434591b710ae2c5452f852508f627fc5858b9506c21c04383870b0dfe0bbc34d87410bb61924092812b0262271417589610b0a0844072801f04651a2e1b085fb0c5a203c38087070e16002422f87b90d362aac51784771642176c58a8b3710b21d9c24788a50b72221c52c8429087d)))) (q (q (ReplayFast.packedGroup 6 0x35fc5ef8c1106d20dac7c7822d13ca281414f833710d24002170c007022603bc2598265055a310c43082e107e20c1418f806905d60c4e68983b285d7001c034816702b618ec1754305888e3eb436f42e1800e044c25980ef13e63ccc1d9812502ce18ec3a582e1063e01a4175cca3184a2b0a170c9f3088e11d40328faf19e90ab617082eb0b7a0ab41558e591e4d0bae1d78d4b13e60aa472c42e1862e0c64223806915850996003811309661fdc077832106d228446bf8d3114ae099462182db05ba0b4417086df07ea0bac18f82ab05521d741a3800e85d7076400342e1868a0d0c3ae82631f410b46003807f1af90b16262852084eb1d2c6464265800e044c3fb80ef09660c841b48a111a6235fc52b826303b20c72131c4470a4907660348d7c80cf0ee415182a500ce27cc72c8f288227044c1dc8cfb1c1a0fd46788067988627cc1dc82a7054a39647a583ad107e179c19d833d108a003c3ca81d905c20c4c0334117877233ec08b4113800e0ee467d85470c76044c1dc893d045f36b443041d5800e16844548abc8227001c0ea8eef0a8e18ec04d81ed077221e411385bd02262182113c2a70ef5044e77789f30772216c08941ed942a001a0f3cc1102e90756777811702370ee42de82a720f62f1a08bc9f30772044e7678496820f1a5c5ce40e78f72117c19340db8f462552066c87f2235014645288f911c1013e101820115b900be25084ad1445004e0938e9c800f001c009401d815200ba009c01d0c4d001e352800904ea01441b0870d0c5a001c00987b9003a04d40668aa315b22c5434987432122215c8be92030d3611dc3aa8aab1f121ac435689930bfe311c655804f04c50336009845f00a2001c5968a5f09f210fc2929229099212ac33f8a29197201dc0368b9f01b60292028c6a5000e004c004862d00a2117c3dc801d0c560d8440b8c9d09de1cbc8db8b1500ee01b406d84cd098e297c5cf8f070a49014e58a8a5f24510146009800908be18b400387b9003a0d8402884b10a4a296c6088bf32122480c8be87551f1218aa028c3610012001c009801d04ea3e4437b80531902323408d870b00a1014e00383610026002413a8f91035206ac0d68e591d9a1bfc7f180518c5a001c00987b9003a39cc40982f1162a2c24349869b020e2cb46338be10d5e1ab47c489090bfa180c53b887f026215e2009c2750026001c316805102660d8438688170d4a00242698227201a08bc34987430d36041c35886ad217a326430140518d4a001c009800906c204d402880530962357480689951822133c26486930d362e5452d91e10a4a2ab475f40518026001c0048361044e07b409a870d003a08bc34987430d36041c35886ad022e07540288113100a20ec6cc85bb154602ac59689dd02f205ec13180e700821142028c6f7003a09f400980cd170205a416888bb00ba0144325875911e6160c43d846f03e901463ad87390c9a01446cb84691125044e0ea801d04fa004c08987390d0617642cd41138bb2079c00e827d04ca1d646bb85bb0b36142438d868902260c14497892d11d21dea132c1e7003a09f416281e7003a09f4132859a85a3142428181ab1bcd099600e827d0b6a1a240d4803b00a20aa428441e78dee00743268553035a19b443888750a12044c62182dd112601443ae411382262f0a08bc1350e1a18b4003801d01ae045c0bc803d132634c46338b131b3217fc8d88809101e32aa0eac6f7003a09f4168883f03aa099400385e5003a155c168883f03ce22ec3f08399074238f2168c01d0aaa17920eac6f703aa0996132864c83ab179400e855704fa16540f388bb0fc20d1c00782db03aa019a162c75d0afe166a132c6f7003a154c2f2422f802604d438680090c5a001c00e8ad915a62cb44ee8c9717e63e3c0bc817b2362039c2288045008242d430285ff04c6132415e8de5189a083a113c0070c5a08bc3498f8b056a1a6c0588aab14b62fcc113422f800e12cc3168ad915a6297c5f98eff044f46c423b8e7e83db04d4386862d000e0fe426b881304ca07b4349869b0fee2d2c08386b10d5e332c7b0890e83db18b400384d704ca1a4c34d91491696296c3638bf3155a42348d890f1174d079e00e85e50aaa16543ae82dd0f39065e10e8ee081d7023c2c080ea832b013c65541138fbe0eda075c2db02c23fc2009c6a50025014641d87db125d004e00e862b0026001c004805101d60654258811306c1065600e827d022e073c68d8f1d1a8208f41a440eb8026001c004836101d612c408940eb86c2004c004800702263a2c07541138c5a00240898d6b0e5e30444518d48822704dc3168817000e002400e80e701b6044c4518d510a4a114452a8a5b00862fec5f9839106b62152089c00701b6039c34d8693026e18b440b8009003a13bc64e8451162a2c240228a5f18ce3b0430280fb8e022ab2075c01d04fa1b8c234873a80a3007430a8013001213540038137201a1fbc45188990a4631e42a240138026228c0754013803a09f413a80510026046c06b8361000e0654089800881d71a6c349801d04fa09d40288013023603ac06b8361000e065400481970e021d0455580fb14ae296c5ca8c11047605f40edc0150acd065e34d86930c5a001c7ea87430d8e2ab407d8a5b17e6215c8d882bc81f718b400e85250a42113422b84b9090a) (q (ReplayFast.packedGroup 6 0x1edc3fa8859162a2cb420784af0b0e28a2207c1af006a0a0426a84c50c260b4616286df05a10fee0038a5f165a161c7604281800e06bc3db803505020edc25684a103ba11341f7d1c518e234c4589885910ae1fc405641dd800e1edc29191b714b630445f9858703b90ede00380ed0f6e1b4c4ba8c21162a01e442c88570fe21822140c3a5035e1edc14083ab8dde1cc2140c0070e561fd442c8b1514be45841918280874b001c31e81ae8743001c076872e8733085436f4387845a28a2168c50b06460b446d18f1c868f3f2c18b41af8e7a001c0d7893d006a0d1c0778387096235ac4ca8c11172a296c6c0872d07321314353874d0d822e3411b81ff1af50e6609b900c870f06bc49e86ef22f6001c0d786ef068e03bc01a84d50e0a0d8603f8c44868f001c0d7893d006a0f441a380ed06c20e0677c837d97060de4678875d0fba09021b0cd6b13262fec09b84d51e810d1e3778b83214232320d7c1af068e24dc39e800704ca12cc077803506c2169c4ca8d6a86c3099401a8361098a0d6c170836f80d2471a170c007098e133409b84b30fee03bc08089951326265c6bf8bdf18ce0da41c3838106de1a5400387f701de35fc1b58bab026e335417086c90db60a6c39081a086df001c2b7896f1a2a180433e86b305fe1b6c390435b8dbe08546bd835a86c3001c13280ef006a0d24034806f00f20d3c22391bd06b7350c8bd434f8966147452b869505c10d2600384b30fee03bc0808995132e30446bf8bdf1922296c6ef87eb06d6147412d845b18e230b45a289df23da0a7c3aa85410f4a15b42c94347835e00d41a2c73d060b001c26a84b301de04dc4128fcb059e01bc03c82e1142e295c1c9851d04b6116c6b842e1800e1fdc6bf8bab06d2335419286c921ad0b3e26a8101059e304452d825a835f001c01a83d10d4e0c140d786e1096a1b4c5a982e1126e1cb439e81371ad630844ca8c11098a2e5452d82370a4a07fc6118929114e1102170c007096a00d426a8d01184204dc67d855e85030bd480c86df1946473476541af8d4e06bc19183d105c20a02171ca1705c62f7c5ad83168687001c29f853d19490b3e0038137104a3f2c08089951326265c6088bdf17f6319c5f08c9114b60e5428e845b059e0c5c1a1856d164617043004343800e0b544b190fc862f001c69686db1d4a242c44b88e0859f001c4128fcb0ade0b3c30083171b8234b47ce85c10b250c5e00386db0b7e33f43d88592860b001c35380ed06460c141e882818e0a1ba46f58cff0aa22bbc11f8dd705010c4e00385c50b8e34b2182c00701da0b840d742f58e56406465191c6835f0b1436f82d103a20ed40d7809b1bd50b861e891a10dbd0b4616283f50646368a162c21506460aa601b8c22806b00d40154265800e118407784b31f5900d6350803482271bfc6b482f503a6426201ac2a9006a0f141328113058a087e00384b10ff203bc8118b0b162a35fc5968a5f02f2148429283690cd2120c20e821e858b1bbc38242a98d42001c154850d098a044c2598035078a09943fc90230f6e2c2c58a8b951afe2f7c52f82d10a3a1c1422686c114a6350a154c007022600d41e282650552408c3db8b0b172a35fc5ef82c505a3001c25987f901de1b8441a85611d32015401f8669002a2fbc61542c585561c12156cf2b238d0aae3748deb0a9245da132c007022600d41e282d11a622c4c81140358d421a9c13282a91c5600d416282ad000e0aa408982ab0c7a210a162c6a704ca0aa4715803502260aac28642ad800e044c3fc80ef20461edc5858d7f055a139c2588ba907650ab63778e4e8557001c3fc80ef20461edc7958b1500aa46f43c98b8d0962393a154c00702261b7c2809023162a297c13184b1042a0ab2132c0350d4e044c15486a104c90036255800c84cb38ac2ee89f3127a218441b85bd172e3e840ad826505561d1465a426587ea09945bb42a98d4e00d408986a105510ab666082448553001c22385dd13e603bc49e82a9106e16f45cb81d90962149452d8c1102f2049415586c10e8a157430d42ab91ea23c443888c71bd60a12154c93d10c10996621834e83b324f4377902911e1028e377824a806b028c01a40d58cca0cda051c007022612cc3fb80ef0146201442a8b0b162a35fc5968a5f06d60a2c13181d9063d028e0038113055212cc3fb80ef01aa0994155831f0516028c1b542ab80d2328c0ad83128553001c25987f701de01fc1688fad12ea26546988d7f16260fea132c007022612cc07783050a020ecc81181251a6d0356003811309661fdc077832106d2028e6bf8b0b204500d6003811309661fdc0778265055a310c16d80a305160c1c184836b142235fc6988a5705a200d42de8839172e0eac1558fa101aa0fd201ac0350552396416283b2806b3ccc0078035197d028e003811301de12cc13282ad05b6310c17088370b7a20e45cb83ab0ebe0c5c18f806906860fd41fb80a3194602ac00385bd0ebe20e425987f701de2b0c6be8975083a265463d8cb91afe2eac50189e306d20dac19b829f0b4215042e940a3800e01a425980ef014631ec4ba4343800e11e40518ca301ab08642db80d48147001c03484b30fee03bc05182d11f5a25d4008899508b610746bf8c2d1f820daa18bc11305d7001c07784b3088e0c1423c87f70a4a2b0c52b8a5b00f2) (ReplayFast.packedGroup 6 0x1b8440f88190eaa25842d185910ba10aa644e890c85371e9440f856d1575081e00386e11a5a1fa487e8ba718e222b4103906511c509761e88f4b076611bc19d8570844f089c6f5809b197d089e14280c30ae100962078025127a1a9c377874d04371bbc6f581ad006e0e6485241e7800e167c3888d16804b103c06b802503ce24dc39e821b00d201fc0378079044e373c12e84c504df0d6c8e3425d869e111c8e34227844e073c7df421b881e086c26282e11b9e1a9c113c35b0aa1086e20780d706c20d246e7808b039e1d920f3c025081e035c26a836103ce01a410d81fd0abd086e00381e7004a135420780d7104a086c11384a3095e094c3fd87e911a60334485899d16bd094e00384d5104a04dc7e5806f19aa267454c4227800e103c06b821b060a040c412806909aa0d846e082270c8a1c442be84471a71089e003840f01ae01bc26a8825026e3f2c10d81a11b820d841828dcf044e111c2a84227800e1fa426a8825026e3f2c28e8a5518ce047e34e80070486047a0d0c3b1089a068210dc00709aa209409b8fcb00f201bc36486db0c92090c4b08253044e128c257805116b22d6c5d58c970435094e00386db0d921fec3f488d11a4a3adc4858fc90c01089e26a88251f96089c28e825b08b60b8c638832d0725089e0038a5714aa2eac633821b8ba61634300420b9a8208f415441e7804a0d14060c40f01ae13541b081151b9e00f40e780c10e560bd472581c59d961b7a060c00709aa103c06b8137104a04041678435132a264c25184af17562f840288ccf19aa1fa446980cd1215014600386c90db6235432491031215009620783c5004a20dc28689370e5a3b3c6e7826506b60aac3a64025844e099402889f308de03041b78024818327cc0d5846f05ea074c13791c0804b01444f983f7098a089c3fb84b3081e035c06080250d2a079c22683b1038a09aa0f3c51d0342296c09881e6804b1a5400386db0d921fdc2598265081e035c3248aad12c626944e281a5018e14742268ea518e207140bb86590262082c4b08bbb05a6009410d8329157e28b2012c7f70f62219414d8025154d086e5d38d251d6e1e944858af316b507164ca899317be2f8418b40c7800e1b2436d86490fee12cc52b8a5b1afe2eac608836b02ee1964098825d12c2174c14d85a104a50306003805113e60fdc26282270fee12cc20780d7103e20640608dc10eaa279c0638e01000204c414f892102ed031e8e580068183089c132805113e606ac23783f7098a103c34a80070db61b2440c881f0fee12cc06b8343155a2e9c43280c1089a3a944708b53169e2cb454a81770be6174a060c00710ca1ec436d86c90fee12cc06b851d14ae296c6708533182202ac14d84eb02ed01461138265018e01a48e38007018e089c2598265081e035c22386df08de11e429c80510182370417541a1800e33541d88a9909a23e92060c22704ca14e434a80070db61b2403c806f0fee12cc20780d70bea19244b189c512c2083409581c50a3a13441698d1f18e2030429f87b118e60a6454b8aa88183001c36d86c90fee086c4708b53169e030464b81a08437001c36d86c9115223ec48080a11d6e180c3d28aa10f2107160038a5714aa2eac4bb8c6718e60686195811f9d6e1802028c007044e09942378539088e01bc3fb84b3081e035c40f80511c022a6454a8a5f169e14742688ed880a3089c132846f0a72111c03c806f0fee12cc20780d70d2a001c36d86c91032207c2fa8343155a174c5d38a93152a1ec44328b31169e0142063c22704ca0f14207811f018e059c41c81a0818f0f141138265023e104c3fb84b3081e035c71580c7132a264c6088d7f17be2f8452d836b06d20c8410d8125026204ac0d083ad0b7a0afc3af8fa1018a0a140e280a684371fdc259834709a210d410d8d2c886b15ac38b8d14868f147422d844d068d086e00386db0d9212cc26584d10435031e1e2811f044e099471584130fee12cc20780d702ee19640928131034216f43af8fa1018e03141d68285014e0afc0e2c6ff1bd606f432781c50d2a001c66a83b1152a113426888831449071600387f7081e035c36481c48827103c402905703410d5640f88190d2a0d0a0d0cecf0766031c577411f800e089c3fb84b304ca0f1420780d7088e1b7c2378479042a14e466084351b82047c209843d02ee0d544ca8c1117562f7c52d85d711ca147429e81a0887b14e409281311d9a1bfc6f5864f1a72134434a83b1800e34b41d88cd4823f001c10a80c7004e047c83b91c0886b089c132846f0dbe1b0428a421b800e1fdc3248d1f18e2238414c81a1920206820e2c1c51d6e086c34a825384a633f2209c805103e20647a68177132a30445ef8a5b0a3a134447f88e110ca3d7a113c3c5081e04546e781031cb20b6c11389f319de1a9c651422785b60f1476783ad0b7a48b404d81ed1aca089a207c03500550f6e1ed894319610fbe003881520fe242c3818b4302921f9445b43ab826e12ea0d7c00718222fcc0d7858716661fc473487ad10ad0e96203836a850311847d640358d4200d2110c3d1044106be0038c1117e6161c42c8b330f5900d600381af006a1edc1d28281099a131c1d5840f095a0fba207c00701da1edc3698b1510b2215c3f880ad18e20fdc22b855f15850eae1d58007006a0a0426384cd035e))) (q (q (ReplayFast.packedGroup 6 0x304469884ad0942296c5898f030bf231c4059819590ae21641b780ac80c3150c076861d1aba30446988a5b16263c0c2388195126619f40308805107e215c42a875f0f3e0d243aa8cdf176e3bfa33ec3b9098a14246b691610c5f0a8c1cf835e80c30ee431783af129e00b419e833902d202642ed84d900c233bc5c183f5198e1d72317c3b918860b7431f8685054622ec67d83750eba0cec4398c38832b35746988b1313262f846338c4709ae18bc4098d45226643c41b78349085e0652238c4b1068e46c42388efe8cbf0e8c6e646559ada0a8c18c839f87720e7c1ba445387720b7431f8b6708a518fe62183b907ea383431ec3b907ea322c19c80c306ea0a9408e454381da25042a181b51cba0d1c30e863b902e34bc6b5462d8fa60cda306c02d1bb1150e0e180ed037234f46988b130a860d1c30688548a8725045e240078a86001a1b9c373000d18ae447800683f307e400345618ac2001a1b6c36d000d0f1e1e3800689ef13dc003446d88da001a307c60f000d137626e80068313062400344fd89fa001a313d16d000d161e2c380068223044400343df87be001a27fc4ff000d14ce2998006861f0c3c00345298a52001a233c467000d186e89c8006831b063400346179dee001a13fc27f000d137e26f80068487090c003405780ae001a139c273000d00c6018800680ab015400343838706001a30accd3000d182665480068bf32ccc0034027804e001a20cc419000d17d692480068bd317d400345e592d2001a13dc27b000d177e92080068bb734a400340338066001a2eccd93000d175e41a80068293052400345d59bc6001a2e9cbf1000d0bce17980068ba344d400342098412001a2e7d1cf000d173663980068b9746fc00345c995ce001a2e3ca27000d15ee2bd80068b8b2afc00345c39d5a001a235c46b000d170664780068b7f333c00345bba27e001a2dbced9000d16d687e80068b4f433400345a3a38a001a2d0d023000d167e67680068b3735f4003459599aa001a2c5ce13000d161670080068b07369400345819b82001a2bfce2d000d15a65bc8006823b0474003455d9b0a001a2abcb7b000d155631e80068aa718fc003454d8df2001a2a5ccfd000d1526679800684ef09dc0034547979e001a2a2cd23000d15062e1800681db03b400340ef81de001a29fc5c9000d14f62e680068a5b1714003450b8b96001a280c6dd000d13ae36d800689cf14f400344db8d9e001a260c5c7000d12662cf8006892f1b2c003448f8d92001a220c6c3000d038e071800681c30384003443d8b46001a06ec0dd000d10d629f80068827168400340f581ea001a079c0f3000d03a607480068813150400340f781ee001a1d8c6d5000d0e1e36b800686df1fc4003435b8fd2001a1a7c7ed000d0d263f28006868f1fe400343458b9e001a1a1c5d1000d0cb62e980068653175c003431f8dc2001a182c5d5000d0bae5dd800685032dfc00342118ff6001a090c7f5000d0096003840f004a34a409083d1042224f42ee873d05021cb478e82eb1fb21a9c02c42eb927a324a140c40f004a084449e828109aa0b8a140c007081e00940908211127a1cf41e880d705d604dc6b58445104a30844ca8993089a115c7e584a117562fec5f08a2919720e4c501832106ea0a94120811d114e02ac485822d066a21fc14087c716c90bae2078025042224f4171c00702420f44430816f800e04841e885bd1b9a0cec1d1816f24590a0600386dd0d9605d44c98be10d2a2ab43e188831ace242a113c711168d0846003840f004a04841e88d2901ae1b8425a822704221cb439e81371fb235ac6108995098a2e5471a82848423001c20780d7096a0a0409084d50422340403482d38abe0b3e15182ab88de0c7a113c73d044e0a6e49b8c92844f009425a840f01ae084426584d1044e0a6c4e68b951822295c0bc85250256116c1c3429b800e01e4037840f01ae084426884cb096a0a043708237053605e44ca899318222eac6338a5b0a4a116c87a87110b150a6e26884cb02560aac1c34227800e103c06b80250422131425a82810dc204841e8829b02fa111c4ca8b950ac208dc0c881ff044d084600384b505021b846808bcb184201bc03c8a5714aa296c0958b9517c230447e1896104f608dc4e090fd103e21fc754890b0e2222b4108429b800e134426584c5096a103c06b86e11b8204841678125026204ac1718a2918e2288c1f68b9f13d6280400882d3065e047419d83b3100a0bac4e689d105364402175c007189a1b845cf854109fa2a7411b82110d2a167c38883b10bfa15b487e42e3800e12d420780d70dc2370443482ab1396273c5988b5111c623ec452869d0d2a1e9405042ab800e0494262840f02420fdc645880510d204ac09884d1099612d437080d70ac208dc0cd8b9f13b625844f889c105a608443238d3507622d3487e87a505550b3e00384d1099612d420780d70dc237040ba899513262cb45ca8bdf18ce158411b86a705c60b3c51189eb05a61a5414d8206859f001c26884cb096a1b8420482cf11c6168c47f89010c050b8e00386e1096a2e5411b8bdf00020014167858b0c8a3d72167c007096a1b842048d350d2a067a155c56d10fe2ae208fc00700f201bc25a86e11b82147c52b8a55172a2eac6338be105563f2c66a87e91fee1c4408f42ab800e) (ReplayFast.packedGroup 6 0x2b0a17bc70f09ae30c215cc08700c108be1c380ed0f721a94004845f016608bc0be846b02f201b415c852514ae296c5ca8bab17e608dc2ab83c70f42215a15cc0ed070e1a94004822f02fa01b40bc846b0f7212b425082b90f8632e45cf80b905ee13c41b783c70617432c18242f790ae2d5c585907f1756194c1a142b988be1ee48d584d1110629645218c3116621a4c34d836f0e060bdc452422f8f7230446988a5b15a62c4c21f8743120e215a030c0611299088e49e91a703cb0f247584061802603b43dc806108be18747398813162a46dc6c48b2d14be132c268807700da05e40c98faa82930dbc65340b388be1ee426b8a43087e342c8db836f0692296c03b880d182216a45d340618f7203b40048941036a118c03e8d8d210a01540be8f21100a203440382bf0776265c1b78a3b147218dc4da85b913d6277c181828b06ea33c419d833d023a2ddc00888630c1e2314801401381da004c03080b302920e1c30f8d6b1822296c5698f1f0e861a4c34d8701155a076e3e18ec08293004c4a640b38026469c8af4061802625341c383c50166177407681491262187c3858743159e2e540f289f300c208ec0ed822283cb24c44a683870e161d0c56c8a5f13ba2cb45678bab172a0f14076813509ae35140ba900d1d3e010403481e5095a2724228801100320d0c2ce82b90b7a08ba15ccb831b9a0cec08e422f92620f142ee822f0862144424884951c1a1f8408e875d01860b74416422f878a322c31f8d9d005a0cf419c8f1502d1088e15c822280c30f142ee84b1044601842de422393e63d2c31f8e59054a048a0a4c0131926004c1e2861f129a0e1c05985dd01da1c2c3a18acf15b22b4c5668b95165a277464b8be10446218440285bd0ebe0b8c4f98149047608bc0edc74315b22cb42c186a503b50b8e09a84d71a8a36640ba86051d5210bc02087c51955088e009894d070e02cc1e2861f0e161d0c56c8b2d0bba03b46ae89f30292088c43082b98b7a08be23882a70245088e3a18ad90f26160a0a4c3c509620b8c11740b380260f148d38ed480c305bc5c1401581da0e1c5ca8237026204ac5cf89570bee2e9c4df8a6310fe153c63f848509f9004e0768061070e004c0a482b90166295c52d8b95182208ec11b817d02f2005405a812f0d4a1142059c30b06920dbc05980ed070e021c78f81930a42131c65c8c7119be02b43cf885716ae2c2c58a8b95165a08dc0bc80b504450c2e0768387010e18540be8179025204bc1858a5714b62e545d58bf304760ca48078021173d0c2e7608521173e0e2c00c862a857302cc0768387010e0ae4256830b06de0d241868f1f099a113452b8a5b1862342c5ca8c110d261a6c0bc8ac5025204bc35b81e904650c360768387010e128425680b305721f0c65c8c71158e337c056879f10ae36245ab8b0b162a2e545968179025204bc34981e90e461adc119430b81da0e1c043861502fa05e4094812f06163c7c52b86a51756114400c83288617128425687c318e22e7c00c83290c562eac0568b0b1b3d02ce07680b3010d05261c38087102a13540a4836f06920c2c25684a1019a0c3478f844d14aa30c45f0869b07dd0c360668cb918e2337c5a290f10f3e2c245ab8be10e06113a185c4d5102a1a1c3cf86930d36228c5d38cdf155641fc2794149902a0e1c0a488550e06300206dc79f0f562e9a009c061070e03b41a0801310660e6c06d83b9061a0c2c210c2190747019c18c40db81da12c41a380db0742295c52d8bab18222fcc18281790be621521cdc013068201841c380ed073612c41a381970742295c52e8b951afe2eac56a823706d20c143a186b7091242aa1d0c4b103261484292844d097212142418bb3046d0e6e030883307720e6c83e85e687370ee4009816700c20c2c3528f4b04fa18ba0cbc4b1068e065c5ca8d7f175608dc1b4830509121aec855419794ae2c2c0b58610802701841c380130e1a31d46ae40138682018417983b90026210c352827d032e18bc2844197877236ec0cb802d001e0a943064013870e03b43878b4b09ae30c40fc8acf15b21a942268b951756277452f90b50026148422887c3002a0064545823306520d0c10283490b610d0604380618a86018415c861c86373c7c0c98523098e32e215cc0ed074204dc6b5863b0f3e1eac608834919be296c78f8193197212842638c208327115c256852480c301842a180ed03260ee4186830b0432019c15c831884330ee462182db05ba0e8c238875d06ea1f5c21082a507ea003c10c8340861b0ee4262865513e50c2e1dc8ecf032e019c3064197877218fc0cb82a3224202620cbc2dd077218fc2298421054633ec2088375067630e20c9c61d0a8603b425883470326201442a8b0b162a35fc5968a5f06d605f40bc8f8f0a4a005c098846108a1064e076854309620c2c030861d01b61434499872d068e24b449588bd1176065c0c9867e861701a47fe827c832f22ec45e872d032e0fd418587570cbd0c2e45d89330eba162447a888910ea19320cbc933086e2234445831b171a45543ae4193896203b4186839b18860b7418583f511261d741fb91bd1dc2065c3af846103fe02ac79b852500d601d452b8b9f13ca064a33fcc3f18860b7432fc8930d1a126a06dc34709be204c06d44718772197a030c54301da0184059cd3d1f62)) (q (ReplayFast.packedGroup 6 0x1704117c74d035a38c210cc1bd0026070402e80ef0dde24cc111822f02f608641dc850905460e7c84541c192661bbc8bd405d837a24cc00986ef003a088c0bc8c111a6208bc52d8b1304fa3c0c30e874d0e4a38c40e08919035a0b6c22386df1a82148c292847900ba07ac1dc8ca0845f007423081bd1266004c3778c111a62296c58991610896149426284c90c3a07ac10cc3b9087637246e388f511e20b6c04788f7244a091c18c82a706e220fc1d741eb868e46c425582b910a906f600986ef003a08bc06b80dd01d203bc1dc81bd0e0a028c646846103d608540c8861d092613744ed815313562c544dd8a5f235645840e684cb043228a472c83f7054a0fd4621908a837b004c07480dd01ae1bbc00e84d7053a09f40de824b03fe187409a871d1896099c22889d9008a325c8c1429d89ae458452d8c1117e6054c0f186be82a743c40a9422f80261bbc117829d04fa18740fe89f306162c545968179024a3b34393821b00ca2462185c6ef09be1bf421d429d845e004c0f5817d02f2049430e8813094e086452d8bf321e208ce0a48854843300748d59161072e131426583b914520fdc645821900ce422a0f5cd311626187426f83b908760b6c04783a2839b07ac34b81cc845f007426b8d6d03f206f40bc8223826a18720dec4d7132630446238a5b0a46111c0fd81bd1a8a18720fcc4d708c245846858a5b00ea30445f9817921e209340a9c14910b221543d58eae82930dbc1a48ba681f71ecc80e401d803a0186043894c803b0024352801d0f720184004807d09de187200ec087003903661a48754816b136c555401d80c218744a0894d003a02d45e2401d803a397405ac0ef068e18ea030c08700120a7403e846300261874377894104461ee40da8c4b132a265c6988bab0b722c4c34b83031ce6461c07783471d0a0a44117885314d6203c2e4854b0c9e38c43a64013802605241c3815308be1a9403081f915b21d0c349869b01b2149478f80b501f61f0a06cc0ed14ae296c5ca8c11083205f42358179155601b409486b7225102d605a861e80c3018405a893102a6004c22f883701b2304452d8525096248ba06cc01300c205240a9845f016a036403680771262187c41b838701da05e409589db245e12c42928a5714ba2e5456a82370e861adc7ad40d9906e24c479b922e816b054c00987b9016a07e458a83c710ae0f4c06c41f988be03b45968a5f08320c6a06cc45f01da202c7348cdf0bc22f9418d40b580261ee40a48153070e018407680b503f20364901880f162a2d5c6c48b2d0e0e1c0403b806d02f204ac83941f98f720dbc1e38f21161601dc03686930d362eac2f4830481b31ee41c380ed01b201dc03681f9057a2e9c42b834916162eac2c541f994d62e7c095843d02f226545d583430d36153a06cc30d0f72117c1c380ed02fa07e46c48995132e304438385ef0e0211dc5d58b3114b603641a18465155502d600987b90292054c22f838700c203b41cd83c900ee01b41f7817906161d3c05a89f713fa16e44fd8bab15aa2c3452c8b350e86215c0c986930d361e1419f88a5068621bc74b854e816b03b4009806102920e1c0a9839b08be1ee41e4807700da0fbc0bc830b0ea61d3c05a8857236e2c545868a5f166214940c984a109721bac212837305f902d6076801300c205241c381530736117c3dc83c900ee01b41f7817906161d4c3a786a50f121e1418882fd016a02e41b98b2f166e2e545d58a5f04660c141a181930c1e19744d1437381da004c0308149070e054c1cd845f0f720f2403b806d07de05e4185874f114a1a4c34d840710de2c7458d8a6b13c6153c30782a106e60e82185c7b908be0fc41ef8b3517e60f1c185885687e31ee421b830b078e2c5434983f0886f1ee442b8b57162a19ec1f8ca5f01b10f7e3dc88a50d261a6c1ef836f078e1db45858bab06510f7e185885716ae2c2c19f8bab07be0d24182430b904e0d243e5830b10b10fbe3dc845f070e26544cb8c111a622eac2dc8b3114b62c4c2ab819305020f1c42b88270d361e243c282fd23e222921e4c17d1e4236244cb8d3106de0d242dc8b1307c6209a1cdc7b908be0e1c07681d7078e216442b8349104e1e241cd807707de029412b8ad913fe297c1e443ef88be265c60885b914b60f2617e85251e062efa1cdc17d1e1a0f8a0a9c0870293004c0768149129a1ee4397861c81bf125c119404f846e037c2ef8f55009e0d8a0a4c94d02a6018449980130c3a0c34396850d0292195c5c681d31af2126c6d5911106830fc423941498f72117c076807d210a36347be8d0b1e421e2440484ad094210940a4430d8f7235746088d3114b62c4c21f81931e060f1c42b84c9057311dc65c415380c224cc00980ed0012088c231807d0f7205f44cb8d310b722c4c34b83030c3a054c24b8501155a461c117c34705220af4429415380c203b40098009044601f40be8995172a2eac4cb8d3116261ee423185b9060618740a98933230d054e34b87b9068e0a44182832910a60af434f815280c3004c0768061045e0e1c352800908be1354906843f0e061c2452d869b1556304420c422f80c2004c076861d1ad634c45898e731299018600980ed00c20e1c11782b908be0c3430f870b0e8607e46188ad900ee01b42688b2d0f8612940bc430d88be0e1c076852520ea) (ReplayFast.packedGroup 6 0x7d412bc1d70a4a111c123ccbf0cc6034a0fac3b904fa143409681eb06de0d2421d875502c2073c767877d050e3f7448d837c83d7216442a879f0f5620243aa41d788f6291c528817f89860f9c276414d888607d20a3c70b0d261a6c1cd8742817f0ee40bf84390bce3ecc6e740b5814a004c0778347016a295c52d8bab18222fcc0bc817d0502215401f87b9028e14340db80be828f46c41a3861109be054c4c8814714d6000c05c85c8817f04b42b385f300320cb205ac34701de029400e8013016a458452185230a42113422b849f197231c44be80bf162a2cb40bc817d007e053404240bf893e18440f5850d025902d607780a500ba007400984c5036e02fc0bc817d024a01a405a81cd0dea07dc0d68d411d9a09c412441cd9fc645da05ac03f068e46ac26580b516162c546bf8bab09ea12ac65c8a2912fa29a40a68085173e02dc05c85d10b91053600181cc817f13141a389951a6235fc5d58b1323620a0442a87b90f3e02d409682bd101229ac05f849f09060da205fc75513ce281c05f80031fca0d9c0118329065a136c349854a817f45042e480bf066d04b639a816722ee07dc76640b5a356132c308816b095631c2052c05d014a03a40eb8b69025a297456a8693016904b60eb8135024a04b400980a501de035c0db801d0a4610fc1cb844704fa10e423c814c83af04b405280ef01d203740db805d003a004c0eb817b04be297456a8257148616ec123425f825a004c05280ef01d203740db801d087e095e2288223807a10ea0ebc12d0026029407780d7036e017400e89931822311c5f08a5b0a4610fc290839704fa0ee4240847f17060ae4133883f04461c3428483a307520d7a096c0a501d201740968a5d15aa1a4c0eb8b6904be0c6c12b41d7825a297456a8a5b17e6004c00e805d036e029407781d709ae131406b82230f7216ec42c82478a7a095a096c01d0992133c26b84c5014a03bc0748013062204d40968b69049a0c2c1998eff13e2117c3dc837308060ffc12343118026007402e81b7014a03bc0eb84c9099e135c26280d702f6088c22f87b90b7601b4292833309ba100c1ff89f1048e0f1c42b82bd06e1091e58a8b0d13fe2cc469082fc84470c2c777824683af132426784d7098a265c6088d311662296c5698b130d26088c386861b0e86110429e8aad0373216442a87ab057902960db805d003a004c0dc817902fa049409a806903ae0c440528523087e0e5c2238479079205360a683a287930ee42f38471063905361dc817f029a1442052c01d00ba06dc0dc817902fa075c1888069026a04940098a5d15aa1a4c1cf919d0746029405ac257088202d21d1c3b9061618bc25b439f94ba2b543498a5b17e61c3c5a581530c360e6e2208aac872f3c0c291852108ae109a188c127025a0d1c52184510032005c188849f1d661482188c347026a0c441868a571afe2eac1b3832d06521104855430d9e06412477f41d7803a01740dc8179026a05f400984c509ae133c264919d061a05fc22f87b9014a11ac199824d03ae216442b81490f121e141b98a590b722cc417e840711490dce77f83ff06e1075e0eb844109b6452a1b8c7b908be088c42c8857166e05244ff878905f90c3612f84c906220c3452e8ad50d261d0c18dc61b08822aaa188c12716d2073600c801703990c3619984ab1dfd07361a38a03039a2c2c6bf8bab06ce18b419641cd868e46c414088550f3e337c3e587cd21760cb20dcc05d003a004c4ca8993182234c46bf8bab188e2f8452d8b131e061a4c0e68523087e148422b81b9084e120423f82b90cfa0c2c09a8c948617210c0bf42b98e1e0aa20dcc34723620a0424f88550f3e32e40dc8cde839b017400e8c1115a61a4c52d8f031a622c4c4cb8b31036e004c26284d709920734111870d0d361d0c2208aad14520fdc12387b9078e0af442b42478772091c7d9843a848f20fc0724223908605fc22f87b9078e149442b8859084e100c1a487ff114908661d783390dbd073626484d718221a4c52d8f031a622c4c4ca8bab1afe0d1c8d8828110aa1e7c0dc8cdf104e07ac77f41b98f961f3418283690882136c2558a2a836f1a9402e417f877205fa073c1ad219d017602e80130dde00740dc81cd0c3a195c0db80d701ce1c120dbc4d5026e1114397863b1842111c2268457036e0d1c0f1c3b508f2109a0e6c01303720174377801d039a037432b84d522c2296c6088bf302a613740f1901e839b01740e68a5b182235ac30e41cd803a004c0dc805d0dde458426a86568373017400986ef003a06e4499821909a6458452d8c1117e634f487d86cd01ba01ac0f18961201e05243cf8194837b37ac01b81ad0035017600986ef003a01740de89330382088c0e682198e9a38c40d6924b11e107363dc845f00fa05ec8d28c0f132e3044698836f069216e452d8b1307c6417421f844b19be0ffc77e41bd80ba1ee400e845f00261bbc05981bd0c3a204c73982ef236e2c5426584d1165a297c23585250d56035c0be817900d201b4095820b13b6073c65c84ab1b9d06f6009801d00ba02cc3dc845f0dde187403e88131ce6362458c91b7162a037407485c1026213444dd8191039a276c4d540b38f72117c26b80b3087e290c8db80e914b60dbc1a4880d18222e9c26e824d2331017600986ef037a24cc0e0805d0432))))) (q (q (q (ReplayFast.packedGroup 6 0x458400685212356111c24f831d1452310c12f83f515b2085459685d502f2044c09280b78492039c053401781de017400d801d0e1e187c09a8fa302f21a4c34d84ab132630446238a5b15a6332c78186070e85002e00d8017001602d649880a5906e48ba005c01b098a029400b861f0026398c02e801d0996134405a8ad90016297c05b400b8026007402e84c5014a005c00d8e630c3e132c26880b515b227fc5968acf17562fe428c842707fe0fdc00586a50c4603ac036810d01ae15246e98e0d07ea06fc5fb8cc10b3208fc20b410d88d605e4095896114da1a4c34d86490bd211042e783430ed2153a075c46b02fa05ec18182fb01ba04c43d38f1080172fe404c843b05b60584767800b023502de29286a5088e117c2b840b58e16097c35287431452188c36083f703ea06a40d68e59001e45dc0e78fd303f61a0c07582e508e5005e05284c500ba006c07780b514b629746088ad50b3605e4092803f002e24c441b861f1f1e051c0968b63039a11ac3278f84802f017405a8a5b1822166c0778179007e297456a8a591662295c5d58d7f0036007426584d1016e187c7c7825f140a28a435284ab08a2005c086836a816f01742cd80ef02f200fc00e845f08d60674255828d06d60d8c1a780b715b9067665c8c7114d2276c58f80b7017217442e4834f019a337c3d3819c816b03bc05284c500ba006c00e8013001a02b405a8931106e0534292847b0972106c0db859b02f201a4092812d16c607340fb81ad08e632fa096c0ef0036386c09641b7803a017405680b5001a029400d814d0a4a11ec25c842501de004c4ca899718222eac2dc8ad3028e06dc5b1807700da1a4c34d85e91556192453489db138a04ac106897706a20d6417e87b30b9106de6088ad304be051c4cb85b9132a2eac0a68b6301f60c0417d87a7051e0d745d384130bbe172426d8a630d2630220a6c8371262117c096c3c510c102d600680ef0996134465c8a291406097c5678ad91afe2cb42cd81791f1e00fc5cf8019002e02d428c84f5021b0d8c1a78336816b097c5678bab0a4a2eb422084990be902b600d861e814b017400d801d09ae2e44498922f003a1324267801b01de02b452d8c11014902b6077801b003a0034514812f15b22cb4052d12d02f1021622f84ab093e32e47aa89ef06060bec3d382d680bb253400dc01d0026017400d80a5010a2c2c58a8d7f17562cb44ee897114be3c7c05691610a4610fc290844708ae09f405a842708fa11fc1d5814d0266098469e90fb0d9a010406e8450815b007402e801b010a2c5452f8f1f16262b545848c6712e22cb45858bab1afe029400984c509a6131c05686a503ae04dc40b825f028e35ac0bd8a0501ba03a4349869b0c92258402180450722465c30040ad81de0d1c0bc838506d212ac05a4085814a006c02e801d002605fc05686a5021a295c52d8a5d1afe304456a825f025e1cd40db808503ae110c80c9038810b05fc4bf80ef068e166c0bc8855148600fc0428389002e0d9a086c013003a017400d817f015a1a940528f1f0a4610fc290810d088e115c13e812d084e11fc0f1814d836e05340eb41e3826604bc56c8b2d13ba34f487d826100821372097c6930d362ab4220910c825b0d1c24f91b1025902b6052801b00ba007400984c509a61334352810d03ae03bc1a380ad10aa296c1c58d52815b131c2668347236204bc42a85250a5602b2086c17f026e205c64e825f10aa1ee456c8ad3165a043464b8d6b098218020ebc16d0c4606dc0fa8d6903a635020dbc735035215ca0bfd00f06de052473490f8825f131c2668347236212ac096ccdd10a9029600d805d003a205426a80a514aa296c5f08bf302a6215c34d889920fe2442052c013003602a400e805d09aa1a9478f8523087e1484223845704fa02945858b151afe2eac59681e3016b03bc1a3849f0b3635ac0bc8a29197204a45458ff50032005c194832d06ce110468240a5902a17e4878885510ae0dbc1a3889b0eaa109c4b1847d0902242c5af897107260e3c09782d48037017400980a5003614340db812d016a036652d8a5d17e60ae205ac013003a017405280b5003606dc0eb850d025a036458a8b1314be2b5412f8a45149e095c22f852508f605fa12bc50d025a051c13e86930d36095c32440d98a1a04b406c8a5d05732b5412f81b983720dbc0a482bd21f1097e5d68147888248f200dc013016a029402e801d0d4a006c0a38b1514be46ac291843f0a42111c22b827d03c5051e00d8013003a017405280b50d4a054c0a3845f1ce645140fa86c118621a6c83f41f58bc632343118fc71b9d051e13e81f503fa27ca00dc013014a007402e80b50d4a252c262801b14b2296c52e8b3117e62b540a981f5028e117c3dc81671dd2215c6b48903017f1de447a401b803a134426584c50026017405280b50d4a006c58a8b0d162627fc5988ad5017e117c3dc8525084e100c1ff88a506060bf4349869b10fe240c482806d16ae0b5c2208536817f09f405f814714520fdc1238e59022a1002123c3b908423d2a00dc01d09a2132c2628013014a017405a86a503ea117c739852502ce451477484271ad20fdc2f182491d9a188c00d41f584fa02fc21d80eb1fa1075e291843f088e09f412340d98a1a04b40fa845f0f720f1c901852510b2075c06c41f584fa) (q (ReplayFast.packedGroup 6 0x1aac191801d0e8e006e14390111cb10056108835b11b216d437587a71149004e009800b002a12cc3fb805b09ee166a00ac013001620f41d8801b17f2187c13f8acf15b22b4c5668b9517be297c5f0803f01da12d411b8061008e132c2688d67011a00547d485c4802b002c1d8827f159e2f7c13b8b9501da08ec5668be11756023c3228499002a00841a1408f8256002c1d8827f159e2f7c13b80ed172a08dc11d8acd17c2067c2b1864303360052046c0ed0016304c13f4047876212d413b870b107a3aa428f845b089a081c6b3888118fd00fe01f804700c3004c005883d0036187c385827f159a2f8426b8ea915a6325c56c8a5f13ba2cb45678bdf17f20ec413b851f089a359c2db8d9909820b8a023c013001620f400d861f0e1609fc5668be1007e135c754813515b227746658d4515a62b3c5fc83b1094612bc02380dd01d23e4c4df8a01041e0cbc3238645115612642e28f69042211b2023c00b002609fc5668be115a6325c56c8b2d159e2eac0ba804100c100fe009800b0036187c01f86a504fa011a030cd670e160ec463f890f0c0a22044698110808f2fe421d82db02c23ecc1af85bd1e9500fe13f8ad914be2cb422f843f08d614948d584cb095e039c65c401b8026002c1d8836d09aa30c4385861e80272534043894d0026002c25a831f01da011c3fb801b00b605e40be8517007e0e845b48efe807f00fc3fb84b5063e295c5ca8d7f17be08ec3348bef03d1011e0099113008d017e5fc8837011a017c1d9833b1035017e5fc883702d20cec0618eef178e0a9c07240478d4a002c009805f0a1a20dc30f804704ba045c0ad857108de11a431e4047896a0c7c076845f14fa011c5618a5d034e01b403b8ad5184230c434d82b502561c1c5ce405f896a0c7c076836d008e14940d38a57184230c45ca8137046e1a6c35b86931589004e030894d0016004c07784b30fee016c0bc912d0026002c00d88370a1a187c07784b30fee016c0bc812507623e441e283b306420da45088a9715aa0c142f8874280b70ec44ca8c1117be296c47388a10a49006e25980ef0846149452d8c111ad6187a009c61f0026002c1d8801b026a1c343a18ad9165a297c02f8bf900b614241518dc908760dd4678809905b648b202dc837011e02b45fc8eef08760b6c26c8f81024611d419e82a700b5023e5fc8dcf011e0b6c9168f80815b2fe413e843b011b0b6c7d9835f0455017e53e843f00bb16ec25783328037004c5fc88370a1a1b94009800b0d4a14345fc883700860074021801b0086143467883791b92017419c875705ce0ed44a7840116d501766788dd30eba0ac41598e591d99010e2868dcf02c202340e78fdc803b025c3118e592445006e7f181ad1a8209c42e9401380160ec41b6801309a642bc61840138c3e002c1b683b1026e006c00e800b06da006c1e88137099a004c6088d6b02f6035c06e80e90d4a114401e8dc706f2003c06785d2803b1a94618852304fa1c1c52a8a5b14ba2fec6088ad51ad605ec12f8f8b01ba03a450289610ee6010c23c8e5e8027296c56980130a49006e09b83b1003630c429187070e02296c34d8c1100b9006e09b83b1099a131c00d8c110b762d0465c84af10d229f452b8a5d17be2b5415a8c3a8037296c5698a7d00270ad434d849d0365002e00d894d003a002c00984d3015a04dc38681131d1a117c52d8c3118221a4c34d844100bb16ec555401380362534352801300362534089800b003a017c26384cd098a02b409b810d00ba24c40758fe3039a046c6088d6b0b7632e41fb80cb10ba04b2065c0d70a920de412080cb1ba9046e02e8013021a03ac7f1801d00362534089845f0016017c26384cd098a24c452d8525084e0fdc08d812d925a33dc45e904707e9046e009810d00be131402e80eb1fc60734096801b10ba046c49888f503ea42542cc8d7b047a33c2096c6231a0e084c8b48c22823735a40e990351af5044e00580ad026e043400d805d12620f4477c837d10c2340c06b8805054e3734419817906320c844c982bf17f60e4202fc01b129a002c0568137003a017c21f8a5b14ba304456a85bb0d36051c8a5405f8026006c4a6810d00ba24c41e88de11df20df46818f1d0d4a373c153827d01d60c6402f81cc821b03bc00e800b0036253430f8d6b1822296c5698f1f04be40b4760405d803a002c00d84d5129a01740568137104a1c2c086845f087e48342228a550a5a04f2086c22112ba389a075c6f5016f06b40fa405d8036002c4a6801d015a03bc26a81371ad611146108c11089a40b4569825e802f392c143815d1dcd002e00d801717f2332400d800b00ba007405b843f14b629746088ad508d6187c38581470c361a4c55580e78b7604ac09889da816f004c00b801b1cc62fe4005805d003a177404c843b05b6136418c8447054e148c2de8a5b1822187c7a386a502f21b7c06b8e0c802f002c02e801b003a03bc00b80b70a1a05342918d0b14b629746088ad502f2187c0a3812516c601f47c481cd0c9e06ca05bc01b002e03bc005801d0c3e04d40a68c2f02f1005e005805d003a02b4385801708be10fc6188a5b0d261a6c2208c111f12192200bc05d015a1c2c00b80ef0016006c00e80131ada0f142ee89f301ce296c52e8c1115aa05e43528743024a1b043b98215016d039e4f980ef0a46) (ReplayFast.packedGroup 6 0x297c5848042811f1264209854b0eaa2b6c38c80b1167e295452f8c4700da1324134408d824230446988a5b1626010a03bc3b1221d01960908ad915a6297c5f98043816207aa010c01b04fa008406b80ef01da1dcc10a9235048a06a40218ee51c963b2c0f791fa8087008407680d7003609f43b980ef07e61b8c360923508f207f407480dd0026002400581210a9a0b141918d43098a27cc78e81fb0cde04dc40b84470bb22c2c58a8b09161a2fcc5d58bdf12e2297c6338be116620eac1ca851d095e010c0328ab10186219c1a288a5082610b4687406589321c4445582271469010e09087ab113e37f458340218042187401080130036002c090804310b22c2c5848bab18ce01942d38305065a123c27580c3156219bc339867100ee204c2fe40658026002c090804310b22c345988b0917c2319c010801b04fa126403284eb063e2ac404c866f0ce219d403b88131212233448c84471149019621e8499002600240058121008621645868b311612319c5858bab0042006c194853b0ca6030c558866f0cea019425a85d7026209ea032c27d0012350c032886300ee210491c81ad0cd901de6a1807680cb229422381bd01a5010e01080130036002c44f806500861b0424784eb063e2ac43398671011e01dc40985d9020a17f203bc27d0ee607f404b4043801204841828bab152a2c2c5a7885511ce205c40984b50966143402182d080cb227c45180130f561e7c010801b04fa002c24c84130eaa337c5a0806509d601da032c0130f561e7c2098cdf16821d544f38a07087a126444f88a30042002400d827d001604842a580910d820c7c3b98479015a284c0478337011a09f43b982150e5a141414280d31cb2019400891410085023e40b808f020a1762056c27d1546026418f877303fa1b040908b1510aa204c04bc72d0a2a034a048c013003609f403b800a811b210403ec1bd0e9901de004812100ee12d45ea40778242002431d877303fa11e40368b2d14be05e429881250e5a3b32036c121162a2d4c42a88df102622e2010c0130012006c005812107621a6c036807710b22c2c58a8b131756297c56a8021060901de1d8800902421e7c3d588a3113e01dc1828a9917562cb452f8acf161605e429285230e86215409284b509661314402838b120e05b440d40778d361a4c1d8809111be2d4c5a88a5f15aa0082036c5530025007643482a08037006c00e805d8d4a187200ec01b0c3a002c0098009003a03a4036801b01ae03b4038805d02421ee442c8b1315aa2c5452f8b0b17560ec43a1843f068a1bfc262853b002e025c0d48bf7197e00ec206847280e31a6c30e406d82421ee442c8b1514be2cb45218a7d095e0ccc5b485ba80bb007429680090036004c00581210f7221645898ad5162a297c30e80218e861a4c35986490a622b1200ec01b0016004c30e81210f7221645898ad5162a2cb45858bab07621a6c3a1846b02fa05e4182869300da0cfa00dc013001604843dc8859162a27fc00d800908c601f4181828b003a035c0778021210d011e2f482cb0a95008600e80e901ba004c00581210f72216458a89ff00360024231807d00e237b44b08a7700261a7c34b85e90af20b6200ec01b0016004c04681210f72216458a8b2d001201f462589ff16162eac0738177024a04dc095801d091e13ac34b84fb0f7200242318301057e0c0c32489611d0a008c14b83bb065a29ec4a783ad0a9624ec19e877d1089007600d80090026002c09087b910b22c5459680e713fe118c5868b3116162eac194830500ee032a00dc00b002604843dc8859162a297c4ff8b2d003a0084914801a804304843dc8859162a297c59681351486017453e401d88be01f4249916322c205f418084dd094612bc2128a288037002c009808d003a2104023801b0d821d3405b8dea8037002c009808d003a011c409884108be04843dc8859162a297c4b880eb0042006c05640e594da119a056c0131026002c04681210f7221645868b3116122f8458a8a5f161602b455886a9115612640728ab28037035c1918013001604843dc8859161a2cc432788671bd648e4452801b10fa27cc34781ab0b2e3502056c45f11021c5c48488a5119e29f2010c0e901ba135409b851d202a412c2518cb2803b002c009808d0e5a02b4286801b01d61b0418f917b0086008200dc0d701da0074191801a81d7117c009800b02421ee442c8b0d16622c544ff8b2d16162eac194830500ee032c073c06d04d501de03b80230605032e329843d12c217a453686750a9e219445240ad8016004c04681210f7221645848c67015a004c00581210f72216458a813712e2205c825808d0026205c09b8b0918ce2c2c0058121011e032c32284990d52180c55986b501cb298423340cb9612319c5858bdf1756002c0098121018602641a288670826239c46f84a3093a077a061c653013102b624784eb01332ac4047c6710ce620c2046c1210f7221645898ad5162a2cb434d82b508d61a4c7c58aab0b7604ac7c34013929a021c009894c80b71fdc5ef805b03761fdc6bf805b06d6167c1c1877120c501862ff89070c01016e3fb8d7f1756167c1b4832d07da19942098714808f002c25a831f01da117c7be8a7d0a8e295c52d806900da2e54608823b02f206440958cbf17ee11cc1fb81e8807f0d0c46e832c8043))) (q (ReplayFast.packedGroup 6 0x216458a8a5f165a006c1fd8587083e3c7c750401b815a002c3db812110b22c545968179024a3c84040802b0086006c01080d30e5a3b3423782ac8087048400587b7017a002442c8b1514be3c0c02180dd01d202648d2824d16d2012204ccf03001601bc11689db0093115477f4043817a002400587b70242216458a8a5f1e062cb431c80b7008500ae005812122cd0086005802b0242002c3db80bd0012216458a8b0d165a27fc64885550182020422f83010042144c6f68e450586128c25780b8804302f4004800b01a602643db80210aaa01248a2861719fe074c6a140c18016155405e80090132002c3db802101a6012417a81d31a86185a04cc00b0f6e048442c8b1514be2cb426b80991e06148422d84a3197228a405b80dd01d208b45b491a4816f002c0bc81271f8501260058049005721040154049818602dc223812100161edc05e800910b22c545868b2d13fe324434a80d30182020418080490a2637b472282c3094612bc30c80b9945215ec26e812902ed012600481210016216458a89ff0102111c1818301161a324452f8b2d16162eac06583f70c2e15546a181671dd2131428e84a30966012406e80e919863ed42c989df086a0a82024c6c1001605dc3b08329009202e42048cb681a71a8400540c1816e002c20780d7017a1b7c23c846f088e1edc090800910b21a545848be1162a297c06180cb09aa147425984af0182205402882530abd032e00585550a71030e05b812100161edc076802122ce0022010c0ed0242008442c40bd8d4e002a05bc00b0f6e04842238099015b00ac005409989ae46d204bc23b1d860ca2048c70d09a630c2047c4ad094201de6388cb90eaa11dc03b408d825610f42ff406b811e2c5452f8f3b00d60232047c17304650236291852509a21f0a03bc34910a901d64f9824680e30ee46e4857080d711243e14067849a1f0a02ec4b306d5010e25184af1971006e25a8121063e2c2c58a8b9517562f7c52f8561046e0c144728bcb0a4a2fbc05e848d0d7a006a010c4b502420c7c5858b15172a2eac5ef8a5f0ac208dc1828d8311ca33d45e58bef017a123400dc41d0ac500660fc80dd01d20a72009cbe702fd002e005805d0041002e00c80210036002c009812100ce04d402182b710261c7403a806b0bb22c545848b0d165a319c5f08b3100e205e489981e100620374209896101b629dc70f919310fe15d44568b4909c62442021c07701de0f340214077824218ec2bf865080cf00640058067063e13ac24786c1002601dc40985d9162a2cb4010801b0242124c038808d01b6023c06b80dd01d203bc2d980911b0e0e72047c49302f23c840958075020d023640985d9162a2cb458481210f7e0754190808d01ae03bc7b1408d8c7605e41e084fb024a39b2033c00b0026006403b88130bb22c245858bab17be008458a8b2d00e2291404684930036023c06b80dd01d203bc048839d1732199c18380668123006400d83cd0026036c502800b00ee204c2ec8b0d16622c544b88021026e0f542978b9908f20cd41d5839109c21ed4166408f8026008400580771026176458a8b2d00e200645848b0b17562f7c522808d01b6124c5868b310036048431d8f210c560c1427d80751e26111c065408d9026048445484131db6075446f830508fa21a407780ed097d01de00c80210036002c00981210d4a24ec5e280ef0c761cda021c6a51cf9006601080130016006424784eb011e1eac0488077026a0234021817b02f2124c038807501ba14b415e89610b561922048c8130bb22c545968a5f00e21162047c4610242216458a8b0d165a297c59880710a4a458425184af11b628a421488a480ef006401084610026002c090879f0f5601dc5858b15165a297c0388525140a2e9c15e84a3096612bc46a84130faa28a478f832f01ba3e3203bc00b00320c7c03b401980421184009800b0242006404781b910aa01c44098c1114b6149404684b50121006601084610026002c090885916162c545868bab165a297c598849300e214948b084a3095e28a421488a50d3e1a5c467801901ba03a44b085e901c90066194830502fa00642f4409180ee023e00987ab0f3e0084005812116162c545d58b2d092601c45d38413060a0d1406e80e912c229b434f854e80ef002c009802108c2006c09081b910aa201440b850d00e2304452d80770a4901c6249807080ef12cc373407189ba129a036c499068901163b982150a0a0b4491990328083373c19140218016010401083b10c39008602080210026002c03880090c3a0484349804510b22c545898a5f15aa02c48028648808b1a4c090879f0f56227c0229005159e2b645ef8a5f11be02c44578754808b04843248aab0162337c52b8a5b17be2fcc46f87c910a9010601080130012006c005813500ca01dc046817902f60374074845100820114021806d091e13ac2968ab10e3217fa036c009008602448c1806500ee0484036885916162c545ef89dd14be02c45a28ab7011e1aa4322886711ce237c25188b8811f2d1404891830242191c38c860504d2203c264875511722bda036c009008602443cf87ab113e023c322806c81232024209860080db04843aa8adb01622cfc52b8a5f17be01b425188e6811f227c3d5879f0012010c0328077011e17fc38c87131561010e0908aa318ce) (q (ReplayFast.packedGroup 6 0x6c21a87b10b7e164c01f86770bd6014200dc00b0eaa006c40c869500a1028e38e84d7110630a40e4890d11a623542ca406780021cf438e813500161a7434a85910b1e090c3d7803e809f034c05e80090002002c03380810f7a117c0be8995132e30445ca8d7f175616e452d830306021cf405184b101f63fe4147851b0992133c6388a29009e0b2c34e86950eaa2ab424b85de809f0024258804f12b214047ae82308147000405e800900ce002c040817d1822296c841883708be1cf43de89970b720c0415f83031922264c6238bf90146146c26284cf005a253c0b4803d016e10241498b231fae0cca05bc001017a0024033800b010205f46088a5b210620dc5fc87bd08be265c2dc8301057e264c6238c9106061cf4051851b098a00b44a78169007a0ebc1908135132a2e540598405046208ec10282010a02258404140b3899e0ccc4ac89db087a25ca051c00117f20afc145800b0f7a020405e800919e20dd42ed833b023a05a4008894f098a028c0178bbf13d61d3c21a852705ad028e09a800b08560b1c1308269040a080438c8961010b1a74324406780020f14033893d18c60004033873d026a02f4004893d09ae403400080bd00120f142ee808508d20f14430857102de327a042c001078a0fd419c8e0d06ea05bc12084950c79019e000829b017a008400484d700160c7c25a8581026a1c744e38203010a116c226806702ea26544c98bab17c23aa400d4085896a002c08f895a80cf002422684d7063e12d4005806f00f242c486e405597f2177478b40358992128c28f402180021cf200dccb918e2337c2da801988260c12000c01b0002035c07780ed015a006401080d30dde028c05e8c8d0d56084c10a81a903560f941bc834d0eb20aec678402b8dde1aaa010c0ad0032000400d80bd0166034c07686ef0b8206b47188020803302b400080ed01de035c00d800b006a006405484d3035e296c4ec8521072e11fc68886ff0d42008607686ef12661d3200cc001001602f400d80190d4203bc06b80ed07722e0c41f800b0dde17040d481ab0aaa12dc115815e8033034c00d800101da1bbc06b800b015a00d43db824b03fe00ac340800101ae002c0568035003203bc0768020805702b400c84d7000203a406e800b00de05c411689db02a626ac58a89dd14be09841338f030cf1005e22f80851eaa132c28e4001815a000422f800b01021edc1bb8f2102fa342c1b78349132e34c423d85b916260f8c18083030eaa10941ff8c70800302b40008067001600ac20787b70e5e02dc6c48055102a373c08a8735017a022c0e78016816f02b400587b700021cbc033802b081e01a403f80b71a622c4c14088571b9e045440a81cf0e6a005e68d8f1d002d02de01580ad0002019c005807f00d206bc52d8f1f0f6e1cbc20785871d8240b46e781cf1a361a842af406780161edc0d78a5b03263c7c0338d311626065463884c709420eda033cf1f001615dc2d18ec080570004056800b0f6e3ec469e813309a606bc4c98d3103ba27645fd8b13089a115c42b81951022258c638847f08fa09841c6804d05a90006033802b0016000420780ad0f6e05f46c480551a6220141dc8dcf16263b3c262850d06c2317c0b240678056002c000840f00361edc034807f00ce0a0442b83b91b9e201416d816106be3d2a033c00b00fe01a42078b15165a05e409286a1043607f4766402b800202b400d800b0f6e00ac0be8f211b123044698836f0692201452d8b1300ce143435080718e5a24cc92a892b125a126c346864c80cf064c8d590f109e21d5465c84a102d500ae00586a1001601fc000801b00561cb4499850d009204640b3404992661cb402c402b80160004056821f0f6e00ac62f85ed162a12b42508b2d14be05e48d58b9a8057002c03f806907720b4a000c00b0d420002010c1650875000605e800b0f6e008402a8071015a002c0be8c1114b63c0c6988b130f6e3c841a4836f1b12000402480ad001605f46088a5b03263c0c4cb8b31192226545ca87b71e420dbc4c98d89017a006c3c387850f12164c3298043081214fc34a802b046e4374290825104aa259a015c4a10f863d748834001801605f46988b13132e32443db8ec70056054c8788001000615ea010c0bd00161edc010806702f234c4589828100e310ec2aa816480cf006c01086ef026a019c49987290e99019e0058079049a008405e80ad09ae054c58a8a5f1fd6148c348844700e10086005807900de02f4056869d0d2a00844ca8c11172a296c0c98f0312b2019c25087c31eba037c55640678a4208c42648f5c8087064c29288a509422e8a010c00b0d2a1a7405687b700f2010c58a8857100a00ac59b802106920dbc10f806f003602dc0bc8d5d02b22c6c5558127049a209c25b8497040a1e141fb81e9066621bc85988a5089a1f0a024ccdf104e023c77f404380162cb452f8feb02f23c0c033402b815a135c010834906de43c40a98cdf049a05e46108c11095a12843764021815a002c3db863910b212b42508b15165a297c05b8f04803b2504658401b80161edc0908021008602b442c8b15161a27fc598801b01ae03a407780350102117c1808303005637b472282c309ba27945948695110e2294432801c8057034c00d80d701da010c05e8323001600842aa8b608037002c3db8121015a) (ReplayFast.packedGroup 6 0x305c52c81310b722cc426e8303114a2794574401588be002c3de8081000605f46858995132e13442658bab0b722cc4181869507fe109c5148c710d3a2ab400a8499091e0c12017c001000e02b422f800b0102000c076817d1822296c8a78a9f0e7a00941bb800b010203b40be8c1114b646ac21f8001153e117c3de89970b720c0c1458c9117f233c41ba833d06760ce408e801116ee16bc4318bbf13de10d42939002804b20dc28680708037029c14483ac800f000c000800b004a000c00083da8007001c0058003010243ec6088a5b1d1a02b2001c00b0d42000c003801b01de34f46088a5b1a3a001c05480011da5006e00380a9000224dc39e803f009a035c00d8003009e03b407480dd000e134c099800b07f614845518a5514b6311c5fd8c112042312c4ed8961135600bc02a8d112402072c10b805f104612248ed402f87ce0fac017404f800e134c099800b00fe118461e404d800e00fc0018fb0807f000400380a907a239f2001c00b0d42000c07780e901ba035c00380a9000224dc769873d0036128c257802f1896353c4c9844d188e2fec24e8cb91406019c4ed402f800e134c07680ef01d20374099800b00de026411689db14aa281451489c1188e2fec72f842b24020984389820e80370f441c0400380161a8400381330152000449b80bd001205e44c98c470006006c25986ef0e9a002405486ff0e4a38c468881ad03fe4702001c007026602f400481791822296c4cb8c9113262fec62380a9000224dc1e8873d00063c7c026802f0dde3be4853837d0dbe040c651857c805f001c09981791822296c4c98bfb188e134c25184af016232e451489ef1406019c017841303e61694628882305a900be099800b02f226545d5803f086a139c0178133001605e44c98c67188e26545d58d110b9617fc1048eb6809b02f400380a9000224dc099800902f2264c6238bfb132e324439e800307a201a402686ef1df2429c1be86df020615f2026c00b00f2001c09981791822296c4c98c67132a2eac0588099087a00fc273858d011a00be38987190c91000e00083d1000e002426981330152002c25a84ad0942378477c837d0bb6014402683f508361f0c0178cb918e226b44f58a0300ce013c00184091cbe2c8c16a4067800e134c099800b000a480402ac7130e320212027c00909a604cc4ac804e809b0f4477c837d117a01341208ce51945014600083d1001212d400380a91df20df42ed8de1095a134c099800b00d201bc03c804d07ea106c3e18959135a013e688917f04c101361e88ef9117a09041764005800a013472f401b896212f48844007801600045b88001017a002400d845f00161ef4040800701de2fe462589970b720c0c1458548805b16e44f889e50606400c2038ae88037000400380bd003603bc5fc80ed01de152421d82a723ed006e00586a1017a002426b8001000e03bc06b80ed00aa1cf400d8521017a002400380dd01d203b409a871d005a135c52b8a5517be311c6338be11a8a099c754804f13b6258479189c10b6a0fa47ca820e809f1c7409a800b0ade071c18985fe805b135c1f5844d1106147c52a8c4717c2099c614890d115630ca00dc001017a001c07680ef0e7a035c0048055005a113400d402d817a0024000800701de035c0768055095e128c07480dd1972088c4ed401b8e3a04d405e800909ae001c07680ef01ae000400588830036275c4b68b3116ba3aa4486869d0d2a233c05087b11149006e20d80090e3a135c5fc826703fe09140d58e0d07e9001e00586a1017a0024003800b010205f46088a5b2106000400d89310f7a117c4cb85b9060232444c98c67009e1bbc39e8135005a30f426484cf0e9a1bfc718864f016a03ec7fc8545066631c43c489ef0a520b5c2098bd0805b02f40048007001602040be8c1114b6420c000801b009e1cf437787bd08be265c2dc830307fe02d407d849f026a0004498800b02fa304452d8997166200246858f0318e22c7c3a686ff1c62193c43785450d2a22943c28e8e8037000405e8009000e002c040817d1822296c84188370f7a117c4cb85b906020afc1818ad3192248a453e8d0b1e0600d45fc84af098a0ccc514802d129e27bc4f1812f0e7a05a401e82d70e9e2c8c20482a0800f00040038b6300161a8400d80bd00ce002200dc00b0d4202f400484d7000e013c000800b127a1bbc39e81350e3a006c348817916be304452d852311e2229c154401b8dde24f41e280091cc6015421d88f511e2328c16d924b245a37345c3400780161a8405e80090002006c39e81351842002c05e8001009e028c39e8135000e05d46088a5b1326319c4ca8bab1afe20dc00d8009078a131426484cf00a21fdc1868369001a280c1908a291f020ecc0b480ab066e1d4c3a885df0f9a13ac2f24051906e0f14028808b012a328c6e7863106760c245e34007817a000402780a30e7a04d400d8009001601a403c80510fee001c7f5817916a626546088d7f14b60da404c832b016e120c61040b781622d1400687f7061a278c13c40a3817a002400d80679f46008202fc00b00f201bc323856b011a30ca00dc04f017a000400484b30e7a006c028808b0875014602f81fd0a11006e00080bd00121cf409a84af0946002c26b871d00ce05d44ca8993132e2eac6238be11922351475480a3093a)))) (q (q (ReplayFast.packedGroup 6 0x22e0008ac8810b00040aa40818002315a03fc00101f101f6000818680f300040c0406f800203fa033c0010315018600080fc80ab00040c7404d8002022419d83bd075a0c244a3402f8002013487f804d024200bc40a885516262b5402a405f8002188202ac00104fe093a017c001005e0154087804d077a05540c786a100023a8a02ac04d00aa0176350804e80ab01343508001009a048417c8620809b000442f8027005e013402a8121002e00043db84d5064e290c2238461008200e202ac001009a005c00a885f00021edc0908813109e2c5452f810f005e009c02a86a7087e326a02ac001021e13143538228809b000442f8001009a009c25a8017063e04843db86251026213c5858b1517be297c34a851f089a34b2026c04d00a3000442f404d8002009c26884b5002e0c7c09087b70c4a204c0d8402f805e009c350804d009f000431a404d80021c3c1d884d702422d2c5678ad3159a2f7c5f98be10c42055c75483e7095e16da017c001005e217a025c001226100fe000810f178e1ddc122402f8002009c26b8121002e1edc0178815109e2c54584897118ce2f8400a871d028a042c7018ea90b96460c62d84bb1106012c05782d513da2802017c001004e00bc01f80170f6e043c09084d7002a1c74409884f16162c245ef8be10d2a243c48888a91156220c6ab869d1a4e2ab4752853308aa0a5413b85650d823bca01fc0270242135c353861d102616b48b0402f8002009c00b86250f6e0c7c25a812109ae1c74409884f16162c245ef8be10d2a09dc74c88e51d520282016c00101ae386401e8584805703845cf402780121a94012c00900431a9c00bc0010c650056000862480171fdc02e400789d6123c324400586d20c142ef80d48007288c1f689a7140200140e5400180161a8400180170002070400380ad08be009400a80ef00161ef4040859b096226544cb8c111afe16e452d80fb1c8a49147fc83010a3614d4263834f1c41000600380ad08be009400b801501de002c3de80810006000401082e10e79009600b8003004e070401380010006005c0124027800e00040018015002e009c22f893701de002c040826509663cdc015804d0dd245ea015c007002a002c04080010006005c013845f01de12cc3de87f714160a3c39e8def106e24dc286892b114e16e418080550d3a011c8bd86c10a0e0c12013c9371b4d005e003801501de002c3de80810002005c056845f09aa1cf409b8825020241bc4c9899717f616e407d8a3e80431fdc2598a0b1bde14741468a5714b235fc2dc87eb1bbe306a00bc017002a001c010845f0016020479b86ef0006000449e80bd004e1d32010c001002e24f400181e4802f001c00a80ef00161ef404087f7004200bc22f84b31416005c52c89970a3a039c32c84d109963d5200bc007002a002c040802f08be03bc3fb87bd0966282c146828f1bde00842dc8c9100560c0402a869d008e005c0bb802d007e264c2b7871118ce164c1aa8600802f001c0108055005e005425980ef005616e4005808108be1fdc3de8a0b026204ac0d080c7002d00fe0058177005a264c2b787d0804f37ac0d681bd0d5620bc013402f800600044a181e4802b000c000801500a224dc01780d701da00fc37785c111ea092c47885990426415201fc001002a001c056845f0016020439e8d51002a00040018051005e03b439e8137015a03a406e80d7126e1cb4003845f00161ef404080bd008200fc8bd9239206e084c11f8cff1a82497c0f681cd098a3c74208840d19e22174572877b06f61d741908dd50f7e249443e804f143231041c684dd05821152027c5b916620c0445288651aa900be0278015015a002c0038081004204046088a5b0002014449b80030e5a117c2a38fad0a3a010401f84c5005e308c8bd8213047e497c6a040558d2a002a027c05500a2000c0e08055000e02b422f800b01021ef400a80210202265c2dc830307fe39141808c1114b62cc402880030002013c25084c500e21a7434a882907fa1d7c0214055800e0054056800b01021ef422f80210202265c2dc8301058649147228995175600040288937000612742da85850d8245ea028c015000e02b422f800b0f7a020426a8021026e209402880d700aa147452a8a5917f616e41c983030642416a02ac007002a002c3de80ad004204dc04084d508be209457e82c300a2137406b82c1009e000422a893d0dde076485185c080a3002c3de81370102135422f882515fa0b047e5810103ce264c4cb8c1117f616e452d83930606147423e83ff0c81013e0768d0a8083073c020404d94b2265c28e8177098a0494017403f8dd2026c03e402f9bd645da016c00b02ee264c6088c6714b614742658061197215b47eb402b80161ef422f8b310d3a1a5404085b90602220c26882c9114a14744328a5514b602845f08c11121a242c2fd8176802b001c056845f00161ef4040800300020054016893706ee303c292802b01ba03a452c8cb70b72102a016c015000e02b4000873d014a00ae22f800b0f7a02041bb8c0f0a4a03a40988a5909ba00b200ac001005624dc00a873c8057000439e80a5002b02f40178007015a002c3de80810006005406b802b095e128c01f8a2909ba32142b781311326265c60b8c67192201842a08592807f03a422f800b0f7a020444184d12356) (q (ReplayFast.packedGroup 6 0xa435084e90e161354065889d0a3900a601480ab005e1bbc01080a301fa11a436f86e3042a00dc06140fd81da07ea065c49f095613540178cd7153624444418881205a31c453a8b450196448a00ec029005e0072055c001102a039c1a38855162a297c014802f003a13548a4401d801202ac00e40e7805202bc07380fd016a03a607480fe81fb0004073800909aa041407e870b070e30c43a18c0b05e2115c2268ad309421eac3cf8bf300ed03f600080e70012135401480a3020a205401780170f6e317c58a8b0912e22f8408080ef00f2073c07e86ff0e8a1d246f5890f1a8219ac45388ee81fb00241438ecb0862143a073c00101ce03f4352801681d3371c04940e7815e00a4017801d8d4a0072025c0a303a607148de40298052012c35080508097013c014c0010052009c02580e9004e00a4000834706a62274701404b868e47cc44e83528053039c01480a30002205427280af016a015409281030f6e215c58a897107260c840254103815e039c01480a3016a00bc000802709ca005c4a5839f240a0e5c678837d088e11e45c2831c805300a41a38027000211841a94029804e000401480fd88c2022a073c0e70e1e03a638e801481cf009c000881509ca039c00b87b70116215c5848be1113a3db2073c38716960bdc5ab8acd11362d52014c0290e1e005a045c7b7064d00a60008027102a13948b08a5b17e629545f08bfb188e118466b80291eda243c441808a819b0dbc6d9408b8002205401384e5064e17e43d5875512c6281c16a8395071e04e42458334805304fc8d74001800200a402e4087888e01d605080e71c5602a407c406d8ae201bc07e4029805e00a404380010d4a0284051808101da02a40818d1b07321b62014c029068e000403a83f900d9021e0148001010e204c385830e810f00041c3802901ee00bc04381970369021e000802905e6021a014c029014202d46e98b830eba0b7404580b5014603e415280e881171a94000402980da0004045807500520e1c3858743159a2f845698bf315b2297c4ee881309ae1a9463f8ea9085e147c441889b08ae213c1b78349029203344d6820317163172045c1090053022c014410980da12b42508001070e00bc38784d716962b3c5698acd1756325c5f080751026029463f8ea9085e243c44187c318e229d45a280cb0bfa448c2b78b9f081203cc1a140cb893207c203ac109000101b6043800180a200bc0e18075002a137c58a8a5f0002148403a802f0386005426f8b0917c2319c5858bab10260d1c00084b1002e1a54036871d021901b624f84ab005e24444878883205a01b420988b30bfa2ab42b784e703120cb2036c88318e22d1406688b7086a1abc03640a5887a042a03ac07500a1022e15180a1011633ea04fc1a901f101d600b8015102600043db8c5f16122f8458a8a5f005e070c8db9161009a1c747ba404d8df603bc0524029810a27cc02680748003014401780a1098a422426b80170f6e027c00a84df161a2cc45858bab1afe0d1c08884cb01961a5408b836b06d2045419086c107660eb473687d705b61efc08c8113015232344798001005223da08cc4970a022ff400f8648822f035c35380ea822b001419483051402139c24c8a30822300bc05084c52112135c00b809f096204363538112813f13140509089098a028406584d7009a03ec000402f821a009c08283b1013e135401784b318150436017809f0fee04540888027005e12cc04f84d50a3a005c3fb810d08b6009c04f84d5020a209401784b30fee2c2c5848bdf17c21a5418b411594b62fcc0864111805e009c04f84b304b504365c48050820f1fdc1c1859f1d020ca45d0819880470e941b583290ede196c011810c808f011c180409f820e1a8404f4107820e014200fc4d1003d041e083809f005e1fdc01380531799041e028802f004e12cc08288130bb22c545848a5f17c2044408384eb063e044c26b871d0a3a243c488845b089a058a089c0a3014a02a40e78d1b13e6082a083c105102600bc01385d916122f8458a8a5f16162f7c04f84b30fee239447388ad020e035c07580a501961c7428e889712210446353809e820f1fdc25985d916162f7c4738bab1afe1824315800b000a10242038106813f013c00b809f020a204c2ec802f0fee009c25983b116162f7c47388e5162a297c22f86930a3a1344695409f809e027c0508105002e1c2c1d8802f004e12cc3fb88130bb20fe45858b13010a15a46bf8bab17be2b54313800b0d26186c2ae802304e5043e071832506d1043614f8f0b0a9d042e09d860282131a8402f4107853e2784500410580be1a8400a41038aa202a2080c0af00aa049404984bb054a4872000c00115c503fe00091dc81fb00041df40fb800212a207cc0010ac903be0008e188073000401c40ed8002491a075c00123bd03a600091e481cf000489b40e5800243aa06fc001217d0376000901a81b7000486240d58002431a069c0010305032e00090c8818f000486040c380023f12060c00102a102f6000814e8127000404940b98002042205bc00117ad02d6000810e815f00041e740ad80020ef2055c00107b10276000809c813f000404f40a980023582053c001030902960008c9a814700045e9408980020222050c0010785026e00083dc813300040a5409580020f2a046c00107ad) (ReplayFast.packedGroup 6 0x11402cc09300f236c2026c79706310116000872d24aa012c32640198006006c00b86a700021cb4286808500b1000e02880250006117c3dc80d10031007601284d30039006600187b9004a117c00d80190dde005c42b8b1514be1a9c00a801f009a147404484ab008a018c81640898002020a031c7b910ae2c345988b1513fe2c2c5d5845f01ae02a401e8053085a02fa029c3470d3a1ee422f82fd06020a3c34a85910bd20cb2026c025099e000400d80190006005c353801f002a00943dc8857162a297c377845f0a4a00348168083008b33143dc8857161a2c2463380a90d3a00f40d284ff173e04ec029401f80021bbc05a80828033000c3dc802508be006c010801710ae46dc58a8b0d098a133c4ff8a5f1662064c2928333096227bc0228019003e010a022c0250006117c3dc801710ae2c5452f8015236e133c264819314522c2463381250062085c70b40438002117c29284b10f720154077803d00320cf4022894f107e1d7c05582d70f1a1a740214045857e0ba47dd80aa803300041d683b3057e20fc3af80aa8007014400d8025002e1edc02284d310ae2c2c58a8b09161a25c452f8c671662458405180030dde00540a28c59072600c410b83210032018c026851d04b6115c320404d8002028c377832100320c9400a835106ae0134041c22f191901360008347057e028c5d587b7017202a401e82eb065a013422386df1c82218c45285330d3a1e342a5404d862a377447a4019816a037c6e6804c8007009426987b710ae2c5452f91611612319c4b889dd16162eac74381931e0614842508cb918e2280c00a81450d2a0e4c01880030c9209842808201044a006419a40458002005c00d80450dde1a9c051804f00c235d4284406180c2026403c8ef280c30004075806101520b6c1d6894f1076399c1a54045804a005c3db8857162a297c781819316162eac6bf8b950d4e01141a3914901ee12c4264836b18e2025c24b85010105011605182cf0089014e01882171559013602a8c8d01922e1c91288ee808b0004029850900fe026403c82a5008a013410c831480ff0004284805501de0b6c3d440538002142404480a70e360cec41f8471075901361d38bc6808b0264152919a805b03ec02a401b803600b40288025006e2c5452f92290002011400b80b50d4e01048bd8d43206e084c11f80b71a8101160128037162a297c54f402d80a2006c012802d096600e400b87b70b422c2c58a8b951afe2f7c52f825b0016011428e844708c2028c8e340458002131435380a304dd002e2598121063e03dc2e3862b11ce169c6df836900163b0c43486b9017608e201cc001002e00542ec8b0b00ae0432016c01b002e00b435380010e5a028c022402d8002009400d80170f6e04844278b0d008e2c5452f897116162f7c5d58015096a0c7c47388e5114e14942238461112e028c01c84c51e3a04041af802d057e15b455c403980021cb44948038808f1a9c026401b80a2006c00b8047004a04843de8053109d011e012801b002e001e0038014806b1ef4090884f0d3a2c544ff8b0b175618ac2df830508121a542c88046800f04843de884f162a297c54f845f0d3a2c246338b0b175629f427c80b1006a12bc22a8cb91316278c00380e50d2a19243898499014a0d14204807e800f1a5400340e58242213c58a89ff16162eac31585bf060a102421e82a1173e027e039830280370144012801b09a6048442a8b1514be458400a8145004a048442a8b1512e20e4c1ca82bf0146297c03d808b8c52147203dc32101c9006e0288017000b009400d8015096604843db884f1612319c58a8a5f16162f7c5d58d7f17d200340588f031dfe13245148a030d2a001c47380051a3e06240a080308037005c00a801b0d4e013e05a809f01f20a9401f401b824200943db884f1612319c58a8a5f13ba2c2c5ef8bab172a12d418f8e9911ce239443486a700f6147c226804f0406006c458823501e60384552871918d9013e434831f18e22d1402780d701d6049410b80311a3d01ee26484cf066631c45a2804f01ae03cc07080eb1eba276c09282350ade0964302404f8002479c00c88b8806f048462a402f89a61f02014c0571615006e250860a8003006c350804f004e000422f802900361a840278037010a006c0138001005e022c03d80ed013a017c8088fcd1a8207ec0d589f31d9a11cc3419217086625e2065c0b501a9022e00d80010f720e1c178805e80f71a9400d40378036017400d802709ae00041cf843e80370144000802708be005c0458017006e00bc00d86ef010a1a9c076806b035a06ac351406b9a82178c05b40378002005c3de802709ae117c00a920900a1007e19d80b680370144000802708be005c01b801b01ee12c41a385a116162c546bf8bab14be26e428e8695003e13442658cb91406005400284970a02192201bc0170002009c22f808a8037000401387b9006e005462f8b1514be27fc5858bab1026008400b845f05de01ac29291ab00360afc18080ab00d201cc03d836f086a03545cf80d7087a0cb200dc0ad010a0eb4668833b003602dc06d80c681570c0417e807b177d00de00087b9004e117c26b91b71026005200cc349003100a63dc8326803b1ee422f91b68003000402e805100030414000881501ce0d1c42a8b151612297c6338be1003a))) (q (q (ReplayFast.packedGroup 6 0x1c0d6864b01da35a40354011a21e000a005c007000206a47f1809308b9002640b80cd10ae3c7c3cf808e800f1a94001c051000600ac000800700062014286801100e20024008800b002a00041a3802915fd00460008021000e1cb42868085050e073c0e98d430152393a005c001004200240038113002e005401485a080130004003872d004214340428287050a000c00a80ad244202dc06d4007800600ac000802100220d1c005801d1266005c37787b70b422c340128007052210d48498a3c800f0004010800900060044005801d1266005c377802508be16845868b31162a297c4ff8b0b175635fc00a880f10121edc1a384770eaa2c6c00c849f0956001c63880d701521a7401e886f00a610b445240198a3a1324199828d06ca00641b540258002028403085030dbe01d200ec021001200441a380030966007422f8025002a2bfc5858b1517be297c28e84c9099e007c02d8f530a161ff2012c01d0042002422f801109660d1c00185a116162c545ef818d14be147400a801f901211dc012401d8002004401080090966002c1a38003002a202400b85a116162c545ef8a5f010e1a7428e84c9004a11dc34a8f5323da123c8ac401981c63f92005c0170042002400884b1068e000c2d08b0b162a35fc5d58a5f22923bfc00a800b08ed0046000802100220064499801e8033008400480ad0022013c22f80170f6e00cc58a89ff0032026405381a9001232fc5fb8473055e00fa008c0010006008400a880f1012005c3db80090062117c01a801106de052451d8adb1472337c5908b3f162e007452a8a5916621a5434e8aad0a961c4c1028497146622d41f583e9110e427200ec1930666148a008c00910121edc5e68a43162a2c2458684c50992133c4ff8a5f19222cc40c9833313de280c23b8331086a00dc0928099002200740398526803b13242678a29003a02ca01bc009006a02b491080b7008500d654f8be7006500c601080a3000b0014056806d0dbe11bc19c807f00f22f1a015c8170029009600084c916820ccc43491eb11cd0076079802a801712c407b836909060dac3a882990b9a0ccc3329126800b000415282a70546026441f84b6800701440008003000a070400080250062005c001800512661a9c022400380a200c400e8003002e00c43de802510ae2c5452f845f000a02b46b186a7001500c600080050062070400080310e5a000c04d80af068e005c01280050962184c03e804b171a195a018c003013602bc1a380170f6e214c58a8a5f004a028400284d31d0e4584005c067000f000449986ef0105001602880010016001c002872d004a005c00180310d4e0f8401c80411a82034c03580dd1a8500c60008007000a1cb400b850d010a0a1c35381cd03a2073c37480a90dc5002e0038005004a005c001809b015e04843db84b310a22c5452f86a70146098c8e3400780a2005c0128003000a001c3de845f063e12d4090803716162c545ef89ff14be09dc47288e70a3a121c434800b07c2096c65c8a2913c6005407280f301c2276c150914c8017000401880ac800f12d404d80a1015e04843db885116162c545ca8d7f17be297c12d800a800b009400b8003000a117c003808d012a1fdc25984d30a3a295c52a8d7f031a2fec1c18a3f028a1cf2003c005004a000c01b8b1514be001a017c54f0689001e7469229015900160128003015e026c01780a0800700040128003126624dc0908005002e1edc4278b1514be001c01a86a7245200e4020874b00d500e600087810352024a01ac0010072000c49b8025000e117c00b87b7126604844278b1514be27fc5858bdf1afe12d418f825b0a3a239c2638869145200d474d900900e603c201ac001000624cc49b8121002e1edc4278b0b17be009425a831f11ce21a401c8b1514be001c12d845f0a3a131c65c89e304ee27fc00a803501e60384150809f13b500e60008003126e001c00b87b7126604844278b0b000a1cb42868085050e0a1401c82130d4e073c05b80a9010100e6000872d010a143414382850d4e073c90a80cf016e036c018c0570029001e00b80050006001c3538031017a024c05481a904e900c600080a30e5a03fc3ba80c2800f00040018937004a001c00b87b7126604844278b1514be2c2c5ef8d7f172a001439684b504b6002c309805901fe00c40778f1d08de1542018c0a301fe0a1c142801b80de036a003c001000624dc00b8933000a00e402340058002000c49989370242009400284d3002e1edc4278b1516122c344b88a5f18ce2cc4003845f0a3a128c2578015028a085c62d803120960ff420a4007800200940018937000a134c00b87b7126604844278b1514be45840518971002a051425d8c5b00f60afc04540058002000c49989370242009400b87b7109e2c5452f8005245200040018937004a001400b80071265006605a805500d202dc181833b05bd00160008017000624dc002893280070144000801b00060704012801b0006005c3538019008b0114000872d24aa45dc0538657171a074c8de849b1b562f241a040458f6e215c58a8a5f098a10fa00cc00100360094001801700321a9c00a87b710ae2c5452f8971161635fc0518045068e03dc258836b0516012409280bd0ec647bc2628071009a0dfa024c001014601241558f1c808b006c00180170d4e) (ReplayFast.packedGroup 4 0x7ac8d88c7108ee127c77f4005800e006404e800f001200540018027000e0014008814509a6024456c8ad3088e117c4b88bf3015e3e5a002c0270006001c00480b50032027406580ad000a1c34008805508be1ee46188ad3013203042628bf30ab21ddc14140098006009c00c8013002e002458a8b1314be2b5478f825f03b500260018027102e06e4066885704be1e7c56c8a5f03263c7c0048f4f00ed005e003800100060274286808501aa02b400f801b018e03143dc86ff16ae08744028dfa8027009c00c801115b22b4c52f8bf30026005c0024013804e117c9018f03078e023c2924005800e02740038004801f009c00380010032027400980b5003a002c0108bf7197e350423981cf08860914206826d04260734007855b0075008600380b5015e03a200ec02700ca0042009c0070006009c00c809d096a0074010874304be1bfc00d80131d81006e00080070a1a021406a80ad018e006c1434021804e048400c8ad915a6297c5f98a9f1ce2007e0038001015e027428680850059007601384b5024200445678ad317be2fcc473801d113e213a00ec027000612d40908011159e2f7c473886904ee2b6452f8b95101e202400f87550a3e11340d18c708017001c0d6800a80331a8400140178012347200ac00701da00540058d40802b)) (q (ReplayFast.packedGroup 3 0x540138001102e00141a38855162a297c4b889ff16162f7c5d58d7f003212cc473810f04b621a4008845f0f72147426385c3020e0b0c0a1900b05f900460138003000e00142598001102e0d1c42a8b0b17be239c4338869162a297c12d8277001e2eac6bf80090032027401180f50d261dcc23c8cb905fe29a4017400f804e000c0008817000a0d1c42a8b1315aa2c5452f84b104be3b02000c001000e009c0048019013a1434042800f001607345fb8cbf1a82073c05480eb08e6103464682450cc2084c5d7400f804e00040018009000a0d1c07b80d9074100260138005068e004456c8ad314be2fcc781800d10aa) (ReplayFast.packedGroup 2 0x6402f800300ba001c0018019013a00041d88387002a000c000844109b600143498aac800b009c00281b9162a297c781800d145240b438f4005800e009c0018001070e1b0400c809d016a037c64681ff0352002c3868005217a27646238bf3159a04bc0dc4005815a026402a4001800e006404e8009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok699265 : (runProg 6 (evenMask 217) (s699265,get4 s699265 0) p699265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h40 h44 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s699265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z620,Z3521,Z620,Z620⟩,(R u25 Z1294 25),(R Z2000 u40 40)⟩,⟨⟨Z160,(R u60 Z3005 60),Z160,Z160⟩,⟨(R Z772 u80 80),Z3660,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u25 Z1454 25),(R u41 Z2185 41)⟩,⟨⟨Z277,Z3227,Z277,Z277⟩,⟨(R Z1014 u24 24),Z3813,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1593,Z2384⟩,⟨⟨(R u104 Z383 104),Z3359,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1159,Z1800,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2805,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z671,Z3553,Z671,Z671⟩,(R u25 Z1344 25),(R u104 Z2063 104)⟩,⟨⟨Z187,(R u60 (R u44 Z3068 44) 60),Z187,Z187⟩,⟨(R Z908 u17 17),Z3686,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1503,(R u60 (R u44 Z2240 44) 60)⟩,⟨⟨Z297,Z3251,Z297,Z297⟩,⟨Z1042,Z3852,Z1042,Z1042⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2405⟩,⟨⟨Z479,Z3417,Z479,Z479⟩,Z1186,Z1874,Z2634⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z706,Z3601,Z706,Z706⟩,(R u89 Z1382 89),(R u104 Z2081 104)⟩,⟨⟨Z218,Z3146,Z218,Z218⟩,⟨Z941,Z3745,Z941,Z941⟩,Z1523,Z2329⟩,⟨⟨Z318,Z3306,Z318,Z318⟩,⟨Z1077,Z3870,Z1077,Z1077⟩,Z1725,(R u44 Z2436 44)⟩,⟨⟨Z518,Z3446,Z518,Z518⟩,Z1232,Z1930,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2888 u116 116) u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z745 u16 16),Z3620,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u60 Z1413 60),(R u105 Z2148 105)⟩,⟨⟨Z256,(R Z3180 u64 64),Z256,Z256⟩,⟨Z971,Z3771,Z971,Z971⟩,Z1571,Z2349⟩,⟨⟨Z343,Z3327,Z343,Z343⟩,⟨Z1115,Z3893,Z1115,Z1115⟩,(R Z1760 u97 97),(R u49 Z2523 49)⟩,⟨⟨(R Z564 u73 73),Z3491,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1249,(R u104 Z1965 104),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2790,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z633,Z3527,Z633,Z633⟩,(R u25 Z1298 25),(R u104 Z2007 104)⟩,⟨⟨Z173,Z3042,Z173,Z173⟩,⟨Z776,Z3666,Z776,Z776⟩,(R u25 Z1464 25),(R u105 Z2210 105)⟩,⟨⟨Z284,(R Z3232 u64 64),Z284,Z284⟩,⟨Z1018,Z3826,Z1018,Z1018⟩,Z1597,Z2388⟩,⟨⟨(R u104 Z392 104),Z3372,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1164,(R u44 Z1820 44),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2815,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z688,Z3560,Z688,Z688⟩,(R u25 Z1354 25),(R u104 Z2068 104)⟩,⟨⟨Z193,Z3107,Z193,Z193⟩,⟨Z923,Z3701,Z923,Z923⟩,Z1510,(R u44 Z2245 44)⟩,⟨⟨Z303,Z3260,Z303,Z303⟩,⟨Z1051,Z3856,Z1051,Z1051⟩,Z1639,Z2416⟩,⟨⟨Z496,Z3425,Z496,Z496⟩,Z1191,Z1886,Z2638⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2839,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z3608,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1399,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z231 65),Z3158,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z945,Z3756,Z945,Z945⟩,Z1556,Z2337⟩,⟨⟨Z328,(R Z3313 u124 124),Z328,Z328⟩,⟨(R Z1091 u81 81),Z3874,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1731,(R u104 Z2469 104)⟩,⟨⟨Z531,Z3452,Z531,Z531⟩,Z1236,Z1941,(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z141,(R u60 Z2959 60),Z141,Z141⟩,⟨(R Z749 u16 16),Z3637,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1428,(R u105 Z2152 105)⟩,⟨⟨Z260,Z3185,Z260,Z260⟩,⟨Z981,Z3778,Z981,Z981⟩,Z1575,Z2368⟩,⟨⟨Z348,Z3333,Z348,Z348⟩,⟨(R Z1119 u24 24),Z3901,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1765,(R u49 Z2528 49)⟩,⟨⟨(R u44 Z580 44),Z3498,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u25 Z1257 25),Z1988,Z2742⟩⟩⟩,⟨⟨⟨⟨Z35,Z2794,Z35,Z35⟩,⟨(R Z644 u9 9),Z3533,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1318 89),(R u104 Z2013 104)⟩,⟨⟨Z178,(R (R Z3048 u121 121) u124 124),Z178,Z178⟩,⟨Z896,Z3672,Z896,Z896⟩,(R u89 Z1484 89),(R u44 Z2228 44)⟩,⟨⟨Z288,(R Z3236 u64 64),Z288,Z288⟩,⟨Z1027,Z3830,Z1027,Z1027⟩,Z1602,Z2396⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,(R Z1171 u24 24),(R u44 Z1833 44),Z2600⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2819,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z692 u16 16),Z3570,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1368 89),(R u104 Z2073 104)⟩,⟨⟨(R u1 Z200 1),Z3115,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z927,Z3725,Z927,Z927⟩,Z1514,(R u41 Z2283 41)⟩,⟨⟨Z307,Z3292,Z307,Z307⟩,⟨(R Z1064 u17 17),Z3860,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R Z1654 u94 94),Z2426⟩,⟨⟨Z500,Z3432,Z500,Z500⟩,Z1197,(R Z1897 u33 33),(R u60 Z2642 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2862 u24 24) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z736,Z3612,Z736,Z736⟩,(R u60 Z1404 60),(R u44 (R u41 Z2118 41) 44)⟩,⟨⟨(R u65 Z238 65),Z3166,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z956,Z3760,Z956,Z956⟩,Z1560,Z2341⟩,⟨⟨Z332,Z3318,Z332,Z332⟩,⟨Z1100,Z3878,Z1100,Z1100⟩,(R Z1737 u33 33),(R u49 Z2491 49)⟩,⟨⟨Z544,Z3458,Z544,Z544⟩,Z1240,(R Z1946 u40 40),(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z149,Z2989,Z149,Z149⟩,⟨Z763,Z3645,Z763,Z763⟩,Z1437,(R u44 (R u41 Z2171 41) 44)⟩,⟨⟨Z264,(R (R Z3208 u94 94) u118 118),Z264,Z264⟩,⟨Z992,Z3787,Z992,Z992⟩,Z1582,Z2372⟩,⟨⟨Z354,Z3339,Z354,Z354⟩,⟨Z1127,Z3907,Z1127,Z1127⟩,Z1773,(R u49 Z2532 49)⟩,⟨⟨Z599,Z3505,Z599,Z599⟩,(R u89 Z1273 89),Z1992,Z2746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z658,Z3539,Z658,Z658⟩,(R Z1340 u94 94),(R u104 Z2059 104)⟩,⟨⟨Z183,(R u60 (R u44 Z3060 44) 60),Z183,Z183⟩,⟨Z901,Z3679,Z901,Z901⟩,(R u89 Z1491 89),(R u44 Z2234 44)⟩,⟨⟨Z292,Z3241,Z292,Z292⟩,⟨(R Z1038 u116 116),Z3845,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1607,Z2400⟩,⟨⟨Z474,Z3395,Z474,Z474⟩,Z1177,(R u104 Z1857 104),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z696,Z3578,Z696,Z696⟩,(R u89 Z1378 89),(R u104 Z2077 104)⟩,⟨⟨(R u1 Z207 1),(R Z3131 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z932 u81 81),Z3733,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1518,(R u41 Z2293 41)⟩,⟨⟨Z314,Z3299,Z314,Z314⟩,⟨Z1070,Z3865,Z1070,Z1070⟩,(R (R Z1658 u80 80) u94 94),(R Z2430 u109 109)⟩,⟨⟨(R Z509 u73 73),Z3437,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1228,(R (R Z1922 u97 97) u109 109),(R u60 Z2646 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z740,Z3616,Z740,Z740⟩,(R u60 Z1409 60),(R u41 Z2122 41)⟩,⟨⟨Z249,Z3176,Z249,Z249⟩,⟨Z967,Z3764,Z967,Z967⟩,Z1567,Z2345⟩,⟨⟨Z336,Z3323,Z336,Z336⟩,⟨Z1104,Z3882,Z1104,Z1104⟩,Z1752,(R u113 Z2507 113)⟩,⟨⟨Z555,Z3464,Z555,Z555⟩,Z1244,(R u104 Z1951 104),(R u113 Z2720 113)⟩⟩,⟨⟨⟨Z154,(R (R Z2995 u121 121) u124 124),Z154,Z154⟩,⟨Z768,Z3652,Z768,Z768⟩,Z1447,(R u44 Z2177 44)⟩,⟨⟨Z268,Z3222,Z268,Z268⟩,⟨Z1005,Z3801,Z1005,Z1005⟩,Z1586,(R Z2376 u109 109)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3347,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3911,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R Z1789 u33 33),(R u113 Z2558 113)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3510,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u25 Z1289 25),Z1996,Z2750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z621,Z3522,Z621,Z621⟩,(R u25 Z1295 25),(R Z2001 u40 40)⟩,⟨⟨Z163,(R u60 Z3006 60),Z163,Z163⟩,⟨(R Z773 u80 80),Z3661,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u25 Z1458 25),(R u105 Z2207 105)⟩,⟨⟨Z281,Z3229,Z281,Z281⟩,⟨(R Z1015 u24 24),Z3814,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1594,Z2385⟩,⟨⟨Z385,Z3361,Z385,Z385⟩,Z1160,Z1810,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z676,Z3555,Z676,Z676⟩,(R u25 Z1345 25),(R u104 Z2064 104)⟩,⟨⟨Z189,(R u60 (R u44 Z3072 44) 60),Z189,Z189⟩,⟨Z920,Z3688,Z920,Z920⟩,Z1504,(R u44 Z2241 44)⟩,⟨⟨Z299,Z3253,Z299,Z299⟩,⟨Z1044,Z3853,Z1044,Z1044⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2408⟩,⟨⟨(R Z481 u9 9),Z3418,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1187,Z1875,Z2635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2833,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z715,Z3602,Z715,Z715⟩,(R u89 Z1383 89),(R u41 Z2085 41)⟩,⟨⟨(R u65 Z221 65),(R (R Z3152 u109 109) u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z942,Z3752,Z942,Z942⟩,Z1525,Z2331⟩,⟨⟨Z319,Z3310,Z319,Z319⟩,⟨Z1082,Z3871,Z1082,Z1082⟩,Z1726,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z519,Z3447,Z519,Z519⟩,Z1233,Z1931,(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2946,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z746 u16 16),Z3632,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u60 Z1414 60),(R u105 Z2149 105)⟩,⟨⟨Z257,(R Z3181 u64 64),Z257,Z257⟩,⟨Z972,Z3773,Z972,Z972⟩,Z1572,Z2354⟩,⟨⟨Z344,Z3328,Z344,Z344⟩,⟨(R Z1116 u24 24),Z3896,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1761 u97 97),(R u49 Z2525 49)⟩,⟨⟨Z565,Z3493,Z565,Z565⟩,Z1250,Z1968,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2791,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z640 u9 9),Z3528,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1314,(R u104 Z2010 104)⟩,⟨⟨Z175,Z3043,Z175,Z175⟩,⟨Z883,Z3668,Z883,Z883⟩,(R u25 Z1465 25),(R u105 Z2211 105)⟩,⟨⟨Z285,(R Z3233 u64 64),Z285,Z285⟩,⟨Z1020,Z3827,Z1020,Z1020⟩,Z1598,Z2390⟩,⟨⟨(R u104 Z395 104),Z3378,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1168,Z1821,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z689,Z3561,Z689,Z689⟩,(R u25 Z1355 25),(R u104 Z2069 104)⟩,⟨⟨Z194,Z3108,Z194,Z194⟩,⟨Z924,Z3703,Z924,Z924⟩,Z1511,(R u41 Z2277 41)⟩,⟨⟨Z304,Z3261,Z304,Z304⟩,⟨Z1052,Z3857,Z1052,Z1052⟩,Z1641,Z2417⟩,⟨⟨Z497,Z3427,Z497,Z497⟩,Z1193,Z1887,(R u60 Z2639 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z3609,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1400,(R u105 Z2101 105)⟩,⟨⟨(R u65 Z232 65),Z3163,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z946,Z3757,Z946,Z946⟩,Z1557,Z2338⟩,⟨⟨Z329,(R Z3315 u124 124),Z329,Z329⟩,⟨(R Z1093 u81 81),Z3875,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1732,(R u104 Z2475 104)⟩,⟨⟨(R Z536 u9 9),Z3454,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1237,Z1942,(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z146,(R u60 Z2960 60),Z146,Z146⟩,⟨Z750,Z3639,Z750,Z750⟩,Z1431,(R u105 Z2153 105)⟩,⟨⟨Z261,Z3187,Z261,Z261⟩,⟨(R Z986 u81 81),Z3782,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1576,Z2369⟩,⟨⟨Z349,Z3335,Z349,Z349⟩,⟨(R Z1121 u24 24),Z3902,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1770,(R u49 Z2529 49)⟩,⟨⟨(R Z586 u16 16),Z3500,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1261 25),Z1989,Z2743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z646,Z3534,Z646,Z646⟩,(R u89 Z1322 89),Z2029⟩,⟨⟨Z179,(R (R Z3049 u121 121) u124 124),Z179,Z179⟩,⟨Z897,Z3674,Z897,Z897⟩,(R u89 Z1485 89),(R u60 (R u44 Z2229 44) 60)⟩,⟨⟨Z289,Z3238,Z289,Z289⟩,⟨Z1029,Z3831,Z1029,Z1029⟩,Z1603,Z2397⟩,⟨⟨Z470,Z3392,Z470,Z470⟩,(R Z1172 u24 24),(R Z1841 u40 40),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z693 u16 16),Z3572,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1369 89),(R u104 Z2074 104)⟩,⟨⟨(R u1 Z201 1),Z3119,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z928,Z3726,Z928,Z928⟩,Z1515,(R u41 Z2287 41)⟩,⟨⟨Z308,Z3293,Z308,Z308⟩,⟨(R Z1065 u17 17),Z3861,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R Z1655 u80 80) u94 94),Z2427⟩,⟨⟨Z501,Z3433,Z501,Z501⟩,Z1198,Z1901,(R u60 Z2643 60)⟩⟩,⟨⟨⟨Z113,(R (R Z2863 u24 24) u40 40),Z113,Z113⟩,⟨Z737,Z3613,Z737,Z737⟩,Z1405,(R u44 (R u41 Z2119 41) 44)⟩,⟨⟨(R u65 Z239 65),Z3167,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z957 u17 17),Z3761,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1561,Z2342⟩,⟨⟨Z333,Z3319,Z333,Z333⟩,⟨Z1101,Z3879,Z1101,Z1101⟩,Z1749,(R u49 Z2495 49)⟩,⟨⟨Z545,Z3460,Z545,Z545⟩,Z1241,(R Z1947 u40 40),(R u49 Z2700 49)⟩⟩,⟨⟨⟨Z151,Z2990,Z151,Z151⟩,⟨Z764,Z3647,Z764,Z764⟩,(R Z1442 u124 124),(R u44 (R u41 Z2172 41) 44)⟩,⟨⟨Z265,(R (R Z3209 u94 94) u118 118),Z265,Z265⟩,⟨Z993,Z3789,Z993,Z993⟩,Z1583,Z2373⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3340,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1142 u94 94),Z3908,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1774,Z2548⟩,⟨⟨Z605,Z3506,Z605,Z605⟩,(R u89 Z1277 89),Z1993,Z2747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2802,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3540,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,Z1341,(R u104 Z2060 104)⟩,⟨⟨Z184,(R u60 Z3061 60),Z184,Z184⟩,⟨Z902,Z3680,Z902,Z902⟩,(R u89 Z1492 89),(R u60 (R u44 Z2235 44) 60)⟩,⟨⟨Z293,Z3245,Z293,Z293⟩,⟨(R Z1039 u116 116),Z3847,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z1627 u16 16) u24 24),Z2401⟩,⟨⟨Z476,Z3397,Z476,Z476⟩,Z1180,(R (R Z1868 u108 108) u116 116),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z87,Z2828,Z87,Z87⟩,⟨(R Z697 u16 16),Z3594,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u89 Z1379 89),(R u104 Z2078 104)⟩,⟨⟨(R u1 Z211 1),Z3133,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z933 u81 81),Z3735,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1519,(R u41 Z2294 41)⟩,⟨⟨Z315,Z3300,Z315,Z315⟩,⟨Z1071,Z3866,Z1071,Z1071⟩,Z1712,(R Z2432 u109 109)⟩,⟨⟨(R Z510 u73 73),Z3439,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1229,(R (R Z1923 u97 97) u109 109),Z2647⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u104 Z2874 104),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z741,Z3617,Z741,Z741⟩,(R u60 Z1410 60),(R u41 Z2125 41)⟩,⟨⟨Z250,Z3177,Z250,Z250⟩,⟨Z968,Z3765,Z968,Z968⟩,Z1568,Z2346⟩,⟨⟨Z340,Z3324,Z340,Z340⟩,⟨Z1105,Z3884,Z1105,Z1105⟩,Z1753,(R u113 Z2511 113)⟩,⟨⟨Z556,Z3465,Z556,Z556⟩,Z1245,(R u104 Z1952 104),(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z157,(R (R Z2996 u121 121) u124 124),Z157,Z157⟩,⟨Z769,Z3653,Z769,Z769⟩,(R u25 Z1448 25),(R u41 Z2182 41)⟩,⟨⟨Z272,Z3224,Z272,Z272⟩,⟨(R Z1010 u24 24),Z3803,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1587,(R Z2377 u109 109)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3351,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3915,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R Z1791 u33 33),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3512,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u25 Z1290 25),Z1997,Z2751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z622,Z3524,Z622,Z622⟩,(R u25 Z1296 25),(R Z2002 u40 40)⟩,⟨⟨Z165,(R u60 Z3008 60),Z165,Z165⟩,⟨(R Z774 u80 80),Z3663,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u25 Z1459 25),(R u105 Z2208 105)⟩,⟨⟨Z282,Z3230,Z282,Z282⟩,⟨Z1016,Z3821,Z1016,Z1016⟩,Z1595,Z2386⟩,⟨⟨(R u104 Z386 104),Z3363,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1162,(R Z1817 u97 97),(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z61,Z2807,Z61,Z61⟩,⟨Z679,Z3557,Z679,Z679⟩,(R u25 Z1352 25),(R u104 Z2065 104)⟩,⟨⟨Z190,(R (R u60 Z3074 60) u64 64),Z190,Z190⟩,⟨Z921,Z3697,Z921,Z921⟩,Z1508,(R u60 (R u44 Z2242 44) 60)⟩,⟨⟨Z300,Z3258,Z300,Z300⟩,⟨Z1045,Z3854,Z1045,Z1045⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2414⟩,⟨⟨(R Z482 u9 9),Z3420,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1189,Z1879,(R u60 Z2636 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2834,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z718 u80 80) u94 94),Z3603,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1392,(R u41 Z2086 41)⟩,⟨⟨(R u65 Z225 65),(R (R Z3156 u109 109) u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z943,Z3753,Z943,Z943⟩,Z1553,Z2332⟩,⟨⟨Z320,(R Z3311 u124 124),Z320,Z320⟩,⟨Z1083,Z3872,Z1083,Z1083⟩,Z1728,(R u104 Z2463 104)⟩,⟨⟨Z529,Z3449,Z529,Z529⟩,Z1234,Z1933,(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u60 Z2957 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z747 u16 16),Z3633,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1425,(R u105 Z2150 105)⟩,⟨⟨Z258,(R Z3182 u64 64),Z258,Z258⟩,⟨Z979,Z3774,Z979,Z979⟩,Z1573,Z2366⟩,⟨⟨Z345,Z3331,Z345,Z345⟩,⟨(R Z1117 u24 24),Z3897,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z1762 u97 97),(R u49 Z2526 49)⟩,⟨⟨Z567,Z3495,Z567,Z567⟩,Z1252,(R Z1975 u118 118),Z2737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2792,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z641 u9 9),Z3530,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u89 Z1316 89),(R u104 Z2011 104)⟩,⟨⟨Z176,Z3044,Z176,Z176⟩,⟨Z894,Z3670,Z894,Z894⟩,(R u25 Z1466 25),(R u105 Z2212 105)⟩,⟨⟨Z286,(R Z3234 u64 64),Z286,Z286⟩,⟨Z1021,Z3828,Z1021,Z1021⟩,Z1599,Z2391⟩,⟨⟨(R u104 Z398 104),Z3380,(R u104 Z398 104),(R u104 Z398 104)⟩,(R Z1169 u24 24),Z1822,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z690,Z3564,Z690,Z690⟩,(R u25 Z1356 25),(R u104 Z2070 104)⟩,⟨⟨(R u1 Z195 1),Z3109,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z925,Z3704,Z925,Z925⟩,Z1512,(R u41 Z2281 41)⟩,⟨⟨Z305,Z3262,Z305,Z305⟩,⟨Z1056,Z3858,Z1056,Z1056⟩,Z1650,Z2418⟩,⟨⟨Z498,Z3428,Z498,Z498⟩,Z1195,(R Z1894 u33 33),Z2640⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2841,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z723 u80 80) u94 94),Z3610,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u60 Z1401 60),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u65 Z233 65),Z3164,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z954,Z3758,Z954,Z954⟩,Z1558,Z2339⟩,⟨⟨Z330,(R Z3316 u124 124),Z330,Z330⟩,⟨(R Z1094 u81 81),Z3876,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1734 u33 33),(R (R Z2484 u80 80) u108 108)⟩,⟨⟨(R Z538 u9 9),Z3455,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1238,Z1944,(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z147,Z2965,Z147,Z147⟩,⟨Z761,Z3641,Z761,Z761⟩,Z1432,(R Z2169 u108 108)⟩,⟨⟨Z262,(R (R Z3206 u94 94) u118 118),Z262,Z262⟩,⟨(R Z988 u81 81),Z3783,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1579,Z2370⟩,⟨⟨Z352,Z3337,Z352,Z352⟩,⟨Z1122,Z3903,Z1122,Z1122⟩,Z1771,(R u49 Z2530 49)⟩,⟨⟨Z593,Z3501,Z593,Z593⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1990,Z2744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2796,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z647,Z3536,Z647,Z647⟩,(R u89 Z1323 89),(R u104 Z2057 104)⟩,⟨⟨Z181,(R u60 (R u44 Z3055 44) 60),Z181,Z181⟩,⟨Z898,Z3675,Z898,Z898⟩,(R u89 Z1486 89),(R u60 (R u44 Z2231 44) 60)⟩,⟨⟨Z290,Z3239,Z290,Z290⟩,⟨Z1036,Z3832,Z1036,Z1036⟩,Z1605,Z2398⟩,⟨⟨Z471,Z3393,Z471,Z471⟩,(R Z1173 u24 24),(R u104 Z1845 104),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z694 u16 16),Z3575,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u89 Z1370 89),(R u104 Z2075 104)⟩,⟨⟨(R u1 Z205 1),(R Z3127 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z930 u81 81),Z3729,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1516,(R u41 Z2288 41)⟩,⟨⟨Z309,Z3294,Z309,Z309⟩,⟨(R Z1067 u17 17),Z3862,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R Z1656 u80 80) u94 94),Z2428⟩,⟨⟨Z503,Z3434,Z503,Z503⟩,Z1199,Z1907,Z2644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z738,Z3614,Z738,Z738⟩,Z1406,(R u44 (R u41 Z2120 41) 44)⟩,⟨⟨Z244,Z3168,Z244,Z244⟩,⟨(R Z960 u17 17),Z3762,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1562,Z2343⟩,⟨⟨Z334,Z3320,Z334,Z334⟩,⟨Z1102,Z3880,Z1102,Z1102⟩,Z1750,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z547,Z3462,Z547,Z547⟩,Z1242,(R Z1948 u40 40),Z2705⟩⟩,⟨⟨⟨Z152,Z2991,Z152,Z152⟩,⟨Z765,Z3649,Z765,Z765⟩,(R Z1443 u124 124),(R u44 (R u41 Z2173 41) 44)⟩,⟨⟨Z266,(R (R Z3210 u94 94) u118 118),Z266,Z266⟩,⟨Z999,Z3791,Z999,Z999⟩,Z1584,Z2374⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3341,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3909,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1782,(R u113 Z2556 113)⟩,⟨⟨(R Z612 u80 80),Z3508,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1994,Z2748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3542,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1342 25),(R u104 Z2061 104)⟩,⟨⟨Z185,(R u60 (R u44 Z3062 44) 60),Z185,Z185⟩,⟨(R Z906 u17 17),Z3682,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1497 u94 94),(R u60 (R u44 Z2237 44) 60)⟩,⟨⟨Z295,Z3248,Z295,Z295⟩,⟨(R Z1040 u116 116),Z3848,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R Z1628 u24 24) u64 64),Z2402⟩,⟨⟨Z477,Z3399,Z477,Z477⟩,Z1184,Z1871,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z88,Z2829,Z88,Z88⟩,⟨Z702,Z3595,Z702,Z702⟩,(R u89 Z1380 89),(R u104 Z2079 104)⟩,⟨⟨(R u1 Z212 1),Z3135,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z934 u81 81),Z3738,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1520,(R u41 Z2295 41)⟩,⟨⟨Z316,Z3304,Z316,Z316⟩,⟨Z1072,Z3868,Z1072,Z1072⟩,Z1723,(R Z2434 u109 109)⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,Z1230,Z1924,(R u60 Z2648 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u104 Z2876 104),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z743,Z3618,Z743,Z743⟩,Z1411,(R u41 Z2126 41)⟩,⟨⟨Z251,Z3178,Z251,Z251⟩,⟨Z969,Z3767,Z969,Z969⟩,Z1569,Z2347⟩,⟨⟨Z341,Z3325,Z341,Z341⟩,⟨Z1113,Z3885,Z1113,Z1113⟩,Z1756,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z560 u73 73),Z3467,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1246,(R u104 Z1961 104),(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z158,Z2999,Z158,Z158⟩,⟨Z770,Z3654,Z770,Z770⟩,(R u25 Z1452 25),(R u41 Z2183 41)⟩,⟨⟨Z275,Z3225,Z275,Z275⟩,⟨(R Z1011 u24 24),Z3806,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1588,(R Z2380 u109 109)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3355,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3916,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1796,Z2575⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3514,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u25 Z1291 25),(R Z1998 u40 40),Z2752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2789,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z628,Z3525,Z628,Z628⟩,(R u25 Z1297 25),(R u104 Z2004 104)⟩,⟨⟨Z172,(R Z3025 u57 57),Z172,Z172⟩,⟨(R Z775 u80 80),Z3665,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u25 Z1460 25),(R u105 Z2209 105)⟩,⟨⟨Z283,Z3231,Z283,Z283⟩,⟨Z1017,Z3823,Z1017,Z1017⟩,Z1596,Z2387⟩,⟨⟨(R u104 Z389 104),Z3370,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1163,Z1818,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z680,Z3559,Z680,Z680⟩,(R u25 Z1353 25),(R u104 Z2067 104)⟩,⟨⟨Z192,Z3105,Z192,Z192⟩,⟨Z922,Z3699,Z922,Z922⟩,Z1509,(R u60 (R u44 Z2243 44) 60)⟩,⟨⟨Z302,Z3259,Z302,Z302⟩,⟨Z1046,Z3855,Z1046,Z1046⟩,Z1637,Z2415⟩,⟨⟨(R Z483 u9 9),Z3424,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1190,Z1881,(R u60 Z2637 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2836,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z719 u80 80),Z3604,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1394,(R u41 Z2090 41)⟩,⟨⟨(R u65 Z226 65),(R (R Z3157 u109 109) u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z944,Z3755,Z944,Z944⟩,Z1555,Z2333⟩,⟨⟨Z326,(R Z3312 u124 124),Z326,Z326⟩,⟨Z1084,Z3873,Z1084,Z1084⟩,Z1729,Z2464⟩,⟨⟨Z530,Z3451,Z530,Z530⟩,Z1235,Z1934,(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z139,(R u60 Z2958 60),Z139,Z139⟩,⟨(R Z748 u16 16),Z3635,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1426,(R u105 Z2151 105)⟩,⟨⟨Z259,(R Z3184 u64 64),Z259,Z259⟩,⟨Z980,Z3776,Z980,Z980⟩,Z1574,Z2367⟩,⟨⟨Z346,Z3332,Z346,Z346⟩,⟨(R Z1118 u24 24),Z3898,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1763 u97 97),(R u49 Z2527 49)⟩,⟨⟨(R u44 Z575 44),Z3496,(R u44 Z575 44),(R u44 Z575 44)⟩,(R u25 Z1256 25),Z1977,Z2738⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2793,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z643 u9 9),Z3531,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1317 89),(R u104 Z2012 104)⟩,⟨⟨Z177,(R (R Z3046 u121 121) u124 124),Z177,Z177⟩,⟨Z895,Z3671,Z895,Z895⟩,Z1471,(R Z2221 u108 108)⟩,⟨⟨Z287,(R Z3235 u64 64),Z287,Z287⟩,⟨Z1026,Z3829,Z1026,Z1026⟩,Z1601,Z2392⟩,⟨⟨(R Z400 u80 80),Z3384,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1170 u24 24),(R u44 Z1827 44),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z691,Z3569,Z691,Z691⟩,Z1366,(R u104 Z2071 104)⟩,⟨⟨(R u1 Z199 1),Z3113,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z926,Z3706,Z926,Z926⟩,Z1513,(R u41 Z2282 41)⟩,⟨⟨Z306,Z3263,Z306,Z306⟩,⟨(R Z1063 u17 17),Z3859,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R (R Z1653 u80 80) u94 94),Z2425⟩,⟨⟨Z499,Z3430,Z499,Z499⟩,Z1196,(R Z1896 u33 33),Z2641⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2861 u40 40) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z724,Z3611,Z724,Z724⟩,(R u60 Z1403 60),Z2117⟩,⟨⟨(R u65 Z237 65),Z3165,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z955,Z3759,Z955,Z955⟩,Z1559,Z2340⟩,⟨⟨Z331,Z3317,Z331,Z331⟩,⟨Z1095,Z3877,Z1095,Z1095⟩,(R Z1736 u33 33),(R u49 Z2490 49)⟩,⟨⟨Z543,Z3456,Z543,Z543⟩,Z1239,(R Z1945 u40 40),(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z148,(R Z2971 u57 57),Z148,Z148⟩,⟨Z762,Z3644,Z762,Z762⟩,Z1434,Z2170⟩,⟨⟨Z263,(R Z3207 u94 94),Z263,Z263⟩,⟨Z989,Z3784,Z989,Z989⟩,Z1581,Z2371⟩,⟨⟨Z353,Z3338,Z353,Z353⟩,⟨Z1124,Z3904,Z1124,Z1124⟩,Z1772,(R u49 Z2531 49)⟩,⟨⟨Z594,Z3503,Z594,Z594⟩,(R u89 Z1272 89),Z1991,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z652,Z3538,Z652,Z652⟩,(R u89 Z1324 89),(R u104 Z2058 104)⟩,⟨⟨Z182,(R u60 Z3056 60),Z182,Z182⟩,⟨Z899,Z3677,Z899,Z899⟩,(R u89 Z1490 89),(R u60 (R u44 Z2233 44) 60)⟩,⟨⟨Z291,Z3240,Z291,Z291⟩,⟨(R Z1037 u116 116),Z3842,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1606,Z2399⟩,⟨⟨Z472,Z3394,Z472,Z472⟩,Z1174,(R u104 Z1851 104),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2822,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z695 u16 16),Z3577,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u89 Z1371 89),(R u104 Z2076 104)⟩,⟨⟨(R u1 Z206 1),(R Z3130 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z931 u81 81),Z3732,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1517,(R u41 Z2289 41)⟩,⟨⟨Z310,Z3298,Z310,Z310⟩,⟨(R Z1068 u17 17),Z3864,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1657 u80 80),(R Z2429 u109 109)⟩,⟨⟨Z505,Z3436,Z505,Z505⟩,Z1200,(R (R Z1918 u97 97) u109 109),(R u60 Z2645 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z739,Z3615,Z739,Z739⟩,(R u60 Z1407 60),(R u44 (R u41 Z2121 41) 44)⟩,⟨⟨Z247,Z3175,Z247,Z247⟩,⟨(R Z962 u17 17),Z3763,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1563,Z2344⟩,⟨⟨Z335,Z3321,Z335,Z335⟩,⟨Z1103,Z3881,Z1103,Z1103⟩,Z1751,(R u113 Z2506 113)⟩,⟨⟨Z548,Z3463,Z548,Z548⟩,Z1243,(R Z1950 u40 40),(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z153,(R (R Z2994 u121 121) u124 124),Z153,Z153⟩,⟨Z766,Z3651,Z766,Z766⟩,(R Z1444 u124 124),(R u44 (R u41 Z2174 41) 44)⟩,⟨⟨Z267,Z3211,Z267,Z267⟩,⟨Z1004,Z3792,Z1004,Z1004⟩,Z1585,Z2375⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3343,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1144 u118 118),Z3910,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1784,(R u113 Z2557 113)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3509,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1288,Z1995,Z2749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2804,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3543,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1343 25),(R u104 Z2062 104)⟩,⟨⟨Z186,(R u60 (R u44 Z3066 44) 60),Z186,Z186⟩,⟨(R Z907 u17 17),Z3684,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1502,(R u60 (R u44 Z2239 44) 60)⟩,⟨⟨Z296,Z3250,Z296,Z296⟩,⟨(R Z1041 u116 116),Z3849,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (R Z1629 u16 16) u64 64),Z2404⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,Z1185,Z1873,(R u60 Z2633 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z704,Z3598,Z704,Z704⟩,(R u89 Z1381 89),(R u104 Z2080 104)⟩,⟨⟨(R u1 Z213 1),Z3140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z936,Z3739,Z936,Z936⟩,Z1521,Z2300⟩,⟨⟨Z317,Z3305,Z317,Z317⟩,⟨Z1076,Z3869,Z1076,Z1076⟩,Z1724,Z2435⟩,⟨⟨Z517,Z3445,Z517,Z517⟩,Z1231,Z1929,Z2681⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u104 Z2886 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z744,Z3619,Z744,Z744⟩,(R u60 Z1412 60),(R u41 Z2127 41)⟩,⟨⟨Z255,(R Z3179 u64 64),Z255,Z255⟩,⟨Z970,Z3769,Z970,Z970⟩,Z1570,Z2348⟩,⟨⟨Z342,Z3326,Z342,Z342⟩,⟨Z1114,Z3886,Z1114,Z1114⟩,Z1758,Z2522⟩,⟨⟨(R Z562 u73 73),Z3488,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1247,(R u104 Z1963 104),(R u113 Z2726 113)⟩⟩,⟨⟨⟨Z159,(R u60 Z3004 60),Z159,Z159⟩,⟨(R Z771 u80 80),Z3656,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u25 Z1453 25),(R u41 Z2184 41)⟩,⟨⟨Z276,Z3226,Z276,Z276⟩,⟨(R Z1012 u24 24),Z3810,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1589,Z2382⟩,⟨⟨Z380,Z3357,Z380,Z380⟩,Z1148,Z1799,(R u49 Z2576 49)⟩,⟨⟨Z618,Z3515,Z618,Z618⟩,(R u25 Z1293 25),(R Z1999 u40 40),Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p699265 ok699265)
