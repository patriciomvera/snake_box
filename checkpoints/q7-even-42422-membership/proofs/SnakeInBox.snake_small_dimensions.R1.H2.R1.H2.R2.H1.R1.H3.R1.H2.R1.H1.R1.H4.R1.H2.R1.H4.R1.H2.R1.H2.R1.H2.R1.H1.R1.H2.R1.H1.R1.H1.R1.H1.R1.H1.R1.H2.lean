import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7047258149) (lf 57349) (lf 57349)) (node (lf 118209782210711) (lf 17249050849) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651726) (lf 3162491) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1679437)) (node (node (lf 40134925950981) (lf 15772246187) (lf 40134925950981) (lf 40134925950981)) (node (lf 10537361557) (lf 3375389) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 6241820693)) (node (node (lf 42334217707533) (lf 139104933028053) (lf 42334217707533) (lf 42334217707533)) (node (lf 29139809902597) (lf 3473723) (lf 29139809902597) (lf 29139809902597)) (lf 69823216672799) (lf 136904298930389)) (node (node (lf 7600770206283894702214) (lf 68727731871803) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 792726454291169416) (lf 3244381) (lf 792726454291169416) (lf 792726454291169416)) (lf 43435608825863) (lf 53332690001999))) (node (node (node (lf 2483200005) (lf 7047274535) (lf 2483200005) (lf 2483200005)) (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 168229171806260) (lf 3383707) (lf 168229171806260) (lf 168229171806260)) (lf 120960038027460)) (node (node (lf 92919001325701) (lf 110016824868412175078228012) (lf 92919001325701) (lf 92919001325701)) (node (lf 52231030431767) (lf 3326245) (lf 52231030431767) (lf 52231030431767)) (lf 101716973658265) (lf 1761367)) (node (node (lf 95118293082253) (lf 69826975031351) (lf 95118293082253) (lf 95118293082253)) (node (lf 810742502202318980) (lf 3260743) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551833775) (lf 6241869899)) (node (node (lf 97316510998665) (lf 68727732019293) (lf 97316510998665) (lf 97316510998665)) (node (lf 10994736881380318601226) (lf 3228003) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 118210990497927) (lf 105785658223678075989245982))) (node (node (node (lf 1006706695) (lf 7047274569) (lf 1006706695) (lf 1006706695)) (node (lf 1269787) (lf 3457291) (lf 1269787) (lf 1269787)) (node (lf 1482917) (lf 1835104) (lf 1482917) (lf 1482917)) (lf 12322920488879339945998)) (node (node (lf 2885787659) (lf 110621361574202983892762670) (lf 2885787659) (lf 2885787659)) (node (lf 122608365592727) (lf 3375405) (lf 122608365592727) (lf 122608365592727)) (lf 1532075) (lf 16577716439)) (node (node (lf 25839664226311) (lf 1144050110474928310) (lf 25839664226311) (lf 25839664226311)) (node (lf 100617059377319) (lf 3457357) (lf 100617059377319) (lf 100617059377319)) (lf 2105505) (lf 68725718605853)) (node (node (lf 46731190509573) (lf 69827243728991) (lf 46731190509573) (lf 46731190509573)) (node (lf 11068532857727317475340) (lf 3244399) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12101532535098123517960) (lf 53332690051161))) (node (node (node (lf 13355835527) (lf 7449976939) (lf 13355835527) (lf 13355835527)) (node (lf 86871888846986) (lf 3326229) (lf 86871888846986) (lf 86871888846986)) (lf 7986405399) (lf 1071978770998050958)) (node (node (lf 11476885643) (lf 202317522370664) (lf 11476885643) (lf 11476885643)) (node (lf 15100813471) (lf 3309875) (lf 15100813471) (lf 15100813471)) (lf 1482909) (lf 66526426865737)) (node (node (lf 96216999387275) (lf 13872496542763149099064) (lf 96216999387275) (lf 96216999387275)) (node (lf 31338833174537) (lf 3391829) (lf 31338833174537) (lf 31338833174537)) (lf 11953940561512800755716) (lf 123709890928797)) (node (node (lf 17044108140551) (lf 140204310388959) (lf 17044108140551) (lf 17044108140551)) (node (lf 11142112669538808283150) (lf 3309941) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 58829040082955) (lf 9445746397716005191840)))) (node (node (node (node (lf 1106053) (lf 7852564549) (lf 1106053) (lf 1106053)) (node (lf 963870386419859607) (lf 3187075) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11879702701) (lf 3244411) (lf 11879702701) (lf 11879702701)) (lf 59929625468997)) (node (node (lf 40134926082057) (lf 7315742765) (lf 40134926082057) (lf 40134926082057)) (node (lf 10537312397) (lf 3490077) (lf 10537312397) (lf 10537312397)) (lf 66524279021593) (lf 102762974726248130400518164)) (node (node (lf 42334217805837) (lf 136905641074869) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 3326271) (lf 55528894341157) (lf 55528894341157)) (lf 12819325087) (lf 136903762026649)) (node (node (lf 9346855575561) (lf 13946306041455445885018) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400875) (lf 3293535) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 53332689936415))) (node (node (node (lf 9463472261) (lf 7986798663) (lf 9463472261) (lf 9463472261)) (node (lf 10330573028832560988168) (lf 3514795) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12483739828) (lf 3506559) (lf 12483739828) (lf 12483739828)) (lf 120960037978252)) (node (node (lf 110511187435657) (lf 7449960495) (lf 110511187435657) (lf 110511187435657)) (node (lf 10551960982613777399822) (lf 3260711) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16711622809) (lf 5973401623)) (node (node (lf 112711552835717) (lf 140204444672231) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239724216359) (lf 3408201) (lf 30239724216359) (lf 30239724216359)) (lf 1564849) (lf 8255168603)) (node (node (lf 720655664502898824) (lf 1711436586065756252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102815948431499) (lf 3391845) (lf 102815948431499) (lf 102815948431499)) (lf 127007486173319) (lf 140202833862863))) (node (node (node (lf 1543626759) (lf 8121032805) (lf 1543626759) (lf 1543626759)) (node (lf 32437539397643) (lf 3211535) (lf 32437539397643) (lf 32437539397643)) (lf 16443154597) (lf 131405532717255)) (node (node (lf 5033287691) (lf 140203773452495) (lf 5033287691) (lf 5033287691)) (node (lf 8191210140627843104910) (lf 3506477) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12819325083) (lf 16577650839)) (node (node (lf 43433863553039) (lf 66528440393785) (lf 43433863553039) (lf 43433863553039)) (node (lf 127005875314855) (lf 3408207) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 68725987057741)) (node (node (lf 10182981046451145187332) (lf 69827243532351) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11611234469) (lf 3342703) (lf 11611234469) (lf 11611234469)) (lf 118760746303684) (lf 193520556818524))) (node (node (node (lf 1122313) (lf 8255299691) (lf 1122313) (lf 1122313)) (node (lf 1286173) (lf 3326231) (lf 1286173) (lf 1286173)) (lf 12416639127) (lf 745557)) (node (node (lf 1155085) (lf 2007157) (lf 1155085) (lf 1155085)) (node (lf 10805813393) (lf 3473717) (lf 10805813393) (lf 10805813393)) (lf 2072733) (lf 53332287234073)) (node (node (lf 113809185431687) (lf 141303956283577) (lf 113809185431687) (lf 113809185431687)) (node (lf 57728185999397) (lf 3359063) (lf 57728185999397) (lf 57728185999397)) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 47830836371463) (lf 9445881521099733975230) (lf 47830836371463) (lf 47830836371463)) (node (lf 11142328850567594819598) (lf 3228023) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 58829979607051) (lf 843877)))) (node (node (node (node (lf 1089541) (lf 16443547845) (lf 1089541) (lf 1089541)) (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702673) (lf 3375485) (lf 11879702673) (lf 11879702673)) (lf 12249124496039062568972)) (node (node (lf 92918464454791) (lf 7315693645) (lf 92918464454791) (lf 92918464454791)) (node (lf 17044242358287) (lf 3440927) (lf 17044242358287) (lf 17044242358287)) (lf 12416639145) (lf 14564368533)) (node (node (lf 86321394720907) (lf 2023543) (lf 86321394720907) (lf 86321394720907)) (node (lf 10773348927599102173188) (lf 3195205) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 17114325175) (lf 136903761928345)) (node (node (lf 149534722342924) (lf 140204713140459) (lf 149534722342924) (lf 149534722342924)) (node (lf 32438613270539) (lf 3408225) (lf 32438613270539) (lf 32438613270539)) (lf 12027664488512367419398) (lf 69825364451359))) (node (node (node (lf 10000375941) (lf 16577847527) (lf 10000375941) (lf 10000375941)) (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (node (lf 7852204085) (lf 1277980) (lf 7852204085) (lf 7852204085)) (lf 61029271330891)) (node (node (lf 7379382255801213173892) (lf 8523735119) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122606352326799) (lf 3424553) (lf 122606352326799) (lf 122606352326799)) (lf 4228341803) (lf 5839052823)) (node (node (lf 7527046286980976582794) (lf 136905775440055) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 56628540153895) (lf 3162443) (lf 56628540153895) (lf 56628540153895)) (lf 12819243169) (lf 8255135771)) (node (node (lf 792721505079361672) (lf 141304224768221) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1053944579064422538) (lf 3424615) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 48933166964805) (lf 122609976598687))) (node (node (node (lf 4765048839) (lf 66527500738601) (lf 4765048839) (lf 4765048839)) (node (lf 50031738707979) (lf 3440913) (lf 50031738707979) (lf 50031738707979)) (lf 3825655847) (lf 131405532717199)) (node (node (lf 80396297311661228071944203) (lf 1144045712696983758) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 88521357631633) (lf 3440943) (lf 88521357631633) (lf 88521357631633)) (lf 16845856923) (lf 66526963769431)) (node (node (lf 25840603750407) (lf 66528306077753) (lf 25840603750407) (lf 25840603750407)) (node (lf 127005338427527) (lf 3539279) (lf 127005338427527) (lf 127005338427527)) (lf 55531042054213) (lf 51132995575837)) (node (node (lf 99516339658901) (lf 14093884496544902529118) (lf 99516339658901) (lf 99516339658901)) (node (lf 792728653582860428) (lf 3457393) (lf 792728653582860428) (lf 792728653582860428)) (lf 118760746303624) (lf 123710025212065))) (node (node (node (lf 22541666164743) (lf 8255266859) (lf 22541666164743) (lf 22541666164743)) (node (lf 51129237020685) (lf 3473689) (lf 51129237020685) (lf 51129237020685)) (lf 16577454263) (lf 1753300)) (node (node (lf 24740957888523) (lf 66528306045013) (lf 24740957888523) (lf 24740957888523)) (node (lf 123705863905425) (lf 3473719) (lf 123705863905425) (lf 123705863905425)) (lf 16979959965) (lf 103971162662587912732344344)) (node (node (lf 96217938911371) (lf 1121531563521802424) (lf 96217938911371) (lf 96217938911371)) (node (lf 10920940896786378440740) (lf 3539287) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 125908377247941) (lf 1008927826794610844)) (node (node (lf 87421443301511) (lf 141304359002361) (lf 87421443301511) (lf 87421443301511)) (node (lf 96218744414351) (lf 3342711) (lf 96218744414351) (lf 96218744414351)) (lf 12175328519691929477130) (lf 1892581)))) (node (node (node (node (lf 4630585349) (lf 1892455) (lf 4630585349) (lf 4630585349)) (node (lf 48929945346057) (lf 3318163) (lf 48929945346057) (lf 48929945346057)) (node (lf 11879653521) (lf 3473789) (lf 11879653521) (lf 11879653521)) (lf 121509793849541)) (node (node (lf 110512261111943) (lf 7315497005) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882915343) (lf 3178789) (lf 52228882915343) (lf 52228882915343)) (lf 136901614297257) (lf 16443416773)) (node (node (lf 112711552835723) (lf 66528440279095) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905692598437) (lf 3342661) (lf 125905692598437) (lf 125905692598437)) (lf 105015911243935) (lf 9150562459341049888920)) (node (node (lf 88520417992841) (lf 139654822969530) (lf 88520417992841) (lf 88520417992841)) (node (lf 58827831894059) (lf 3514795) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 69825364353055))) (node (node (node (lf 13221666949) (lf 16577781927) (lf 13221666949) (lf 13221666949)) (node (lf 7969822190145161576596) (lf 3178761) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363716797751741415444) (lf 1425454) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 52232104501263)) (node (node (lf 7379454317793767399556) (lf 61030076637231) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 122606218076303) (lf 3244331) (lf 122606218076303) (lf 122606218076303)) (lf 8254873643) (lf 14564384967)) (node (node (lf 17043571204107) (lf 140204310192311) (lf 17043571204107) (lf 17043571204107)) (node (lf 56628003266567) (lf 3293515) (lf 56628003266567) (lf 56628003266567)) (lf 1515681) (lf 68725987057755)) (node (node (lf 46731190542357) (lf 16980549853) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403964941) (lf 3441003) (lf 59926403964941) (lf 59926403964941)) (lf 12101532535098123534404) (lf 1008928926440472734))) (node (node (node (lf 11208302727) (lf 7047028777) (lf 11208302727) (lf 11208302727)) (node (lf 10404369013426501148682) (lf 3178773) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4228309015) (lf 131406606491791)) (node (node (lf 13624254603) (lf 1144045712428351662) (lf 13624254603) (lf 13624254603)) (node (lf 10805829785) (lf 3162419) (lf 10805829785) (lf 10805829785)) (lf 12550774941) (lf 66526426882073)) (node (node (lf 81605370651179753903570950) (lf 13872496543863466164280) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1035927981531652230) (lf 3277139) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55530505150469) (lf 105181121531399715726983196)) (node (node (lf 117110136316053) (lf 14093884494345342271550) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026049810447) (lf 3178869) (lf 61026049810447) (lf 61026049810447)) (lf 58829174317131) (lf 123709890961569))) (node (node (node (lf 22541129293829) (lf 16040943819) (lf 22541129293829) (lf 22541129293829)) (node (lf 1279072873654468620) (lf 3244315) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 9076653869361651826838) (lf 7852466261)) (node (node (lf 24740152582149) (lf 68727329169461) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351717) (lf 3211577) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 136903762043081)) (node (node (lf 113810124955783) (lf 69827377979499) (lf 113810124955783) (lf 113810124955783)) (node (lf 92919941079177) (lf 3359067) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276964839556) (lf 1826911)) (node (node (lf 118207768879239) (lf 17249067257) (lf 118207768879239) (lf 118207768879239)) (node (lf 131403384938639) (lf 3449251) (lf 131403384938639) (lf 131403384938639)) (lf 129206375243915) (lf 1876069))))) (node (node (node (node (node (lf 90117) (lf 7852630117) (lf 90117) (lf 90117)) (node (lf 118209782145159) (lf 17249018081) (lf 118209782145159) (lf 118209782145159)) (node (lf 8781505959783715618958) (lf 3187075) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 51132458688581)) (node (node (lf 22541666230281) (lf 1126030764498567338) (lf 22541666230281) (lf 22541666230281)) (node (lf 10537361549) (lf 3391773) (lf 10537361549) (lf 10537361549)) (lf 31339638497305) (lf 7852433477)) (node (node (lf 24740957888517) (lf 139104933028021) (lf 24740957888517) (lf 24740957888517)) (node (lf 55528894308389) (lf 3506491) (lf 55528894308389) (lf 55528894308389)) (lf 69823216607263) (lf 123709622493337)) (node (node (lf 7600842263877932630150) (lf 69827243630683) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 828755251310133384) (lf 3277149) (lf 828755251310133384) (lf 828755251310133384)) (lf 56630687899719) (lf 69825498701911))) (node (node (node (lf 4630683653) (lf 7986864231) (lf 4630683653) (lf 4630683653)) (node (lf 10330573011789929414664) (lf 3424517) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499317) (lf 3408255) (lf 1499317) (lf 1499317)) (lf 990904631520952460)) (node (node (lf 110511187370117) (lf 1957999) (lf 110511187370117) (lf 110511187370117)) (node (lf 10551816850382935736334) (lf 3162407) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136901614280873) (lf 6376071255)) (node (node (lf 112710479126669) (lf 13798732086666477748310) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682362613892) (lf 3293511) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 140200551833759) (lf 8255152219)) (node (node (lf 97317584773261) (lf 68727329366109) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816082665643) (lf 3260771) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520135) (lf 123710025162959))) (node (node (node (lf 1543577607) (lf 7047274537) (lf 1543577607) (lf 1543577607)) (node (lf 17044376608779) (lf 3178765) (lf 17044376608779) (lf 17044376608779)) (node (lf 1482901) (lf 2031736) (lf 1482901) (lf 1482901)) (lf 12322920488879339913230)) (node (node (lf 5033271307) (lf 140203773485263) (lf 5033271307) (lf 5033271307)) (node (lf 7010483411371519295630) (lf 3391789) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1532059) (lf 14967038103)) (node (node (lf 43431850270727) (lf 2039929) (lf 43431850270727) (lf 43431850270727)) (node (lf 96218610196615) (lf 3490125) (lf 96218610196615) (lf 96218610196615)) (lf 17248493745) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 69827243728959) (lf 46732801187861) (lf 46732801187861)) (node (lf 1351139264859291660) (lf 3260783) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 119310502125765) (lf 1585320401457348696))) (node (node (node (lf 13355901063) (lf 8255283307) (lf 13355901063) (lf 13355901063)) (node (lf 102265185861787) (lf 3211543) (lf 102265185861787) (lf 102265185861787)) (lf 93696104730989123407757334) (lf 1071978770998018190)) (node (node (lf 13624369291) (lf 24696963180) (lf 13624369291) (lf 13624369291)) (node (lf 88521223381137) (lf 3326259) (lf 88521223381137) (lf 88521223381137)) (lf 2072757) (lf 48933972287513)) (node (node (lf 113809185431691) (lf 136905775554777) (lf 113809185431691) (lf 113809185431691)) (node (lf 57728185999399) (lf 3424597) (lf 57728185999399) (lf 57728185999399)) (lf 11953940565910847266820) (lf 139103322218701)) (node (node (lf 30238650343447) (lf 140204310257855) (lf 30238650343447) (lf 30238650343447)) (node (lf 11142328850567594852390) (lf 3342709) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 58829979639883) (lf 1153045214564941984)))) (node (node (node (node (lf 1138821) (lf 7852564517) (lf 1138821) (lf 1138821)) (node (lf 963870386017198214) (lf 3195139) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 97318524526737) (lf 3277179) (lf 97318524526737) (lf 97318524526737)) (lf 51132458639373)) (node (node (lf 79791760533807327459983364) (lf 68726792478765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 14832345237) (lf 3522845) (lf 14832345237) (lf 14832345237)) (lf 11511025036863824265240) (lf 14832836821)) (node (node (lf 81000833945388945089052676) (lf 139104664461525) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528357404677) (lf 3350935) (lf 55528357404677) (lf 55528357404677)) (lf 17114325179) (lf 136904298930377)) (node (node (lf 1224988445433233416) (lf 13946306041455445753914) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32438747504683) (lf 3318163) (lf 32438747504683) (lf 32438747504683)) (lf 47834057990151) (lf 69825498701855))) (node (node (node (lf 10000343173) (lf 7986798631) (lf 10000343173) (lf 10000343173)) (node (lf 10330573028832560971784) (lf 3522821) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1482805) (lf 3539327) (lf 1482805) (lf 1482805)) (lf 1695823)) (node (node (lf 110512261177481) (lf 8523735143) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551960982613777367054) (lf 3309863) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 136901614182553) (lf 6376054855)) (node (node (lf 112711552966797) (lf 140204444672215) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841275035655) (lf 3424585) (lf 25841275035655) (lf 25841275035655)) (lf 1564833) (lf 6376087579)) (node (node (lf 792713258540826760) (lf 1711436586065690716) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 129204227498123) (lf 3424613) (lf 129204227498123) (lf 129204227498123)) (lf 1035945575462789254) (lf 123710025097375))) (node (node (node (lf 4764852231) (lf 7047258185) (lf 4764852231) (lf 4764852231)) (node (lf 50029725442059) (lf 3244303) (lf 50029725442059) (lf 50029725442059)) (lf 16443154581) (lf 113813078204559)) (node (node (lf 2885902347) (lf 140203773452463) (lf 2885902347) (lf 2885902347)) (node (lf 8191210140627843072142) (lf 3522861) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16845889723) (lf 9076798002144061472918)) (node (node (lf 25840603750411) (lf 66528440295513) (lf 25840603750411) (lf 25840603750411)) (node (lf 127004935774343) (lf 3440975) (lf 127004935774343) (lf 127004935774343)) (lf 46734412161093) (lf 53332555702301)) (node (node (lf 10182981059645284720644) (lf 69826975227999) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 95119232770189) (lf 3375473) (lf 95119232770189) (lf 95119232770189)) (lf 972888033719779464) (lf 193520556818520))) (node (node (node (lf 13745036271623) (lf 7449960523) (lf 13745036271623) (lf 13745036271623)) (node (lf 15944730714125) (lf 3375385) (lf 15944730714125) (lf 15944730714125)) (lf 16577405111) (lf 745559)) (node (node (lf 15944059559947) (lf 68727597867109) (lf 15944059559947) (lf 15944059559947)) (node (lf 123705863938193) (lf 3506485) (lf 123705863938193) (lf 123705863938193)) (lf 12148121757) (lf 66526963769369)) (node (node (lf 96217938927759) (lf 1153058410315284696) (lf 96217938927759) (lf 96217938927759)) (node (lf 57727112224777) (lf 3424599) (lf 57727112224777) (lf 57727112224777)) (lf 112713432342661) (lf 121510330736797)) (node (node (lf 47832447049751) (lf 9445881521099197104318) (lf 47832447049751) (lf 47832447049751)) (node (lf 91277957943849737030778894) (lf 3252619) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12175328519692063703115) (lf 876645)))) (node (node (node (node (lf 872488965) (lf 16443547813) (lf 872488965) (lf 872488965)) (node (lf 31337759301653) (lf 3260675) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879686313) (lf 3391869) (lf 11879686313) (lf 11879686313)) (lf 12249124504285601153036)) (node (node (lf 110510650499207) (lf 7315693613) (lf 110510650499207) (lf 110510650499207)) (node (lf 34636696870935) (lf 3473695) (lf 34636696870935) (lf 34636696870935)) (lf 12416639129) (lf 14832804037)) (node (node (lf 95117487743115) (lf 69827109511271) (lf 95117487743115) (lf 95117487743115)) (node (lf 10773348927599370608644) (lf 3227973) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12819226783) (lf 9150593986187843240136)) (node (node (lf 149534722342920) (lf 140204713140411) (lf 149534722342920) (lf 149534722342920)) (node (lf 58827831877675) (lf 3440993) (lf 58827831877675) (lf 58827831877675)) (lf 12027736546106405347334) (lf 69825364418639))) (node (node (node (lf 11074117765) (lf 16040911047) (lf 11074117765) (lf 11074117765)) (node (lf 119307817394313) (lf 3424519) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557072917) (lf 1294366) (lf 3557072917) (lf 3557072917)) (lf 52232104534031)) (node (node (lf 7379454313395251101828) (lf 8523735087) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 122608365609119) (lf 3457321) (lf 122608365609119) (lf 122608365609119)) (lf 4228341787) (lf 7986667543)) (node (node (lf 7527046286980775231620) (lf 136905775308983) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56627600613383) (lf 3195211) (lf 56627600613383) (lf 56627600613383)) (lf 17248542897) (lf 104576584825608357357895706)) (node (node (lf 1220629) (lf 16980599029) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3211625) (lf 1417261) (lf 1417261)) (lf 48933166964745) (lf 140202699579551))) (node (node (node (lf 79187223900077411688054791) (lf 57731139051561) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10404224882845128286218) (lf 3457297) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 3825655831) (lf 131406606491847)) (node (node (lf 9597722763) (lf 1144045712696983726) (lf 9597722763) (lf 9597722763)) (node (lf 10805829789) (lf 3457327) (lf 10805829789) (lf 10805829789)) (lf 1532077) (lf 53332287348761)) (node (node (lf 43432789794823) (lf 66528305946681) (lf 43432789794823) (lf 43432789794823)) (node (lf 127005875298439) (lf 3162451) (lf 127005875298439) (lf 127005875298439)) (lf 46734143692805) (lf 68725718556701)) (node (node (lf 117108525703317) (lf 14093884496544902529086) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 3482023) (lf 1433647) (lf 1433647)) (lf 118760746287240) (lf 141302345490649))) (node (node (node (lf 40133852209159) (lf 7181262891) (lf 40133852209159) (lf 40133852209159)) (node (lf 1279038238836817932) (lf 3490073) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12282290327) (lf 1744981)) (node (node (lf 42333143932939) (lf 66528305913909) (lf 42333143932939) (lf 42333143932939)) (node (lf 15100813465) (lf 3506487) (lf 15100813465) (lf 15100813465)) (lf 1135009372759752860) (lf 123709622509769)) (node (node (lf 113810124955787) (lf 1153058410315055288) (lf 113810124955787) (lf 113810124955787)) (node (lf 10920940888539839889416) (lf 3277145) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747289221) (lf 1135030266232471708)) (node (node (lf 100615985504407) (lf 141304359002337) (lf 100615985504407) (lf 100615985504407)) (node (lf 131403384971431) (lf 3375481) (lf 131403384971431) (lf 131403384971431)) (lf 12175328519692063694858) (lf 1925349)))) (node (node (node (node (lf 1409392645) (lf 7449944167) (lf 1409392645) (lf 1409392645)) (node (lf 48932092846103) (lf 3326211) (lf 48932092846103) (lf 48932092846103)) (node (lf 797232803100295312) (lf 3506557) (lf 797232803100295312) (lf 797232803100295312)) (lf 112713566560397)) (node (node (lf 84122371432581) (lf 68726792429645) (lf 84122371432581) (lf 84122371432581)) (node (lf 52231030431771) (lf 3227941) (lf 52231030431771) (lf 52231030431771)) (lf 12416622761) (lf 14295802005)) (node (node (lf 86321394720901) (lf 66528440148023) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517145063557) (lf 3162439) (lf 99517145063557) (lf 99517145063557)) (lf 140200551866543) (lf 9150593986187843141784)) (node (node (lf 97316511015049) (lf 2072701) (lf 97316511015049) (lf 97316511015049)) (node (lf 58827026554891) (lf 3539297) (lf 58827026554891) (lf 58827026554891)) (lf 127007486189767) (lf 105785658228184424664186958))) (node (node (node (lf 13221798021) (lf 15503777959) (lf 13221798021) (lf 13221798021)) (node (lf 7969822186296669536392) (lf 3211529) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515701) (lf 1638472) (lf 1515701) (lf 1515701)) (lf 12322920488879339946054)) (node (node (lf 1138699) (lf 69826438291503) (lf 1138699) (lf 1138699)) (node (lf 122608365592731) (lf 3260715) (lf 122608365592731) (lf 122608365592731)) (lf 8254873627) (lf 16577667287)) (node (node (lf 25839664226315) (lf 135805189939383) (lf 25839664226315) (lf 25839664226315)) (node (lf 56628540137479) (lf 3342667) (lf 56628540137479) (lf 56628540137479)) (lf 2105529) (lf 53332555816989)) (node (node (lf 46730922074117) (lf 1153060609606975708) (lf 46730922074117) (lf 46730922074117)) (node (lf 59926403915789) (lf 3457387) (lf 59926403915789) (lf 59926403915789)) (lf 12101460469257547055112) (lf 1144037465621446814))) (node (node (node (lf 13355786375) (lf 66527500509225) (lf 13355786375) (lf 13355786375)) (node (lf 87421711769739) (lf 3227925) (lf 87421711769739) (lf 87421711769739)) (lf 7986470967) (lf 1071978770998051014)) (node (node (lf 10403045515) (lf 7449976937) (lf 10403045515) (lf 10403045515)) (node (lf 123705863954585) (lf 3195187) (lf 123705863954585) (lf 123705863954585)) (lf 16980074669) (lf 53332287332425)) (node (node (lf 81605370723237347941498886) (lf 13872496543863466033208) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1384489) (lf 3293523) (lf 1384489) (lf 1384489)) (lf 55531042021381) (lf 105181121517887267174711324)) (node (node (lf 954862087250813060) (lf 141304358887647) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 61027123585063) (lf 3195253) (lf 61027123585063) (lf 61027123585063)) (lf 43435877294091) (lf 141302345474209))) (node (node (node (lf 40133315338245) (lf 16040943787) (lf 40133315338245) (lf 40133315338245)) (node (lf 10478164980977407000588) (lf 3277083) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1515577) (lf 5973385237)) (node (node (lf 42332338626565) (lf 13724918087123332661300) (lf 42332338626565) (lf 42332338626565)) (node (lf 29140078370853) (lf 3309881) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 119311441666201)) (node (node (lf 113811198697607) (lf 69827377979483) (lf 113811198697607) (lf 113811198697607)) (node (lf 101716168335497) (lf 3391835) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 53332690034767)) (node (node (lf 118209782161559) (lf 17249067233) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010555477762724118670) (lf 3473785) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 129206509461643) (lf 7315726437))))) (node (node (node (node (node (lf 90119) (lf 7315693637) (lf 90119) (lf 90119)) (node (lf 819742003801809030) (lf 1157564759124410592) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8781505959233624260750) (lf 3195259) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 59928551710789)) (node (node (lf 40133852274697) (lf 8389501035) (lf 40133852274697) (lf 40133852274697)) (node (lf 14832345243) (lf 3440925) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 5704818709)) (node (node (lf 42333143932933) (lf 136905641205973) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528088969221) (lf 3522875) (lf 55528088969221) (lf 55528088969221)) (lf 11732696719070832541742) (lf 136903762026697)) (node (node (lf 7600842271574514024582) (lf 69827243499579) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828759099802173576) (lf 3211615) (lf 828759099802173576) (lf 828759099802173576)) (lf 47833655336967) (lf 53332690001951))) (node (node (node (lf 4630814725) (lf 7449927751) (lf 4630814725) (lf 4630814725)) (node (lf 10330573028832560988180) (lf 3449251) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1532085) (lf 3441023) (lf 1532085) (lf 1532085)) (lf 112713499443340)) (node (node (lf 110512261111941) (lf 8523735147) (lf 110512261111941) (lf 110512261111941)) (node (lf 10551960965571011592206) (lf 3211559) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12416524441) (lf 5973401671)) (node (node (lf 112711552868493) (lf 13798705064517816729654) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026919682631049348) (lf 3342663) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551768223) (lf 6241869851)) (node (node (lf 97317584773257) (lf 14020088513050675347548) (lf 97317584773257) (lf 97317584773257)) (node (lf 96218878664843) (lf 3309923) (lf 96218878664843) (lf 96218878664843)) (lf 127008023109831) (lf 140202833862871))) (node (node (node (lf 2617319431) (lf 66527500755017) (lf 2617319431) (lf 2617319431)) (node (lf 32437673631771) (lf 3244301) (lf 32437673631771) (lf 32437673631771)) (node (lf 2007221) (lf 2064508) (lf 2007221) (lf 2007221)) (lf 100949364644899552838074382)) (node (node (lf 1812062219) (lf 140203773485231) (lf 1812062219) (lf 1812062219)) (node (lf 8191075032088930599054) (lf 3440941) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 2056379) (lf 16577650887)) (node (node (lf 25840603766799) (lf 66528440393833) (lf 25840603766799) (lf 25840603766799)) (node (lf 127005338443943) (lf 3539277) (lf 127005338443943) (lf 127005338443943)) (lf 17248428193) (lf 68725987057749)) (node (node (lf 46732801122309) (lf 69827243663455) (lf 46732801122309) (lf 46732801122309)) (node (lf 11068532857727317475340) (lf 3285391) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 110514274869385) (lf 1585320401457348696))) (node (node (node (lf 13356032135) (lf 7315742795) (lf 13356032135) (lf 13356032135)) (node (lf 102265051635850) (lf 3277079) (lf 102265051635850) (lf 102265051635850)) (lf 12819308727) (lf 8781650092016033906830)) (node (node (lf 13624500363) (lf 24696963176) (lf 13624500363) (lf 13624500363)) (node (lf 10805813401) (lf 3391797) (lf 10805813401) (lf 10805813401)) (lf 1417373) (lf 66526426865689)) (node (node (lf 87420906365063) (lf 136905775554745) (lf 87420906365063) (lf 87420906365063)) (node (lf 57727112241161) (lf 3490133) (lf 57727112241161) (lf 57727112241161)) (lf 11953940565911115702276) (lf 123709890863261)) (node (node (lf 47830836387863) (lf 9445881521099734106334) (lf 47830836387863) (lf 47830836387863)) (node (lf 11142328842320922066958) (lf 3162487) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 50033081278475) (lf 1153045214564909216)))) (node (node (node (node (lf 1138823) (lf 6778560549) (lf 1138823) (lf 1138823)) (node (lf 963870386419851398) (lf 3219847) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11879702697) (lf 3309947) (lf 11879702697) (lf 11879702697)) (lf 12249124504285601153092)) (node (node (lf 79791760605869319544422404) (lf 59930564993069) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8117288054694580748428) (lf 3359007) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11511308765289750364200) (lf 14564368581)) (node (node (lf 81000834017446539126980612) (lf 1135043461982617780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773132750418941878276) (lf 3547567) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12819292335) (lf 123709622395033)) (node (node (lf 1224988445433233416) (lf 13946297033705294348346) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 25841543503883) (lf 3342687) (lf 25841543503883) (lf 25841543503883)) (lf 56630151012359) (lf 69825364451407))) (node (node (node (lf 11074084997) (lf 6912794663) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639461) (lf 1179664) (lf 3825639461) (lf 3825639461)) (lf 61028197556295)) (node (node (lf 110512261243017) (lf 7449927759) (lf 110512261243017) (lf 110512261243017)) (node (lf 86441664369572064459407374) (lf 3326247) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 9150418326558640242840) (lf 6376054807)) (node (node (lf 6346382602072256233604) (lf 140204444672183) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628003282983) (lf 3457353) (lf 56628003282983) (lf 56628003282983)) (lf 2105535) (lf 8255135819)) (node (node (lf 792721505079378060) (lf 14020088513050675347548) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 102816082649227) (lf 3506533) (lf 102816082649227) (lf 102816082649227)) (lf 1035945575865442438) (lf 140202833862815))) (node (node (node (lf 2617434119) (lf 7047258153) (lf 2617434119) (lf 2617434119)) (node (lf 50029859659787) (lf 3375377) (lf 50029859659787) (lf 50029859659787)) (lf 1499191) (lf 131406606491851)) (node (node (lf 5033385995) (lf 131407143362735) (lf 5033385995) (lf 5033385995)) (node (lf 8191210140077751713934) (lf 3359023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12550758555) (lf 1777753)) (node (node (lf 43432789794827) (lf 66528440295481) (lf 43432789794827) (lf 43432789794827)) (node (lf 100617059360903) (lf 3457359) (lf 100617059360903) (lf 100617059360903)) (lf 55530505183301) (lf 68725987057693)) (node (node (lf 10182981059645553156100) (lf 69826975227967) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11611234445) (lf 3408241) (lf 11611234445) (lf 11611234445)) (lf 110514207752328) (lf 193520556802136))) (node (node (node (lf 22541129293831) (lf 7449960491) (lf 22541129293831) (lf 22541129293831)) (node (lf 51129237069845) (lf 3408153) (lf 51129237069845) (lf 51129237069845)) (lf 12819292327) (lf 185823505596500)) (node (node (lf 24740152582155) (lf 68727597867093) (lf 24740152582155) (lf 24740152582155)) (node (lf 15100813469) (lf 3522869) (lf 15100813469) (lf 15100813469)) (lf 16980025517) (lf 66526426767385)) (node (node (lf 113810124972175) (lf 1153058410315284664) (lf 113810124972175) (lf 113810124972175)) (node (lf 57728185999369) (lf 3473751) (lf 57728185999369) (lf 57728185999369)) (lf 125908377215173) (lf 139103053652125)) (node (node (lf 10256777044238889312262) (lf 9445881518900173848766) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 131403519221927) (lf 3277175) (lf 131403519221927) (lf 131403519221927)) (lf 12175256455500821782538) (lf 876647)))) (node (node (node (node (lf 1409359877) (lf 15369543845) (lf 1409359877) (lf 1409359877)) (node (lf 48929945346069) (lf 3285391) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318390276241) (lf 3416479) (lf 97318390276241) (lf 97318390276241)) (lf 100344827939107644646129676)) (node (node (lf 92919001325703) (lf 8389501005) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882915351) (lf 3490079) (lf 52228882915351) (lf 52228882915351)) (lf 16711622839) (lf 16443482325)) (node (node (lf 112709673787531) (lf 69827109511255) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517413531813) (lf 3260741) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 8265118743802991411352)) (node (node (lf 149534722326536) (lf 140204578791611) (lf 149534722326536) (lf 149534722326536)) (node (lf 58826892337163) (lf 3473761) (lf 58826892337163) (lf 58826892337163)) (lf 12027736550504451858438) (lf 52232641437727))) (node (node (node (lf 13221601413) (lf 16040911015) (lf 13221601413) (lf 13221601413)) (node (lf 6789122479188201341064) (lf 3490055) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7852171301) (lf 1376296) (lf 7852171301) (lf 7852171301)) (lf 61028197556239)) (node (node (lf 7379454317793297612932) (lf 7449731119) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 87421577519247) (lf 3506473) (lf 87421577519247) (lf 87421577519247)) (lf 8254906427) (lf 103367511432038939215052822)) (node (node (lf 7527046286980976582788) (lf 140204310323415) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 30239724199943) (lf 3244363) (lf 30239724199943) (lf 30239724199943)) (lf 17248542881) (lf 1810525)) (node (node (lf 15944596496389) (lf 16980599005) (lf 15944596496389) (lf 15944596496389)) (node (lf 24741897609229) (lf 3359083) (lf 24741897609229) (lf 24741897609229)) (lf 57729259986953) (lf 140202699514015))) (node (node (node (lf 9597689991) (lf 8121032777) (lf 9597689991) (lf 9597689991)) (node (lf 10404368998033204142090) (lf 3490065) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 7986421815) (lf 122609439662223)) (node (node (lf 10403029131) (lf 1076488969238724782) (lf 10403029131) (lf 10403029131)) (node (lf 123705863954589) (lf 3506479) (lf 123705863954589) (lf 123705863954589)) (lf 1532061) (lf 66526426882121)) (node (node (lf 43433863536647) (lf 66527500640313) (lf 43433863536647) (lf 43433863536647)) (node (lf 1035923583082487942) (lf 3195219) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530236715013) (lf 68725718491165)) (node (node (lf 99516071190661) (lf 14093884496544902398014) (lf 99516071190661) (lf 99516071190661)) (node (lf 34637770743823) (lf 3506545) (lf 34637770743823) (lf 34637770743823)) (lf 1663051) (lf 123710025179297))) (node (node (node (lf 40134925950983) (lf 109412288176133265261412394) (lf 40134925950983) (lf 40134925950983)) (node (lf 10478164980977407000588) (lf 3522841) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16577388711) (lf 6241853525)) (node (node (lf 42334217674763) (lf 68727329300565) (lf 42334217674763) (lf 42334217674763)) (node (lf 15100813457) (lf 3522871) (lf 15100813457) (lf 15100813457)) (lf 1564735) (lf 136904298930391)) (node (node (lf 113811198697611) (lf 1153058410180837560) (lf 113811198697611) (lf 113811198697611)) (node (lf 10920940896786378440712) (lf 3293529) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 125907840311429) (lf 1135030266232406172)) (node (node (lf 118208171548823) (lf 17249067261) (lf 118208171548823) (lf 118208171548823)) (node (lf 131404458746027) (lf 3408249) (lf 131404458746027) (lf 131404458746027)) (lf 129206509478091) (lf 1925351)))) (node (node (node (node (lf 2483134469) (lf 7986815079) (lf 2483134469) (lf 2483134469)) (node (lf 31337759285257) (lf 3350935) (lf 31337759285257) (lf 31337759285257)) (node (lf 450613) (lf 3539325) (lf 450613) (lf 450613)) (lf 121509793849485)) (node (node (lf 92918464454789) (lf 68726792429613) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696838159) (lf 3260709) (lf 34636696838159) (lf 34636696838159)) (lf 12416622745) (lf 16443416725)) (node (node (lf 95117487743109) (lf 69826975162455) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905424130181) (lf 3211591) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866527) (lf 9150593986187708924056)) (node (node (lf 97317584773263) (lf 68727732084845) (lf 97317584773263) (lf 97317584773263)) (node (lf 10994736874783114616842) (lf 3162467) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 113812943986823) (lf 105784551419033653416149022))) (node (node (node (lf 7231862348606289805445) (lf 1108016365720617126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969822190145161576584) (lf 3358987) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622757) (lf 1671244) (lf 12416622757) (lf 12416622757)) (lf 12322848423038629232654)) (node (node (lf 1006739467) (lf 61029808201775) (lf 1006739467) (lf 1006739467)) (node (lf 105014031999119) (lf 3309867) (lf 105014031999119) (lf 105014031999119)) (lf 11585104751532957843482) (lf 14564384919)) (node (node (lf 43431850270731) (lf 1144050661371723990) (lf 43431850270731) (lf 43431850270731)) (node (lf 10847144912192706764806) (lf 3375437) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1450145) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 1351104630041640972) (lf 3244397) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12101532526851584983048) (lf 1144036915261587614))) (node (node (node (lf 10134610055) (lf 108807751456828358694338600) (lf 10134610055) (lf 10134610055)) (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (lf 3691307031) (lf 999912930287337614)) (node (node (lf 11476787339) (lf 202317522370664) (lf 11476787339) (lf 11476787339)) (node (lf 10805829777) (lf 3227955) (lf 10805829777) (lf 10805829777)) (lf 16980074653) (lf 66526963769429)) (node (node (lf 81605370723245044522893318) (lf 113643491687329514818043960) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 22542605918217) (lf 3342675) (lf 22542605918217) (lf 22542605918217)) (lf 11953940565911115726917) (lf 123709890928845)) (node (node (lf 954862087519248516) (lf 141304358887615) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 61026049777679) (lf 3228021) (lf 61026049777679) (lf 61026049777679)) (lf 58829979623499) (lf 1153045214564942040))) (node (node (node (lf 22541666164741) (lf 16846250187) (lf 22541666164741) (lf 22541666164741)) (node (lf 1279072873654419468) (lf 3293467) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 31339772715033) (lf 6241820741)) (node (node (lf 24740957921293) (lf 13724936101521842143284) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741763391493) (lf 3359035) (lf 24741763391493) (lf 24741763391493)) (lf 34638307647519) (lf 136903762043033)) (node (node (lf 113811198828687) (lf 69827377979451) (lf 113811198828687) (lf 113811198828687)) (node (lf 6789194545579406164104) (lf 3473755) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 69825498701915)) (node (node (lf 100615985488007) (lf 141304224751841) (lf 100615985488007) (lf 100615985488007)) (node (lf 8781505959783715651750) (lf 3506553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128656552321162) (lf 7852597349))))) (node (node (node (node (node (lf 141837671120900) (lf 7315693605) (lf 141837671120900) (lf 141837671120900)) (node (lf 963857191877664902) (lf 3162371) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97318524526761) (lf 3219847) (lf 97318524526761) (lf 97318524526761)) (lf 51132458688525)) (node (node (lf 40134926016521) (lf 7315742797) (lf 40134926016521) (lf 40134926016521)) (node (lf 10805813389) (lf 3473693) (lf 10805813389) (lf 10805813389)) (lf 66524279119897) (lf 7852433429)) (node (node (lf 42334217674757) (lf 136905641205941) (lf 42334217674757) (lf 42334217674757)) (node (lf 29140078338053) (lf 3211583) (lf 29140078338053) (lf 29140078338053)) (lf 12819325103) (lf 119311307448473)) (node (node (lf 1187857) (lf 67627146502203) (lf 1187857) (lf 1187857)) (node (lf 828759099802157192) (lf 3244383) (lf 828759099802157192) (lf 828759099802157192)) (lf 56629748359175) (lf 69825498701903))) (node (node (node (lf 78582687194285503361908741) (lf 7449927719) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 84628054252196339615170568) (lf 3482023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1532087) (lf 3473791) (lf 1532087) (lf 1532087)) (lf 120960038027404)) (node (node (lf 92919001391241) (lf 7449960527) (lf 92919001391241) (lf 92919001391241)) (node (lf 10551960982613777399830) (lf 3227943) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16711622825) (lf 7986683991)) (node (node (lf 112710479093893) (lf 13798732086115580952630) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 3375433) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 6376087627)) (node (node (lf 6493974569610265067656) (lf 1711436586065756268) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 129204361732267) (lf 3342691) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151111) (lf 123710025162911))) (node (node (node (lf 4764803079) (lf 66527500754985) (lf 4764803079) (lf 4764803079)) (node (lf 50029859676187) (lf 3326221) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148056213) (lf 2080894) (lf 12148056213) (lf 12148056213)) (lf 122609439695047)) (node (node (lf 2885804043) (lf 131407411798191) (lf 2885804043) (lf 2885804043)) (node (lf 8191210140627843104918) (lf 3457325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325099) (lf 14430036119)) (node (node (lf 43432789811215) (lf 66528440393817) (lf 43432789811215) (lf 43432789811215)) (node (lf 100616656707719) (lf 3359055) (lf 100616656707719) (lf 100616656707719)) (lf 1153025970560958624) (lf 53332555767837)) (node (node (lf 10182836931263069331460) (lf 69827243663423) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1351139264859242508) (lf 3309935) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 119310502109321) (lf 1585320401457348696))) (node (node (node (lf 7305658333200028598407) (lf 7315742763) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102265185853578) (lf 3293463) (lf 102265185853578) (lf 102265185853578)) (lf 12416639143) (lf 712789)) (node (node (lf 7453250302387237781643) (lf 24696946792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863938201) (lf 3424565) (lf 123705863938201) (lf 123705863938201)) (lf 2072749) (lf 66526963769417)) (node (node (lf 96216999387271) (lf 141303956299993) (lf 96216999387271) (lf 96216999387271)) (node (lf 31338833158153) (lf 3539285) (lf 31338833158153) (lf 31338833158153)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 30238247673863) (lf 9445881521099734106302) (lf 30238247673863) (lf 30238247673863)) (node (lf 11142328850567594852366) (lf 3211639) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 58829174300683) (lf 1153045214430691488)))) (node (node (node (node (lf 9262121092) (lf 107598678076773038304034852) (lf 9262121092) (lf 9262121092)) (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 97318524493969) (lf 3342715) (lf 97318524493969) (lf 97318524493969)) (lf 12249052438445024641036)) (node (node (lf 84122371432583) (lf 8389501029) (lf 84122371432583) (lf 84122371432583)) (node (lf 1302559) (lf 3408159) (lf 1302559) (lf 1302559)) (lf 11511308765289750364184) (lf 16443449557)) (node (node (lf 81000834017453136196747268) (lf 1135041811574325428) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348923201055662084) (lf 3178821) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12819292319) (lf 136904298930329)) (node (node (lf 1224988445433233416) (lf 13946306040904549089338) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 58827026571307) (lf 3375457) (lf 58827026571307) (lf 58827026571307)) (lf 12027736550504854519879) (lf 52232909873183))) (node (node (node (lf 13221568645) (lf 108203214782563847118569510) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507017) (lf 3358983) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639445) (lf 1245208) (lf 3825639445) (lf 3825639445)) (lf 43435743043599)) (node (node (lf 6198790635083801870468) (lf 7449927727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88521357582479) (lf 3408169) (lf 88521357582479) (lf 88521357582479)) (lf 1531963) (lf 7986667591)) (node (node (lf 7527046280383705464964) (lf 136905775440087) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239321546759) (lf 3539273) (lf 30239321546759) (lf 30239321546759)) (lf 12819308705) (lf 6107521051)) (node (node (lf 792721505079378056) (lf 1711436585663037532) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1053944578930204810) (lf 3359079) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1646665) (lf 140202699579599))) (node (node (node (lf 4764917767) (lf 66527500738633) (lf 4764917767) (lf 4764917767)) (node (lf 50031738740763) (lf 3408145) (lf 50031738740763) (lf 50031738740763)) (lf 4228325431) (lf 122609439694991)) (node (node (lf 5033517067) (lf 140203773255855) (lf 5033517067) (lf 5033517067)) (node (lf 88521357631641) (lf 3408175) (lf 88521357631641) (lf 88521357631641)) (lf 16845856939) (lf 53332287348809)) (node (node (lf 43433863536651) (lf 66528306077785) (lf 43433863536651) (lf 43433863536651)) (node (lf 127005875364007) (lf 3490127) (lf 127005875364007) (lf 127005875364007)) (lf 42336097181701) (lf 68725718556749)) (node (node (lf 86321931657349) (lf 69826438225983) (lf 86321931657349) (lf 86321931657349)) (node (lf 11611185293) (lf 3441009) (lf 11611185293) (lf 11611185293)) (lf 972888033719779464) (lf 141302345490653))) (node (node (node (lf 40133315338247) (lf 8255266891) (lf 40133315338247) (lf 40133315338247)) (node (lf 51129237069837) (lf 3424537) (lf 51129237069837) (lf 51129237069837)) (lf 12819292311) (lf 1761493)) (node (node (lf 42332338626571) (lf 68727597867061) (lf 42332338626571) (lf 42332338626571)) (node (lf 10805780625) (lf 3424567) (lf 10805780625) (lf 10805780625)) (lf 16980025501) (lf 103972048137830297584173128)) (node (node (lf 113811198713999) (lf 9445854497302812229816) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920724715757726105608) (lf 3490135) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111478853765) (lf 1135030266232471756)) (node (node (lf 10256777044239291965446) (lf 9408965512754617893054) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 131404458762415) (lf 3309943) (lf 131404458762415) (lf 131404458762415)) (lf 12175328513094859710474) (lf 194620672491620)))) (node (node (node (node (lf 2483101701) (lf 134155788124324) (lf 2483101701) (lf 2483101701)) (node (lf 31337759301641) (lf 3293443) (lf 31337759301641) (lf 31337759301641)) (node (lf 11879686289) (lf 3441021) (lf 11879686289) (lf 11879686289)) (lf 12249124504285601103884)) (node (node (lf 110511187370119) (lf 8389500973) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696870927) (lf 3522847) (lf 34636696870927) (lf 34636696870927)) (lf 101717107875993) (lf 14832803989)) (node (node (lf 112710479093899) (lf 69827109511223) (lf 112710479093899) (lf 112710479093899)) (node (lf 95119098552453) (lf 3293509) (lf 95119098552453) (lf 95119098552453)) (lf 17114325151) (lf 9150593986187843240088)) (node (node (lf 88520417992845) (lf 138555311341754) (lf 88520417992845) (lf 88520417992845)) (node (lf 32438747488267) (lf 3490145) (lf 32438747488267) (lf 32438747488267)) (lf 12027736550504854511622) (lf 69825364418591))) (node (node (node (lf 11074183301) (lf 16577781959) (lf 11074183301) (lf 11074183301)) (node (lf 7969714099905612644488) (lf 3522823) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7852171285) (lf 1409068) (lf 7852171285) (lf 7852171285)) (lf 61029271330887)) (node (node (lf 7379454317793767399558) (lf 69826438324271) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 122606218076311) (lf 3522857) (lf 122606218076311) (lf 122606218076311)) (lf 3959775259) (lf 14967054551)) (node (node (lf 1171471) (lf 140204310323383) (lf 1171471) (lf 1171471)) (node (lf 56628540203047) (lf 3260747) (lf 56628540203047) (lf 56628540203047)) (lf 1515697) (lf 53332555817037)) (node (node (lf 29139004497941) (lf 17249050845) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926403964965) (lf 3391851) (lf 59926403964965) (lf 59926403964965)) (lf 57730333745221) (lf 1144037465621446862))) (node (node (node (lf 10134560903) (lf 8121032745) (lf 10134560903) (lf 10134560903)) (node (lf 10404369013426366930954) (lf 3522833) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4228309031) (lf 131405532684431)) (node (node (lf 11476770955) (lf 1144045712696787118) (lf 11476770955) (lf 11476770955)) (node (lf 88521357598865) (lf 3522863) (lf 88521357598865) (lf 88521357598865)) (lf 2072763) (lf 48934106505241)) (node (node (lf 43433863667727) (lf 13872496543863466164312) (lf 43433863667727) (lf 43433863667727)) (node (lf 1035927981128999046) (lf 3227987) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 46734412128261) (lf 105181121531399715726983244)) (node (node (lf 117108257235077) (lf 14093884496544365527102) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585067) (lf 3539313) (lf 61027123585067) (lf 61027123585067)) (lf 50033081294923) (lf 141302345474265))) (node (node (node (lf 13745036271621) (lf 16846282987) (lf 13745036271621) (lf 13745036271621)) (node (lf 1279072873654468628) (lf 3162395) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 16577388695) (lf 5973385285)) (node (node (lf 15944059559941) (lf 68727329300533) (lf 15944059559941) (lf 15944059559941)) (node (lf 8264866511433774596240) (lf 3178809) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576082975) (lf 123709622509721)) (node (node (lf 96217938911367) (lf 2056315) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920940896786378424328) (lf 3342681) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1026937276696404100) (lf 1135028616360984732)) (node (node (lf 100615582834823) (lf 141304358969569) (lf 100615582834823) (lf 100615582834823)) (node (lf 131403384971407) (lf 3424633) (lf 131403384971407) (lf 131403384971407)) (lf 113813212455051) (lf 15705358564)))) (node (node (node (node (lf 4630618117) (lf 7047274567) (lf 4630618117) (lf 4630618117)) (node (lf 48929945329673) (lf 3391749) (lf 48929945329673) (lf 48929945329673)) (node (lf 483381) (lf 3359103) (lf 483381) (lf 483381)) (lf 121509793800333)) (node (node (lf 110510650499205) (lf 68726792233005) (lf 110510650499205) (lf 110510650499205)) (node (lf 52228882882575) (lf 3309861) (lf 52228882882575) (lf 52228882882575)) (lf 16711622837) (lf 9003002018649834291348)) (node (node (lf 112709673787525) (lf 69826975162423) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692565637) (lf 3227975) (lf 125905692565637) (lf 125905692565637)) (lf 105015642808479) (lf 6376104027)) (node (node (lf 88520417976457) (lf 68727732084829) (lf 88520417976457) (lf 88520417976457)) (node (lf 10994736881380184383498) (lf 3195235) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 127008023060679) (lf 105785658228184424664186910))) (node (node (node (lf 1105927) (lf 8121032807) (lf 1105927) (lf 1105927)) (node (lf 7969822190145161560200) (lf 3391755) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16443187381) (lf 1687630) (lf 16443187381) (lf 16443187381)) (lf 12322920480632667160590)) (node (node (lf 1812045835) (lf 69826438094895) (lf 1812045835) (lf 1812045835)) (node (lf 122606218043535) (lf 3326251) (lf 122606218043535) (lf 122606218043535)) (lf 1564859) (lf 14967038151)) (node (node (lf 17043571204103) (lf 1117028512710705334) (lf 17043571204103) (lf 17043571204103)) (node (lf 10847144912193109417990) (lf 3391821) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 2105521) (lf 51133398229021)) (node (node (lf 29139004465157) (lf 69827243729007) (lf 29139004465157) (lf 29139004465157)) (node (lf 1351139264859291684) (lf 3260781) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 12101532535098123534344) (lf 1843297))) (node (node (node (lf 11208351879) (lf 1925227) (lf 11208351879) (lf 11208351879)) (node (lf 102815008776331) (lf 3293461) (lf 102815008776331) (lf 102815008776331)) (lf 7986405415) (lf 1071970524325265550)) (node (node (lf 13624270987) (lf 202317522370664) (lf 13624270987) (lf 13624270987)) (node (lf 123705863954577) (lf 3277107) (lf 123705863954577) (lf 123705863954577)) (lf 1482925) (lf 53332287332377)) (node (node (lf 87420906365067) (lf 13872496543862660726840) (lf 87420906365067) (lf 87420906365067)) (node (lf 57727112241189) (lf 3375445) (lf 57727112241189) (lf 57727112241189)) (lf 11953868503918762827780) (lf 139103322218709)) (node (node (lf 1237015) (lf 140204578824383) (lf 1237015) (lf 1237015)) (node (lf 61027123585039) (lf 3277173) (lf 61027123585039) (lf 61027123585039)) (lf 50032947060747) (lf 1013431976714764448))) (node (node (node (lf 40133852209157) (lf 16846250155) (lf 40133852209157) (lf 40133852209157)) (node (lf 88521223397517) (lf 3326235) (lf 88521223397517) (lf 88521223397517)) (lf 66524279136297) (lf 7852499029)) (node (node (lf 42333143965709) (lf 139104933028069) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528357437477) (lf 3391803) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 123709622493385)) (node (node (lf 6420178585566483398790) (lf 68727732002907) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 828759099802173604) (lf 3539291) (lf 828759099802173604) (lf 828759099802173604)) (lf 56630151028807) (lf 53332690034719)) (node (node (lf 118208171532423) (lf 17249050873) (lf 118208171532423) (lf 118208171532423)) (node (lf 8781442908838841073806) (lf 3539321) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 128656686538890) (lf 7047258181))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3435e8c730a8e11e4208841906aa1fc4487896c98e713d428685111872311c0a8878b055631cc3e34ce1814e19c252dc9731885029e61881b30482139461b84e9188a138426a828d0e6a3104339868b0d2a1dac61e889f14b6029c6718cfb18861bac3e68b911442304c4d589af0976338267dc9f9188e29163c58a4499c710a4622873519f6125462186eb0f9a2e445108c131356338c4bb84bb188e34f43bc8cd699f71cd42a38419186a25d462186eb10ae33e669c87cc814f30c40d98241051a1dac61e8673188230bc0e480a714b21dfc3c28c9194122d4c3364a5b986213a462284e5186e1dac61e889f0d16135427084290e6a06cc23784650a2214b42388239188e25cc617878b19c6310c60986eb19f1094e0d980e904d630c412084e9185a0a3405f801b04a6042c3008a5b036630c412084e90c020a34648876e99bf26ac4d784bb11de1082648c1b3186209042748c4509ca30dc44f828d09aa13842148c3319e630bc2878735188219cc3458c9119f633fc62186eb19be1f3267fc24113f2311c67a8a45948a338a648c50f048211a424a82c718861de43758d3d0f8e12ec5cbcb97192226aa67dc1b3048233cc617850f188a310467d8c430dd633fa67dccfb12e5352e44c8d4991c6351e68087c892d725ac6214d4592ea310a6a1cc21159935060b18d3f813a003a04fc09f001d29de53c8beb15b9296e337876e948b304c5108b910f91095661d809f1959094e5228a1114b6290c5048a7704a6095420f8669039934f637587c71722288460989ab135e338639888ef19c134ee3e48d399a02239a69bcbd317a134d63e38d33845213ae6938b9289b313ac26c84289a630b1c1648165041534be21b89ae9a5b08e411f8057041934ae5148b970f9934a65cc8b969a4f2fe45374d25914622cc61c840302de22c461f4d238f4a27a44f68877132d34866578d1c9a3f2f5c1ba8ab7945a2ada68ec93312e532ce0d98c310482138426a8429051a1d843388d13185e1a842748c4509ca30dc3b28c3d113e113439a89fb0a7e311c0d68d1519c630445188c1f13ae22cc4588cb31871344e24981fb1a25346e61887610ce21a842748c4509ca30dc3b28c3d113e138426a8429089a1cd40d9846f08ca14342888c39188e344c6178d15116634664d589d71822345e6108c1e9a2b25f4398825714f2284456e8b57084206f43364d138dee08e2053c1b31862090414684e909c2135421486010926029c68a8238814f06cc6188241051a1cd42748c4509ca30dc27084d508523104300849308ee344c6218d17014e345411f40a7913e02a40538c3b186a1f0c5ca8a2717a2337268bc6cd0dce08fc0548c3a9a2718046898d158d161dba689cc45113e1cd40d9823f12e602a405389f9187630d46238cdd19c634465e68d0f982a304a686ca43148a28245088a7714b6071c0e4841f1a1719a412b4d098ec219c410087a7058d337e5c88a21182626ac4d784bb11de337c1294d07813e30ea67fc50f0e6a09042a38411083230e461a889710ae341c163847719fd341e39a87791a0b239c681c7c31a032f445e98b9499ff0904164816d187e22d44718bcd1442304c4d58ce312ee33f64f48c4698f331e46094cfb88ee24b416382c302da1eda67cca2119ef2e443e14cf58ef21e1c164816d187d33ce28781f309260b1c11c8cf18d1633be35b867099db026c0074ceb93aa275c411892499d311942144ce7814e30d2672c9a91356200c47d4ce3935626bc4be897b086e1a1c670c25719bf073453b8c0314b1337642c88e699b715ac2e94cd9995e25ca66bc46b08ca27a266accd30f4e32bc66487e699a732bc3f24cd18f52233c0b78662999f228c4588cb30801333610882150b8132e6480890311fe19c42148ca90f4a24ac29089ec8a37146c65c4ccb989e17fc072840499931d7c3384cc78f4a24ac4f444ef91fe13bc654892b13cd331638585d099871ea4660c8cf13d513be480867089bb13bc26e8428997f08d46174cbd918a26444f34caf8dea32ba65dc9e513da264c65cc521085132de0da81b9190132d62a7854b1903001c640866c996705bc61f4cb18fc61f9c35b8caf8e0219c2656c16702c2003a655c39702960f9a654c8c511961fda653c8eb12c132965438ac797a62b1a651c5d30ba215a42b587f70b46003a650cc6b0ba617443ee85670d7e19c264fc9af12c2304c60a8bf48a2b145461c4c9d8f8a326e30b8c999722325e60a8b3e992b05bc0d54c93951232465cc8c1a991f0e241e14c8d9112322e5d287ee99130e2c1f34c698e9a31a46318b5318062f62643c80310160f1a642c0071432285a641cc69000e32065ac8c7f978a284a63ec9e5188d31ee248849b085131e660a8b9098ef30545414c758f9631ce5468c21171d31c64ba8973120624c42144c6f894612642144c6d8ba2174c2b385690ce2167c2b585a10fee003c2fc80e698d71bcc37f867098d31cec3a3866c85bf0b7c6164c678e9a1f32632c70b0e1e30ec61780890455318e33f88fc98c31c2c4fe87e698bf044c1d283d098bb17d43134c5b88ee07d449f4c5990aa1b9c4ab4345986a0d1461c4c578ad6196c62ac5f7001d0e0e1c18c3498a7215437385b898a315a43144c4f81be17fa626c65b0cc6037c2fe4c4b92c2255c22a8926989317042dc80470b2d) (q (ReplayFast.packedGroup 6 0x72a6c5cb8f1b1330845a34d87800e290c6c2cc03140d25ce11c8d2d08ee25ca6c1c7cd1b0334044714d3f9a021f325e8ca2717a2239a692c8b111c9029e053808f036134561d38c389a13300c5ce4ced8cba30fa659c08f19d9316e45988e2983f05940074acd812234fa518c38901cd27a625c83be87db27a44f5883118b509ae1f488e304ab2b346108bca814f06b40d8815f19d9027e345869512e9006e00d81b301d2090405f826b1862029c176828d0e6a1d9c3b2876109ca29143388c45187a30dc2268d130d42040444f8c2f185a342461981c907da28c450189fb0a7e26bc6218c47035a06c46098069144229b404f82551965027e0348055052a1e641148c3f0dda058c04f8c3a946306cc618824105da0a343b384e1148a1d843388d7f188635046238d091866344c6178c450eca30f42728c37113e1cd44d78c11182628c45108c1f14da2f3468d81ad036201a468a82558526140c1148c390dda095268dc411083230e461a88b310ae237a68ac1b318620904176828d0ece138452287610ce231143508d13185e11346a08c471a2a342461981ad1b0230fc3cc8d1b13ae151c2338d249b0305bc3d18c391ade22cc114829513ad35fe65784951a39350653f89391ad50fb61208c3103660bb41468a451a1230cc3b086711a2630bc226842f07da12cc6a08a0313f614fc6218c47036206b42448055186a02740078cb30f32058c61f4d4188f6090461881b305da0a345228d0918661d843388d13185e34846218489186a10642a38d1b0a22311c3cc8c3f036206b40488d409a130bb42878d0889b3136461b4d7d898a12fc4f34c5d98ba30fa6bdc19307ce35e66a18a4c9943328461d4d77845235d65fe8a73973229ca53ecb8b14f935ce0a381929ae312fc2144d6f8d9a1f926b6ccaf125625cc6b58ce9887612fc6744d6b8f4a27a42628d229ac7288460989aa951b30845464d61946229326a9cbe71249342e12b8d0b0cd9354623c8ce1986a0d0461c4cdf86560f825a9c96f1366279a507ca0f000d029e1358c3109d2029a53fc50b0a2210a2529c5c10b76207c2cb4a09800e095c6708a0e814f311413580a71ac6310405f801b14a62822537ca0f007e001a529cc3105a630cc1728c2f0e8a1c946b08d511aa619b4003878500d604fc3b7c76f0f952826622826b1862029c1698c3305ca30bc6b18c41017e006c5044a4589aa13842144a25943a29fa508c1e30556113c1144a0996a6282452c8a110f921f343bf86df1aa607345ab841f1ad528465a98a0914b22e445c98b95144228945138c1314de294c66f8a45083a0734334825714f22844507800700d604fc0c94b53940e2d4c003806b027e064c5298a27172a1f243e6877f1aa5291666f8d6d086e26a4398825714f228445078b57000e354c0358a449adb10840e68add0cd235ae5088a7904ad337e20f8cde8eb72e043ad4d6997d62d5a699cd330f99359e1e4837e9acb2d1c6108b269aa31c943408a071aa2283a6b1c26b1862029c174c2e91859355e6ab81cc9ac31c943408b5316ae35465048a1114b229e412b841f039934f66a982571a172d5c670cbeb14f130066018c0095b32b6421043ed88422b6456e8a091422296453c8d0b0399093e3e681c798f226ba053cc41038e029a0e4c4370d0e073452c8a0915b22d4c210824f0cd9071e00d80bf04d606cc0748c3104820a346a884e5186e13542708429020230f46b08c330e6a3114618876b0ce2071c350844d0392310c37587cd17222e4c5ca8a21144a289c6098a6f14a629140358007140e283c5098a091422285452c8a7916b234f4334868707da095a522c193027e0a440038229140e284c2178a09142a296456f8ce087db12ec4d441c98e6a3114618876b0ce2071c24a8933148a347436686bd0d6e1ae437c87cd18762e540428a2714a6064c09b8145028e30e461f850d0a8e11e41f68662838f1a840d98c2f092607ec11a823900d21bf437d86bb188630ec0e48b93172a28945138ab114a630bc2498193027e05140038c39140e1434504847914b20c9c1a081c7186a10cc42d83729ac309ac61881b301d2090414684e5186e040461e876b0ce21a8426a84e1085211346a88c450e6a02fc00d850f19e6080461782c705861de43d98137188e34543e48b91172a28845138c1314a626a421b8687032607340358d5f94ba357663f8006952b28a454a41c98f9a1f2433d877f0392356e3368a5918062d4a6acc23708d208fa6abc42114b2300c56c40ad815a30d26aacc071709354e36986df0cd93546278876d186e040461e4d4f83be08a26a6c9bd0f6d34f633681cd0e6210dc4d44d0d92da1aec4ba4ce18842337e0e684bb0d0e26a2639c7cd0edf064c1aacb9504a72f4c52940a784d630c40d980e9048213542708429089a139461b84e9188a30b41468735188202fc00d8253014e33843b786010216290c6868a09140e2b64003835518e6310c37587cd17222884609889719bd31ce0d98c310482139461b84e9188a0a3439a8a4593f2311c44b8a4486ab0784214873506aa310c3758c731a7a151c23d849108d630d4038822914de28945c987c70ef21e2c3c48c47187e335c4f688c3132d34f62088419187230d4244885719ff01c4195822919f70dd4671ca7115672f4c5594355807e1cd4499849512e6) (ReplayFast.packedGroup 6 0x231e46388cd0fed1ede3db82ca824330b40908c3692eb27c448189749dab25f42104bf792be2e4c4f5cbf917ed27964f5847113c93b4e44b88990edb31143b68c3c9da31e2c3e54ecf832a0644041814508190b1e163823d0596036c52f440d986a103461c47038e061bdc3384ecd810e020c61d870d8e1a30ba765c08503293b264c888c313d53b1e38587e49d8b0bcc3868ec38fca1f9c3d18cc893db27b43d7867093db198c4f686c50ce13b0621981ca9d7f1c2c3878c3b010a30ba5a9c4d709c610a44968b529d7b1d8c38682f30fcd3aee0a381909d7305246fe4b47968e190a75bc49f092a10a2706c915122616543368e0d16390d060f98341092e11e2758c8ed11d6388252ac1391d6128a652a837514522ad275ac8ed03721b947594a8384ee08845418c1514d93ace1158d7512c13ac60758243031603445268c2114793abe29f83d09d5b0cb41958a168cbb17dc32e4ad791be28845eb8dff145b28b456b45cb8c3e047c08a800f012616842e54eab828e1e641554ea98bea1972753c5990cb908de11b8c2e9d4b2394751c1911d432f5474fcb9914a93a7613c827701ee03ac0db8c7e98273a5c4ac8957090e1b945714a2191be2f345108c131d3726ac4d78e9992fa25ec74bc8ed11de2b8a70ac0d31c293a563ae86709d2731ac3f24e918362047c60f81ae95c72b8c2104e8f8dd61f2a161c2c305921b0c1054e8d8e921f22745c3a30a0e0ff2744c3410846368c1fe8e8780aa03740074e8580d20e12741c38506fe00b41924e81810639fe375876e9cfb0f0c1e3838b071e0bec17f8dc49cf7159c2b486710fee1b0441e4e799b2a06526f5c4931bd539de1618c32813f027c6214e7582e2097c28c82c89c3b387461c4e739c82134c63d4d559aaa151a738ca2d14e939be24a8df89cdb09141218c7e9cd707947254be598062f925accb590cd939a672e89aa858b0b146194e67858e30ca71cce39188502b60568c2e9ccb079436c82289747226c5d140a7814e30ca1d3c05900b60e9a731c3ff032939863a0824704f1393e0058e4e9cbf2d045e98c189cbb25e44bd8dc29cb725444a985c094ef108453b82589cb3055c3cc86409caf37e46f2c4911bc935562878df8920b2414621479f8cda1e7c6aa8b549cab15fc42285be9c73129c71c4e53913639462a686169c3719b41cf8e1b16ad393e00680b09c9b345c7114e4b8cda2d645e281e11426001a724c6431aca16fa723c247048632d2722cc971651387e3208e1f0c85390e5108c13135d38fe71f8e418a8e137c53f4e3f892637e271ec055030118a63148c3c9c7720cc2e44e39920a25d2201c403187138de50380069c6b002c00680b49c67002c00680b29b8f30e428c8dc694af063c1ffca2d14ad0e9e1ff865f074e17f228fc51f187138c60528099001d38be1ff8c389c5b197433188790bf910162028c389c57244423c4e2985560aa40f08a08974723ac4d74a15942a2e8a05ccd93055102de05c8009016d389e0f78e258cda298c706cc0716a9285e3f78a17000d18163028e0c955b11241914a1d943a2ab2711c9d713b225e44bd8e21922a244c6e14e1f8afa383a70ec3a307f535863208b47831e35845a34e1b97d62ae270cc33f1c2f10845528c0715b508e611c823f00ae3856014800e9c270254050800e9c2308e461747ab85b61eac3ef4e0f8bae17646e1c66d0fde370c5ac4e0d8a92180c34f88e9135d382e17085469c1322d44704e078ef21e64702c9eb188d380e41688210b7d380644f83c69bff0ca427f83e89bfb0e2c27c83e69bf70e341f34df989a6137c2144df78cde291427187769beb138c26b842918f637925d1cba30fdd37ce28784950a8d37c65d087ee9bdf1eac61f4ded8afa190a6f5c49d085137a6284825d058d379e2eb85db1969379628785469bc706b40d8815f1599378647188e7135e26ac40d88690ffa34226efc7690ce1297e04b80a3001d286650c8a5e9bbb165c0038b1d180e282a6edc08703252b8e571866d143a2d726eccadf0841375e42c85c098ab30fc3148627005e31526eac23514a1374e4f68c4698ff31fc21044f189e2311264ac40f192937463138dc19b8217dc2fa86f91945369e2078da69b9f0ee44714dcd9ab6073260fc15f183d372e4638c38952f28b454b4a1b800e287450d4dc98b7616fc3ff8564919323246234a0d941a2c726e3c51f0851371621087ef15be370e5e28ba29b8317dc2fa8ca30e0a19c26dfcd87021536ae1688daa944f289c5964bc3942a2f0a684c8fb0fde34245ec4dbd8a4a1ed41654dbb85a236d263fc00718fe2b7a200c401187136e623b820a9b6f23ec4d74db584b60a326d9c8e512ae208c6254ba5916a23924f3c9e7188d285e50b8b8b1749317662e8c3c9afb35f46234db18e1224044ba4daf95262d365e98b4c9b5b0b5c6d5c16d035136a616b8da782d6069a053c2d7014d3696339867096572e4c11acbf9165500f626182e304b632cc11f823503e207d40f9800f0ce210a434684410079368e203840308020d041d184289b0b001c6c28b0e8ee709a43b94da180de367e0a18192925724ac6234d9d8f0e27626cdc0690325366603785bf0096064a6cbc1931b2b0d543e44d5f9abe072a6c9ca8d149936462108a1d15c5363e33d86d11b1933063c48c471872330461f4d8d9ab6))) (q (q (ReplayFast.packedGroup 6 0x30c41728c2e85d30ba461842ef985a0bbc61742f3985e0bcc62042df98820b7c619419f833e30b20cbc197185909fe13f8c30850f0a1c61842e7986230bc1738c4085c730c461782e318590bc66208c2f05e230b2175cc4118620bac61647d38fa631024d8c9b118891f5e3eb8c4093b7276c62349f7988631044fb8c4693fb310c62289fd188127ce6238c4113e631124f8cc47188627c462249ff988627fc62249f5988e27d4622496992d2310a4fdcc451402310249ecc4113f6311a38cc943137a24f2192c9430b5e083c38c432186b60ecc190426987660c9209ac3b304d2061c3008134928330e46568c2c826309a41d98601030e04c217bc2690f7e083c147818705ed234631589bd11a123564de89408b5716bc2d545ad8c5616b21e9c3d30c56235246cc3d30c5626f446c48d387a626f44694ca9988e32a461c490f9336243a32fc65f187d0ff61fe8c38994730ec6518c3c989b18046268c3e932f266c4cb4c4f8c56313a46bc3d30c5626f446b4999937a26624f7c9ef188d331e6218c47198e3102661cc47187230fc6618c4084cb09a4132426384d20a3c1314261851e09a41304cbb988a311c65d8c38997b30e46228cbd188d0a361468c30875f0ecc1d74d159a2a30da1fbc3f718710fd61fa8c3887570eac61b43a5986e0e9461c43ad875a30e21d4c3a9186d0ec61e983b0937726ec62243f987f230e21f8c3f118710fce1f98c3886f30de461a437b86f630d21a1cc39068630d21abc35b06ad0d461a88c3886970d2c61a435987a60d621a7c34f18710d261a48c34868f0d1c61a434d869a30e2293c3d3051e26f4293493f928624fa106c28f04190826107828f0411082e107820a840b083c147820489e709a44cd83b309e5146e623851b187124364cd8943121912b64a1835b041e12b226dcc4509b630da269c4d3186d0e8e61c83a3186d135e26b8c448a23144462342bb857630ca285c50b188d141e2838c388a1b143461c42c1858230ca4eec9dd188d0af615e8c328a4b311c61985251871147e28f8c328a3b311c28e8c328a3330cc28c8c388a2f30cc28b8c468a2b145462345139866144c61c450f8a1e30ca284c5091865196e32d8c3e8cc7198c61f46658cca30fa668cc41188e30b461c8cd1187d15d62ba8c3c8ad330f42b48c3a98af30f461f8c57187515c62b88c3c8acf30f42b38c3a8ae715cc61e456f8ade30ea2b5cc3d0ad630ea2b6c56d187528164cd89430f7e26f45024ccf985a333c61c4387870e30d24b7c96f188508fe11f8c2e847708ec617423d847a30ba4b8c971188525b64b68c428b9f173c61d4c71988631c462245cd8b9a30ea2e9c5d3187517462e88c3a998b310c61d8cc5188117262e48c3a816b083c2d7835b01690f461e88c368b8b171461d40999876026461a40ab987630b40558c34814730ec0518c2e845f08bc6174233846630ba054cc3b185a02a46174d079a0e30b204dcc2d013630ba052cc3b014a30d2050cc35014230ba0d0c1a1185906660cc8c2c815b02b461d409d986a02746164091985a024461a41a5834a30b2057c35b041e061c05740b786b6083c0c385af016d02c60c3820f0b5e02c220dc3d3030e0d6c1d9841a86470d6c1914c659882319462146198c3230f230dc61b187917ee2fd8c3e8bf317e461e45fd8c0217f2665c62b199630e22ffc62b0bfd17de61e85f7187d02ce0c385af06b602ca103c20f051e081a099c3b304d21804099412d84d20ecc0c3812c825f0ecc3008187025d06063158187051e06020bfc3d3051e061c0bf418387a618ac0c38182834f069c61642c9859230ca166c2cd18650b2e1658c32835306a461641af835e30b2330c661187d15e6300857883bb09a40ee41db841e076a2bbc5af0aed1c763df8943041e16bc38e46f998761be462146f598821bd462141ff83fe30ca100c201186507d661981f5185d139661b84e5186113c661884f1186d139e62284e7186d04860908c30824b30f46168125186d0f361e68c36882b30dc61a84151859101e61c8c37080e30d220bcc2d082e30da204cc37081230e2094cc37025230f208ecc2d023a30da205cc37185a102c61c47bd8c5626f414787bc830b0f4c315828f030906b60d68c2c835706ac61641b1836230b2093cc3d024e30c208ccc3d023230da08acc3d022a30b208fcc3d023e30b2657cc43195e31023b6c76d1861187630e8c3c8c3f187c61e475f98821d7c6224767986231143b38c40999331146648c408ed730f43b58c308ed330f43b48c448ebb30f43ae8c408f9f1f3c6204763987a31043b18c448ee309a430087bf0ee11dce3df899b0ee51d9661e8c310eca31023bac99b04d21efc3008774936f26dc62247db8fb631023d7cc470f5e30fa3d1cc3f0f4631023d2cc470f4a31023d9cc470f6630ca3e8c7d118811f563ea8c408f731efc147862b0f7135363df862b1a991eee3df89bd051e1eea3d8cc330f6230fa3dacc3f188e1ed461942b3856630ca158c2b118650afe15f8c328f5b310462387ad186537be6208def18651e9e61987a718811f9e3f38c408fbf1f7c62047dd8fba31023f2c7e51881317e61c8c2d18be30da3bbc99b04d218043bb4cd59866310c6228cd518811046616841118710b8661982e1188127e662189f9188d280e6218a0318810bd661682f51881) (ReplayFast.packedGroup 6 0xe9a720cc371c82311a71fcc391cea30ca6aacc371aaa30ca6f2cc331bca30d252fcc3b14be30ba1d9c3b31d0630d2705cc411c1630ca71ecc33187a3a446164deb9bd630ba709cc2f1c2630d271dcc37188e38fc61747ab988230cc61787ab187d38d661e8ea9187d38ce71d8c3a9bc730f474a8c409bbf0d6c2d7820f1c6937461ad85af030e38ca147c187051e18ac71e4d7f98823a4c61d403d985e30cc616803d186134866218d21188135066218d7f1881266e623899b1a8231026d1cc371872368c61a4dbd987e311c61c8dbd1865315662a8c3c959b30b45668c34996730b46598c2e9b9730f461d8c431ba230fa6dacc331b6a30c26ddcc33186236ec6164943985a30d46f18c3287db311c4a18c2f07da30ca6d5cc2d186630c46d58c3e9b63310c6228db1185d029e61780a7185937066218c3d1876370461f4db9841e36e264acc3f186a30b464a8c389b4f30d461c8c2d1b4e30ca6d4cc2f185a30e46d48c329b5b30bc61f8c2d1b5a30ca4b9cc43051e25cc6174d1b9a3630b26b7cc3d1bbe311260fcc2d183e30ca696cc2f051e34b2679cc3319e630ba6b3cc371ace30d266dcc3d19b630ea53fca7f188d35b6621899b188e35b46204a45948a30c2691cc471336348c6204d6b933631046b58c469ab335bc6204d319ab230ba68ecd1d1885344e6178d13188133666218cd91881136626c8c309a1b34346214cf5985a083c6988c3299af335c6234ce7985a33d461948c9919230fa466cc3f119a30e2465cc47119630e2669cdcb187d230e61f88c3188d231661c88c5188d26564ca8c4693bf277c6234991988a26446234281850230c2145c28b186124be4978c42926b24d462349e193c2311a49bc937188d24c64988c429253311c4948c4284bb30c412e8c329217242c622496392c6310a4b2c9651885241e4838c4291ff310c47f8c44936726cc62242b5856a30ca15bc2b718650fee1fd8c38927324e462349339266310a496cc43125a311a0fec1fd1865240e6218903188924264848c4289c313846184267851e099a0ebc1d7185d073e61781cf1861074e61781d31861074661881d1185d07660ec8c2e83ab075461741fb83f630ba0f8cc2f03e230ca0f9cc2f03e630ca24bcc35092e30ba32bc657187d194e3298c3e8b3f167c61d459b9876166c61f45a58b4a30fa495c92b188513be6238c45188613bc61c48cf987e30e44678c469973310c6238c39188232e462249e393c6311a4c9cc4713263112291cc470a4630ca290cc470a4230e2249c493185d129661784a51869126662184991869128e62184a31869127624e8c2e894330bc2508c348957310c61a84ab185d08b61168c2e893f127c6214495892a310a118c231185d12a662184a9185d13b662284ed186d137e26f8c3689c7138c62244dd9862137462244e9988a13a461849b5936a31124dcc9b918890a161428c3089ab13546184c6d987631b461e47119876310c3888c2e863f0c7c61b4319986e0c6461a431d863a30d21e4c3c9186d0dfe1bf8c3487030e0461a437d86fa30d218acc35062a30da18bcc37062e30d21c2c38518690c6e18d8c348937126c61a4491892230d263dcc7b186931be6218c6f186932c66178ce71859129e62184a7186918963128c3c83ef07dc61745a18b4230ea0fcc1f9185d168e2d18c3a8b5316a461f40939876024c61640979876025c6174095985e025461a408f985e023c616425f84be30ca12dcc3104b630ca325c64b187d0ae615c8c328cab195461f46598cb230fa0b0cc3902c230b20b3cc3902ce30b20b4cc3f02d230b20b1cc3f02c630b20bdcc3f02f630e20bacc3902ea30fa0afcc2d02be30ca0b8cc3902e230ca0bbcc3902ee30ca0b2cc2d02ca30ca0bccc3f02f230ca0b9cc3302e630fa157c2af186505ae6198c3902d630b23b0cc410ec230c2480cc4312023112383cc3b0e0e30ba384cc430e1230ba3d4cc41188e1ea461f4599987e166461d45f5987e17d461e46498c9230fa323c647187d19363268c3e8c9f193c61f46518ca230fa2cecc3b0b3a30fa2d3c5a7187d05be61f8c3902de30b20becc3f187205f4619416d987e30b40b68c3287df0fbc61c419d833a30b20cdc19b1859103e61c8c35081e30b2209cc37082630d220ccc2d083230d2313c627187918863108c3c8c47188c61e4c519876314461e4ca1987a32846204c619882310c61d8c61188932b66218cb118811f863f08c4098d731046698c428fc71f8c620470d98761c3462046fb985e1bec61d46fd985e1bf462146f798821bdc61746f398821bcc61d4a01987631ac62045c78b8e30ea387cc4318821c3c617470598861c1461d470198821c0462145c38b8630ea37fcc410dfe30ea385cc3b18821c2c62147158f7e083c2d787148e371efc2d78943041e1c6a38bc20f0f7e250c38b47138f7e16bc4a1871292cf259c621412b986230f40958c36824730c461e812318590f2e1e58c3685130a2461843cf879e30da141c2831861044e61b81131859046e618811b1859068e0d18c2c822330c40888c2c822f30f408b8c3085a730cc1698c3085bb30cc16e8c2c85b330cc16c8c2e85b730cc61782db18810b5e6198c2d05ae30ba16acc3318620b5462042d1986230cc1688c2c859f30c461982cf185d1f663ec8c4085db30c41768c4085cb)) (q (ReplayFast.packedGroup 6 0x1eea809c977135540360d7900d036140460498d07183e003c08981aca01f250c7ff900d823a307a801d009196606bc80181b0a017047400750098226058c0d64b5b96b619b2803c7a90cc540160899003823a05a400750018c26176c2ec8a169fff06bc0d6811315993ff62408ff783c608a26aac2d91fee35527fdc6fb0ce13fe656f8ff789a637aa7fac8ed0ac53fce25283849fe304dc2014fef9bde05e43314fed81ca197a7f5c851194d281e1148e650456078c0f08007140e282c6018c0714b22f9c493895b11de23b40e64fe9810639d27f3cc7b068a3a127f2c695121d3f8e7278d549eb720347ad4fe19bf2137c4988a5b12da1a3c4874ed59c9e2b7e2a3850d1bf1284e0f181e103ca001c5058a13180e2f145f38adf1daa33aa76dc3451db53f7e4b68d0d11a93f7628982d90a8d3f6e2138fd9884613ca7ebcc77149d3f5658385049f870ba47e14fd39c2234b47e8c6c912dd3f3e041818a9f9b2d14565cb0d15953f2e1e18fc99de6293a7e3c79705553f161768fc39e563eaa7e0c49f14fd3efe19683749f7b06c40d780d3026600240c24fbb80aa0612561cac3078d3bc677883e69f7332bc7dbc7e70fca1d847dac7a70ce13ece6578fb18fce1f943b08faf8f4619c27d6cfab0a2229127d5c5471f5312545224fa78e16174a7d2c685004607327d1c0cd1a793e86397872705493e7e1c583c29c030bec7004ae195c210827cec5c90ba6016c2d64f9b8e4e1e247bc85f30aae3e6650d8b3a9f2f0d543e64f959be629126cacd951f193c8e0348f229f2724b45224f918b3217227c7c49f121d3e3608081949f171adc265cc7d1ba6132c4cb4f89828a1dba7c3c1b7037223ea67ac02902652cfe67e892b19e92cb65c88b95182a2f4c59f8b2d0b7e15fc2be88c695870ddc5618c15155d3e1623e837495b3300c56c4e37980638da7c1c5171ba53e06494896a9eff1ec47bec7bf0ce23dee2b385c89ef31e243c28f778be635a63368d6916693dd67318b9a9ee705140c84ef187d20e3c7784f719c223dbe0ee8f6d847a00ac7084f6b85e61f9a7b4c1dd04753d9e38787e69ebb14247ae4f659be63d8e26b8f6189c610a27afc96d14b6240438a4f5d8a1e10a27adc7ff06ed3d6634587709eaf1e2c281814505513d5617d83c695632fe45584f53902a15da7a8c4c107612b4e5e98ad29e9f19047a6c5d50c4d3b8e18c8ee29e970a04733449780d2021424b83849e931e0c3e54f478e9a13927a2c7490e9a04aa1fac34307460fd463d837f062a0c642148f290fed3d0e224881304d13d06283850d08513cfe28a8402898f38bc20184c7075d3cf643f84cf07613cee48a8ae29e73099473b4e1580aa385279bc3b310260dfa584cb0b16113cd611e8cbf0d220772799cd150fed0d6e409835a9c4b38940f64f318d3618a2797c49114893cb66708a449e5714345224e8787fa3a1c2014f2990620e14793c05708f13c960a386409e47021c041871104793c8644a88e29e3f14942024f1d906a0d5a78dc08310ae3c660ca8f179d42239278ac49f120627fc6a24ccf9166333a623c22904560dd41938c469e271674788c7bf0ba13c3e421833106e93c362ce85d09e1720244d749c1938226a2784c77d0f8d3c1e2ce865e9e0b17342e8868d0af13c0e1a1843c9e03186c2e64eff92f626aa77ec7b50cc53bee3da866094df2fac5374ef9811221641bb88e51def2ac45fc8bce9deb17d42d4c5a90fed3bce60a8ac29de30e347564eef8d9a1b9c2e94eed8d863322775c1f51ccd3ba63878d449dcf152430b4ee58ef20b32771c569102d3b86093800e9dbf17d432d4edd826e05f43c38d969db70c541bf4ed9945a30aa76bc6e70dd602b2769c14903213b361c38ec980b20d6221fc43f08920dfa763c6b718993b1636686e70ba13b0e2fa865e9d7f1de43c386629d7b10ec1c34eb78222046c00744a189423abe0e88cbe9d532e6c51683e89d4f096c1644e95917e276221ec381087a0e12749c11d12813a4671883869d1716743314ba18fde2ef45f58ba0918f185c2a588c6988f077c1088067188b15ec2df4c43910e23744358612988321d45e68c15176d2d065e98b40987f0d540c64c3b908a257a61cc91313a130ce3978a76986323f44ad4adb980e2b6c21049bd86360e1a463c6170c26153470747bf8df21c14338444b88961a740ed47b7987e231c61c462b937a18ac3df87b7186525d66218c4512ea311a4f2c9e5188d30be7698c30858f30ec61782c718651c0e617870318813a267668c409cf730fc6228ec9188d39be6208c431d8e30ea6fbcc2f188a30ec6208ec5187d30f661f8c451d8631024f6cc4713da30fa61bcc431d7e31025a9cc45188e2d4c6214c35987a31146208c2f1d7a30ea616ceb718850d066178c3518720d046194aad9d5e30da32ecc3d0cba30fa2e5cc2d187a172c61d46018c0237da1adc35b1559393e61b8e6f188538e671c8c349be7310c6f98c329c6330ec7188c349beb30d46228df5186537a66188de9186538b661f8ea7187516be61e8e7b1875083e61f86011c59061e10781870b5e393a11cc239185d0b0e10782c31865371e6e38c329d0b30e47458c369c3b387461b4e83986a30e47448c369bf337e461b4e759d0a30d2739cc47186a39cc61b4e57986e30cc72b8c34874f30dc61c8c3f0c02) (ReplayFast.packedGroup 6 0xf2585c9fb1869291e5858a4694c32c2c5304aa196162a8255fcb0b157d29a65858a6896b72e2c5ad4b8997162e225bacb8b16e92ce65c58b3896472e2c5914b1797162c5a533cb8b14cd2e665e28bbe966f2f1459b4b21978a2c8254ecbc515392aee5e28aba95532f145544b7f97d637c2579cbeb15e510865f58420941f2fac5074b7d97d62fa25bdcbeb17b92c7e5f58b1e96272fac5894a9b97d62a6a553cbeb154d2d966038b6495e3301c5784007980e001a5bccc0718092d8e6038bda9667301c5994b11980e2c4258dcc0316c52c366018b1a9547300c55144bd961a12f2231cb0d08c510e6586843880a72c340294027961a009a545cb0d15151ad65cc86b496032e645804a2f973228ba5a1cb9916852d3e5cc8b4e95132e645444b6f97a62dba068cbd301a120be5fc882e96cf2fe45b34b0597f22c1257acbf915e92b765fc8adc946f2fe451b4a2b97f228aa505cbf914152dc660a8b70901f30544074733982a1cca344cc150d112bbe60a8aee948330545204a35982a28d250fcc15143d2db66108b6c96d730845b54b5d98422d72581cc2116052ba66108ae8946730845194a239842288a43acbb910e92dc65db887496df2eec43a4b6d976a21d2417cbb1105d2dae5d7882e901f2ea44074b69975a203a5b3cbab101d1fbe5d387ee96cb2e7c3f74b63973a1fba399cb7b0e652d865be873296bf2dfc3994b5d96f21cca35acb6f0d692d5e5b686b496ab2dc435a4b0596d61ad2581cb690d691a265b0868896032d943444aff96be1a2257ecb670d112bd65b186888cdb2d743364af396ae19b2578cb550cd912f658284bc95df2bfc25e4aed960612f2575cb0109792ba657e84bc88c72bd42314ae795e6118a572caf108c52b76577846288732bb421c4a4195ca10e251fcaeb087128f65748438946f2b9c21c442195ba1082068ca4101a128d651f80d0946728f40684053946e014a517ca3500a528ae5198052944728bc02940279456009a50fca1f004d282e5118026800f282c0034e5f814e044c16b8cb320190e9e00683a69137226c72f505f8bea417a826c7f120993f867f084e687eb21ec1fa4b5393e22d4a86ec9f11375266e211899aa15f051c8574cb993e232e2794c3491e513ae645f8eb889df27c42774e83880e3a0a01ec281007931963668c64a1b73d8484c5043881a410a7ccc0c91f314046808900c9fcf101c7f34edb880e3b6a7cac2d31f293e2e35d8f8a9ef31c9c7bc4497810e125a673c78b19cd3cde21f8f369b1f1bac6c74cf385b233ca6acc6eb1ab132ae27b8caaa17327ec85c509f93ea427a84dc9f521353cbe2068f2ea0970b94825500f882a403a7ffc4151ffd3fe62048ff89dab102476a4adf88122b7a7e1c4111f853f165018fc49f730b547dc4fb785aa3eda7d6c9f91f5939ce2098e7299ab27f466a4df793f637da1a0c51f0681395e2098e569b57048c6d54dbd82fa36f2742c4091d0943664fb8cac9bd30b4c6f44601884618026ddc1111b75344e1798d12998f27dc6634c5f8816317a760c0211d8136e63648db8a1af144c20050d58cbe19843d885aaa1a7029c08a8cb29dd71ecc7754f838ef21e1c7c150d194be328a867c177001d3b8608b8ee0a19b074c33850cb8ed619c2864c1f30595431e289817d080543160b9800ea1871a2c3b950c1933e275285fc5f70cbd42f6522844d1d3542ee47789a6a1730bcc3818c3ca16f254c1bb50b586520dd2859c2f32112378c37b87a30fc9132e3d28935099542c659a85f0a15f1e243b750ad8ace19c2855ca011f6142a649b89e69c9739947258228a14f01540bf800b015d429620180dd075d428e17d8376a14307943c282aaa13f426484ec4e314fd426e27184d714fe31ec2a350998a8e425e26b8deaa12b09a41c050938dd63b42848c38500d20632812c6a10ce13cbe7979024a11f158c4c78c01161d423635c85cca11738844af50898e063daa843c6cd0dce30f2842c6cd0dce1f92841c5990419420650085cea0ff28043f3507d8d9a1bac3f3507b80fa0bf45614e5f8a9a2e8c72f8616a0f3151c21d84f3084e12b283bc1b504f941d62c085bea0e7185c722ce450b8141c63c48e8ea0df291424885110a8d41b63f2876120d71e943384fd9897e3f642935069845208ac0f181e1036e06d463f4de78c26379c30b4a75935626bc4bd89791d62257c5ff8b0d14ea399411481e31d35419e48b895ea0cb418408f81151282418e65981aea0c306c40d681611965417e32784caa0bb378c311505b8126341c2e3800f022a188a82cc7e30fce415e35b87bca0ab0e241e050538dce41467cb8194a09f145480f89e708060374267c4cf075d41361a2837f070a0ecc18d8e86a097409426a8dea9ec314342838f60a0931c0c3f35047828e1e2481a504587fa03740c05043894a02b41a283849663300c598504189820eba81fc6e70f9940f61aa8ed0a0771b9c3b7503982ea003a81bc09506860e1281ac74920671f24818c35503213b661c78979116e275c76c83e6a05f17dc52f502d8ad61732506c7ef0b2a28345cf502b8b2a0cf45918b8b155540a67cf9027865a0ca46e250259e56151a811c57b0b9940863a487cca03f14541fe4b15978a2c527ccc147027e3e642f9501d8106065280dc6bf0b55406635b8716a02f135413350158d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x30ec645520792c23ac44af5205836a01fc1155203871a03c41e1520191da1d4c4d751ff91fa15948fecb1717c147ee1218cb6a3f3218c1e151f7890e47d60db822aa3e724944ec51f18cde1eea8f7c8e912e147b6670837ca3d700240058184a3d30bbc65981b0a3cf35743a2873916b1479617e83c6a12b10f484a51e391d2327a8f0c7ad0fc5477e2cb91dd96462fba8edd19707a147666c88bf1124d2fa6895802d17d13d467a883d0a3af21a44d551d5811208a41ba845d065a249a8e9c1b1035a058456651d185fa0dda24ec237093a07728e7cde30f4a473637b87e4a397225c47151c9927a0bb483751c7927a42228e2c0871e31470e59c8abca383141c70e4c39990a46fc645897b187146fe50d8b3b0be146f65bf858d141d46ee56f91b9892237e28dbc6cd0dd246d62548d44a36714546548400a36327e426b8f63185a46be4968a5aa35b14546548402a35741243f187e70f4a1a3419251a98ace280433887a50fb9469e04286ed2335469642b8d2487eb100c1fa83faa347017c02e8478a3433d8c49689f514b53c9e02c8f26a33f17448cec00f0b4219c28cdc8550b8144ae02a912aa3330fec200883511a1375e034809301221ba46eb5197910217fa8cac855010a3c628c9c5991c5a1adc2e7519195aa0f9243ad15117de322c4938889071e257c4f58874a2a322bc4548c8a974f215c3758083174e05148a887851cfd463e6708f62a31b1d1c39d866ca31721548c04f3b92c2255c2408f3aa31315a4310518782f6025c2ce8ffaa30b020c7ba9092a3070024006812ca3034574747517f801200340968169012206ba8bec11f022a003a8bdc17b0686100a51ec2fb036e120c51e8ab306ed45e647091779cfa45d65658bd6a2e7138c26b8429125a30b44ff8a5b22a71bf48a9515589ae30b42718a7f16a61bf48aa51719192230c3fb516f96b62fbc4924027836a0bf4013516d85520aac121824503c631fa8b5c9f509c6135c4da89e5085145a65888b1ca2cf01a4044916585de06c28b1cab115a12d9e44982ff16cd45860b48163001d457e3e4915d9a0223928adcc851436322c4c1866ca2af417c5d4ca010fb926664dd84c513312e9e5d384891752201c8ab8bd5156a23941ba8861104e45664608b7f1781455e5398e9f1a5208a40c9829f1d1d45562548b5322a71c24338515190ae05140418ba709121bac5d48e7f032644844308c73100e1dfc52888af1a4e322c115868116b5453e3c587c89753020c5d4514d8d06159238ec5730aea19c438e87f7126a1b2c6e9846f0409452e4ff84a71a1943f631385f72216417c71890fd21bd308632d86630bee38c461051498ce2451e3b4900ca28b14545a9514392561ebc63e51419096210450a513f911244f645488e2a277129c4ff8a5b1e2a351489a88ff08ea20e41ac8ec9001209a41c35139832a064c07680f9027e357289bc9f91ce5405e80b828ca26b3cdc6a25133940632bc898c7e721ca1f92897cc910b062c6a896c16902c61894895c02f001d44a60d681b102d2058c893cd07001d440631391011b9544963748d3f11b9448e0d681b102c62b32890c145223f239488ecea10325446e3d1864d0ce21a3431050ef8c9216648774b5f95162d7a88cc70b14061f7288bc7a30c9a43ba88ace9718262d6c5ff8ae1090e06dc21c5113911e23ac5b3c8df16ce2f3a888c6491e01443e30c9102a21b03dc0da818b1fae09f2885c627220244263138c5d0bee2804651510783721b94476868914da088a882c00f0fee1af441a8066a2071efc2e451018c9a192443c862918aa15a42b385c700ae1fdc33888310d9531ae5018c6aa1ff215442c90fb894e0e1a878d0f121f643f432d85991bc6189c31080d3006a003a87ed0fb0c96280462b85cea1f7018487b50f18f46193c87850f98ace188287bca010ba143d627d8aeca1e7280c42a88e6a10342042ce859921e203640078a0119b543c66f190efa15a1882840c65f0c364202576c24512fa2bb2876c6d921d724544af430596b62d6464583051ab943a61488220a1cf189c33090e58f46378a871cde321c319c42b98628a1bf417c33186610b3a16642fb800f1bc6418e2b58628a0bf1e8c6f18671201b159c3144ffb8cbe3f8630d8d6d0b9d04a608c8129001d3d4e01d8f529be31a343144c218c96193c6108c570b9935b63838ffa8df7301c3258c150ce21bec2e84c2180be16746108c358ad21732610c5f50fee17442e6883d0ace1aec3384c158ace1c1c2e7434d88060d346fc4c078c4a189c2b38772980b0bbc8314c038e9a1ba43e68b91172a31dc6878d3717f309f44d781b717d71a1c6f04be987a2189426985f507612f76177900297b7393c2a34bb7959a003c42c8d06976b2edc5da4bd383b219c25e2c9f9177f374c5ddc92d1bf12ee60bd840300ca198a5dbc74d112e03f40ca8a4f04a63a7c6878b9517aa26bc3e6894f11cd2ed63a6889701fa065452782531d3e31dc6878b9517aa09f44d787cd0cf610dc6f04bb189be368a5d7c5f717552eb63828f7a9757189c330865f0d7e432a5d3c6eb10ae12244738bd717aa39c41ff8ba697531bac42b848906ee2ad45398e9f174f34a41148193053e1f2a1d3c055074d2e7e328905e973b1fc47f043f588120fd24cdc93d1335132e3fa84ca971727dc6b6403d8506) (ReplayFast.packedGroup 6 0x4e9e4f5895ea74b00a405753a39cc204e464050eb8daa43aa9d0c8ed0dc22582190c44106414e7e32f861b22054e7617c8816a7374d642e953998e0608f29cbc57d122a190c4ec8b4f18514e169c28ae0a117213c84553959c4622ec64553658c3a4d929c9cb5b181a2632428c85105fe203a9c8c62b0d6e0b2a9c7c07b1ab94e3603182ca91170e3c44583c2a6bb22dc9ae4f759eea1f2a9c5c8ed0d114e2617f83c6a70f021c8295385871a32129c1c2f31ff138ee1798e3aa7031c3405685d0a6ff2b641978e36a6fb10fc486537b8ace174a9bcc007072e2b6a9bbc97910ce26aa9bac4c101c209929b9c5690b914d66386856726b14dc63bc87dea6af15c49ab536f9bca29129b6cdef0fc5329e7798ace83cf286c0f38d90909f213c653536b8b0235729b4cdef0cc14d761c7888b12f22dc2264c2c5059613249ae536787020e1c2338358a6cb1c0c3d553638c46196c2b98faea6c305243cc85030c82190c1f48eab05521cbc066857f0b0211742f8833d143a2cea9afc97913554d76162865d04c94d6616d9358a6b7245437853599f6a1f7a92fd25f06794d5e31490f18c4203642ff5081a1e2420486f53558e1a1f9a9a9c0691d12020c7b582f30eca378c3ae8d7f093b1b0c35f849d0ad6173a9a8c2e11afe1e9c6f1907e945342bc292840107fa04dc1938a2903254d3693f934326994d2e9a7934b00da01e450d534f81da04f40c8534da5ee1dec336534b832a064c07680f90286286a9a4c17d1df9420e36685cf046e34c4841534782fa3bea9a2c137028a3bea9a1c6dd0f994d063d08b8795e62e1a8c3d18702514cfe200805f07f94cf6005800d015d4cee2b5903982f640e299cc97b13a14cde7108958a66b1de43c5817d0cc14cce162933185961324132532f81d20642996c97d15dd4cae0568ff2a65318943249102a64f39c457e5325890a0d9c6ec83bd071a3572991c50313b14c866b7862083d728544ea81eb1bb1275650a8e5d1bb2245c4ea53119a864c4298fc37706ea0bfc756531d938e376498dc8ef13514c6654a8c28849b28546458b59049a32126e2c8ef1b894c5e56c8a5903954c564d489c312ad4c4e36e8b58a623345c1f389d7071225dc441530f935223b45ac530d85fa0bec63f530b91d622744d74d0981fa1d341e183c704fa26bc1c7843510161a1c6845309826e05149478662a60f167488153058b3219246b79188a607286c8c687cca6030fa497fcad315254bf6144828b0c4d4bee36e87c6a5f311142208816a5ef1f243e586d124fd40ce07e9032846308c411685d296df2dbc60c52f597261f32979c8471cb940ce3a69032a5e3166433852ef8f6238b2976c2c50a6a0b32975c6eb20a14ba671886490b994b9e2b491890c52444688885f71c614b964cb8cfca5c733841bf52e19b8e368a96fc0f719094b76492897913a14b6e4bd920f100626a296cc8fb134d4b5e90a85f0a5ab15fc2c08c8b05fe0ddc1b98451067d4b4e17f8372a5a3389c64880010b022c3c6e452cf94c607b28fac48323e94b365128b3aa597371c0b88400a59331bc4b64ecd8fe2296c7668d44a58f1df43e452798f9649e43e64c838f12190c64185b30f893b36409892d1d994b16236847125873cdc4b64d699ad217c2960c92d1ec54afe1e58380a57b0e9470952bb803e361a28ec51d0a4610a295cc24304f1361e6c3810e9d2b13d474a8a7ea493257c92485bea56f497c19f52b595622942959caa116314ac64be89a8a55f11346fc4dd59b9237540c952ad943a0cfa955c23f197e1af410652a9867e159458b8aaaa54f3384201529b91de4a6a952cf2d07094a8e1c281711c254a8609b818ca53f1e240a390310f954a7619e83e49c4b389415282ab048a141294dc48512c1320e32183e50afa0e346415299871e285294bc1f314894a560fa87b105954a4e2ba800ea52307c4007528f8f6219c2946c22903be0b32945d0992513143c7b1528786320dfa93ec0dd01be49f455652858a921892941c8ef12fa25e46e252819de60f1a93fc7450e7219b293ec6250c4e1a4c7a9527b83de088a93cc7450e721e0c3365277871e0f9293ac809229949ce51385bea4e31594937cb1516b149b61a18177080549ae3c1877d15c549a616584c90589499e0768c84a4cb362c31e52639bb22a741884fcb827603b41c68fcb032149860038e37163a2c3c2cb87e9122645344ab525f800e2a9292ecfeb12c2322c92dcb17229949662be8dc28bf317e400752578e6a188292ac1370321494e40c8c48a4a31d14927c78516b549360768190a49717dc33052498d5e249a923c2dd248149160328384a48719bc2d651f993ae47e44ec52419c7a024c683917d183e06b291fc7350c5148f66568de30dea1e9c3f2523b8f0e1f2a91cc10320ed48de1c38317183d48d616881aca46713341d750d385ae434c71e4f098e763c22918c1b90e8e09f2917c73b16b53bfe39c8efea45b25f44ea522b8ad218925bec25716fa29e2914c1ab19b62502913c45d03d948961828376a44725f44eb51f99c4221c48fc5221836206b490fcd071281127624e823ca43b095c2ca8b2114f5486e7308b58a4330bc48305217829a485612182a8a4271e8c6f1911aa4231f8c30e8ceca41f1d0477f520da256188a905c2f1011e06ba904c1b90ea609f261dcb5b1c42)) (q (ReplayFast.packedGroup 6 0x3794274851329d2077c234820103e6382c66484110fc203f404186cd203a29446938229091232baa75d3f716b64b5655592d4a9d30b8427484d70a26539e1658e6702e209926f2c40d1bc9539666487e0a9c733cc73b54e1a9b639daa6fca8b17ad5376120885729b60b2ca6e8779251e4f24383823d1c2201a40d98195149e31dc13954dd91624e4478c80690479536e09b817d294f22c475254a5a5420b2a713c4890dd6020c80e92b525d65294a538a510d5a1c7c22e804d1c4e349c340822aa9b3144c78d94a511461de47c194d782fa0b2a917c0fd010640741298e9f172a2f54a6794d129aa535c645949b245d535e45588431e31535644994d3909a239aa68c8a51112238aa67c7470dbe1f32917c0fd203a094c5ca80831eea1f2436986df245d533623a88390d822352a65c96d1ba623fc65454c985c237bc16454c7914622c40be8404a98b229444488e09c3308a4701845d009a3862a61c6c10d920b2aa60c70512023512a5fc705120225aa965c1b90ac50eb62138425001a05c41d692cb1e3a0feaa5ec191032a01040ae80772977283c5254c8d8f0e22c4747918117362e54424883f07fe34dc0c88195269e238c0208077190a3232a5cc83f191952de2ce800ea5cf094c5ca87cd0e6a1d2c97354b5826e05f40c8878704a652ce5ca8e8ea96301a478c54af87f60ff409b88a31d49528616c85132942215c45192b5064e0ff2a56c6c7041552ae0358077190952a61fd8f1d21ad529e04186eb032a08a46938a50a94b020ca51c6eb1ee948ce0709232a56b12240418375256a0652a50c2d905ba020c42b8f1905b93a4642a8e90a93f04dc4678402a93b165c2df549b8efa1e0c5ad43f387e60e02867c6dd190133ce0b890ce851729141458cf2a93307c4033549780da3212a4acab315c9523ea478ae0a927325c58b85630c2d524685a93fca91f2c5c2b1548d9f3e3762231c32908c5522e2ce80990ba15226345871695bb11fc194891715b915b62b685c8a90f36243204a1394260aaa91ec2df2479521637a94838fca1b0466c548181ee41da82cc7e30fce41643468fb4a8ff0bc438187e4a8fb0bc465987030fbe193c0d4547b81e24ae2a3cceb5263e03c49f7535585ce4d52a3bc2d51f6e1f8c37f8fb4a8eb01740075473a74243aca38d41916b147363d382db239943160bc90c4a8df44ac2e4546d83160ddc07580f7100e3ab2a35d1a90c51478617091e0a8331d043c89418a6db0b849b653c78a4a4f1aa34c517278d519e0d481cf22c1519663b8276a8c70dd41bb832d05fe322a8eec59723ba249aa30c687086e3632a2fce6d15c2154c5ad545d8046357aa2dc1b51ab9148e29184dca8b324a43fb54579b6251569e08670a8a71dec39d87c4a8a314746e9544f8baa188aa26c0ed1435512e17d842f06ed51264828670a88f23b462554458d8e1af42e4508da11a174a16bcc1f01520b5c0d4544381d6286c8c687c90f9a1dec36e866ca883020c3758c72a87f286c9a6543d8c4a191c2e4543b9c0a1b044f3543986520dc2a1bc19501f23212a1ac15506560fa2a19c1b7196e35744c28dd8a86315dc312542f836e06d46c88ae10cda179464250318e6a1db43e480fd206150b63628a5aa8574d2c97b54298af6190aa13c06f0282064a762ced71d89449e0499126a84b13847ae542383de389c53181bb000d50864b08377273b23a49ce52939672322a2d4d2930ce215cc2b885a9001d4cee312933b1755507e0bd800ea4e749cc5ca541d839e307aa0dc5a1012617425d7c163175d50664bd82470e65301e3c581451b2d2eae6038baa9b97372c3148c5d18aa016c2b385690fee0164338892f1079505e37c85990b92174430c912b0cbd50563b994138d2a205aa08c5f70c4a1a4c33850bf82ea42faa07c2e303515036947816d0cc5502e03480891b5950261a4893b10794a4e2d285a725261fda2fcc59f0b4217e43fb5407983e07c416b82c4a80b1bac0548ec483ff07fc165530982924c22a01c9eb240d4cb627c838b265922764be897b15c52146475889d10a150062cc86630cb6037c0bf861900aa17329ffc4f924454ff61bb837506564c32868cd6d21a14fee4808670a7f34f8c3b193d90fce46ac34786211376036443e85fea7ef15f436b85bea7eb091427b82a8a7e7378c3e893f19256374a9f7c88b1cc2370a9f6d07f1afe4fae3d28de2a7d315fc5a353e79226245c19f4b11962215929f2c2f907051f666f187d9277d4f8e86c8de30f4a1bd43f253e1995e1f729efc243237d4f762b3890ea7b701ec64253d9a0921f8c3f387a506494f5e47589a6a7ab1e945008f9ca1e315a487853d38ec641fa88dc763187a446c3f153d185f612141bb53cf828204ec6ae5213a262484c908d1310fc6484435c8de2a75735bc9d553cd865a45ba9e5c9eb11d225829e4c0870dce3dd2484c92b125a19c44848428a2db0aac0f0916c86a70d4c41e53c78f66374a9e2c59523ba2492715c1df1c554f0e1148223085e06d46c88ae10cda162c6425169a2d2165a9e0c6fd277f24ac52d50b588fe42d29dec4d104c94eee16c8f5d085207cc31553b983e63d8a9dbcc910b0a38da9dac0d302fd4ece37e8670a7631ecc33853af8ad2440a9d6c7bf0ba522f645e832d0c820f9406785f09a6308dc698820ca7574d5c33853a99222) (ReplayFast.packedGroup 6 0x38dc2188a43021554ae09182ef1b56058c8b081cf047e32fc35e90cb202d5476043847b2a32105ca8e8410aa533adc0f88eaeaa4f17540735525818e1e2c0038a4902b1548e9c283beaa4310c44d7551d9132329c1b38075010229142268cdd179a3bcc687951c9b7f0e346df551385de544a2d9c74d112e239c5e68bcb17aa3bcc6878d891a2e34a41e383bf135e26ac078843110e212e46428c0d157a2b841d0844f08aa22d46ce898f0ef61cb43e185b30c75547e2178e6caa3b22641e383bf02124e1427484310e9226ba085c4e9112e0f1c4d78749021509561f4825511c9546e3a487c2aa33022404382ef0a8e01a48b381af051235c423782bd00ba110c9554289997e08f43488443006207741444ca788f6329c0448069010e4e661779398994f02243818ca6aa2f45d41df55138822436aa74c08700ea02041e383bf01d24e142089166994f022404382ef00d211ec11f94e903ae329ca785511916a542e44c81092a222382a78d50b0fc935c66b88546994f022404382ef00d211ec11f94e90062075c1b0836700ea02044fd893d140611fc242950d194e459aa74c089010e0bbc034847b047e01d404094f1183e110c0f8800f03e611ec7ae842904be0b247da869d29d2280c77454e988fe1214a7454f18112021c177806908f608fca8994f1090a280c7b587e50d2e542a6b8c46f1ae1545623b8a5aaa27022404382ef00d211ec11f844d08fe280c221842909aa077434b8f6aaa2345d41e354f18112021c177806908f608fc22194f0994f104420b93851166140c44b8ca7077d53c6044808705de01a423d823f06c20d9c03a80812a22074ca788670aa230bbc23d823f03ba19bc34b91c70fbe1ef48b081a9035e03a42088417270a22cc28183bd194f329c1f1550f8daa15f448a8b02a9d307cc0f894e884c3003c13081f0aa1b07d4338550b8d8619c2a72c9fd29c954265a18bd49ecf39b413b4eed8e1e27f47b38eed0fc9541e458915ea017044c805550582da0b22a81c1f1276732fc11e869127654e161c59384aa03074c384823e98ff12dc0658c7ea9ff26aca7ecac7183153c60fc81fb29e153ee3c286cf0f8953e63bf8b5aa9e71f343e486a30db61dfc6c654f183a2073ca74c429001e12bc05d8c7ea9cf20941bb837308a201442cb88b5067d538e39a8c2f1a09538638f867d0cd953764f993ed27b34f6486c41ff8f6607faa6dc8730be6470c1d054d98f163b4436887c929971cdc33654b58ef20aaaa57c1391ab94be644c88e2a5cf0e245e68ef307854a8e4f3943b127d3b9609b80ff1ceb3a8c4734de5888204a41e883a51a2a003c3fb857525f10ac645988b102f90abe28984e709ae3d8c27184e929d20abc4ff89f50a7614fc2a082b102d61c6c42b8de503e639dc1328e2781aa06b26f2c16b1bca11cc73b82cb0ef209940708ccf2301379620183fb114621ec9198ce723011c6e0b58ce108060fec43d83af01ae06b2158c51301fa0ac43758e27296a3234670840307f6228c3db8cd3232a4b9c1d780bb29790ac628981f3056233841a092a30a26100c1fd8e7729864eec6699232856303f442b94dd29c10abe2748f6309ae139c289871b055e0b646f581f3047a3db470893c900d206cc07e8195149e31dc139824129c50abe38d94e909d2139c157840d082214dc91780fd1c4e4682157d4e909d21c6c7b184e70a2639d407e8de50a720ac42398477055e0fec1c48a5b1c4e0e141bf806905f206547e483bc8563139c7b194e909d239d407e8de50a721c6c27184d70a260ac4772922f23413b9667091348563389c67082b110aa0ecc1c2837f0fe601a47188815032a4bac0b88a4f0e6a0fec77994e6856352bc772817107ee536c15883af10fe3812772c403114621ec8c092331dc9379673a85131bca151c6f9846b08d2536273ac51302d60b749e4846708d2100c1fd8e77197721ec919471ba9d213a42718f6309ae139c289871b08d208040f9847308ee19c4339868b0d1a4f2407e8cbb081a379415783fb080621eca738ac91d3e39d40ca4cbb81fa077c366922f0106407465e8a4f14a2094c74f8ef31a4e2ac411a8b9517aa08a424487bf299632eca7382bf0809539ea5083aea99721642df88a3119e2384a29888929d552861c480d701ca0f0c44c8622a793144c20882dd0a8d1c6e2748f6309ae144c38d816b08220b7473b94f30a8d1c6ea7484e91ec6139c28993c90a7a14e416c871b05621adc338868b0d1e5284670847907f6100c43d899913c152863bc80fd0d9a53c238dd3c905b214e429e94e909d2139c07e8f6309ae144c38d82cd04ca03841fd8ce108ea48bca5094ca8e371b3409b817d02e2539c67084790d761c6c3df892d010a53de3c3876e8e371c6ca7ace310709539e07e922f29ce24b4713c8571c4d539e23c83f91ba54f2627484d70a26539c7b18de529d213a427380fd0d9a1de49e494f181063dd29e4c6b70ce21de46b693c90e1153be0348cbea9d313a47b184d709ce27eca7487ad1f6a37bc45894ef29ea03f4a7887030e02465437f54f585c2144c0b584111cee382ca79c26508ce03841fd54f1a9d21e9c66482e113f61f9aa77d4e91bde3ed43d68f6313f60b846f284e909ce144c23481f308ee382c20880fd203a3a7c5ea91a5195e53b6480896ea9d3139c7b189fb05c2))) (q (q (ReplayFast.packedGroup 6 0x1e2446755a9859e543416555a78da21f0aa7fc97d29fe3e7a2fdc6610cc617eca5b55a5a51e568e16081d91c2156862cc820aab3f198caced597251d566e2cd8356ab331d2444f861686430c8440b55978ba21a342e6559581fe1392ac9c00f1e1b297c7865591903a0dd2753c1731d4d563e6f782db0fc9563648a86ad13b1562e0048d0705a23adc0b681a8ab132d6458a85629f2f3e5c80e4a2f83c201c41958151145d561e9018f9f04b1561617c928086c30bbc1b04e4391d2390aac1ca012af755ec338558194be1c342e9557f88d62352abeccc90fb955ee16a87610fbd4b3696685f2aaf3158c5898a78aaef04042785575859e0a32ab9c5d1005e1722ab8c229053e064a171c0091d6e073c171828caadf1cdc5ac556d80da35726a9c1e303ca2b6c6a94b638db61b3c44e8ceb19ca2d8c5f3556b9caa492203ac07520e9559e2ce9566a8cf02a42ce85991a623adca335569a2c206a2ab3c5cd0ba21a3438b86b7041d55960388a1aaac709145ad8c0d131d321e7008c8711f5503e0748109281d5586570930d190a041c1e3555f81de3212aaec07901f60652aadc8ef12c14a9625292a4aab3129c952555799c20e12aaac10109c9554e04185ea9fef11f47fb5551a35e2912685c0cb096e342aaa7c0ad047916ce28085b2a95f04fca57554d827e01b46cb554b8cce152c52955498a9e1702aa3c13f2a8b01bc0c650039dfe400aaa1c44703b9550641d80650b5954fe0348386aa7b000c0029536a9b7033ca6d553b848a0a8aa9ccbbb14b554de95c8a1aaa671dfc3e4552f885e3632a96c24504f1549613a82950445547e0399068aa330a240d85517836251d60d780d3847e08f4069803128e9542e4518402aa0f06bc0d680931d6d53ce8948eb7012605a40d748b7916e388aa74c89f250552d617481ad02223012992c16322c2046c8f45283974626ac94189ae9ecf121c240821d1ecd400e4d7946104f93f4645d932297ef1bac5fb8e8e9f57129c9628f629e9324940f18455045136fe4d788e912d933de3a4874b09d1329e1748faa88df12a4708823f00ae35c4237820d088a3f42641c2ef0952151a519cc7719ed262613c951f04f917ae0a281928b6713ec57043d7913e548a1b0c16d035d092644b83c682170bbc6fc811d02260a240fb800e81e303c46538089010e0bbc1b6836700ea0204034810b082241948b381af02de05ac4a08789023604742d9874b2a0e27d2085cca70112021c177836d0216105c8018e5f22ce22d43c4812502421d2c8af410b81e20db41b3810b13ea27e444b847f090a239c5e68ef329d1042e0788ca70112021c177836d06c201d40408069116623945e68bd717963bcc5168d170492042c4ff8485270a0f8c1f284f9026e06a407493248217020403a808706c2329c459836d11ca2f5c5168bcb1a2e09240858bcd1a1e3bcc1b3889707ae54841df83c70e9236fa1ebc36729d1092622784551bfe0f8c6ce952513b1042e65380f106da22cc4728bd51a522f2c68b8bd7145a2f34779836106ce021c03a8081011201a412489ff08fe1b9c242938507c613d4784810a849323945e68d0f1de601a43a688970b6626ac90183bf097253ca085c8b305de27fc23f8485270a545c1f183bf07ca140c27c8889113204dc6c881a9181e1fbc8be898d122607c44e88779059503c66538089010e0bbc1b6836106ce01d4040806908f65464208841702160f5c3a3873b01e222cc47294b517aa0e346948d5d16b21b3c7a440f1994e042c1eb873b0e9a542c641808708f6546420b841101120db41b0836700ea020403482ef1ec611348b98485270a545ca5a88af1152454450a8b39190a302c6ec85eb01e2262412483bd158228cc1ef8ae8a96b54bc47243d79906021c23d9519082e1044044836d06ce01d404080692a5a54cc45188b30a52455444b88e7179a2f5c7798d0f152e0f1c1df89ab2a4203a41ec83d7270a25dc6d68453296a3812a99c36d2a662392a9ac16d22c205a40ea92aaaa67320c085808708f6546420b8411194e0224177836106ce01d404080692a5e0e341c594f2aa6345c432885750c4953ce0038a49190a2f546948bd7145a2f3463b82ef2a622b8422783e9026e05640d480e90f9253cc14c8274aa632f546948bd7145a2f3463b842f2a6204dc0b683e90f920a6c13b553185de06a4074827caa5f2f5c5168bcd1de60f9409b81a901d20ef2a96c10b010e11eca8c84170822329c1b6836700ea020423f8485270a545ca9688e517aa34a481f55179126545ca6a552d915222bc9c29151142a32146ec80f104920ef45648a8904f1542e085808708f6546420b8411194e0db41b38075010222643a581092a1654b45e68cdcaa5b22647798c970782185c1c6854d2a5732148a8551da6020aaa79ac42308de3cd2641c08100ea0d9c1b68ca7010e11eca8c8417021616cc208808905de01a47b19511190606a414481f722f9320e09b808100ea0d9c1b68ca7010e11eca8c8417021616cc7b18411116a2394226808708f6546420888b50216105c653808905de0d8403a808100d22f5c5e58bd5145a362469483e5270a121464181f32765042e043847b2a32105c2088ca701120bbc1b6836106ce01d404080692a3a048c0d481372a5622d44728bcd17ae3bcc6878a2d07d20f94227838d270a) (ReplayFast.packedGroup 6 0x43441f34bab916622d449e90b287eb03f41fa84e6889f3d0474343f587ea223c227874d0f922e5469b8b911a1e239c3fe89ae87eb113c3a687c9172a34dc5cd8a9707fe2e4468780f701d60fd40a293f503262eac47188b322a222a44578c85142a010c60582a5048e263c4d54bab81d203fc07580fd01ee113c1fa81450e9a1f245cd83ff0326570c0348a9727ea2e4468788851baa22cc45a9151115e321450a942700d6010c60582a505561bec12384fd1756263c6ec931b1b81375644295c300d21d343e48b95169a2e6c8af8dd526be1fbc321883f10823704a088bab0caa3c42ae1c0690e9a1f245c78d17172a34dc5a68b9b1146457c471888526be190c6ea87ef107e210440e8dc11fa2525e312856922e1375655f8a1b008a37529afc81f008e285a1fad49701fa0fd49af8c7b2bba3a129afc40709be57747a08b0787fa0f24aed43f5ab862c1ca4b80fd01fe113c07b80eb01d246e420384df1e8257743a687c9171e345c5ca8b4d17362a5c5c88d0f07ea0fec1e883191bf21edc85881370c82190c1fb8e2aa16322149af4e2ba37a42c21fbc97b1f4238ac4e843f5880e0fdc1d295db062e0fd400755db880e0dfaae1d49701fa101c07495c319520c64aee83d1074631ec1bf55c3a92e03f4aee8e8518f6101c7f3cd67203d2c1ea4b80fd089e1d343e48b9b152e2e4468788a32b8614545d8813709be5774aed88191fce2c1c8eb8b64abbb33846fc55db880e228c80f8e851a2a31ec94387f69fcf14547f383451d0a10a4226893708f2077c15282ab0966141222cc2a908b20a92aecc24704ed475e43091d6abaf302c6ec84312a4226a4430898eab8703dc07588a511561fbc50d813f01fe22c4451844f0e9a1f245cd83ff292e03f407495c30325573e18b837d2b930fc41e855c3827e1d343e48b9b152e01a4037804300d60aac27a84df0df6368aa4bc44f01fe03dc07e80eb01d25724974874d2b861f245c88b9b172a343c1ff8ab71a6e574ca4b954d1c6e286c54c834d114a22ac3f7434d8812574c3a685152b9e01a404380832bae215c47388610fde206445686fb26761004201834d0bee17d41d18357001e265c6b684750ad627bc32385ceabaf1c4425495d0ab9f14542048193026e100c19395d510ae573aaeac37506e610b41895497a2a2525c2f555d3909a223c47355d193f214546fc892d13ce25bc4bb88e91351573e4fc81930bd604dc28a84090802130468a8df9132e24b44f355cd89524f02a0fc65f217e507aae5c5990ba1572607580f7089e228c97495c38e9a1f248af8b951086213469b88e3110a1fbcaa68a1aa827051c0a288cea60723fc4b552e981fa139a868c873073d375654b8a2d27ea0f94433839e89db0aa422c81ec889f03fc07b80fd01d603a43c487850f1613b445195ab22e205143fc8dd525d2216404390d1032637745268a511a862ac41f4837306ea113c27b842d06262a746ec52e98ad21894314923f0bee192488794411ada297c2e74dd58f121e2c8b88dd51d9b15a431285f725d13756ad588a30f0a3754373885511ca2f5c5ea83ff1a52509c9814dd58f121e2c8b895ab04670c642099137094e27e41c382f706fe08cc76644ed8f161de407f80fd01d22e9c27686e709be29fc5e245b98326294474f8ab117aa0dcc1ba88e7085a201c18944ed81d203fc07e8ba70f161e143bf878901ee03ac276808700de06240038a1b190a2a9458e866d231a1f345cd8b95145a34dc6ea94130b72212c42087ef25ea4544471886707ca0f9c22bc457067916e63e68b95144e34dc2dc88e50aa2454497ac78b0a2a570a6eac5b50b2e209447244ed81d203fc07e8ba701ee03ac6ea92f509da57226eec82d00a23772276c78b0f0a1dfc3bc80f701fa03ac3a3874d04de46345ac89f1143652bc276804f0326293454682a309ea374c702892d132610a2ae4c7850f121f346398b95027e34dc0038b1d0b2e209442088e4a5eb1e2c3c2877f10aa57243a392f5207e31cc8cd8b95172652bc3418d3713d62fb46d955c996b252bc0c98a51046a27acae2919aab8f04dc0a28bb0ab8b21545ac8b5b162a35745f785650b0e202462555c38f161de45e24dd581d203fc07e80f7174e1e143bf8dd50e8e4bd42dd86850f9a31cc5c8829928c94bd611a92f49bab2d6458a94af1ba9504e81f86e710aa2e545c98d37144e27ac62985bf00de239c71b8007100a2c3c5f3914d1b65434604388590f0a1dfc2f58a511d3e08d45ea85bd0b7e1b6c5ad88e711ca20148a84ba78f121de4a0885f70bea2e9c8684c578cc6173c0bd8c56974f1e243bc94110bea17dc3c594131842198c5d38dc12256440aa09c789063f16742cc859b0b52003c33887f70c520c7ca0954118cb616742cc86250c4e15aca08800eab83171431252cf8bee17d48684c7f87d20f9c194832b18fe4de496782a2ab7f09f413c8247048609145ac81c30382376475695bd89fa0fa2addc8e511ce22d444c8408ab7322c43cc8642ab6f1a140118d8cab6b222445388e0a713224c9c455b38f5a1f8292cc57f24b145768ae87caa0c7047c83144eb8dd20224244822b09d61f2aad8d2710046007c13e82730e7656be122945ea4e339b4ad787470e7649c2ad7c27904ee06e42b28b0f15b238dc6488b1b0186261c5ae55ad80d216fc89355ab8f16)) (q (ReplayFast.packedGroup 6 0x2b8268ec491116a051420984e710be4c445dc93eb1a3a064c5268a8d1a8636241f49361064e29fc4968d2308f2378c0ef8627055621e443e8e069e7b104c0a28df9092227941e8831909a622d479e929d27d635ec68ec085186e34747b553eb916a051427384f50a0638ec49680851a46064c6f18a4d0c4e36242ea887910fa381c3205311916a104c5eb8bcb07fe2a5c5168d891ae64d840428e3aa53b22d40a28bb917ae0ffc5168d7307ca0c9c24b4f3d9bf2113445a81450fee206457588551772570c5eb8007145a2a9494e4aeb9bf212445ce49e589a637e445a841307120ea41e483b11e7a220443d862715d64fac4f24f6f862e0df25e8c88511c52ee642a8ba495d722d40a285030f3235ec9888069179643fc5d243a987120514209800b075231ec57582f31c76151c2818df91e6a01a46bd4aeb875231ec1c48413010a061c0c98a4d1a860f941e48a9d864e0df24a4c0ff07ea03dc07e80eb15d6215c4a48a9d17a23dbca368bb8abff0784afbc1b7044157b639a87dca8db020c47295532ba622bc5288ab12bd12ee642b8bd10912020c2048515177229445588375064e51b447295d3114622b43f7901f0806286c1d2803f030151b6041848906ea0c9ca364bb98a2a102449e8d730f52233c6e98bb928da11d441c8356a8db102428a88cf127a51b2ab6c56b0c453dbe2448083127a2f5c1ff8ab71ae60dd41938f6f08121454467946d9986407c7428d15132d3dbe244808317ae39c473283ff1ae62adc1ba8ddd06ee2f346878bd51d6a0514517832d1d5a51b418288eb0e8226ba5e8c93d05e642cc9c18147116a2f444724a9d87ea252449e80ff15d6215c07e8885153a122417990b32706051c7048bd197ae0ffc6ed93ec953b22145758857153a2ba65e88c18953b221454e874112fe26aa54ecaeb110a48043f6894910ae2a7420e88ef134e21a446f8bcf13d64a6c4ac86a716b62fbc4934a9d81fe22143f583f512922bac42b80f701fa2ba43508de31ede237c5eb8e71156e2a748e34fc7810e35ca7b7c93d10ae228c45388a90f5242cc28a80830db2374c732891114e62ff44af4ae995d603fc44292010fd60fd44a4893d10ae03dc07e80eb16b62d6454f8d5d062601b41bb8ab515623a7c5398bcf1ae6237c85991d703c257da4a4caeb10ae03dc07e80eb1ede2f345eb8bcb1a1e2a5c55b8d1715d21fac4428979114a480490789a711de4dfc48a894916b255b47e3537f93a2274c3cb95fc9f8f0dd41bb831315324dfc71b8c9109f604fc0268fc6953b020c244960106ee2a741894ae99ede2f3c4f58bd71ce20ffc5e68bcb01fe2bac1fa80f701fa03ac07495ed15d151ce5078a1b166a57fc3364ae99ae6215c0c985eb027e52bc5078c8515722cd41ce85ef28325804af8947308fe12147368ae10b6625f457455f1abe2297c2fb90df24561edab00c4891d6a5802af8d0f7221316646f19108abdb3dbc5e58d171b122f3468780ff15d60fd407b80eb01d201a4043818900da020c74482f32bda57c43cc8641187246fc447920eabe317442cc8de32be157b645188b121013dbe57588572c0657b40418f6eac07221445288deabdb03fc57591a510ae03dc07595ed141e286c6428d5d166a17bc7b784891d6a574c3f788ab1226237cb0190ed12b22d644ce88ef0f2250642d98c2313ad580e5fa8bff283239c4b00ce6516b151c655889eb06ea4f9c4ac4f6f87ea03fc07580fd01ee2bac42b94710e1a469485982f301d2417c7b755ed81fe03ac07e80f715d60fd407495ec9edf1f7c6f1875d1a25028e2b580a30b9d344e1798df909be14ec68981fb1edd57fe2f79418abfb2d6c2d955fb86262a843f755f784e208824dfc9cd137e272c4d382ab152e307286fc17521bd57c682f87deabdb04fc01f885728e24694ae988e50326228c45588b3149e29443f78c8b21be42046938ab115422ce458b817518aa57542f7856114be1cd40269419220e12247328b5aa8e3021cae988e5115622943f78c8b1542286c58b813f1bb616e45288051046a16f42df86770ac92bae07f83f501ee03f407580e9140657b4af88859010e57e485995f71bc651c445588a515d6574c3f78a1b0c4e00fc2fb90e3001d2baea3888a51166216404395f9179a2f5c69b83ff1ce2376c09f94af1b4a2baaa38cde310b2021cafc88e5179a2f5c5e58d3707fe39c455b8d171bb617ac09f94af1c6e001c54c8aa527c21de4338867315d61fb43f589792baa275c280833e95d7283c59a8ab9190a0e742f78aeb0dae51c2575cff723ea376473685b312fa2baaafcc8b11e2f3c5c6b955f7940657daaf8ca0326a65214af891191bc657de6a08df8abeb166488755f3a21e33b2af8c7792be21a843d18147116235cc5268e9f151a36245ea95b90c82239447195d3108622145068e2b03c23e82af7c70b140657bcaf8c7bd20bd57be3608a5a9a3b280c6f18d1d1bf152163858a0305e612a47b594851bc557b61fa80fd1c9e57ae6578a032a7157a658d8ead153257529dfca030e161f749df8de2abcf280c28a8df9125a374c67e88c5132d2e2e5c58de2abcb215c74b8958a6034c0415155e38ec6378c3ae8599121a30847719170abc3064caefcea111cd570e0379120a6372154995846d06b220ec9c050d1952a0a8a788c8b511c537560a288b51e4a) (ReplayFast.packedGroup 6 0xea4aee9383082603ac1e987d5089a143470387f710323594350893b08f2077c36186c70d7a26fc101838907f60ff409b88a30f6e1e643ee87351d9242c44398c19169a1902764c7ef157e0e724dfc3f52bda26fa60bc5811c9126fe1e980ff109203f41fa84e711d6223c4a483a90faa4e0c74d8c1713d6386c45188b11842571c37689bf12ad386e4478e9b183234dc5b7c84911b9080eaee93830a1a1fdc6b2893b08f21af436386c30406077c3508819089a104c7f487d509ce386c3ee85c928121cd42a488a30f6e441c0a387991cba375479490b116de3b2460e8c191822178c7388b4d1a2e56e44e8894b27853ca63f78c8b1b222d6c24381b7048e2a0a764c8852162344446e4e1ba70657742098e1b07f60ff43db8181030e0e1270dd5dd0826359a703c0fd09ce25241d495dd08264a1a6eac4fb048a434487a4b6f910a25e45b790b09af723b4937914c9acb37e42098bbf07920ff44188f291a43081c23c4bbf88260dfa3ead5dd09ce1f548dd95dd08260c6429c837e925f1e542be8e488fab14542098ca91d0a0ff468a87f7132e42a46fc43d381fa0fd42738949075257742098a03094e3b549c183d30a2a37e4269892d2bce348c23c87d50ce2081c71c805d23590f4e1d480fd07ea03a407f84e712920f4a43bcd650b790a4e14981e11cd61d0474e47d1940635046f143d394064e0c25395dd08260f4c1bf8385062a0c5c0588f4100aa0f241fd43d3894e280c3858d211a890ea607480ff01fa0fd4273894901ee03ac1d48bbf0fa20f4c4978877094e1c2c52d8d451a4211d441c94cd1d92381c2e84d21894e104c273837f087e0c6448795ef15d71d7488c492f9166140c0a287992bf22e9412a804517ae2f2c5078a97145a362455c93f51ba921de07480fd01fe0fd4273894909be03ac07b8bbf0fa20f4c45985030752051485990fd20be1cd46f1875d0d421bcc2cc890d18423b8c43b888f110a24bc47681b90dca4a742a4868916022b3c60d92b1133b0f9c1f4839f15722dfc19c8a0e925f221444788b30a062534516892f07d2013473594730f22308c711494d97fe30ac711879116b6388454f89d3061e26744be911509022562497c503152e28b415582a307ce1e441228e1a90ef0fd407f80e901fa139c4a480eb01ee0ea487e8de30d421cd45df90b30fa20f4c4598503028a237c5e68aeb1a1e01ac90090b128e50f4e1d4887709be29fc1e9487790ee39ca3e8cbbf01fe0fd407480eb01fa03dc2738949075224bc73987d110ef129c9df870b0fb21ea43d28a5b235224a47ce47d181d203fc07e83f509ce252407580f7075224bc6908bbf129a13d41e9ce7309be35ec1e987d128d50f4e27383d310ee24dc6fc48779ad6378ca3543d3a8020f4c43b887919fa4c6c31354019ba651ac98dcde3127237e2703c6c51bc61f742e186289a43228c45a87a9184216646f190fc929b03f41fa84e71292104c5df892f1c7639cc07580f7129a104c29c8d209af743f482f95e29a4305144718bd707fe28b42f583e900d20c9c1c2494d909220fc703492f977e03a407f80eb01fa03dc1fa84e712920ea4209850311662534447888509be24bc41f8b7f0fde2ae450d803f1af60bcc252931b0a8d24be4598503028a129c385948514b63514488892f13b230ac6138a2d1a6e0fa44108f3c925f1de43cc91191bc61d74a00892f121e1fcc469494d81fe22cc28180e901fa0fd42738bbf01d603dc4a483a9028a2534253870b290a296c6a2891111d258244ec87792232378c6908df8ac13308c6158d0f152e4fac4d756018f2e079498cc9d926320aaa4a6c8b30a06253448a879713b251b6b028c26929b03fc424883f1166140c07e83f509ce2efc07580f728da29cc54a9601129a4804b03cc192c0b34dc47156018a0603f41fa84e7177e03ac07b81451846343c988873527d642224a6c849107e397471189d30f321e444a5894d21662d64725953b80d63572a36cc291836480472e89a7128a274a9f5c74104de1d4c73582a2a6c339ac1145311a40239a285dd0fd20be378c3eb85990b92174430c8e3101ba38b25dfcbbf01fe0fd449e88b3140603a407580fd01ee139c4a48df90a76150485d88e4a53b38cc31285f50fed42ee45985030752104c273883f1092366c79ec8e31c0f22145bf87ef157235ec50d4d9b815a4cac3868473047935ee0a2806b03c2064c6bd8a4d073e2a34a9d4d1d957637625dfc53b01fa0fd42738949127a140c5eb8145116628b41f4832707fe104c6cd838495d72f5c54b8e71179a343c900920f1cd60a8c575801b09020882575cbd7152e2f3468782a3055609bc3cb8e9a93cb0a8c1558247048a304c74b89c08753051420983a9140624f442a850311660954472832717ae0ffc2f58069010a3fca1d4c1450826139c4f290b3010a064c5268a511d3e350c11a8bd515d6129c68e83a90a06238c4728d7b07d2223c442884107120c9c3f783d1070a286c18b803f01610ea668e84130f522efc8b888c306320f441d48f50977f2efc7394d1d914622cc73987a9177f14ac5df4aeb810a215437691a711ca239c2df8549114622cc447857b0c4a454480385f7190a00fc0bf49e58826139c45a8df909be134c22689e507a20c6479e8d1d0fee2bac42a8bb92b862f349888c851a1e22141cc88712176))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72a149c0eb01ee321407480ff01fa0fd42738949075206243ea806f1432080c49e83d3129a2ca4593839d18ee23bc47681cb05261584aec8b5a852724543cb8292929b1f548cd85490c52162e3ae858a873b03f41fa84e71292104c1d495dd07a6062438c8203127a2ca45138d0f17f6255c48a839d0ac227023eac4a505e6577420980ad0e1a0df411e823f062e37e40fd95430d36378c314471990aa4caa2c6c6f71a25162e6f187d71a250e7607580f7190a04fc07480ff01fa0fd4273894903121294101893d07a60ea4aee8911122e2454489839d151e2a34687856121623a6c44784df1d9228547a08df908f207ec6f18dd51bb223bc4d48e5d03860c3457f45618e821d4c5ad439d87a60fd4101893d122a245c48880eb01ee321409f80e901fe03f42738949031212941d495dd05560a9427a84fb1386091c00d826f1d2e2d6c6fc89a908f2306c0fd8b011bc60c362a4862885271a845818de3061906261fa8203127a0f4c07f80fd01d2139c4a480f701d60a4c35089150f2e1b640f28de30312321409f806b073a2a4415582a50a02006c2af8a6b061a2c0a1cec6a11bc62c14186c58b0b0a43f20c4c29303ca0f4c36c83f5040624f43cb891501fa139c07b80eb03122a3c5488a951a1e349c4f58b0518520c341128e6512b6257c13888eb21624d7a186c487128e16cc9164189852607941e986d907ea080c49e879701fa139c4a483a92bba104c186826f04e20a941538137028e062427a84fb0b6647045d883fb128e23bc63d87b7074a3acc18c8e90861b0a4c0f283d30db20fd4101893d0f2e245433580fd09ce1c6400d8245128e08945368a731a1e2ff4858895b240e23ac49d429387ea080c49e80ff01fa139c1e9894901ee03ac18682930cd21d4c47681b90dca0e7454f856103c2078c2c690b1135226bc4be888f128e2b84645830f107e29045fa92068b1b1b940dc8c1d18362a2c7388b0104ee0914736855f128e10e4406858c8ac31b940dc87530ac201ac3ea8c1d151639c47b382248fab1b9447689a9135e25f444789470b1a4c9c11245618dca06e44768753044629b463b8d0f04ee42c44d78245111e251c645883f1d690e7637281b911da1d4c58b8c85027e01ac0f09107044629b45398d0f17fa26bc44785611bf22154226931513c90a4e18683f5040624f407b80eb073a1e441238293190a04fc1fbc1e105490a4e07f80fd07ea139c101893d073a25ec123879107ee0c341e980f701d61c640f081e3141e2cd43ea82a909f616cc14988ef1512306c4d447d592f6091c3c881470faa0a7461189d7114a22ac2f78c8b16ba304496d471987ea080c49e83d3054e0a9427d85b30312251c0db8a82873b0fdc18683f5040624f41e983a901fa139c4a480f701d639ac5ad8b59295e3574035894d073a30745458e7104ee08841228946873b2d646ae8b5b157a2a7c73590b1073a37544a3822114e61c6428085b31d363a5c447830f147d253600d81b70b660a8a4a3c481090e2b8238cce7114e642c438c8e9b135e26ac48b848115ce23ac19d8e5c8e33223c64588ab107e25321fbc30d07ea080c49e80fd09ce0f4c4a480f701d61d0413782711cd62d6c5ac8a9f295e35749f582a500d614044e484fb0b663a5c243822114da343c52089a7111e0c3a186c3f5040624f407f80fd09ce0f4c1d4894901ee03ac5478a911a1e349c38c87d507ee1e447358b59061a35744428979216201ac4d382710446254c11047d59a1e051c09f94af28e62d643a090b087ef03fc07580f701d203f41fa84e707a61c6454a8c291522349c5478d0f040624f41d4894907ee39ac5ac830d1aba22144528979216201ac4e889a704e2251c11147199522349c5478d0f18ee2a5c3a988ed03721b949008afd04ee223c2c6822303c6157a2c6c08500d636142b0455f844647dc0f08e6c861b2a446938e6b16b632445ac8abd161e35741ce806b1baa0c3457084872bed0c3654f8a911a4e2a5420e8501122e1204573833b061a41a464586ed111e23ac424855f16d10fde54a8c291526094c5478d0f127a139caee84130cd225ec3a0941921624b6c26f8f410b1a388c28083f68b1b228c45883fd0326021485d43f79c46274461c84fb122601ac0f08f28840703fc07480fd07ea139c1e989490752577420980f701d646ec9c187d50406217c3fa8d151bf214e4295844d07f60ff409b88a319a621e43cc87190d42189c39a83f71c362a4c54a8b4d185256e479291bd1c5630e455c866900d607842c6839d1baa3ca21fbc0e901fe0fd407e84e712920ea48dd82031a2a104caee852b07fa21e4312854907a64e0c07580f70faa1fd46fc853907f61c643508cd30f32228c09b844d07a20be442f83f7111e26fc334824705520a9427d81e10526321454285b311de121c0db8a36937f1e644df875311da06e43728689169256e47158f24937f39ac71082a5048a2d6c88a893b907e322a38cc71908f21b0e8d1820687ef03fc07580fd01ee0fd4273894907520f4c3ea82031a2a104caee91bb0a560ff4669879911460fec09b8df9089a14e43fa885f27060fdc900920f1cd60a9413789af1d3623bc3508e6d0e3200fc69043f78f3230646088b4d1a6e345cadc8f2511ba0fdc4248e2a840703f42738949075246ec29c80fd1bf203f41fa84e71292) (ReplayFast.packedGroup 6 0xaac71481e103ca078c334925f109a09326e7c0b91166140c0a29101149a350c1f38dcf09e1441e3bc87e2a203207405c818913fa35042f58069010a55dc3b38ca0a1a302e44598503028a43441f38ad51d3e064407684f0a1a30e3405c84e6a1771c2c88c87351992183c2cc85490b9142a60dc81b715c53d9e70185bf16ca2c742cb4f579166239279ec76313fa1c2c3ee87a31f5e159c88194c1297e3ca62cd957e9db717d43104ec9a1de42025d9c6210b920364a5b485d96ca2ecc42e4c378e1604a42ce8bad0ba217247d78e150c3633b205ccd4103762074459814511ca238c3fd8895110a225c6f28765025602e452681910bd601a40428c3700d6361c2e98cdb0176159c8cf40b9837622cc2818145151a350c1f383e910422d943f78aa51c0e032c05c8eb388ba0a8a703c3e907ce286c4ce804d096e0a8a05cc8210a06051400280b9067a1e6442c8a389bcb22cc4718897110a23943fd81bb0a0605140c48191149e293463b8d4307ce0fa44108c8b1e7a02e406587970ac209e26eac9011f5d350640e82f3095220745018d4103121c3c2818145032229345468dd51bca381c70bc69d1a89381e2548a030e1e384469681df08ee0aac4b787790d2a1f826f2cde51c22110c7b84de5903a53c26eac66f0952280c3878a5b1dd21b242228f709a8320746ea8671140635045224dd583a60b9c3878a0309522914a8a8e108f7b19bc3de4dcb9d42063a6c9c8e32a12185a6b2c79104ad348670b833c99b31f7c66c8fae9a273ebc3ef4cd98ce61bfc9b88e2298db1d9444b812b07513196123879105512da648a9600837720744598503028a2efc5268a511d3e2a346a18bd507ce0fa45b487790f2e1e4463682a311c6219c22e8d270002239441087fb142a2d945328b59154a07b419e807703760d8c1af88570456319433b8a030fca282c0c482ec98db2da43c88797116605142818bbf149a350c1f483e71d3e2f545278c7714a2000c40e84b711ca238c41087fb10ce2dfc50a8a7915722d6412b839f01ee070444c83b7112e1d8c4fd827d211219f403b8a0a980f21cc1cf91c30be52da645981450a062efc5268d4307d20f9c74f8bd51a2e2a340018afd95fa0aa25a5c24709d12bf625b89d711ca238c593873110e21fec50a8b7f18162ae44c68897073d20764598503028a1e2c57e881d164e2ca45b48b4b177e29341298e9f151a345c5ca8bd51eae0aac4ec8ed111ca1c943548675129645ba5dfc1450322004c2f54b698f1622cc281814501720f9c56a8e9f152a064405f8f568173030406580b903212d2e0a2850311661e2c40e8b29164e2d2c19580071436298c5b483e7177e23948ae8bd707fe2a5caa982ab0d5207b25dfc365109a17ac3f78e9f10ce2f544714b6995aa350c74f8bcb0bd60d94472481d95fa1e2c4598503028a09541f48ad515a62a546948c271eae0aac76889d90e4a1aa433a894b103a11848b74b4b8f1622cc2818145164e2ca492f8045009a17ac6c982aa9653117c22e9318964f208441588e51603276457fcd1717952bf63c588b30a0605148a78c0722be2e6c5c783ff152e28b468b81911eae0aac1f489d9002602fc02183651042117c92f4a8383b619c43818a8295f7088411586e51cd52a0e0fd823c948324444f744f1831213c251cd1011b9528de2c0857f256d26fe4c989be93cb46bc21449c190ce285a4dfcc6f0852254e4968cd8929b331c338494986321f52251c31509463b6c3ea42039162080a43bc87722161edc6f195f5245521de6e590df282e378a3eac40707a20e8c637837f19c20d0c6f284288dc304dc0a38145119a101c1a28e2f257a0e12245c86507eb4a4c2f8408d9c6e28e404643d380120034ac943c98ba6189c2b5800f01c6039406f8c6c8753417c1ceca010fbd080e3cc8f2483d3083411d41cb91ca239c447915083130fd407f80f701fa03ac07484e71292104c1d483d30406062425281cb15f607a43669037073a19bc689439d87ea03fc6f180e901fa139c4a483a903121f541e980eb01ee080c0e58afb03d21b5437086cd08265774179852d05260f241fd813706320ff43db88a3062e37e42268719127a003c06f86230a923d4c34d8d3100d20e7424585810afe286c33687410bc6386c3f7448b90ee56e21cec7991e4a2d245a59419046a2d649b585bc83d30a4c6fc893d09ce07a40fb95dd0a5a1f5420983170792003c93e83fa83d30e7429684132bba1c640f48bff17f60a4c54b8b4d1a6e0c641e483fd07f6228c3db813711ba1e64adc8f25111e22147d08e2a873b14b420995dd0e32077c0f48bfb17e62d3469b8d1705260c641e483fd07f6228c3db813711ba1e64adc8f25111e22140278c3885271294aee8bbe83d312946fc852d089a11e4488895712be23bc24541cb81fe03a407e83f509ce25241d481890faa104caee83d30e3212941798203127a03dc0758b39190a04fc03781cb03be013c0f48561052616fc5948b27144e343c6c48bfb216256e42f784df28323d046fc8b5b08f223b448889568527158459c86cd0dc238445ad81b30f22091c4bd827715022a246c48b5d183656e485885ee839703ac07b8c85027e286407480ff01fa0fd42738949075206243ea8203127a0f4c14986e10daa15845ad8791048e25ec1528a8f18ee343c13b89a9086e)) (q (ReplayFast.packedGroup 6 0x3a7c1cb8765032203a417683a893a70bb44fd90aa872f140c0a288b3008a0f9c5678ef304ae20740c483970ec6225c1e143978a060514459804507ce350c0c489d31796207412b8ad51d3e0e5c7e7908121fa445c8889183276a33b24e9c81d04ae16646f18ec89297212444988de866f0b9c087d0cd1a61011612b80b9103a051419b810f10aa215c38680ad2702174c2bd8567008a17ac5268d892b724bc21cbc81d1166472c58540458172043c42a8257103a0cdc3868857015a174c2b39381072e06ec4598503028a0234022804307d22b5454a8eab25e1043e1cb8257037622cc0a2894b0716274cae188e51c6e2f5c52183ff0322062408749d3929612dc20f84af066e0e5c12b81bb103a22cc28181450e1a274c5048a81179629345d288df05e62c2c6f58c6d031209cc0c581b300d208fa504c503151a350c154879718fd274e3868145015a274c2f58a4d151a0a8c0ef82f3094a08f24e9c08d008a010c980494b9166140c0a28255066e0e5c05c81bb1166140c0a29121008a283c0038a7914c623945eb8bcb07fe2a5c68b819103120ce4ac6922691e7074c11f455f8eca43f21dcc32b06523ab46428d5d1bb22af4242855f073d0cde1cb80b9037622cc504838b071e2b441dc833701061224756855fa63e224c5588bcf11bd0ee60a28503116602e45b481bb107e21247148c8b0fde29f4642806b066a364424388f318560ee45388a6b04a62a342af43b9890e088411481bd12962d6c3c889d886730a8c6b282aa866f2b44504838f07160e5c05c88b30a06051419b806b009a0ce44e98a7d07722f5c1ff8a970abf062c15182ab031235921dccad1066e0cd402680b91166570c035803f14120e2c0a2850316d20e5c12b81bb103a2e9446f889707721d8c0c590fd149a29447708a8d1a4e31942af82a293a7251c645889311be2f5c479c3ff1ce22a5c479818a866f2b44504838f0716051428188b301722da41cb81bb190a30344a38afd0fd220ac19b89d31652309457d8235010a1bb47b34b298f322c9a57eca1b190a2da492f8c8b122e2ca4449879111be19b45e786e5274d2bee6068ad114120e3c1c582570172207445981450fd220ac19b8afb00d2274c6158c2707fe34dc0c583b911bd274e28189d2866f225c19b88df1a6e2fea57dc947181a22cc2818afb1a2e274e7e889d30f22263257dc76317e6257c4fd86cd2102445c3ee4ad194120e3c1cb88b30a0605141f48d431796239445981450a060fa456a8a9515a202e45b481bb10aa20fc4248b6519162c74642806b03c23aac2c78a2a95530e6c87b4a09828a282474f824d032128262738bd51bca13922afd0a915f6157c4a386e516b523ce151801b04411d665009130872f22cc281814501820e5c1f48ad51d3e06421cbc0c1028a0e5c5268190866f251c645833710562b844778958873716740949108872f03041cb80cb0736033c1c680050176095c05c81bb103a22cc2818145151a362468b82a30552080cac6845d0f221d649bc8af114122d9442488f303da2994554833d060642e488985490aa25602479c84911e6121c372896117f634dc46f888f09cd28260a280c111662084752475988ba22ccac68a63154a07b43ac818b010608641088217067a2084415895f17ea31dc13984e48eb322cc5288e9f156227ac5ea8759067a020c244885706ee237c4038b7f19161fbc5de8b5b1b222284372929a8eb320844158c1309cd095e05c81bb1166140c0a282570322293474f8a8d1a862f541f383e911ca238c41f88571092221c44c8b650fde2a94703800501963acc19e4257820209360c484e4817306ec4598503028a350405c8bd707fe28b41f48327049a07840f182570322554c2f580ef0202497c03487e90fda26742578c6f08260e1212bcd41049a078c0f088b3028a140c05c8bd7145a0fa41f38bcb1b120ffc0dd881d032203a40c480c10eca554c2f5925f010a20b4adc8a38849b22cc0a2850301722f5c51683e7152e0ffc6a081bb05460aac25b80cb0f2205140c885eb031201ac50440b99a8206ec4598503028a02e47ab90d11b9e06445278a4d192e2a346a183e707d22bf41268c650eb20a8c155879704ad1d667358e290ea2219c439861284af140c0a288b3103a02e46a08dcf032229346a183e7096e0fa47ab90d115fa09345468c65104229446938a4f192e27f40dd8eab05561de412b875910ce21cc85d86110c2602142db826d04451d665bf8c8b133a2cd45ad88990be61d4430942579122212c3ff870b2bda185a126c8b3028a140c0c88a4d1a860fa441083e71b122a345278c970376207479e824d0f2e1e443ac8e29054612dc12b8a7914f62dfc59b88910ffe17cc3084e29904207840f18c8524be2e064268c8a8eb3219c43986110c2619f45798b810eb1093641082a9055612dc0f081e31c52093450d925f0cd21c9439787eb163221642b1860e9e7b06ec28181450f32080c1548873096e093257ec0b909ce3d5c45981450a06207405c8d411b9e06445268d4307d20f9c5288d271a2e2a3486881bb071e44046328afd0ec620844fe87790f2e1e6479e8085109645043ee8c8b16b21b3464281b9009a088a880c503028a22cc40e80b91a82373c0c88a4d1a860f9c1c78dfd0ec60fa454690d11eae27f40dd824d05da441a126c8210552) (ReplayFast.packedGroup 6 0x14548d09337118a4c643bc878925ea46bc7028dd3176a21f4262892b00d24c54214844304754c665e28b911de6343c98c533793f2454c25293c114b619c44948e390fed4c663a687f3118a57448198897026e0f0c1c491b28467111c17982e51ee6094c5ca933704661de42738bc58e9a1f22119c23313f2454c25293190e9a1f243c49171178a4d7e28593439a8a242452d5337888e0bcc7b98e9f17aa293c6878ef318ee0b9498c9327912e342445788e2a63327e48a984a5263227e46a2531992025152585c2430be1111e2238b0b26314c6e8a9869ca63301148a99318a62b4c541065319894a495298ac06300ba199292ac9f90d3b35149e08a5b125a34b434e867092e71c3c34b89729d071ea43f24b0b888e05140228e831ee63a7c5ea925516154c0638187e0a5c71a6c2e752db927a1f843bc87a50c863c9433885810afe15f43398c8b24b2299c7d0872f09d92c2e96d91cb11ca238c42a889916154b6e49e8bab116a22643d488e710aa4af638687e4a4ab111c0a280451d063dcc1298e9f172a2f5491692bd25621dfc8e192550f914af69a192b78e8e1d1427452b1a27e2d645ad92871126454450a929d907e2392943c8e711c621248a8522d8da21e143e551c38e7254ca795c74d18ce253c4d74e83894a39cc89b89f5127a0644527825318ee2e54272874d18ce09f43668ed7036608fa56fced7070d111e252840d088e2b7c79591c300d2384c1d28e83226e48b452bc40d09ca37e4296874d19c2453c1fd8b9b026e295a741d1c3014202b403484a5088e2b7c79586e709ca37e429684e71d0628146339413187d48ae2069227aaae37e2795cf2b2387111c87bd5dd1fe710347f94f2b894a111c56f89fb127a10349138069015a384c050885501760e9429684e51bf2338474183fb114604dc0ba818d0f32293c5268e9f18ee36245ea8e610c86080c46e857f111e221444a83f4888f103425291c30a8e111c91389fb112e43dc7958ef3179a2b2474f8191026e48aa8e1c4a5081a111c9138f410a1a3d8c2218441112e470c87b83432555489e501870f0a8e11bc2218f40888f3cac7798bcd159234a474f840d094a06440ca8137028e04e409f8069088e48b444b88e31146489c1c2522d93fe436a223c069081a48ac84f914f1da2534436686e70dba1b440468011245a224c44c844711ca22ac6458b5b24ab1cec2744447881a129438c9037070e174c67084470ad209a2916c735081a427ca6884a511c6239c45588490e32322c81b838719c22d6c223800f04d21cdc2fb9188a457103425288972396239c4518719244f40dc67084471e8210a426084009e5710342528f2b0a2a426c2a38897244e27e2890c2f9070d3cae20684a51e56151c8908a0313f6225c913c3c705f243dc1c351c3894a0df438c80692201448620684a51e56151c3c59121140a44247b184e919c20df438c82f9078e0ef444988890712445492a83faa24310342a389ff112e0f1c17c912125c62912890d53f17693cae2868f2b112e3d8a88ac78b04a63a7c5ca8bd5229e1f2c472873b0e8e1b444558dc2a21740dc223510980d23b5c7ba4f2b9e82143420684a51e56436c4ff9037088e43de03480ad10aa4402223c387088e4aaa795c40d094a3cac1e382f92a7e3d0420684a5176a43dc0568386a203577c0ca50f7832a3a7c5ea90f311ce21542228ee8991f10342868ce1191e0fea868c40d148a33841e390cd85f20df285dc7650e0613847a087df1f5e074c80b828d01c205d41fd5089828e372c692506d914a322a7e8c8170fed3d5eaef818e950708fc0e881d3039e2a0c5224f3d927a41b47b54d9b881a12946cd8a44872f0e5c2724ec9800e321458e8c8b0b2a23ac48a86a512ad0e5e080818f1c0201e40368007190a2c742d9825713b2244c2ca43378e1a0e5cae58f0d066d0e5e38683969d6722c447147618ec219c2744cea111c538a671686709acb22640808dcf032255747c6901d026e04e409f8087190a286c7038bcd17aa31dc64b8d291c523594097c08700d2040474482f3025e185c30985490baa173c8c9859d1a620cdc755c1b304f904be17987350eaa1f7c3d18faf066e074c004800d025e405a714cdf713fe453c3a194d89c0f239ca6894d51bcb210c6454dcf84a63a7c5ca8bd511ce215c50189ff1acb1e2c7464d418c22184c33e856298ff021c9f44a0b85fa153c5054c6d8cf609d2603c1b904450c0e241830306ed2fd625b872f180d2fce3a881b904e92bf65918afc86130c2421a933696530be41bf4afd96b61b8caa54339854612dc19c4afb89524224179809f1f5e39ba568c755113e26aa567c75529d12076341867712ad0ea635f85d0872f17440068599066d095e48a879713b106ee48b845112bd011605c88b30a06051402283e71a862f2c0dd885511c906ee40e82570376140c0a288b3008a0f9c56a8e9f072e0ea2521c75327150e5e40e825703760e5c0348aa88377140c0a288b3008a0f9c6a18bcb15aa2d3c74f80b903762e9410195b911c617ac0c888491413030c432935e872f140c0a288b3008a0f9c6a18bcb15aa2d3c74f80b90376252c1cb934f174a56e42f594d126bd0e5e4598503028a01141f38ad51d3e095c40e839700d20ea60c580e903120bb43b283a8872f22cc2818145008a0f9c40e825715aa))) (q (q (ReplayFast.packedGroup 6 0x2f2c5ea8ef31a1e345c6948bc5148a139422695e32b012c9e3c589d91dfe21643a487c3135e2d8c36786db086a10c48b78b2706e1578e3c580e9024638043a48b630f8551d625482ef0e2202a4a3a55df8a5a12faa3ad4752251571e4718d01178948760ab88b311c62f5c5e58a97145a362468b82ad07d250d4adc864113b20334397832d0d5e4872ae1c89709c9563642c88e4897f454c25f5581a64a06b29e6c85902ae52fc9e682548a4f21648ae44bf99063d0425484bf14fe149cabfc47114b53f361e38fcd0c2d4766194832d23b1279647e8b5b17c125d64ba89e4a4c7008c219880d24c532763a58c9d04fa2a1c63b8b411722185c33b87c4993b19ec3428c9caaef19b46c882fb2a2221344218e0eaadf1cdc2eb86129173176445c8640aadb152c92c554b86560f92a9fc27d04f2096453b8a7903862bcaa99c07108fa39b2a91c9911186279aa84c3a502320f42852d0a507f94b2642c92c8aa0b4b044f884d729d330b44b654d985ba5412a5fc8b50afa1e0432154b789ee2b82671c2fb19c5527e194847d19f63fda671c48323ea338c1bb54559ce22b2c55b8ff706e60caca91545191ce505e68087caa813264c28589e69a571cd46955401932226ea9f5cd810f954fa666d8d4514b617447a1892d12520e0c0328358a7bf1eb4a284309885a0c2216dd38f26f20b6c3818671047e08f40eb81f304c2097c21453c181fe06429b8c08505b601a49b893790e0619c411f86970f554efe7eb8190a76b20d41c153a7906616aa9c7d37905b623ce38188f30ce14de616d81f50dee08f29b8c087010a1292948cbd3047d499e11f823d03aa4a428c2d18501f235728c2c191032a01049c7504b808a2e6c5ca83ff1a6e53449b593151916461493380fd027e064c036806b081a412c50284e8a4cf461407c9266a6d722ac94e5185a30a06440ca808d008204e499bc07919094c6645588e4a62b224c42488e683d3011444c93152202215c0f4531591324c5442b807911ce2f5c5ea83ff1a520644768914f245a52bc36e956ea62b01140f45185808a46140f452a1984219842ce8ee125413a8e0a388b11b8b3a8c8e5495b92be256c4248dc4a5871c843978274a5273e849ef82a49b47274448989150b29133e09f806b0319111e20695dd07f90a4e18a83191e82368a0f4c08d03d2111c44b91c3099e453c76887450da62d646608a4f1d3e3bcc5ea94d111c6239c4558293142933060c8819500ee52ba267ccc1081a023428a84cf13f2151c17b8a4519c224b49615115a526279a267c515011a07a42238897081a3a3c83886eb20861de4ad587cd204245ec39a8ee1212630842cd8599222a24fc4f792a10cc210042fb85f5099d4a860ba864b2ada003a949c515203e100c06e887f075d445628a840d19c2100c325933aa12721540429100998302340f48447094e31ec82184d4888f111c2538c7b21263a3c285899313ea1de46604447888e424c76886cd0475111e206909b05ee13a20f4cb9b07fe064409f8139011a065403b8a1b00d22e5469b8b911de610340f488971ec63384248838483d3238c473881b03d20a4e40083c683d31fbc43683c2811b111c17982e5011a07a43a686e10526225c8218b91173631dc7798d0f07fe09e413e83c7240206441218433004204fc6af5043976a225c3a691c3178a48b43e686dd16b230fc0c894af0532005c13c8f2b994a0f1a61fc897149e3a7c6878bd51e56239a370cf7304a63a7c5ca8bd5238648b43e686dd16b64a1c447888522a24a7464544979f3217cc2ac929285270a4c209844705ca0bcc0f4874d011a129424b9043207e2e6c1ff86e0892f0c6422382e505e607a43a6808d0fee345418a8f41082637e467083fb265604dc81f8497187d07a60f484e69b471edc6d141e9888e0bcc04682e503d210347b982531d3e2e545ea922d206e1f243e6877f0dba4ac281bc7470e764ac20f4c4a503d22e6c1ff8f73032a01a4777d18f07093b161d08abf0fdd07a622382f3011a0b94252922d25421b9c36e8ed726560e1c98a87c90e761d2c5ad9115008a40dc67081e9028e22c475d8ea51d3e212441f8bd529a2322a0f4ced70dce1b347628eef19b616642b3954303d1445622382f305ca023498a87c90e764a84373932b0dba48b488a5315811a111c17992a10dce4cac36e922d0f161dfc88ad115231e3a7c5ea92b0a543023422382f3245a0b9476887cd0f96445438f8747149e3a7c7798bd5256256ac95052f58f961f2436e873b16b14a862528515231e407c201838901ba0ef470990cca22b3dcc75d81910a2a463ca4f42339d3e2f54a68823311cd424675d81910f6e3fc2119c8932229023604684e7011a08cc0229153094a08ee4ff840d231e44d2046c233008a103422382f30f160b943a68bc517222e5463b8ef31a6e08ec8198897176a0f1c4738139027e01a413e82f9004243fc046423b846608ec22382f305ca1e2c5e28b9b07fe011420684a525421fdc370c6e1068a4242950c40d094a0c64801d5dd06fd08ee22382f304661e2c022915304753f6e09b83fa84770bcc1728bc517360ffc5c88d0f18ee12942a0852b14b61d3413e81b30fea08ec6fc88d5112e2ed43508015200508ee20684a519c211dc7ed823b1a2a01a495083fa8467454c22382f305ca12944fc8233081a) (ReplayFast.packedGroup 6 0x12244058cff06ee201c010915a837b1cd428186df0f8e2e6c5c78b931ce228c468b89eb037a215c24489610d0e08aa0ded3230e6a3d245f881bd04562bd423d91ee837b06e40de876d27fe3642a1ed01919da1adca0d9610946328b454b81e306520a9c1f18241146134f665b8d3ca20b2134181505d88f6120c23e8a5b113a27fa405c503280a215c24488df19fe2f5c5e58bcf1ce22adc68b89eb04560ddc4eb896100421a1c405915aa0333c1c2fa86510bee192489385cd1946565c2b58569220a19c2783d5ed20ba583c78396150bea17dca1e95e7224e198c651959720315856783960f0cbe1674b08d17d0c4d579e2ce917d0b3617d462887f6a87b17dc8938dc09e0f583c82e95ed1e0e5844af39615287958664b8854312d5585e4fc896cac2b1adca4487beac270cac7568a1b12fe19b2b08d60f0cc619842cc85f50bee19c4893868b1945583e8b08d07023e15ac2e686550c965042a99c9f914fe381214aca8b1ce209dc14a82252a66088a82ed0811a0e024c893916122fa17dc32f85990b8a4172783c11f22fa18748b08f0692974e248ba894a99ff078467f560d820641ea795c2fd02063cac91c5563848e558ab05c5990cb558263a289aeac032d6c8a855f9836e0892afbc2e9202d519656983e2a867091c39d8278955f140cafb82a70552052ca1987c7043608641ba9465155d57dea328a8ea8672e445cd8b8f18ee2a5c68b82a713ae078c0f08277036a50caaf6c0a91ada57b4af7c5672b9619c2af6c0a90ba5579e2b386190ce2166432f55e38c4a19242e74e298ace18647145447991628545ad8bed288d493e5e68bd51a1e34a4900930b0f8e493c645559390ae237c5e68bd71a1e28b49858ef0aa2b4b3c32f54f1997e4aac239837ca907048c31354759366279a9e6c84119154e4e20a81aaa5c710540d8527d865a0ca4492521d91c62394ae9888510861fba085c0c10a7e042a8dbc15106560952364cd811d19083642c915e8217030420b82ef0216225c8db86c9041946de060810b1ddb105c4b9c89709d11b2677680c10d921e2c20c84110216105c44b889912e622cc281888909520bbc90e88e522be46dc5e587350e8e1cec0ef8d891a2e08f44ec81a10152023c23093cd18a9487642c80a903ba11ba8dbc78b11ca457c5eb8bcb0e8e1cec54b8d17054e27644eb82450d4e4e4a0eec4a903b93bb606086c9083210440858417112e22644b984a9190602a423784e903bb36c478a8cdb03b9320e3c588b30a4d25ce45986cd0e1e1c443c585268d93030420b810b112e45ca085d153021612a417786c91eda384427184e91b620772364c10b1ec612a4a8a469d9b02453a106c70f09523bb47b587e50ece1d7c66486c11ee2240c4b7410b89521a743888a5b021612a438882ef015208f452d86c908ee083402e800d0012030420b8973290a04cc0d4410b8d3a11bc254871105de02a411e810b0d9211dc106800900c6320c97181dc990712a434e871105de02a411e86c908ee08340068009021610a425780c103be104420c8f930f16140c90e95928d3b454c34e46fd90e60e342f8469d8182106442c86fd11ce2f546948bcb1a2e104425482ef14b612a4641878b0d39320e4888bc519063e4a7e9ca5b122224ac3c58c838a0622cc4ec46fd89520bbc38786fd290625ce38782ef0ec21f9a37ec70f021612a41778c8312e6296c7b8847705de3dc437e81dd001208324b9c2ef0952042c3878c8312e61f9a641c66f14b61b247b846fd85de3844696866f29e1042e060841909520bbc211844508861384237810b0e1e3f4a237c4a905de1c44054823e82171d3442c88e7179a2f546878d29135e1f3447491b681830bbc06084e302161bf464184df0882110c270889708de1b3438787110e9a43fc67c46fd8216030427184a905de280c4fc878b09be11042218897047e1b3438890ff28a1042e06084e3084632c4054810b10b21bf450189f90f16239c5ea8d29178a2912593c45506e91bf60548cb110b20bbc060842309c6042c641844309c211bc366870f097f1d3467c410b912e37e2060c2ef097e27fc0608897112a04940d880a91966042c0d641f786461fcc8cc410b824a49f2060c2ef095212fc4fc89ff14060304a3a8b270362042c14480d303ee017437e84f3084e0832aefc74516b12c9e09b88b10f16026c65880a91966250442c80bb0a06563412a8bcd17ae2f2c19683291a1e28b46c48d17164e3bfc1f38641297e367443989250be2560659c8beea8eb12fc4fc80c11162280c3c589ff11c62f546948bc529694c9623c840307f624c443d88d081830bbc25495df097e27e4501878b13fe030465894751166238c5ea8d29178a4c940d381f70511546e366951aa8eb32c4177816f20ca069c3a480e902160a240fb8bc509e62e4421384c118ee0fec13e834303664aaa0fbca4503ee3ada060c4bf140651d417795df13f21e2c4ff88592b0205bc83287492bc6239c5e68bd51de6343c6948eff216226ac5e287c312fa291436786db089a2d6c44e8abd05f638041df80c10741578e3c582ef09ca2f145ca8d3711ba333c1e683a51966069a593c74910b21e2c4738bcd17ae2f2c5ea8d0f156e345c69489ab135e2c9c3e188ab0d9e1b6c5b188f71cb9560625f8a0328ea0bbc4fc878b13fe140c459958d179a)) (q (ReplayFast.packedGroup 6 0x3c1c02b82df09920b2c0918765246a0fbc3f188d313b9478e1ba8377065a10cc01095faa20b16ec02d80550ef238d43fb8d3501223c1c047905d004e216403488a305ea44cc88281ad024a186c90889fb112e44b646f8bd7179e2adc4f59420a20b3c1c17a91330b76023c02a877900b638d43fb87f91a6a1754048905d004e216401f80691146105c20888d3293e24f43f18de30ec61d9435088971d6a338c46f960d0f8e2e1c5e68bd7270a0cb43948c771de62adc5b89478a0bb122482dc2f522652e1e5c3879a9e0f009c2dd809110b2023c01f800d00d2228c3748f0720b61e143c5877f2b5645c4ac687f917ae2f3c5ea8ab7046a34a46eb95ad0f9a19f45ac8b15164215942cb8025065a0dca82dc5bb011e009c45186e90a4e024280cc77309cd3c1e01388a30b76023c374809110b2016c02b805505ba3c1c3bc915c9e0f38d4165851711a6144a2ddd17d0b76315277bc74d224916ee77b85bb0bee32cc5db8735004e1ba44518d3f9a7e239277bc5bb0bee003c016802f176e2b3465985f50fee1934328917d004e0bd489981ad0dda122420b841111a624f43f187350ec6205c44b91e28b7745f403488a30c4e1cd478385bb196240641788de30ec61c0c0d686a12262009c42c8417082244cc49e88971442346c77b90b4a033009c8be86270e6a228c80c8ced0ef20832816c6930c494066451885911ca2f3c11a857b250a16f27a4cd1f22e116ee8be86270e6a01a40138f490dd21f345ca8a270b764a142e045bb9e92009c374917d00d23c1c42a8859013a189c39a87cd172a289c31285490d2615dc2dd8671102215ec67686c10d6e129c4b84fbf8ef233b27a4cf0722fa189c39a80691146009c3ae8de30ec63ebc3508ced0d720bd40d687e51e92105c49e8419082244cc44b8a2106521f1a7a4c6270eba215442c89f7081e027446987f328613c1e8be912c9a7b00bc3124d3580aa016c6764d1f91fe541257ac40f07012abe3a68897224a21546014a8f97aa34a481f810a94d71cd46b787cd1463225c6c040279e0e4064013859d0cae194c8be89858c4e38a4312480b9ce22f5a3e3c8570912347c46f468996b62f845ac8abb12fa25e472e88430742237c5e68ef31a1e0efc4d7843511f51156438898e804f406422a9161004e565c7bd868b20b51156683902c804f009c33841bd883206aa013d01919da3ebcaf6928f0ef23c1c45186a10f5e1adc36085c92ae61744a0d856900d202ac893917d0f6e02ec281845510f631740738241037a501436f8689004e0a9c3e38a9315222a541948ae71566349c614951d123e0dd41b7822113ae05448f740279f5e57b436f87af251e3c1c35b85c90ad21edc2e880ab00d21a843bc88a3042a009c421832d06ea2ac45e788df10161dccae1480b84821cd4557876c8f8f140c1538a9315222a545598d2718520884431880a8d133ebcaf686df251e1de423d848308fa086c4b88a5b054e0d6c4ff8a8f155a1dcc44e8d0f112e3d220dec7350a06174405591270b9215243e38b9117362e3c54b8a311a2e0a9c4eb81bd08f6120c244821312e2296c47489ff0d1222720dec7350f8e2e6c55b8e710ba202ac034822b037a218e4218fbe837b2e3c68b85d10156449c2818b9b146202ec03485c90a9206f44054455a03233b43d7928f1e0e1adc2e485690f6e140ca0d917d0ba2449c05580690a923ebc36086a12bda1de445188d3103250f439a81bd08aa2bd401382a70482039c1c48863280a122469a48639e0e1edc46988191f5e57b494787791146218c110847b14b627fc3b98d3c90c7140c5388a6b15a6345c1f1932313ae0ca4398916e804f1cd43d7928f1e0e1adc2e485690f6e140c2e8912701763ebc36086a12bda1de445181e303c2009c5438c27172a4c8c4eb87c7280a24948b78be712f61cc4003876d13fe09d452d81031c9d009e39a8f070d6e17242b487b70ba202ac0348faf0f5e1a84af6928f0ef2228c55980270f8e2e6c5c78e711a2e08ac2448984804f2accaf6928f03c21ebc78386b70b9215a43db85d10156506c8be912700d215247d786c10d421de44519405043626146118c2b18ee343c43180270eda0ba47a48897082e44a2013c7350176009caec8e6a9e931cd43b682e9134a44a44749618804f1dcc01348638176218c4268e5d22b61db4013c9ff14b630b42698103004d218e5598d370e6a237c1bb880710c639748ad83050eda00743988274930b078c2819323130a275a57ac8d31032140c2e880ab00d2228c5498a91151a2a545598d27171e30a43e3932313ae501482e822103c62616492916f17ce260c4c28b65220a354a22ad5ed1e0e228c80c8ced0ef23ebc94786a10f5e1adc36085c90a92174403480ab224e506c8be85690f6e234c40c943d037a1cd428180bb1e924c8c4eb880b08aa078c1948a3117361f1ca8e815115ea0a9c5498ab306de0dd48f7c021109a456a7a4c7350f5e4a3c78386b70b9215a43db85030ba2449c05d941b22fa3ebc36086a12bda1de46158c29152e34a43e39405042a0a9c15581511a7a091c65b4d3d8eda0ba4894961909c2243a57ac731097634f2405c7350a064c8c4eb880b17361f1ca02892522de2f9c4bd89850eda06dc56d480b8a06275c9918a97156e202c8b7897b0e6226143b682a7036e354a405d40510ae) (ReplayFast.packedGroup 6 0xbc42c8855034620c40fc89710956126417a8833106a1f7c32686591bde1e8c104862722fa024403341f985ea44c40fc82390fbd07e6013802f10aa25a40fc8859034620cc41a87f10eba1f3c4878449087e4ed40cd865d15990fbe0929392847319347d786990c4107e6013802f10aa068c418876313fa32bc3ee8dd512d500be0d188331192206445183ef139240b45ee802f0e6a378c3b187650d42225c46f8bcd1a1e042c9859310805f07e41f7902d05e200ba0fcc1a310660fbc81682f1106a047c8be811522c2023c033920b03f21c0c3388de322621f7c32686210d36150c11c4bdd82da37bc5ee936519d940b61f781a3106620d4845816d21a640b48be81a1293140b61f7908b21a605b445181a3004e23945e78235106620c46d68069196617dc32e928f205a188c2a4868d0d3217043739618a117228c0d183ef004e23243c5810b20ef1b9c8ae4dab8832448a5eec16d1bde36b432e8cb293930fbc2bbc41717b90fbe0d188c91146009c1f785770dd234f44e484e49a7b1e2c8ae49c987de15dc09181a31192233440c88a3004e05b46d5923500d2106437488e5179e08d42e0854920ba16fc5e58d1717ae28b455b8bcd1a1e18a431287350eda432ca7185d50d421df49ae89c91eb62024181855108fa22744d249c9942a322c5ac8b230d0634f44e489a4a0bb30bc314487591ca2f3c4f5848921da2f5c55b86ed046a17047ad896106ee00948a68b0f0d0632449e890b50b7e2f343e3832b1ece49849c285e913062dc22bbc2e902461d94017c1a30fe2009c31486270ca219340d487df005e1a342bb43ef90ea0fbc0d188c9119a228c01382f520ba44cc2f689fb223517b644b88df179a2f2c5e78ef31a2e27ac9019077112e343c90785030dda095c9008b5916b62cdc4a385ed26ba481a83bc245265941761f782f510ea068c41988c9119a228c013816d1bde197467691330baa1bb47a4889711be2f345e78d0f26ba27ac9079201211612245668fde9e931d8c4fd87e290eb04941f7887509913c1e00f90769a7b34ac2cb86ab0d5e2762695c05100960fa243ac65122c204941f7841705ea34f40d844c9882e0bd40d643ef8346232440c88a3004e1ba4472915d179e2f543be8783046a34a4a6787cd16b22c84624854907de049491f43ef9146009c4728bcf046a1ba40d188c922ba1e0c40c877d17aa34a4a678b591642312458a88330ef21e2c0b6865d0f9a2f5c7388bcd1de60b7426481df07de06a47ef917d011200fca4e43ef80d22b3411181b504e24e242b241a3834605b41f782dd1c7a06a4208917d10ea37bc82d921111a614cc9c68e3490eb0fbc0d1816d05ba06a48be8027118621d2623c4a92765230e37386e90952540a43ac02707de068c6d582dd1fbe21644518e3d11ca2f546948bcf046a05b40d4811522fa047c208915d0f9a1de439a871f0e8e21d4044940703e24cc243ac5c10b7e15243558edb11a64d020d1c0271e92215478386e710ea0bbc17481a30112122445188e522ba2f5c5e78bd50f0a1e2c3bf8e7113d634a48b891f512c2319ca6787f913c9068e0d18f49004e3c1c373841920b9068e43a82e905de3d240138f070dce0fbc45180e922fa04940d181971186228c5578539070a262e1a38f6291872154244808911ca2f5c5e78e71156e08d462348759e92009c78386e710aa0fbc4518d2b023e45f408a81250246458401f8fdf035e1044472915d17ae2f3c5ea87790f0a1e2c3bf8ab7145a08d4694917111861f3463387f90e6a1d1c8c68b5916b62c8488285d510ea484c0a58d5d01020bf42df8373065a165a43acc0d09fa13dc6c8898b090a0bec43a8371865a0dc2909c3e907ce0cb494c4d2b9e92009c78386e710aa0fbc45181a90ca223943138d2b17a93c1e1f78f0705ea3f7c0138f4910aa228c90981b12ad206a420b8411026e194431387351bc61d8c350889715ae54c2909c3ef1e0e0bd47ef80271e92215445180e9023e45f40929161007e06bc942841111be2f345e58ef31a1e345c82d88d30a06095c42f921313f60f1c9009203273b0bf4a39505b8f5224f49084fdf883206c48be917f02493d2682d810b07de228c01386e9273a106482e80e9023e45f40928123155e27fc7a484a70f16457487f83851e860d1c7ef505d804e0fbc45181ab0362194482e86270c4a1e2c3498f5321fe45729cec10b004e1ba41f788a310b20224472915d179e2f543c582351a5245c42e087cd1a3e152439a874d02460ba43118651035147be374915c8e47091c39182789e0f0bac783512d82de102c0d5510599da16a4310505da2c2065ca984f0787de048c3b281a90ca2189a2ddc9f727c50fbe2dd8f071bde0fba4eec33f143a1fba2ddc5bb011e015478389dd00b638d43fb8d35220a024482e802710b201a445182f5226644b40d684170822234c49e87e30e6a18643b18765112e338c46f960d193e2f5c9ce9454a25b009c17a88591146049430d92852259277688289dd0b76024402a8f07011e4174013885900d2228c3268faf0f5219cc3ae862701d20494091819f19c644cc94288df179a2f5c5e58c771ce22adc68b8e6506ee0bfc8f78e231cc257f2942c89723df27ec90951058b76023c01386ed1e0e416a4eec5bb1e0e023c013877907de4414376905a87df16ec02d80551c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x262c2d58059035a14ac201483d8a6227fc01c8027005e0194263916111920d4c3bc8859251e0abc48088b323de454c8da45318072009c0178065098e458446483530ef221643738531055e15c6459915c8a6300e401386e700ca00bc263916111920d4c3bc885913e601a4326857b0cbe17d42fb87bb0fee003c360805910790d4e4fa87af1ade19c429894010fee189c7b185f70c8e24dc1a9800e8a631a6431444c7a2c200bc2b88b2b13ea27b426381a90a6206aa595d1610072019401384c7035227cc16e44c7898e15248b08039005e009c1048779165600342fb8c550cbe1afc6b74b2b801e32cc3748dd716561f2a263c5710fe64584013803900ca216401786250c5217dc6b7800f0b4e198ca0687af13e6016404786e9131616ac26384e693e706a40d5898b05dd15c62b887690c5126f63d793fb2a0921d637480890c9b49cc3e542bb85d200bc5d79569041245840d6802700720194017800f1966016c32f85d50bea19344c587b1251e432c3398f31051a0aec01c802719661ba4034806510b2105c2088a4509d214dc459958d1e4e225c5e68bcf10ea3bcc687935d046a24c477f95ad1bae1fdc3fc912f161e159417e801f078d262e37488590b561042326c7b50f5e432c4de867084134584017864d001e016c331403984121d941758123007205b46f792350a7e1f8a01cc2090eca0bac4c5916102c6048c80b80390c51262e104876505d6048c01781a913161934331901700b600ac007498b84120bac09187651f5e262c4decf31202d262e1048123005e2eba2f6c6e3037208aa2d2c7a913ee4f82255c8a9110a237a104c98b0412009c0328859005e0bd489985a5026e05b48b0816302de00444e488970bda42cc5d5893d0a06564c39a84aa8bdb44cc2f689bd21c527260b7816322c2105c5f481b0937b24f48988f8b0d7217d44e445a593160bd48998065004e082442c802f099206b40d490e7112e10442fa85f71966122437689bd0cc6016c2d48c55001e1cd46f1802d193e16944748fd0937b1ea46f785ed916617b24c5c2090ec60bd47a489fb1f5e37c489844aba8fa189a1a4caa117c50a863d489f2841300bc08f9161022a45f417a913320b6375415083490ec63d244fd82091db63ebc34691308693104428188b300ca04948be803f01d2225c68d8bcd17963bcc6878d172406222c1e3920104ae4e72104c11f22c20bd482d87631e9227ec1048fae854300bc8be811f22c2045417a8dd520b644cc0328125004e216490581af00b6016432f86630bea18747d784c7116617b44fd820993321a3c89840658832082403282f520ee36ac8bf917c8413048c1748daa80cb10640178209095601940b78c95220a047c08a84c70fe64252032c06504123f7c20c8539070906765f68c4918961a0c5ac4065804e08247ef82ef05ba1ba40328855095616ac20c82a1115222bc1a489f503390d2644b874d28a2239c3bf924e833b009c1048fdf05de0b74374806510aa16ac0ce87af1ade0d244c5917c869308240de864f0c4d067620c802f033a45840b4831b06b220e4a048c7b137a10a218dc46d08ea374a0cec02f03390a86193802710aa1ba4017918b11ca1de43c2877f17ae2f547388d290f9a533c8c68b5b0542095409b819d8356067433142a189fa13dc1508d91128e57e2032c4ab004e08247ef82ef0dd20b7420c802f094e2e741c38385064e441403281bd026e458418e831b0fee0d2441c8429211625b452d868f121e50243c588b30a063aa43e5508b93f227fc3c588b31807225c9f5406585ba0bbc017802701d2047c8be81971e8601943318c03211625c2601d4cd18064b02882cc95068645f25cec4a704123f7c20c802f0bea2e748be8197248a197a601c89718052e762fa84ab004e08247ef82ef05ba10640de8c9522c205a45ce803b0c492e763fa84a70dd243fc1be8359084e108c23684750b5627e427995228b5722cc69e44ab84121064092912d07de45840b18169062e3d443fa936684131064017802700d232c4566809102c617dc08a864d0cbe36ac3bc857b0d7e0b742d587f1107620dc87284a7041212ac4fc8b9ca1cb1ba442a92731d1d082620c84a704123cdc845d0152c2d2f765ee8662a0ef049420a9122a05b05bc20781ae9deb078411449f393e61d8c3f14dd59fde37bc5eec063266527269b190e50cb525a63769206919300bc32686610cc63bd4007465990964f32326c02f02c6492a25fc71f09331ca44d5443f91ce239440188af22a22c5c591914d1891081644b84be83f32404a8241a5a27e1d1c39d8b5916b6450447288e7112645420d1c85520ed0676032917c805f009c0d187f1119220d44188833005e215442c81f9040a067421f81a5159a197424c84ab894e0b741bf8315202a25c452d89ff23e2243a24cc19d034620cc013802f10b210fc566865d040a07e442a8831106a2324104901505b910fe013802f10b221540d18835083208e20cec205004e00bc42c8855034620d40cc819d0473129c1c242098832129c79b8970840b009c0178859040a45f409180911fbd0816013802f10b236aa0fcc027005e215465782f5004e00bc42c8855034620cc418913103f225c424c84ab0412378c3e786cb047205b40b482048473009c0178859034620cc32e8ced159a18740d44209804e) (ReplayFast.packedGroup 6 0x277c7ac90dc907b27c441e498993e2240c47f896322e229fc6e949379c8a1832485c92b0ce100be3da8779004e042c2748937005e242c3df89f122e2278498149378f5e19c448089f1094e4b044b6490b804e1ebc338890109d21ed40858779005e1efc960806492130544517832b23212326038815103c20cac51144639e564e242b1443f836e09f21a9c4fd08fa078c23143219eb6158a15dcd911bb219b496185df28b502d627e847d03c60ca4572406593e2502401ccc2d12dd00be41b808910b222643a5810919c61f148398b9117362e542a68c77192e39c469b8a272a5a184c7fb88e10b7e364443588250fdd009e013806510b200e405a917d024a048c01f82bb106e00bc3bc8321021651443bc87cb17362e5451380891ce23fdc55b8a8b1126222444b885919c61de42df85c106a61a843d78f671a7a0dcc3e5882505fa49c45c743538ce21eec0fc4321805e1de40138039057620dc05a812300ca04948be803f023e458408a8859040a51448ae87cb1112224c5cd8b95172639c455b8d37144e27ac19089f50f5e19c433988c32a2645444578b17164628545ef835301e202044af89610aca10fc3578c5286a721649e885bf11fa0d4c2cb48c38112122473285a79ece0dd2190c859106e081464188ab082228543f78c0517be28740448ce3091217b447e9470805f009c01c82bb106e02d40918065024a047c8b0917d10b200bc46486610cc6186c2d38671040a242c19043f78ef21ebc33881f9112e34e45e242bb816a04548be8039004e0b7415d86e91966230a15dc039005e02d48be81150246047c8b082dd17ba1ed494786730ef2019409280e9004e216415d8cb321a607c42088c47116623945e68bd717962f3c5ea8ef3156e345c11a89eb1a521f0c39d894b23f213e427f83f701e243ac4af8c3b1226222473e43f78e9a21649e885bf1b222f8c8c68c6306a71abc62c42bb90b20224a288353041b225c15740b5804e00e40328859005e02d4004820d02da502c15d86e905ba06b40d4841106a61de4331857b0b7e08d45c987cd0e6a31521a9c64d22ba15ec4598efc8577026c6d642958e8a2d6a106c0b500160024013803900ca216441b82bb06a60a543e28b9b172a39c45138909190605bc20881ab035a30148b38c552b5a0ba47fb85c11ade47d435087c517362a5c42c9451041a201443088ab191628545918dd90b2e091402583f6921302d448487af1ade4382484c027005e27d4032885900721f145c989eb172a289c0089451041a24dc488909d1c0a264c4c489092a09262642c895f18b2122407888031cb6544c92d9150926f27d441ed09d1ba51c7648195048aeb1ebc9f842958072009c05a82bb06a620dc3e68b9313d62e545138d3717362adc3bf87850022019442c8cf911ca21842ba80890b8216fc2a48805104a322c3f78b7f16462d6c50e8bbd29ce228434282fb052a41722bac02700ca216401c88e50f1627d43c288370aee042ca8994d5087e22bc50a8bed18950d4e0138039106e02d4005806510b21cd41a991e90aee042c41e84110e8e1cec38e878516b206945908bcf046a18a462e85490aea494c3fb471d8e6a1f2c3148b950ae634dc33886a1206d0d4e39a8027007220dc05a800900ca21641a985ab131605bc62a81aa86a71cd415d8027007202d40058009005e27d41a987af247e31742d4871d2a0a26cc8a143538ce215cc91f42bb804e00e441b80b50022002c032885905761cd43a687450e720ba41a98bd7179e2f5473882351a5220f404485c10b7e1f2c3558b59202e2c5459081b30aca088c3f481e10b2d20f600581cf2bed20de37386e902150aee15d835317aa34a43e6803886a7009c032885906a614c644b88e686a7105c4e481ac857700e405a8011004e019442c82e905de1ba404487cd17222e6c5ca8b931a1e39c451389eb23ea3fdc2e085bf04120d4c2c281e1044606e415d435380ca009c42c80b5002200e417482ef0dd202243e68b9b1ce22e4c4f58b95144e17042df82091fee47d454b8b911a1e31dc73683530f0a079411482a5054e262405e80071aba29246ec84f702b50d4e1a982bb8576131e4478f0a86a706e413b42bb8aca2c3c58a8ad919222f7c4c08ce4841312247f58eb50452399426340b5804e00e40328859057602d43a683530dce082416e82ef207e02242448b9b172a2e4c75a8e71144e27ac11492051cca466c2df8feb098f257c0f08565105245a2104c039004e0d4c37382bb016a1d348b0806510b255a40d68209082e1de444b8d0486a70aec01c80b50e9a4584013806510b200bc1a982dd2ad206b4104841708221ed444b88b311ce3bdc5e68cb3011e454c68785f7135e197c86a88e9106e58621a9c2bb007202d43a69161004e019442c802f02161ba404487cd172a289c2df857b0cbe198c2fb8779001e00fc26381ab00b20d4a263c417112e51421a9c02f004e00e4032885901121ba43a687cd172a289c2df857b0cc61de432f85d50b822e6c7388ff723ea2a5c5c88c771a520d4c2d587bb2832100c71786a109ea0e24576945f15b60aa413c8a49017a056a1a9c7790dd2022442c874d0f9a2e5451385c11a6e2e4463b87af0ce219cc79f85272ba6454458b8f070ac902d68b080270072019442c802f098e23241a98531107a27cc08586e9016a)) (q (ReplayFast.packedGroup 6 0x26dc1578899136a22cc7e5877d0f06238c5e68c771de63e7ca9f49b7936e1dc46b784e91ec6070c22684e70e6a45ac45180fd055e22647e588e3179a31dc7798c9704f209f41e38f9f0c2610cc61949b78ee235bc2748f6309ae070c4dc844d09ce03f439a89b70f6a0abc44c8ed31f96293c63b8ef3192e09e413e83c71f3e55bc2198a76936f1de43b88d6f09d23d8c26b81c31372139c39a89b5855e22644598d488ee313a47b184d7038626e44da84e7136e1cd43378771055e3f343bc87b1029240c27e6c2010a1e113407e849705b23f3445990cd026e0524166824104ca09e40718a8704a63b2c71650cd81fa06445278a4d04a631dc6a18b9504fa48c40db87c91bfa49aa7e6c93919f926e628782e10ebe33247da8201092f399c16580db04c9070e27184d71ec613a486681c30ebe4d1466441c3892e139c27480fd219a02347b1844d13721cd47e6952d04f209f4a3d943322aa29441298ab1172a453c3e6867b16b6070c0df8ae08387070c03693172896215ca8251558322065409f80790387286c73681c30cd93f3624b84e709d203f4866808d0e6a2a1c63b825317223dcc75d8191032a453c09f813900f2233c6ae916b22aa1de497a449789ce13a407e90cd011a3d8c22687350d42199c3358d6f1132125c543825316822b1c0c8955d0c260f0c4398f98892f03f4a96827d092e293c77983c71eaa0bf498b4497a8f603f413e952d1f1a0644aae808700da4c5ca9b930d1eaa2c647e68ac90ac62d0c3f487eb092e184a866cf63089a13a427380fd0e6a43343508cc9268e1b4c3c2952d04fa1f140db8b9b1bb20ffc66050cd9ec6113427484e701fa1cd48548a8704a64d1c7b990cca68f31dc5c88a8704a613a427380fd05ee453c767901d213543367b1844d09d2139c07e84e309ae1cd43b1875f19921a849a290a9150e094c56388991d9e40747c683c70922338403490cca68b0bcc3818deb03f63dc2854d52d04f209f412390a8a1b70bcc86d533593fa14e46a243b79f5e1f72021c2250456010c0f743b5876a0edc30b437196b627945f782fb06e2249a998c8ff1a89211e196884706e94b2644685d90c254b1634189ac9c3f387c3ca878f16b54a6649593dea50b1f340c986db24e74f3c5ac527184a64f0292dc0451f712d8e6138d9c91b30b5465787e09187216c46141358dce2d8a098c131001604d246bc8d90fea235a56bc85715ad183e0a6860ea4a716c4ae2471b8e3610a245ec7ed11790fde1fb87a8a1a34344272511383124e8a818d0310ec5125e0a3849694d729ac6f15059a0b2444a927c793272d492e9fc93ec9c3b109c70e504381fa410a922c9f92b9948d60dc942ea33f336c8cf4d9b85da366a505c08114152a0e1798a828b1b19bc2c64d7b901235ea159c2b32b4926fe4fe89bea1bf046486f5219884654d2232c46525891f664fb87d89d2b3a547a0521193ee4fca8d5d3d50f51444e8d590d8a1c3212488942cf859e4382864c8b521913cf61738f3c91e70b9c479520b90aa4b228f8c1472b713b1e35c8ec6a3df0404a0751078f16441a38cc8570e3147863c9950e95bb13fc56e51d38ec653728e7c6e728093cd62328f349d23215c74851c19166531a8dac7f326ad46463c39334a2ff05249a25169a39e41227c1c7891f053aee0c48eba8a3327d4a0440d39c2a034a1d6c51907590a2e49e91e0850b0a141454e3b927a38ea8b3c8cf268d45364679348a27b10248e05131881e474a5fac0cb17e9099e0718266a25f00dcaa148538a9a214c2e05123907225b288dc8a3116a0e9420051059bf214b40f98e76a1cf239c4728895116a009a871c77922be22cc45a87b4a1c307cc12d8e76a1bb11041e84bbd91662ef286ac2cb08020fec0f98f1c98772f346878c3b135d432645188b10a36100283bc9f128ad25d64f88974a0bb091c15340c1882e030472f505b93fa30f281ccc1f1ced387670e8f1d08013f7e44a8cdc85e3102c17892191d273a4c0d7460f81e6176c320863f0c1e1e3cab64f8b910e44f216bccdb05ad3d6679895d311ce238c4d58843138a1ca44c78a1518153cc644291d711c53c2e42188ad11c93bf644a80269d53105c72f4e518f5a1f92722cbcd1a1e26bc4748ee89be322c442c8dd7912a23726ead153252136b60ec823e9a0b1ed428e90c9194b14742148c8389860b2262ec1d5197d02fe13e8277017e0962624c8b52b19311e4888970951f1d2c44a8a8f11cd30ee4748d4497d307cc6fc4bdd912239425dec8a3116240e47174b9d93fe0bd46578c3c96572cac67489ff12da11c47b14b2b92062caa572c02f15ca2cae7a08aed1eb92b96572890113fe00bc0138899165605b415782dd29b222cc16588e317aa34a45ce8a5b0d9a2ebe67b87cc973b05b40138c2d04be19c4363820e965723fc4ff802f004e2264576816f0f6e3f0c3a58109229e2e4464b86130baa1982576c027113222cc4718bd51a5233dc8a74ae591fe00bc7b18911004e226423b847513e628bc0b682dd059528be3c589e093e705bc3db841108052786459946d264520f627e832928ca02d2017c02f107a240c47f8a7f13bf45c44f88dd31cf6516241ec83d13e24b044b549c98a9a152cb00498b9f3e3294a96483da58220f24c4c99319f920f601784e9131227c441e898b19fa264ca74498b804e) (ReplayFast.packedGroup 6 0x307c0b68011116a472c5e68bd717962f5463b8ef31a1e28b46c48d171a52480c90089af135619e43e18ce70f021dec74b8b5b0cda303450d898f066a49da33cc8970e9a26bc47792010da219e43bd8af31b1e29e405f4679912e1d344d788ef261626ac90092030c82190c437872d1c56363c33c4c3b8e9a225c81c8e671cee00443bc813702d605b445a91cb179a2f2c5ea8c771de6343c6c48d171a52480c90089af13564c2c32086432b4e1f0c477886f0e5a363471586798cf223de08488970786480490788bf23f213fc1ea8e97159e162432140378952109c7b1874d098237e42618c9b0a12109416c803702da53640138d05251e1dd43848605251e05b4284841121ae0fec3db94cd120a25c2302c109112e22cc4718bcd192e343c30b8613241e18140d9889e806f454c64d84a9084e3d8c3a68df9112e00dc4fc93c9116a30ec4714679931e30246058c0d15e62cdc53e86a504b218ec13d81090be100de25482d9084a2ddc01b84271ec61d346fc88970986326c28484af19ce22c44718bcd17ae2f2c5ea8ef31a1e28b46c48d29241e26bc4d590b10f863d6433c88b1112e04dc0b58c1f0c82190c6ff920300221a9444e957711ee38aa01bc4271ec612a43a68df9112e130c64d8509084a0b6420c8cb10a8e27e467388b111c62f5469487c30d9a2ddc11f8d4d0592307c01b83869eb335341644c9b895e109c16c84d319364d9426a80fd1ec6225c3a68bb500d2021c9a684a90e2208fc0d9827d150e31dc5448d371722306c7ac8bc4a69b225c42b8c3f11ce08149a58bd50da234a49a653978f0e22c4ae35365884e4d94522539388b624929b2c4a51936134c21282d909ae2ed49c9806903664d9411f539381fa225c3a6827d150e094c5638d371da606441e188e3081a04dc1c490c8a6cb134c07e8c9b0d9a4d94388938d1da6293c74f8c771de6343c5ea932709ad4e36157840d112e1d3410287cd21fe56145c8536589a603f464d84c30a120b649b28ed303220abc09b8fdd05914d9661f84d69937134c64d84c30a120b649b19365094a4e3426b80fd0e9a2ed40349393179a2f5463b8d2904fa1f340d986cd047d4e4e44b80fd11c622cc3da82c9026e06445278c3f18ee3bcc6879326a71b1424157817d081a225c164877909822f1486b8b95114658129b2c5090986326c9b184d305b24e3416487790f6a4a3c9b282af176a01a404385670e0e174a9b2d36517aa34a45e284d6a71b134c28484c319364d8c07e82d9026e05f40c8841b149e3a7c63b8ef31a1e2f549b2909f187e4c9a9b2c4d31166238c44b84d6a6c70b6494b8e671cee1ec4947864f02f24314865857326af3b843114c9b884e326c52253498652245c27f949521694d1e44b8e0129fa26ba966cc971a1e185c4d288eb0ac5326e26b84d30202130c284842505b2326c64e8779059204dc0c892cd149e228c1588d0f2a664bde4bb8ad0993b22643a587c9193a2e445ca8c771de6343c69b827d078e10cc6f04c9b89a60404261850905b2326c61f8191026e0b243bc8fdd1da61ed445986c89fbb12942068fdd140a13044ed90d6987f094c5ca8c3e99371d2c08092f7268e064464d813715920b24694877928561ed29a3c897149e094c63b8ef31a1e2e5413e8279078e26bc63387c90e560bf43689460a5ef225c3a58101268e38041e382fd1936293c1298c771a1e2e5413e920f1b1e319a64dc101112e0f1c17f82fd07861d2c0ca819100da021c09b80c70592286c3bc8b1925ee32742b18c9aa68f1d2c5648ac71d3e2a246948c192aba09f4633920f135e10dc6c753458bae176c64050cf8e922f2c5ea8d891a5219043e195a70bae176c8674e7581fe225473a52f59bb63a84ac652cd81fe22544e0ce8903210d963a68bc522be365c5cd8b9510862134036807906ca0ffc5168d3703220f9447180eb13811b2644a86c8a513228c4598e04a4d702cc02a82ca8ae31de4871874d13fe27d43738570a2d7106c157515594be35b411f418380aa060a5bbc66f16ed43366f1875d16ef07d47b846f1916612a442b88e5179e27ac5eb8a2d07fe2f3464b8deb095e11ec0a4818f1bfe01b403c808726a6225430986170bae176c2ec8a1b190a481c5bb8ae10cee1bc4477891512b140c681889fb055e106c9448e0aa06322c444b88e31cc7398c5eb4e3f80d2063c74f8bd5234a12a470b8e109a2334444d74dad8ce21c0c6d64d9b8852097c70982da913f31dc7798c9704f6222c9018613259a561a3d5c5f306222a6c59a438385e6129411e81f103e608fc9bc889f1bde1eacabd8697225e4e041c183870b360d64206489fa0624e6c17984a5047a07cc8188f63047e2fa40f893791b3643343f0893d140622c48e58bcd18ee3bcc64b8d0f0ce2227c0d9867303b2074c0eb84290eaa003c71f827b241e185c5d195792b0d433644f81f11f6a1eb415b82bf03a61a6c0eb81310eaa003c45888e3179a3bcc64b94a12a4e184a6cdd0311ed60bcc252823d17d2227c49e88b123962f345eb8ef3192e0ffc1248017004a063c30b81490eaa366a818c2f3094a08fc9bc86970ce13f3642b91d09f97216437c8a5a98671bac3e68b951a6e2e6c55b885701061224a2088e507ba0dd24dcc50f084e0b644dbc1f3092d1dc639a84e709d23d8c26b80fd089a070c4dc87711ade))) (q (q (ReplayFast.packedGroup 6 0x37ac27482d91ec607cc27191531b623dc22a1c2af11321332284c529046d13363a580ff076b22cc4718bcd17ae2f5464b83ff1a52185c0ca81910f9a1f2400c86770f0649ca1d6c74b1132360a1c1c7870292365a16dc0171bd64f2401b82d90832105c29484e91ec6138c22681f305b6125c3bc87b3057a1ed433883831c2208f47b681b30d3602a465981a12072216412080e30c461d2c44c810904f6537c7044383916a1b3438486910e0e1a3442b8cbf2b1a01a404d8cb303422f3c5ea9039046a34a407185c11caa1f0c311860b0c1245e216dc2d9002e37ac2948f6303e6113427184e9082e10649e48037092e0b6c6778f7085b722cc33786731a9a05b40138e770e962264084824111c62f3463b8ef304f63d547cf83c700424c5a15eccf11c221a5c7b842b7857a317460f42618f0e36743e189110d9a1b9c4b7423785b24a2a01bc9fb05b200dc7da87030ebe1f9a0ebc70d015a0e0a01bc2d9002e3d8c274850f136d005e26b81d70a7e08dc01b850905b2005c254870f09860b247da809f1ed5005e0eb8261056e08dc26a80370a12109c16c84c31bf253241648e7701fa225c3bc870303be0b6c20688b1239605245e68bd717963bcc64b8d0f07fe362490183c71116483c0c786430c8201a400b8047070630ec8df42db806e0b64284823709860b247da86730e060adca6484271bf2225c26a80fd03ae14dc13088b1234a40c44a58bcd010e01e47798c9726a20f0c1e38755076a36146824261846e00dc213842505b209820ebc237006e1424213842505b208b40eb82618f5a3292116c4a91406151a0ebc2b7046e135401b8509084e0b640eb8d550a8e130c26080fd112e11ec25294c9059239dc3bc81df03e252a411687550de108b645f814926a2215c0438c7f269245e20ebc2b7046e135401b8509084e109411681d7094a37e46cd80fd0982532486491cb179a3bcc890824883af00dc11b850903ae130ca6441d791ee08b401b82b7046e135428482d903ae03f42694231874638720ebd1a517ae0ffc0f881f5084a075c164825f099a0b6c130867121aa05240c780870ade08c20ebd1a5179636245eb83ff179a325c45887791f6a1c0c3e781d7031e150c043854926b21d5444a861683af19cc8d28bcf13d62f3464b88570292050c09e83ad001e00440eb8d5d190a08fc5b98aab08f6320c474869f0ade15cc8758755112a379a641c9eb28e225644b0808726b523de11b850905b223da2a1c643031e15ec04385ce845b08dc28482d911ee01a415b823709aa00dc28484af084e109416c81df045a130c6fc84c129920b2407e8897206243247da88e31c2602b43398bcd17ae2f2c05d91e11de6343c1ff83c3241e063c5ad8149157a466442f83a0856f08dc26a80370a1212bc16c8c830f5a37bc26b82b71406150c60281af035a434c72f80bb04be02a465880e90eaa225473b885b21e60eb43ba81df2a222f3c0aa8add2619150e01b8c831bde1eb415b88b11406135c7da86730e0608dc26a8509095e0b6420c84170a86104442b889711be2f345eb8bcb179e31dc7798d0f156e483c70b8069015232cc85a93d104be364473b866d03be478270bc897240608f411f81a903be07c40d980e922fa2b747aa875514ee09ea15bc2370a120b6415b88f7898639da15bc2370a120b6415b8547045a06ba15bcc83056e135c01b87030f4e37bc3d68fb50ef208dc26a84af05b2105c44b88b111ee12a491e84c11e421d540848bcd192e385c309823f0baa32cc0d080e691ef105c44b84111a362f345e58ef31a1e362468b8f6b0e6a378c4d7930b11ed320e16c8509190608de261823699371cd43ef4237806e1c0c01b82d9046e326c7ee52779bc61f7a64dcfb5057e326a7eec23702be32cc60f850905b2399c0fa8fdd047e075c3384fdd806e0b6429d87e4846f00dc28482d9046e3ed4a868e669b1b34dc7034d85912e176c3098b45192e2b2c5e683c706d6239a682c0690706158c0368d84846f109c6fc84d501fa3d8c09b803705b208dc29d893d0562472c5eb83ff031e01a411e823f057e1a5c3ef4237806e563c01b82d9046e341434b8d8d1c21341601b82d90fcd08de01b82d9046e1a5c3f34237884e37e426a80fd026e00dc16c8d05031e01a411b8d8d857e1f92682c03705b23a7c5ea87e50952129401b91a50f59326e0af8c1f1966075c11b4c3b8eaa03fc44a86130c2e063c2a7854b00de4dc48f0934495bf215c73a4775912a22d44718bcd17963bcc6878d891a2e2b5c4a589af0f2623da01bc427006e291233cc2fb0779181645a874d0832105c8e58897179a2f5c5e58bd518ee3bcc6878a2d1b12345c6949203261626ac90086790f861e1c39487812c262d6c1f28c0d02070e3c4c7403799361424257842705b2130c6fc8f63098200dc61d81f1020605ac20890d707f60b2478e8fdc8207109c7b180370e9a37e42618c9b0a1212bc16c833505921de408180270f6a4a3c3ba88b30c0a472c3668d0282070b6428484c3095e326c2138df91ec600dc19a82c90ef230ec0fa874d112e22d48e58bcd17962f5463b8ef3192e343c6c48d171a52569c3e18d0502060f1c17c82fd094a106456f4d058dce02a43a6930b112e26ac90092030cf205546ae8a1b16b22c6439685630ce218ec306857b18290cd63a68897026e) (ReplayFast.packedGroup 6 0xf44bb8749021213cc9018f9f078e184c22182fd0e5a32fc11f822f03be1b3456e87c30ef20fb215acea9011e00dc0cd889502b2005c6f582d903aa04242798443088232fc0d7836102d6057c15a88b51d220cd446e91751f3d029e97388e6811f029c0478e5e845f29dc98b827a814f105c047c0171bd6023c9c782d9002e37ac9bc80371b5a13ca047c0370336225416c8069015232c415c82bf045e023c20b841119ba2f345eb8bcf1a1e2adc85a853f0fca563c7db87ad116a0b8a047c2bf03e6077c054809b183e32c40478cb3006e066c44a8159002e37ac16c80a7296a151c06b80d50eaa24f487994a929922f345e58bcf15ba343c8f08e9a857f005c04d8c1f05b205641658fb51bd61c0c70881d90852113465880a91bde066c01b87ad1be22f346878bcf116232cc81c80d50a120ae405384c905c610420cdc159002e37ac16c860521a60afc04d8cb30342066c38490390596038c7da87030eba384434d86228e131814869841910ae00dc0138411116a105c44b88df17ae2adc15f8069216a4f440548bcb1a2e2f3468782d903be07d494b822f1bc6480493b91c7241e1de48f093ff15c50afe30290d30832215c01b8027082222d420b889711be2f5c5168bcd1a1e2f2c0ac80171bd60b649bc8de3238e4e3c38492010352483c09b8dfd1bfe4e640ef81f3057e10a43ef842b0e1a2b848f08b5a8c0b009c0ac80171bd60b6430292970a1232fc11e81d3039e307c33895a927221eca284c09b0a1232ca302c02702b200dc00b8deb05b21d34384860500d2026c0548cb3011e32c415c8c1f0dce02ec4da81f503e610a421589b7179a2f3c5ea8c77046a27ac694919b0b7e1f0c2be87790f0e1dec16495b7048219c43399253003e09ea4dbcc49082252a429883a4936b1b9c73b82cb01c21de43e18b951a6e312420893c921ae28144ed4709822a45f40f881651e71181616c8605034e307c008813724821b9c42a8159002e36a401b874d004e439c5e68bcb179e2f547798d0f1b1208d469494bf0f861de43bd870911ef26dc6fc47098dce1d3444b9203135e48046bd8b592336314c0238d5c8c0b00dc3a6802705b2106420b841110ae225c45a88dd179a2f5c6878a2d13564c2c0d48137183e004430284b51de1161626f8f5c82b30b6400b8deb1eba0adc0ac8585035d056638482d9002e37ac7ae82b70856144c28b88b309ea00dc20c841723962f2c5ea8d171a52056401387871b3a275c9ff8915122e364444e927f25f5056645991cb179e27ac5e58d17179a343c64b8ef318ee225c42b874902b206a48f794ff0c261a34a9492011c2e252c44583c71c461b3490382fd0f0e1e0ca97889e8e130b6400b8deb1eba1c249bc8dac8e13144c28b88b3006e0b6403480a919620ae4ac68bcd17ae2f3c6878ab7216a16142998417239a41243b082e31bc5161615c8cb100d2144c28b88b3006e02a4ac68bd7156e42d45e68d0f179e0b6400b8deb1eba0adc8698e5f296a0b8e44a8acf0eaa3a6c489832d0b0620ba15bc15f19660ada11bccb1070e32fc11e8691225d075600b8deb05b200f65228285007a07cc17190388347245c74d40db821200dc00b8deb05b2036c2a384f51eba110c222842b0346238c0ac8bcd17aa08fc64b8d0f1a521b3430b920f0f861e1c3c195b7113d068e01b80171bd611bc471815582122f345e58bd51de6325c6878d171a52222c90186130c2e394c90789af04c2152c2f988fb16f62cd206dc109006e005c06d81f3085210ac0d188e3179a2f2c7798c971a1e36241e3888b2406184c30b920f135e2034012868311f62f645f08b311c6e324458b85f302aa52fc2b141a3940a00da06dc037002e37ac16c852d09e6110c65f809b1966307c7139038806f005c6f582d9006e08dc4ff89f5055e22cc06d81a309ce22644718bd51a5205649dc8cbf047a16143668f5d0a660adc75781d5034e1d2c09980d50f861de497646f1819237ea346c77d0e5a275a317c86f1319161601b823713fe27d415780db0346139c0ac80171bd60b6465f823d0d2219c435b82cb092e5072284c25b20710b5e0fa81f30a1210a20acc8b31132238c5ea8d29179e08d45eb8a2d156e2f2c03480a9196632c415c93d1216a1b9c05d85c10b7e214c2a7854b02b213e45708d91190a526c2c294cb0f8505666958ef1141e4e1452583e302b2380c756857d0c5e456c5b641a3846e27d401b80db004e1e1c15788b313fe068c11b89f5006e036c0138787055e22cc4ff80171bd60b6405492410832215c8ae86cd047a07c48be82d681b74ee406d45718f0e05247699487149915be76983552475150e07b93ce8a1335b494842db8e96150c3be89b481b708dc29680da8573215c42a80ac81b713a416c82b90596399c06d801704c90ae611b82af13ea22cc4ff8037002e37ac16c87790ade0ae4274850904ca0b6c0a480d5252a15c46b6823d00d2065407f91488ae321542b8460b9c2208f47b681d303a2003c338842929863c9a2b7c77905b239dc09b84e90a1308dc15789f5116627fc01b80171bd60b6416d92e903210b6e1298e9f172a2f543e588e50d9a1b9c42b954e846f15bc11b82db002e37ac28484e905b2139c07e8f6303e600dc24b877922d6442465f823d0d2233ba304ce11047a06cc034857384fa3f5c0ca456f802e)) (q (ReplayFast.packedGroup 6 0x37ac16c8513081a151c19a889701fa13cc221823f1c2201a47098095015a077c0fa8bb5017605c48798a03127a2f345eb8bcb179e0ae47798d0f07fe08d41e383c32402483c0c7838921ae4e9c1858143299237bc0718cec861711bc524815d2332478442f8b591aba009418592590b7911be0038af10daa01ea19ac40d0a260cd200ac0151ad9073e0038a1b190a29243f79151115a057200ac1cf002a215c01b803d0d9a036c043870303a31d346338cf920a62e6c5ca888f110a03ac07b83ff1a6e289c6cc88e503a216fa1b0c8b301fe1d5415b8e530a9e152c9e78e2306831aac5ac42b7912a03fc7ab428185b2005c7fc80db04ca441200ac281056e103400a83359bf233847f98e1305c705c4130c3a507f500560e7801510aa00dc36680db112e09844734015802e0adc01b81cf007a1b3406d870d015a1d3463390f71722225c07e8bb5187e13cc63b8d0f2402064413c827d0856010406280151abd0ade6b68281006e073c36680db002e0b6442a87030e9a438c10288f680f701ec01285c0850300dc36680db0a2e144c4598585112e238c130cbd51a52319c38141cf806e1c3c06d874d0d9a00f43e68b95144e34dc5cd83ff0e22073c0438859011e574c2df88e711ca366407580f7110a07464128a16839f073c0e881f3006e1c3c06d874d0d9a00f43e68b951a6e2e6c1ff8b911a1e31dc38880171bd60b6489b8e5712ce0d0445994271e62239432c82b703ff03ac96f41cf806e1c3c06d874d0d9a00f43e68b951a6e2e446878ef318ee073c38841d1806e1c3c06d874d0d9a00f43e68b951a6e2e446878ef318ee1c446fc81cf81fa2ed4993808f00d24e3206dc03709ca225c06d86cd03a2073c0ff82610e92454c42a88e7179a2f546878d290f861e0c85e42618e06036a0ffcd6d01b5073e0e8942501b6139401e8037002e37ac16c929702021b3444b87030e92454c6b6885511ce2f345eb8bd5192e0ffc69486130c2e073c3e1854b0ef21c9c0ff94a483a3509401e80db09ca00dc00b8deb05b24a5c0e8826083ff35b4034807b00de32fc50d8691204a19b20e7cd6d017603b4140818f00d2021c2508cbf0852073c348800f03fe19c2140c13b027a36f2130c703112e454c6b6885511ce2f546948bcf13d608d45eb83ff179a343c77986cd04c232fc03485bf0b820a1416b82bf050203b40c780c707850afe01282be85af19f4167c8ed135d0a1639c84990f850a0692993b70d5e2c3c93a8c5883a30b6406d9425252e1c0c36684e5006e225c0e882cb22a61de46b6885528a10746142801705b2036ca1292970e06139401e80371bd607442a382cf26c605f40b982810836384c65f42cf85ae225c15888e31796362409b87030f0e19042ea82cf04b60a049068cbe859f225c15888e31796362409b87030f0e19042ea82cf05af385414442cfa5fa55d215fc0f9078d074606d8037140a454a06dd425252e0b6400b8deb01b601a401e84e5006e225c7088f6d03a2074c21482d7251e0afc00782cf026e05c406f88b511c62f5c1ff818f02024bf215fc0db001a0afa16bcf4b1c210b0693582c6857f015430541ff9272468c0ff42b784fa06540d994ee856b24e4a3442618d220a047758712845f1eb416c8017006e13cc142930083e30504aa241d582021d5444d88971de6325c6879203078e222c30b86132402483c012831115322cc458d8e37192217cc45d8141249d066e63b8c971a1e09f430b9201135e10dca2e4159916e4e520aac2d70479036e11f823d03a203060f98428811f1b343878711010e414201ec03d0182066c0478037112e005c06d84f30886337423740db807a066c0ac80171bd60b6406d80a902a9066e0ac808f007a030401b80171bd60b64658823f088613ca06dc03d02b2005c6f582d901b6055611e81f503e6375421440db807a03040ac8037011e005c6f5806901b613cc09ac4451a89036e42c8bd7156e2f34687803d0182036c01b808f112e280c4fc874d241e42c44d781350db61b3c5788c9116b62be45ec94632a42123c22892d311f5036e0ac80db007a030401b808f112e005c6f582d902d610449e4822d13f21d3427984430882108c2378e11047e05540f88cb3196202eca5488e7071203845e68bd519ce3bcc6878d2907860efc90789ab0f86042417f86db0d9e009c458868882b300f48a9415590b232c487f41358e9a225c45988e3179a2f5464b8d0f1a5226bc3e187870f06009c0cd8109086e56dc30b40db811e00dc01e80c1002e37ac27a85171eba144c21581d5045e036c6a287110e9a225c45988e302aa2f2c5ea80271a2e34a413040db811e00dc0ea874d0a2e00f40ac81f105b2005c6f58f5d056e144c06088970a6622cc06d802722fa1e1c09a81a6845f11147ae41d5807a056416082d9002e37ac2898517018200dc44b8a030e1e22cc4718c9b1c8905667ae844302b1066e084889e826b144c28b88bf011e00dc3a68f5d085613d401e80c1112e01a40548cb110b238245e68bd717962f546878ab71a2e34a46ce87c3026a0ca4593415985b2005c6f5803d22a63842047d42503a900f6047803d01521b9c15c819b006e1d2444a8cf8807b066c01b808f0e9222540ac80171bd60b6475482b50832104429f885721ce2f345e78bd518ee3bcc64b8d0f1a5226ac4d788ed11de) (ReplayFast.packedGroup 6 0x4e141e1422f865a4a0a0eac2d90142005401e813503060b240aa80c1116600dc06d80171bd6075411f8a5f01aa038c117418382aa028400a803d018222cc01b80db002e37ac16c813701a6060c0ea823f14be037c117c22f01fe372c790422f9bc64d6431141d5802e07520c1c13702aa07cc0608095007a22cc06d958d17ae0ffc0c780fd1bf1055600a803d026a025400b8deb05b23db411e82c1002a0b6400b8deb1c22110c7ae41358142005400b8deb05b23ed409a95a31eb904d601e80c1014237bc0a48fb5006e025400a80db002e37ac16c81551c2208f409a869b0d2e034c0c180df045e1f9a0aac15517d104d601e80c1014237bc0a48fb5006e025400a80db002e37ac16c8e11047a39dc09a82bd0d3609946e880d501c608bc9a880ff1c7d08be5018857056e188a060c0a1012a005406d80171bd60b6428980c1056601a452f8097045e0e940b884091ff237e486a83fb03e616347da8def069e384434d8f9c856708f49bc81f31b5a10a2117c037112e030411780a1012a239c47188571162280c57d422f807a036c07e8e628183144c01b803d012a005406d80171bd60b640438859018210a46fc889701fa239c5eb83ff031e04dc0aa82c9088608fc6e8826483b3050c6404155807a036c07e80a1012a005c6f590311bdd04d670882cb03b23ed2060c095002a00f400b8deb05b207cc0608dd10479028604a801501b600f400b8deb05b2028407e8155026a374411741358566036c01e80a101ee03ac07e8037012a005400b8deb05b204d41b083d517d20b1a1eac7790f6a22d4185436185660554006803d01b6028407e809505b210247fc83a502e2435c4ed90d4826b0acc0aa800d01b600f405080f701d603fc07e80e9012a005401b80171bd60b6409a836108123fe41d28171140a52a486a84df03e60af45bb93bb14710d8600583610bee4314185877913090c2e1b28bc502822e5450d8d3724390ace0aa803d01b6028407f80fd01d200dc3a68095002a005c6f585171eba144c09a830b05660d860a4878706c90ace00585f7218a0acc4c2430b810e216419a4155807a036c05080fd1bf2030616c80171bd6005406080db0a1e07cc7b6800f00aa3ce2050c0db007a00dc3a68095002a005c6f582d902aa2ed405080bb0182297c42c9053238a04d4140c9f92a71030611e926701810286050803701b61d3401e809502aa06541298b950f921a8c74f8bd52ba629445588a4f1a1e31dc13e82791e6219ec39582810cda2d645ad841f0976298450a8be113523b0442190b719c90a06050803701b61d3401e809502aa06541298b950f921a8c74f8bd52ba6293c6878bb5002a005c6f5872b04b229e45128a7d15e61b7490e88a3026a4544ae84155807a025400a80171bd60b64034808702a9028606d803d006e1d3400a80171bd60b643e68b91173631dc1ff80a1032a01a40ebceab047d028601b803d012a036c3a687cd172a34dcae980eb01ee02840eb9151190a01b40a08c7283af00f406d80fd014204d407b80eb006e02543a687cd172a34dcae98b911a1e005400b8deb05b237e479881f3047a36f40348c730286073a09ac8a311660ac4289840908020e9414040a181b600f407b80eb01fe03f40748037012a1d343e68b951a6e574c00b8deb05b22394471885710b2210c44287ef143601b463981431472137c6fc81f3057a26e204ac0db007a00dc16c8095026a395c18580691c2602ec05681d7226e280c459874d066a02843e68c7317362e540a083ff1a6e065447180f7110a321432c40a1807a036c04a82d9026a395c1858069015a075c89b8a03006e1d3419a88b30db602840ca82531d3e2e545ea87c911c6526c442865881430b6409a8e5703ae280c18580ad0d9e1b6c01e80db012a01a489b80370e9a0cd4420884b01420e0c8628e13017603dc1b08d970ef214b41ea4361916605049e78a1b16b21fbc3be88852b8d0cd6459915f11ca3c643be878317ae2f5407b83ff1a524a120ebc03d061602b403480db006e0ae40eb8ed703a1075e18582b9007a0b6409a8e570826025400a80db002e37ac71d88b303ae03a407f88e5066a2f2c6c483610a5a37e42c584df03e63dc4708869b092e1de4a27864086c30c2c0508135218a37bc2c283d483af025409a84131c7622cc1858e13017601a416c803d002a036c01b81d710aa23945e68bd717962f3c64b83ff1a2e08d40f8818f026e05246f78c9b066a394c1ea88950c26185c27a854f06c2286c5c643d5826a0b645f482ca86c3152c42a88b31c461c9c3ce86a306c216fa19ac03d012a05246f78135002a036c00b8deb05b21f7c26f90cc861704d400a80171bd60b64117cbe9047904d600a80171bd60b6409a823d047e07560fa81f317a610a209ac03d01b603f401b8897012a005c6f582d900d22ed40ea8a03026a22cc4718bcd17ae3ba468783ff11d2063c4d781490eaa44ca09ac0db007a00dc0348bb503aa280c00a80171bd604d411741d5807a02b470980bb01b600dc0348bb501fa225c04a801505b20ae44738bcd17ae2f2c5e78ef31a1e0ffc68b823513d60f1c1e1888b031e07c41ec83d5026e05246f781d50a2e24f416590b325ee0fb20eacdef112e343c900920f061211bc0ea8b850fbe1cd46f1930b0d421e747114095802a036c01e8037002e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a4159810f0ba240bc313410f8b321674338810f0ace297c2fb8622857b215c05182b7114652c42e842b7a17e003c0bd95148567215c6928bd717960ffc6c4934b04061c8433641e990ae412c76886e70d9a03a40f48ee107a6051ca53427b820207a20f5c1eb032108be44b88570386239c36e8bd716b201e41ff9138845b2bcc3ad41f5826e504c20141f3a45a4ac20f5c06d2899075603482b92bc1070e44b885711ce514467c8bd70f0a1d141ff866d16b244e403c806d295e493450d41c18e3a29fa0dfcf931ba500de01b890e8337100c06e83fc830744e45ac40379022188a00bc01505e6005c0468189006e011449e8e7302022eac274818300d217ac74f8bd52395060e00a8017011a062401b8045094a2914274899b11e500de00a8017011a0624060806905e6005400b808d03123cbc4fd840d006e03a452284e519c2225c08090f317ae0ffc0c981472175030620692a4806f005400b808d0312129438680ad1505005e17980170e1a00dc49e8e83006e0bcc00b893d27da00540a380c103062b7c00a80370386471a0c1c4a9002a00dc179893d2635030600b80370e1a3cf201bc017002a00dc4fd8a030182051c4588799234a2f345eb8bcb1de60ffc6c48d171d76064c0c8820323e201e403680c3000e2c746d189790e5a0e5c8df40c1802a005c01b870d05e6030419b809714be060c3b28ee10bee344c0aac5670c45030600b8015008a00dc4fd8a0302aa0bcc06041558e1a225444b95f1025f046478681288183062442b80450e1a4404473806900f201b45e68bd717962f3c63b8ef31a1e0ffc68b8191027252bc0038c8516e62a9406085d1073616642ce8f551a620f1c90091130b6606cc1b38c830f2e2454860827c81831d540cd4037802a005c0229383006e06240608155037e37dc0e088e722023b945e68c77192e04ba0e0c85715f506fe00a813591623a2475d40c1802a00dc0c4801705e64d4ca42875910ae422201bc017006e1d949aa4037802a005c02282f3215622c40a3938302aa04044e04017802a005c022808710b203040aa8037270604048804037802a005c0608135028e00dc0c1cd6509c9030600a8135027204fc0a38859006e005c04382f309ca42cc89989fb112e440447380f9179a2f5c5e78e37190a343c55b823513d62c3c9e880c108fe2b844be89a724ea396a060d0eb06ea0ddc9d08ddd05fe030209ac859006e005c6ed8e9f17aa04d4272897311c243cc45890b2826b04d400a8ddb002e0114179810102aa373c7fc4135802a376c74f8bd510b2005c0228087026a44040aac895113227ec20490da826b00dc2728135216627ec44b90f2826b216400b88b1238900de00a8017008a021c1798189006e27ec9c1819510b229345288e9f151a36245588bd5298a04d40aa87632166441c10191f10afa160496a8b3914ce060c2f88003048613b49494183802a2d2c2768fa082ab21640c4808701c104d600a8017008a00dc4fd938310b2062404381472166038644c9100806f00540c48017010e0bcc42c8195220247145278a51112a223c44288ab116231dc55889eb226628543f78c8b1cc2036c01b827d04f204fc09c8245143600840df837306ee11446ec40db8ea6268c2b08e210daa255a01bc859010e06248808885111e47144558a15032a293c6878c771cc209f413c82450486036c01b85012639036e3cb89c5261d00de42c8087031244044478885238a22ac58d8a990fde06545268d17151a225c1558037038206fc0f5403790b2021c2dc804d1435005e00b84e9002e036c00a8037028e24f46ed8a4d1d3e2a346c48bd501c214c49c140e1802a051c17988b5177238243878895111e22143b292da81b724f4179801510b612a498d4017802a00dc0a3893d010e06240c68a4f14a23a7c63b8ef3046a2f5400b93830166225c1e383c305fa0bfc730889710b256d447088ad16362dfc5878ab901b654b4a3d83a081b71d543a99259018315942de40b38e060bcc49e87e50f4a33248e340a1a13e025620d84e6802f1c0c04a8015028e021c0c4818d1d3e2f545dc8016812b00540a380870312063474f8bd5127a0bcc2858deb17724c6a01bc703127a1ea417987e4802f24f417984a9045a46bc20d8df8802b0b6400a80a1002e24f472840178142005400b8deb05b200dc03482b2807b38cc46940378142025400a80db007a005c6f582d901c207d49bc87a71eda00dc0598dd100aa4cca01bc13505b2005c05080e10f4e036c0fa849709ea37ac9bc86a10182025400a803d006e521452f87df01761cd40aa8137029217dc977415590ae22cc4728bd7156e42d451683ff179a343c12a818f07ce0cb407e80f71c364ddcaf4413585b2005406d80e101421e9c33780c1006e00f404a87770fc2344c501814910ae0ada070c0a1002a0b6409a80e10a5a1f92070c01702aa07cc214842b0142005401e8135018222cc01b809501b60b640c182c904820384ac68bcd17ae31dc64b83ff03aa49da0f8c14925e9075642c889501fe1d5415b861703e204ec2a7854b1abe09ea070c2d90142005401e813503060b2400b815503e610a421581df018222cc01b809501b607540a08c9b0fbe1f946f18a03112a03fc132885711c603540708bcd17ae2f3c7798c971a1e2adc56e8617045e0dcc17c8025155a) (ReplayFast.packedGroup 6 0x24b46549474847b005c060874d030608ce00a804522e507ce0c1801503e6011492241f3802a005c0608189011a1cec3a386a116b2075c74f8bd503ba060c0ea924483bb005c060874d09cd060e00b80c10e9a139c00a80170182062404688570e761d1c11988e7030607cc0ee423397ae2f541ff8d2903ae48b45ac41dd802a005c0608189011a215c3a3873b030648b45ac81d71d3e2f544728015002e03040c4808d0e761d1c0c1922d16b2075c74f8bd514a227ac5588a4f18ee2d6c5f78be11126222450a918d14c2215c3a688ab1046209c0fa87c103ba4f441b983751d8211fc11e41dd802a005c0608189011a1cec3a38b5903ae2934546918d161201e403694af14363894121845883af06440ca8079295d060e449888910ae1d343a3818917362e545c983ff156e34dc4f58191032a239409f813900f209b4a5781d30da22f7c645882303ba255a050c015002e03040c4808d0142060c0eb885704663aec0c88195026e04fc09c806900f2021c0e98a1b178e0a343a5918d0d421e1491686d122ba51445c788a310c245247fd857b04ce412c84f88c1104614dc14481df16050a3600a80c10312005c04682330322065403c81d3295e021c75d81d710ae060c050823f172a34dc47388e510c20a347fc89f526d6322c44882c784ce35b415e428d802a005c0eb80c10312023442b82330322065403c94af047e2e5469b88e7172231dc0438069026e3aec0c180a1209614544fa88cf113227b43378707228e460c7558d30847f48b43e487cd0efe4c4a119c015002e03040c4808d03ae215c0c180a1149e29441298e9f18ee2ac45ca8bd5245a239c47288610466427c11f8409027e04e4a6a826d0f920a6413c426d8e761d1c8c68b591436285403c82fd104e0dca119c8571d3e2f541298b95031208cc8d2914f1da21d2c36686e7057a099e2cc859d0252452211fc015002e03040c4808d03ae215c74f8bd511ca228c4738253172a060c0508515213e27d42048899047e1f243e6903f0ef21e2436682bd1ba616642cd893f092611dc304423f802a03040c4808d002e075c74f8bd50142060c84f840929aa215c47288e710c2094c5ca922d14a227ac5588a4d151a293c63b873b0e8e46345ac8b5b16123d8c50a8be117de113441181f50f823894000806d27a2363c11ecd91045f091413941f59b6607764af843111f9075e0c184a920ee02840c189ff1ff212a400a80170182062404681d517ae2f541ff8d29032a453c7688069010e1d2c36681dd047d07563c5818929aa53440f58b7f1636322c50a8ab9161e075409c81d300f20bf40ca8f75149e29341298ef3151a2e548a7874b0e761d1c5ac86cf0d52157450f826d054e0ef427d83a083ab07aca6a94d116fe2ae450a878b031206445278a4d04a63bcc5468b95229e3b4439d874716b21aa415582a509f6140412183a10cf237620e9c13f027232120c1c015002e03040c4808d0e9a060c5c88b9b18ee0ffc0ca806903a612a404781d683a7005400b80c1031202340c18b951a6e2e6c1ff819500f2064409f8139143648744518e371532021c75d8ab71722343c050885711ce225c44a8ff9140a070e8c3834c8307005c060874d014200540c4808d229e2f1463385150ef21e24ad586cd03063fe420489f90dce070c6f5849307463a14200933f026e05d41ab8adf14be166c62b41c3802e00540608c670e9a453c05081831ff227e437384090d9a2f14ad587890a2a06240468df90c1211cc0cd81f507fa3cfc52f8adf079a1bea0c1c015002e030463386cd0e9a453c82184a924a9028600a80c10312005c0228f73149e3a7c63b8ef31a1e2f5408781830d9a02843a686e109524c9ca9c40a1802a03040c48045014202320c1c015002e03040c48f7304a62e54022808d18ce0282087c045031227d44fc874d0dc1030600a82e5038612a4060804503a903060e182e5002e00540878f2f081a03044ff89f900d2384c056878b03a61394522889719c2066c45193eb11c61b6c3678bcd17ae343c1ff8eff0305074e172810f0a5a3cba087c10f002a005c27284e901da03e40e986710d4208bc44b823d0e8a49fc39c8b5b14362d64703806d1d4244e211ec78b229e55345ca8c851b19074e08782e5038612a4272810101d2454c00a866f03a61daca808d2d202e0a342138dd104ce0552117c1c30952454c0fdc9f92aa1043e00a81c309520b9408781d593f24c6a087c015002e13940e1915309520b943c581d504a63a7c5ca8bd5229e3b44a6a94d10e6a19d40f58a1509d2225c8e18e8d11ce238c5ac885911621a8433881d3175a455408b810e83d7210c98c41d5838612a4172819500d23c8ca8081fa8387139400b801503aa215c0e186dd0da225cc4738bd717aa0ffc69484e9238619b45ac822f295e07ac89c41e9922214620e1c01703aa215c0e1897328a1070e0ea8015002e1dfc0e184e883ab005400b808d01da03e40ea823d0d9a35b442a897319f25144473877f0f0a2f5c5e783ff046a366450d92b70cd9075600a81e909c2291453f897303aa04dc0a29413081a4a9a160c735185e33e211ec4a505ca08fc11e81d303f719c40fd8a4485671b9c42a8cf884f71e2445a8d4883d3005c00a82e5008a13948258ed103d23b5c06041e984f6412c76886e70d9a453c33a8735245a)) (q (ReplayFast.packedGroup 6 0x32d46ae81070c2d068e2818857116622544738bcb1a2e095c5e68d0f03464c8a19bc01702de1044013800b05de4184a5a80e915a21d544be897b0786536c309408b804e225442b80a90a0622cc46f8bcd17ae3bcc55b8a2d066e47bc7008f9f069a05440a5808b07c60f04194930c8117009c7798e01069e001c9c28a3b011642d21a7cef323c90d3644a88571166237c5eb8a2d179a0f9c1f48dff03ba0cac81393850ab2214219bc8b310ae04dc8b083e707d207746fe8011071a0cac1dc80071476022a179c8b3004e2254a7981af0eaa04dc56b42e5802e0bbc25284192a2d0af600b82ef082e04940d841c590ae22c444b88df179a2f5c5e58bcf1b12345c4f581c483eb005c177841120c9071651687990a06055ca1a932327fe095c4eb8ed907ce37fc489897b1d320e3405986451c1a2834764855b10a102ce1c6930d0dfa46fc59a842115e612140e284388017005400b810b01660b94179800b082e07d40c2c1570f32215c4598503236e239412a8bd717960cb45168d891a2e0f9c0ee8dfd0c82095c4eb838d0e5a0612144c6dd0e861f0a0fac00b21720b1c274418590ae26346048a0f16fe2bcc478855b16cd002e27481f505e602cc00a82e50a06425c00b810b05de14b427184e71ec635c4226800b10b60614034828921721e640ab88bf1a4a2f5c5e58ab7145a362468b93d11bfa19044eb8d910e5a303c3174289802a005c41b812e830b005c177909703ea14b42718d712a31002e0548f350512002400581a7030a44a20fac2f305ca02cc00a801702160bbc84c89fb09ce22cc42b878b22ba07d441b86dd0da20af2179d097002e0bbc20c833705e613a47b1823708e64caa19bc01719621064172909705de00544fd90b90a8e13a42718f631e6a35c48f58289034d0bce00a80170216215417280b3116623940598015002e20dc3c5941685cb425c00a80172a260bbc20884d705ca0bcc65880b313f61e2c83290f7113213a43a587c9172a34dc46e88b120590bce00b8cb10822005408582ef0e323384885842885cb005400b95130216215c05989fb0f16104417784e909ce07d483242d9957e303a0ebc78b22be07d44588026816713a400b82ef213e0b1c0eb89f501661f92163c017002a042c20c88570822105c09788370dba1b4415e81090e9622640fa898b04f6239c3bf8bcd17ae2d6c579866d18ee3bcc64b8a2d166a54f47aa86130be62b841c788a9065213f41f142bd804e1e240ab88b511ca457c5eb8bcb0e7628b46c48af315e219043218b35163a08fe45e86fd2a961652059c1d7002e0bbc84f80150216106442b8411082e1de4059812f106e02a40fa80270f7219bc24e41f58e96226469d41d78d9a005c177909f002a042c20c88570822105c38184e9025f0284087c02701831e2445a915c81431d2c44c8cf8811f1e248ae408d99522d4a00bc12f03ae12a408780a1002a005c0608189011a023c0fa8b951a6e08fc0ea84e6847f043c00a80170182062404680a1025e12a40eb808f03ea2e6c1ff8ebb13fe4cc43db914483eb453c3e495ab2289075e09784a9021e028400a801701820624046808f00f2453c3e487cd238614544fc87790f0a56ac702897703ae3074ae888971355075e0c483ff151606440eb829918da2d6203cc18917222e6c5ca8c9707fe34dc0c881952ba604fc09c807903a6286c90e8087112a184c473886b1bc9021e5ca8d3703122e6c1ff8191027204fc0ca807914364874451808700d204dc75d8b911de6370432f86610b3a070c0ea889707ee0dac1e341c382524cea097c10f0142005400b80c10312023442b9387047e239c47281f5111e22144518897112a04bc5c88b9b1a1e0ffc55b8ebb0322065409f813900f2074c50d8a9f19164dac0e1412f8f921f343c48ba70d9a04ba11fcbd717aa0ffc69481d7047d07d600a80170182062404680a1270e043c15e87c917360ffc75d82d903ea412c16341f5802a005c0608189011a02849c382bd0f922e6c1ff8ebb05b206440ca807903a62f1c0348137172231dc5c7885711ca228c4738861021e14544fa88c113da209441187690ace305413c8621048e0a4432381f50da22c0a16cc015018206240468857051a239a15ec015002e03040c4808d10ae239c08780a10ef21e243bf87850f1614544fa81f5051b226427341f5a70e35b40fa82bd0ce64bc20fac85711ca228c6e989111cf6239c4308b5916b62e645e181d717c22fbc4608a5104a61fa440c89eb172a22840fa87f7207e1b3415e85991ade24fc8c4831b0bee192c8208404821f028400a8017018206240468f7304a63a7c5ca8bd5021e1b8442b903f245a1f243e6823f11ce2e9447287790efe1b3436e8861114622bc9588a151122099c5d3865b0cc6186c11ece150b9d08ce43e865a821f12a400a8017018206247b98e9f17aa094c5ca8a4d1a2e350c5278c77021e0514050808d04662f148e195d3011e1e147e9823d11ca238c4218885142a56fa11ed1511b4a2d6a0f9cbc52386319cae9889511c61e148a88b5b0cee185a0eec38f11520f9a0c1c59b0ba1028611e81f303ba005c060874d030627fc254874b0e6a028400a8189011a14f42718f630a5609b40ea8bd717aa0ffc6948ebb032a3b4403480870d9a37048a491890c42424401a856708e63da2136cd1f2a0a) (ReplayFast.packedGroup 6 0x20400a8017021607d43aa8109006221544738bcd1de6325c68780a78786184c9648ad1019e12e42eb898f05b20e82018c01705de104483081f50136034c05980810016005408580a9035e059c4a08011006600c405384a529e1029e0848755112e215c4738bcd1de6325c68793890786184c30b92c915a2480425c85d7211d026e00580b301a6225c0408015002e042c013810901e2215c04d84110a2a233c0b780a70801026e06980170102026c163893d0f5251fa04dc015002e042c00580d301e2215c013808105de026c0d78c05035a01a405480d9151e3f7c49e87a9179e421467682351889026e00b916102d2058c04d91e9006200d40ac80811bd6142c23d8015002e042c00580d301e2215c05982ef0a76131417282f1210604ba178c7a925790b9642b8027151e3f7c3d48bcf210a4ea467e4159802e458404d816901a602cc00582ef002a4864955842709e503c600a801705de129420c8cb11b5606bc8b0816902b1034e06980f08573269462c8977148107b644b89ae83471e546f640d38166002c44b8081002e07b406980270e92068c15c8cf8857b22bc41682548573005400b810b05de215c42a841929e5068e04081ed002e005408582ef0d9a20dca3391ce81a702040f680b30016225c00a8017021622d40ab878911c62f2c6c486430c8215ec0698419239e068a11bc86f0e5a370a0d1c8570baa22d444b88e317aa34a43e194e30e92520a069c015010207b43c488b502ae02cc0058897002e238c5e58d890c8217545ea8d29179e08d40d181232a36034a0d1c08103da005400b810b05de06c403480a90572068a069c017296a005404081ed0f1222d40ab80b30016225c08588e3179636243208bd7156e2f3464b8ef305de03a475b8e150246034c7cf803f00be0b943a485db219e11ec38c8617003252420f6cf3d238e1bdc3b041a38166002c00a80170f1220dca7185c10f8615243a486228167139405980170aee22d400a8081082e38ec3c4800b178a2e5469b81a3015232c441b8526834702cc00b8577116a002c0d18dd70579068e00b8417002a042c17788570e3212946fc84e508e608da059c017082e0bbc0598cb302264182059c017082e0bbc74980b28197059c0d740b3802e105c8b2408b972a2d3432140818016005400b810b05de022c20b80811ff2281483082f1022632ca040c08b010222c400a87990016005c085850302ae02cc65880cb13ae309c5a68d370c8615ec0d182bd112a237442a938083470204458800b002a140c3cc80cb13ae30a4694808b178a1392065c0150102055c28188b10f32032c6158c27152e2d3432081a3019a0aa20d1c015002e042c00580811162032c6138d3706021e640ab8b4d0c82190c6158a2d12f625e44be85030116105c0d1833707d60c9c41687191916237459c837283472ae455e8b7f1672207c6eb85f08197002c4bc897d002a005c0858081011602cc0ab850311621e6499182571226245c0d18b511b122a5c5168bcb060228543f78a65143a2afc1b381ed067a0ab41f580cb073d0d9e0058015002e042c040808b016632c420b82ef007e402c0d841a3802a005c085808111621e640059323122e244c281825712f625e44be808b0166055c321864106ce29a41b08ad51a862a545e581a3060228340f68c8b10aa0ab459c88dd019a0dce44a85f086cf002c4bd8015002e042c4bc808111621e649918eb11226140c12b808b016632c42528417164a1fbc336888f10920c045e68bd7152e068c2ca85512242203a1b0ca1d157e0cdc1f5805106790cde067839e8603223c5b741a3802a02040ab85030f32013c15540b382ae140c458879910ae46dc12a90e7065a0ca45eb8bcb145a362468b83e70c8619049ff825713ae21bc067839f15722c7c2108a0f16fe1654180855521c1022e04088b1002a1e6400580170216225c045850302ae238c4f08ed9179a2f5c5e589151226245c7798a2d1b12345c1f383e91bfa190c32089d71a561cb474c81a301660d34700860715ad068e193838d0016005400b810b094a1064658837d067a497c17c8aa516662d9437e855921c1022e040800b002a005c08582ef082207d483080e901e2022c2528cb1035e059c4a08159806600c4a7840f1802e0bbc2089061296a059c75b408b9162225c42b88dd179a3bcc7008bcb1a2e343c64b87990eaa483c900894b078e185c8fc808b05fa158c58b85b2811722c442b88dd1796345c5e68d0f0f32022c4ec82571c46245c078408b9162215c46e8bcd1a1e1e6427d85010116199c078c74f1d35022e458885711ba2f3c4f58bcb1a2e2f34687808b0e7a03c44e889a7122a3a5a078c99f138625644ab84850daa2272045c8b110ae23745e789eb046a2f3468789ab21623a6c4bd92590daa43ac07885be8103005c1778081196240b400b808119621064252800b004e225400a82ef0a0622cc4718bd7145a36ac0d7813722c20fa40198a9c8103005c2bb8015002e042c42b800b004e225417788e7179a2f5c5e58bcf1de6325c6878a2d1a2e08d419b85031166095c8db808b03461cd43a4874f0e7a2d645ad8b21069e0564909877902961f7c65a8d5d0d9a0204529434f8a9a21420d1c50310ae22cc8db889511ce2f2c68b825717ae28b45e68d0f192e068c3c889af11d623b45ac92130296))) (q (q (ReplayFast.packedGroup 6 0x2240d480d5041e16642ce820a86fb210c42687ee86e30fa425883e486cf49f4ac88922847f0dc420e89e483672f546948bcb1b120ba40058123248206cc39a90cb0f861b340e28c1f0352449c049825b0a52076e60f82c3040240e20e2cd070ad606a42e78137285106ce0918bcb1b122f5c73882e902c606a409b8c1f0c8215aca27416385d249040058069224e341c6dd825b0366112c29b852909c2291429f903903b6077c23b869112de12243758226802f0ba40058157002e1e2445a80810342058c091833901663eb420b8367038a1b7c1b98b950f920df44718bd7179628b46c486430c821c845788b59163a2cdc11f437d85d23bb47d64373969a34dc32088e30baa30bc31341c58f964fac5ca8c2f03890d9e35086d321961f2c163cb95038b2d347a740b38f12055c28180b30da631d485040b382ae1e2445a850301660f9c181943507d20ce40d082c7109a16ac8af88e50dbe2f5c54b81c505510ce637485268607219c43988e305e31904177cb4f17a90b1e1968503116a055c5b28a0d17ce56e493e8b4d16c507163928d0a8343215c8c04185892a1372040c2e908320204055815902c7005c45a87890d9213a20acc123036102ce3c48ad515a62d3c54a8d29184e1904154923b13ae1a3425d8fa2813723b4b044081802e22d43c484e50063002c3748c0309d1005e01882e90016005c0c28417034202cc6ef815901021d941638163013502ce0188185082e005c05988b500d2055c174800b06722f5c5e58ab7145a345c0fa88571086213406982e50f32140c6ff876124264c8c3508bed1249061600b80b3116a00c40348185224e02ec272800b09d2225c0e2848910ae1f1c46f832b17ae286c55b8fcc838b29145018ca70e161254abf401780620ba400584190122472456680ab1d6e005c27240b389ca00c40e280ab016647240488eb7159a0ba40058017835a037c00b87650c4d071605982e9030a13940e282e9016600c40c2912709ca02ec45a806902ae002c1778bcd17ae3bcc55b8a2d04360bc41818fac830b00c40058ddf1f760ba40d681210102048a059c03105d2002c20c8417034202cc5eb83391bbe21640ac80811c121d9444b82c70fce06146574339882e106417482ef038b1d9416c82e5038a27ec9e942ef916a4be2059c0310342105c20c88b500d2055c174800b15962adc516821b0166449c05d82ef05e2034c181c48910ae5242178c89902ae22d410d800b0a0637fca1a81dd07d20cb43f7884d06065582177c21b00161d9416c85031bfe07741f4832d0fde21349fe848905cb280c38587e685b324f49f640b3916a01a40ab800b1bbe21640ac80810eca1f8c3f387790d9a39242bf82c70a0602cc0ee8e0911261fba163c7e727b21a4480b408190b2002c44c80811c1202cc06941f58436042c0fa847d1b21086e27b8c8883eb0ddc1ba82ff05fa0ca477884f71b21042e24190a281e3175c3c786408103226442c8e09179e08d45e58d8917ae28b455b8089116a055c24486ed27a242d44238fcd10a6086c8cd4017802e280c65384651489005e3cc88b502ae1bb442a801700e6305a018c2e90062105c09081b080630ba40188081021603a409181f502ae215c44c8e09179a3bcc07889fb127a3e7c700850306990ab617f902683eb3adc01f812301d2002c17486ed10b607d210dc54b1de2387ca5b41f5801602240ab88b5113205644978e09179a2f2c5e78c971b1208d46f385c10e6a180c3f187790c81042e018800b010212240ab88b510ae042c3768089125e058c0fa8bd7179e2adc516823513d64f4485a8fcd06ea01d49c283e709ee47644af41f5916a472c274416390ae02cc6924159801624f40598c48821700c417480810362215c45a8157001603c44fd893d112e07143cc85031a363b645eb8bcb179e27848db8ab7145a36244f589131bfa0f9c321834d071a3b2403e93d081e341fc3b086f307521f92040ca0300620ba4040809b0e161f9c3f287610d7e331204dc0d30a6e026a069d0d90ec21e9463540b38a06216404488b502ae2f5c5e78a97156e28b411a8dfd1bfe50d41f483e703ba0e349fe8483204e4e14570855514fa170410d83388137140c3cc8859116a055c2748529148a225c2268e0913c209545eb8bcb122220ac1938a97145a362468b917908f237f40d1864113ae030c0ef927d0e5a2df415640818062055c1748fad035e06c445f850301d23adc0918061198a226442c8e0909d22f34779888b27120954700902880630ba420c81af03623adc02f823905d210640d88eb7007e048c09091c90a0622fc3cc81570062226447189e117ae2f2c48a8913122e28b46c483e9205656e2018c2e9083206c475b803f024604848e4800b002f1bb428188bf0f32055c44c885511c6278412a8bd717962f3c4898917067a28b46c48d1713d62a946fe81dd0c82275c5bc8b6515b6175c3178487109d0056281932313ae388c489891712f223b450a93471bb1002e0058015002e042c17780810166225c069809b006222d4054893d22d21d540848f21179a2f3c7798c971a1e480c1e38f9f1116184c30b920115a22e8c4d780250bae23bc4c78c0915362c4c5078b7f237a108418885630656210448c882e81531e24ae340a79a1e325c77988970eaa042405340318136002c05980d3112e) (ReplayFast.packedGroup 6 0xea41b381038e92040c5648ac71a5230648e187cd07d60ee2081c8af11521d241f681031832306c69b8d2929aa1f3421cc3eb19150fb645788a90752226433591c317362e545c78d3729aa28546458bed1646248c2c78353119207b4700948c83db041c07a8c84820722bc45483a90e9222641dc8b3907d61f3467c8b91109a325c50a8c0b17be07b408188fb0d06185c30680f50be5040e20f810287d71b7c3698b5a877322a43a4889922a207b4a6a88f510122f345ea8c971a52185c30687c901ea3de21b3c00b11c62f345eb8bd51de6343c69491c30f9a1b3436f86d316b22d6caa88bef181a28b455b800b08f630b4257810315c20ca427e835307d20d9c0a8814b00fa3572081c2fb1356040c1df43a991661e2c364421f89d2562c0b6828d05d253cc0cb820f004e005444c87490752024c2ce81a901d20fac5e683b9192e1b3410f43eb91c6228cacf43b9979a2f5464b8d290c261f0c2ea8fbe8753009c3a4889908220ba4007825b077a22cc1d488e317aa34a41dc87c2877b145c3da8ea68753096c0b682e907510ee62948ce687531b34294800b1cee0b0c23b849514b50a36174853f29e5087e01380930b3a06a42e780e91dcd083e50190aa832f009c00a82e929e62264208811d0016122442b81972156274c49e88b31a362f345eb8bcb179e2adc5168d1713d6083c28183a9051a04dc6fe83e907ce37fc1a6832b071a4c349e8929b11de087c21c428d8a0622cc14643a98a0622cc42b8069224e0ddc1ba90b51f9a02ec17f832b261a3bc49ff829926590a3650081a92b963adc3b0859d19b2173c17f854921c1083e17494f3215614cc013816d1bde562c1074197823a00540cb8026841f3a9c007859d041d065e42b800b0dd6226467b8cf8823b106408e82e929e5047620c80ab023a45840d58027002a04cc06b80d9017606bc16e82f5051a065c11c90fb068a4eb440a85790fee1edc8d9866f0f7617ea0cbc8990e96042400586eb0f9a2e445cd8b95171e2e4c63b8c971ce22a5c69b89eb2a5a185c30985492326174c2e687170af6166c339923904fa06dc0cb8563161e2c6458b8ad91c6e079c4a3906900823e84648878512362c0a0cbc7eb0ff2212440487f70f6e23740cb85fa851b009c00a8419015604748b081af05ba22640d5813301b202ec00682f50e960424005828d0dd604bc1d687cd1092228c45988a922a22e4433087af16722c5c63b8c970ce2185c30986730ac617cc1acc1b525850a36253823921f63d0c0cf897112da1b34845419f88ea20e41ac411d8156106400a802700160024008811d007600cc6d58c9503560b7417a85d30b9a4234366859b0cae19540cf823921160d64576831a833f1b343a5889902121c5c09783ad0f9a19cc424915129262e420adc6eb025d047600480ab0832047417a9129205a00d49b3859b0b9904760058419015643ec013811d02b640b20cbc6eb12c2255c24088231b222f243dd88c082b714e41c3411d80120ea200ac0270016105c08e82e905ea00540ad8197033e06ac8b08169051a0c5c1d4c38126ce1fd42cd88352ae6565c7638716851b105c0058027023a0ba417a801502b61d2c37587cd172a34dc42b90e709cd067e3a586eb0f9a2e5469b8b9b156e39c403480ab224e122442b80bb19f23e2c423822b112206d4af44197882e047417a8027002a002c0cb819f0519056e20b811d05ea009c174874b05ba005400586eb0f9a2e6c54b8e71171e05bc0ad912d051b044cab3900a82b705bc37580270e9601a40cf80ab224e122405d83a51cca08a4115906903c206d42578245196e001c3bf8a4904c6056c07382a90baa12d45ae4015882e047400a816f051a449c04983a501560ea43db8e2f080214d42978f410a1a111489183568753137c2a083a502de105c7a083fb1bf214e423a8c5f102625b2146c015225a3c4c8054015882e009c146801501560bcc1c3831722c23c141d481aa802b105c00a828d0f7e0a021d4c59d20150bce0558319070d0a3620b85390239005601388b3002a0b7417482f50f161d2c36487c9172a34dc14688e2802b22cc013800b29e644a408e80e9113200543a583ad11c61b7c5e68bd51a523bcc3e4914f1eaa3e7ca4d816d07722b8200ac015004e047444c912901d253cc459800b1afe27ec501848910ae583446f8bcd17ae2f3c7798ab713d6222c90190ed263e01a41794015804e047444c912901d253cc459800b0ef200541d4848910ae237c5e68bcb179e3bcc68b89eb1eaa43b40d08def1f5e140c9918a010ce6275c48b889d18790ea601394f3023a44a407480150ef222cc1e98b9d07520ef424a854687a700543bc88b30d923ebc3d182e50e161a5434985c912d63ca404f40158ef222cc1e98755002a1b245014015913253fc3bc88b310ae28144a588df1bde2bfc00a43d3801627ec0d089fe879b44a40b781af224e341c04980d901ae0f541e688a307a62ef21eac50d07f6119c2a343cda25205bc0d7912701ae036404983cd1c5e0f4eacd865e879b44a40b781af224e035c0498779023a194c3db8f1d07f60ea47d78a010ad90ea61d4800a823b44a4804811d224e45840d743bd8d923d8a1dcc00b089a0b748089129035e449c04980d501b20b0c97785170a26082c16287791bde002c45983a98d920684595439780d2)) (q (ReplayFast.packedGroup 6 0xec16e84e524821d345e2889517222e546878d37241e42c44d788dd07d61ff46f241c38d9a1bac14084e700761ba436f86d3010612841da84a51b8217442e9859d0ad21edc0e143cf8f161d241e78e8c876b00ec04186eb09ce1b7c36984a1076a129625284e4879f55343648d9717362e5445588a5079d129644a874901fe06548808a4f108621346878e6889431e1c45884e5093b1d3424e884322bd0ed637584e700760ed43c584e50e9a01e45e243b58dd2128401d80830d9a1bac27384e50e9a0ed42b485c90b3a02bc9d2802d282a28e21dac4090fee1edc68a83b4894300ec36686eb09ce102437486df0da620643f8849309ca12743db90c70b360d44ab980ae893b4e5c24cc8b10f0e223c4428a151cba2fb45ac8485171e345c4e8939313ad124e40c80830dd21b343c58493028e0fb46cb888f110a1ce421c44938fe21fd499e87b70b3655cc2e4946f015e198c02c85ae88971edc86343ed9162051c88e88e2879f04e41ff8d372aba574c50b43b59dba435a0e3c6c50b9100ee0e3803b0dd21b343758281245638c41d280690706104caee837f062a3d041f683fb02e213940c482f714ae3b521c1c4130156489a0e3c6cd0dd61ba401d828108260ed40e380ab070a20e423a819f283623520e3c3b500761b343758281038e104c1f68383070a11d46fc43b580760ed418c83150d9a1bac3748281038e104c52d897113fe243c3378699079e0e0c05543cf870a55042e7438380d23d1c1c143b58d9a1bac374803b0502071c20990fb06fe01a40558099033e0e0c52d8f4713fd071e01d86e9002a104c37586cd076a0e1c1c2831506320fb422584e51bf20f3c0e3847514723f944b8444b86320c547a087b705260fc422343ed8076139a1dac03b09ce1ba401d80151c6202942728413076a05d41499002876b1ba43758045218a071c2fb82690b8a046431242699efe19720e3c8b30e9a1b2407f88950efa0ed201dc6e90dd61b7c36986cd07da225c0e3840d089600ec0348e31176a02ec1348f37226a0dfc4b889f905f2076424981750b9220543db8fed1c5d124e0ba80690b32166c2e288d5092612642388a4f07f63bcc82a42698dd200ec36686eb07da071c2258069176a3cb208bc11704d11266074810104d1124e0ca8f8d01d209a62fb90cb0c45076644b8eb317ae2f541ff8d29032a064c24280f903b100ee36686eb0dd2071c2068387070a0d14670849312e235144fc88d50d8a173c40a803b088209a2249cf430076174a225c40d015604741c38385068a33841a1844b1e861124409803b121e490c2e7444b92e235144fc88d50d8a17420e3c3ed112e071c45a88e317aa34a45eb83ff08961ba436f86d30dd612145ac846f05ba106492083cd091f145c4fc8546890b1dec39c87c8838f112c1f688970dd21bac36f86d3023a071c4fc88b311c62f5c5ea83ff1a5211bc5ac8739258d11be24280ed01f24f3c6ae806b0325071e44b86e90dbe1b4c37586cd1a8a23a40e387c108de22cc68888e2890b06540c88077279d11be44b93412aa21ca439580fd135a324c13c41c79a8a23a444b846f2aa22f143a681c688df296c4888d4511661b244718bcb17aa345c69489d913a22f143e484ff0e6a22742158a45126211944088a39024e2eca232c90f0fee1a64242444b87da225c37486eb0d9a11944fc935f0dd20fb4237811d028a225c23286eb0d9a27e452d89291a8a112c71c809f0d324d0c3fb899522e238143bc9033090a040481a4485975a17d42ce935688ff1b7c3698bd717aa0ffc694844323862d62237c8970dbe1b4c45a80a904f6238c040873917ae2d641ff844288cb0114459878b023a571c040444b912e1bac4888a2f1215110e7b99139177e03b4a9d43ed8dd21bac36f86d30d9a08ec89d841905b60f4e02291a085b708ec89d841913fe296c48894c11e2a3d7427480fd23420b6c1e9928f0a7a3d8c3b8847714720b2c70a8cdb21890f4e7698e9f17aa293468b8d89116a05243c3857111ca274447186431126207c11b43cd8f0e3a321dcc4951ec50ea6ab795890c2d0d9e5878562855b042c1bb82ad06e90d4e7c98f82869b3edca3b86f30ec1087e0a1818e80df01bc9ed415b8f5a2362081c015023a002c0cb802702121d5444b8103043e056c5e68c771de6325c6878e612a5a51ec1e1920115a2536c43886150742118c58b8abc843f040c0b78411002a04740cb80270212087c64e87790f1656ac3318f3f051b27e42cd859d06360d5a10fc411023a009c17a8a031cde0f343d4415b802a225c0f9811c8207005444b811d032e002c01387551e5604244c58103158a2b247798ac715622a245a18d29179a3064a3d815b05ea087c24488571746524446f80712a55087e0848a031cde0f4c3d441f390ae239a0adc75503e5040e00a811d032e009c005821f051a040c42b815a820704240818c9d075a1dfc1f5428d802a047444b81972406002c01387551e56087c6428151021238044c582f5051a140c1a68a0307a635fa146c2f5023a002c49e87a91cde122442b8d5919fd087e0cb811d002a009c0058109112e0f1c17f888b19161d544c58e0115c230348a888430212225c3aa898b11be2f345eb8c771a1e0d4c7308ad1123e263a0cbc11d002a009c00582e929e6104444c8197041e0a3410f84e90e92) (ReplayFast.packedGroup 6 0x12162cc90cb147111de013917101721eda1cbc5c92ae62eb4862928f19da1864134c61b147105ce0b98268807700ec37583971c9d10e617b80451da90e5e375803b094e02cc04181c7092a2ed47b143678dd600ec25380b30106071c61684af08f61ba436f86d30e9603fc0ca8a4f14a231dc7798c971562393c44c8f550c2e184c7ad81d715c20d647878c8a86b321cc2ee83c119220bf41b341d7962e2d6c1ac856281671bac01d8e4f038e02cc0eb8789072e2f145ca8d371722343c63b874d0dd61b7c3698897079a4e5c8eb89ab1bc2558c0db8276872f1bac1dc803a864322c434e41d78166071c375803b185a12bc25386e90dbe1b4c00a802702061d2c0848899005e453c3c58b9117362e540eb81d91de62a5c69b8843109a22947aa8e07142a37645ad81e30a024172059c1c70dd600ec6168495093e129c23d86e90dbe1b4c7ae82dd08720054013816d0e9602cc0848899055e00bc45988e303b22f345eb87790efa339c63b8c97156e49a4648824104ea185c1cb8b0f036a0c8221cc2dd0dd600ec24f8f5d038e30b424a86e909a614dc7b1853b09861314920889702124e5c64e8779167d0f365188bc486b700340af82c283b31d2c6a541c78dd63ea401d41c39dc216740bd865f0c361722070c10101c106ce414916e830718ec32180c90be105961528fa1048635a2046c74b01fe39e201dc03b0dd21bac36681c3011a060c4ff8f152982468452d8d451eba13a491782dd09ae31c42148477126605949478ae482cb18ac60f816506b5060e01d81c30dd61b3444b818303661d349cb89f91a8a23a44d78c19183634dc69494d511c6121445688a7087106ce0c181c3112e023401d86e90dd61b340fd87871162238c5ea8d29038e0f340d941c7912e22c44718bd51d3e1b7c3698083269e07620c1c1c3112e023401d86e90dd602cc0138083176a060c0748365038e238c5eb83ff032604dc231847fa5de1196865862688c7370421195f31471108e2cc85c507d7432c314402b80561a7a1b2d28f0ace1dac5d686470c45071e451808d038600ec059802701062ed416986eb0d9a071c39c81fb11661df4158897b0a261f2433082c9172217541208732838f228c04681c3007602cc0138083176a0b4c44b86df0da61bac36683eb16b2071c5eb83ff032611bc09b85130cc20b2c16485f5148a48cc2398404830702340e1803b0166009c0418bb5112e1bac36681951d3e2f540c1873907d6071e70381fa830700ec0e1808d0166009c04181951d3e2f545278d0f1de61b7c3758897078e0bec6f040b3912e1ba436f86d30dd61d24059819702da042464e877903062f3447188a30cc217543098b4516822b2c60c8e011bc1060e0848c771de6325c13c86170e5649bc23140b38e92225c04181011f1a36548808a4f1d3e210c4268c9717aa184c471886b0e4e10e2046c03b03861ba436f86d30dd61b340468897030627e452d8d45125623a4059810301062ed41b281011f1a1d248808a4f1086213464b8d0f0c2608dc4d240b383061bac36689f914b624ac4948d450166023401d81c30dd21e242118fc3038e042464e44238f12225c04181470326365c74f873917aa0faca6a88e307a722b44538c8a838f3e74222856927b9060e04681c3112e02cc01d86e90dbe1b4c37586cd0f16060c25093971162238c5eb8bcb17aa0ffc6c48d29229e49fc9a5841102460ba42524183838e023405981c300761ba437586cd020635940c18083176a0d942cc85d10b924cf4a3785690f6e3b0c3fb4365a1963df42ce830b9dc228e20e3c08d0386225c059803b0dd21bac3668a5b1a8a0c2c0418bb507da0f3c0e38423120e1edc0c188d50fee1b043628ede83071ba404183cf0d9a124c0c141c786ca071c487866f175a166c46a41c78fe220440e388d486cb24c449990cb28921192185c103272e3f0a046c0b303861ba437586cd13fe3c549988a5b1e82023418584111ec611dc499893108ea27cc992894102ce0d6e2d6957286171b34375808d007648bc274408d9e820232059c1c300761bac366830b07a61b34375803b03860c2c4ff8a5b12221b7c36991a111661e2c2818a2f264622644498c2b004e2a5c5168157016631949098b5886171ba444b830b0206005c45a80a8861711fcaa983550951070e01d86e90dbe1b4c37581c306b60d944fc89ff11660c2c05c878b002a1274174430b85ba0c2c169436586b600ec0e186e90dbe1b4c37586cd06ca12e402282d30616139a25cc6cd0dd654e225ac843170112a6ae991c307d6454447188e5110a37921b2c01505ba0ba414088b50f1212a21adc03b03861ba436f86d30dd60d6c1b288b30f16011400a80170953127427343658dd61b34140435b8dd61b3414086cd0dd6139c27281c300761ba436f86d306b60c2e45986df0da6020c185877d29362d641da8bd707fe06542a18192861722cc1b28bc502762e6c18583ff01ee06521dac8e32ba607ac4428c8a86b7105c00a84a12481070e36686eb05021ba40e1801511621e1c273840900761b7c36983b5094204947a3914f172a2d3425284a90356449c68395090a820d6c6a244a99282066466d44a5835a07144a044a191621e1c3a48895079a2e445ca8b8f1a1e34dc68b88dd1086213472e89a513a223a462343b58dd2005445887870812)))) (q (q (q (ReplayFast.packedGroup 6 0x57d4b0543db80ca002c45188b511661a74137802f07b2020c0c48145031629445588d27149a2a345278c77115e22a424488571d6a39941ba837707b60cac7308b87242a0c12032c00b114622d4459869d04de00bc1ec8083031205140c58a51046a2ac469387a900ca1d8c3ee8a0107bf1b3445a808311661ea445488a310b217042df857b0cb6401c2fb817f195e00fc2448f5b1185019613788a3116a22cc34e802f07b2062400588a900ca0f7c42c84a125810f7e34e826f005e228c45a88b307b2002c50088b511661ea4451957d0b32572c853900680cb002c04181450316294411a8ab11a4e22cc45a87a91152228c63e8dd3132229fc1ef806510ae1284abe85991899019648180648943020c0a2818b14a208d469386ed0912399495a885319fe3d9a1efc8a9116a1b346578a010912215c732885319fe169a1ecc7a905ea009c3f287e307b2332476386bb132231f21ecc68b0eee009a017c26f001622d401d83d9004e1d2c0178103112a216467c402f916a0f64013874b11660f7c0178b95144e34dc5cd8ab71ce222d41ec8027001600ec13788a90912215c25c80a119fe230c00a43df801600ec3e6402f805e139a1ecc00b007609bcaa98253172a319c0418e9f17aa05143b794cf0efe1e145ad915129aa139a137c69d001622cc45a88a30a2e1ed49448dd309a225dc48882dd05c200ec346836f10ae09ba1b7c8b3116a1ed428b88a32582374a137c083116622d4250873b0e8e09bc3e593410d421ab433881f9091235dc4af426f81062e445cd83ff1ce22adc0ca819323ea0dbc07580f704de0f7c1ec814108fa32145778ae0894322cc45a87b518661284a82468d80161a74459851709a20b8401d82dd116a1ed4944897718ce1d342bb868d22a11a7600588b3116a24f44fa89f900761d3442b8c331dfa33e2268c8b3116a1ed445192891ba60f746dc800d02f24ef416443dd9cce134424b436f832a064c07b83dd06de1a6a1ded5d309da454445988b50d3a1b2416985170f6a0ef40e381370d360b2c008800f03fa29120e3d1510d92002c0e38b89116622d404181930ede31cc52887490e3e08d403187a110b21aac2df46c98016020c0a285eb06aa1aa234ec2ed0d391aa600581c723861dbc9288c7280c722d48a88b891166228c005808305a6145c3da82d9077a071c03181930ede31cc528871f1a4e1e843568229091227e40df4063916622d43da88a3026e1a6c16586630022018c00744ed8016020cae984ed2b1a23944718857112e22544428c8b0d9204ac3548b9b07fe17ac0c98137029228e486595f525dd1b2627695d311c622146458b39112a239442b958d0016020c346870b14064d440228189028a17ac5278a4d18ee343c5468d430b721cd43a085610fba07943bc87a91ac20a9406685f08b73574c27688e3110a285447288572a5a2f7c60595bf1cc209f4333898f0b711a36005808300761d346338c73173604ec0a083ff190a03dc34646a9801604ac35181c70f9a1f2c39a871f0e8a28e43c08b5a8d471c2c501876505da1f9a34fca0326a11a7645a88b30f5224f4855885911ce22543b287e28d37454445481d3027605040e74697aba613b43f788a924391a360c881950276050499b4341912e44044738cf928a203b45eb8bcf0e8a0ffc11a8d990b7e46141a0467d8fe2101c18c838706fe1f5402c81288cf73d8c496851119f910be17a84190a8d10b63ca864080df509c07d8191032a04ec037424f885a10c420f842b08f6002c2438483085e19ec005803b0e922254127467b9eba280c1708e0b1cae103420c889702020f1c5648ef3158e3a7c5a18bcd1832316c50187ad0cf61cd43aa88d88cf7040444b800b0c2626b4437872d131e11bc605442f8016120c243842f085611ec33d868d140619f47a0840d0a8e3f1417a80ff04fa2a2460d88952a4119f623d800b090e1a3450184830cfa106417a8547085629fc33d88951166581ca90468d8016121c33d868c8cfb10b40058487090619ec217867d0d1b00ec44a87cd18f2548233ec04513f2051433e80ff04fa49c4543467d85da39cc44b8101078e3f240c8467b8e6a1d243aa8a0305da32b233cc57d0d4616fa33ac2e11ec9195e0838a0a8cab04dc0c8816e8ca70b4c9b7464780fe5522128c66911fa2f6458d8e3715b2260c2f482510e65191601d915d1162009c3e58b9313d62e545138b9b07fe02142df903b1b32469c0ca80bd003e4982315c9e7267e0ff4494892d06ad185609182d10351182e16892408c1310a463795568c0b22c497c40fb81f6557a301c34301320e122fdc8a717a1177645a83e68aef223c2bb45bd8b1606540c88077027a32122dcc1b719c916be3f788ad243916360088013032602ac60f83ee821b291c0868a1b0b1701ac6cf4585915a229c50a45799ac6293a2bbcb91172a343c69b89a50ffa239a2b8cbcd1a1e42c22b6c51b13bd156eab9800e8a8745c44f891428a8322544548f8b12fe1774620453f9f16239c47188af10b914ce01680ae8a63101c0bd8343070a0e04637831907461edc717452798de25d2284cc2d12e913b642188af11c912e644894d2895336e4105846912e112966b18bcc86df0dd4400836e8943240c47f851d13bd127663b8ef3192e09e491c83c70c2e184c40685630e5e49ba249c10723c9) (ReplayFast.packedGroup 6 0x1d940c4820105f21d8c6f186e110ae1b6c0ba80b71ae6293c779802d04920c6418a84ca805b08043b281890dc2215c36d817510aa28043b182f90412002c374802d00a9132e7a08ca909951b8610086e70eca062410086db02ea422449e86e08db7002c6f18069010a280436d8763001601ac3b281891bc61a8439a8ebb149e31dc34d46e18dce1d940c487631bc605d484491011e32145444b88a30632132e2658f33088d05d617c875d0ec63ebc370817b026e05d4007818b062e293c44b92808dcf1d940c4800b05f21d74041848906ee2ad474f8d7307b63ebc09b86e08413082400540b78016080417c87630eca280c3ed86d3031202dc104c409081a225c041885709122b0a05bc2010fb61b4c3e787d7140624f40058765016e1b9c09b86e902ea05ec00780110eca062400587631bc6064452886db1a4e08d44f580852126215437691a70b7e225c10483168dd306244588ebb232a29346c491f10af61742373c7650312002c3b186e111623a8c78d95dd227a31ec1c246e180160be43b186e1010a424c7658855112e29441498ab109120dda05bc76504021f6c36981890f9e280c49e800b0ec600b402a86e1212602dc44b82928dc3378c71686190bdd015600588b11d463c6c8ca95dd062a38c47a08260805b080401680690eca06240058de30d421d8c09b80550316003c0588a4f149a3a7c05d817518ee36245ea88b123e2080c2fd936b060228340008e611c551b4e20881ad036200b44a044498892204c48742f1914622c41588660856b280c76a42018eba1d8c3b28de30e6a0bc47da82e118d61b7c100817d026e002c369808510aa064c74f8bd511ce34944728897127a228c15a8df88da705dc0b8800f02fa1b7c17085131afe15ac3128c4f11022ab407e94450da5080600586df05c2144c35082cb059208041208df9112e03f413c8a871512094c69b8c1b1d960b64635930b262222ac41f88de8dbf0b840b5841103591b4e73382cb048204dc9df827885e31d8c6f186d3004e104417a81ad036204dc0b3816122562edc31285d5189e21e443e888107a2225c36f879911620bc447346df8a2a24f4a1d46dda24e15ac4a081aa8da71d943698a8704a6002c0c48de31d9628040c481951d7601a436d46d38eca1d8c6f186a10e6a1b4a36dc5992102173c36ac5690f6d1b4e0c482790486398413e952d00161a6c0dc81b7027e01ac5ac8b5b15763034570844d1bf2062c5278ef31a1e225c1e189ab07424ddc22a432f88fa0cbc1ba469b84f209f473091fa8cdf18942fb88a311ca2f5469487cd0d9a00ec52f95e28bdf378c3798f908aef53449b593150fdd156e45288ab142909a62ad95f504d2440a2adc7bf004e19bc32f865b0f5e4a3c022817b217e156a2b9c0ff1d95114e394872b1352324c13b437191d21d346338b9117362e546878a2d1a6e2af44d78f31111e322c8a888e510420dc4132c39f07c908763a6845318e5006e33480ff01d603f40c480f70e9a1b4c005803b036e1f345c88b9b172a15dc68783ff1a6e1a6c4d48f3111d2144c204801b043a01a4041806b010a57747718c850472322c9b5826519521dec863421d80761f345c88d0f172a34dc7988b9b1ce215dc6398229009232140e78be10ae5006e204803b0f9a2e5469b801b08f6087463981370bde254424488e52bba542a2f7c03b0f9a2e545138b9b07fe2e4468785770cd223ec5ec8be117c62cc471b8b17021a012c2f78dc90e661efc3be88cf2ba11b4e3a687290f922e6c73883ff172231dc4bd898112ee006c07e8189001600ec36992af1d3a01ac639804904511b4e01d821d18e61b449578e9c8da3145c2c581410f6a233c20490c71c0a577424489f884cb03fc3a687c91722343c4d484370aee006c3998b951a6e2e6c73883ff0cd203ac07e818901ee002c34d86d10da61ed413246d38f9215dc5c88d0f172a34dc7988b9b07fe04345f187ef19ca22b441f91808da315dc5c88d0f17360ffc5ca8d37135210dc34d8f31144e03a410e8c73026e1b44086863517c623944a88ce48da317543da85ef119e2cd43329411162615ec6e4469b9e621a6c0c9806b190a2f846459151253a339234dcf31279e050434d8bdf190a15ce472893b19c909960c48517001603f4204817d119e3cfc20095dd07460e9404182652519114e2b98453001510c653d8dd904b210c439889a88ae7349c5c98c6688a71d341118453053e28cc36844538446012411584530e9a15cc07b80eb190a283c0038be114f2319c5318b91172a07bc63b8d0f1a6e199c3358277017e3cc420f84bb135233942bb8951039e23922b9c74d0ae51b460c4829104e91b26005803b18e51ab60e0869d937a347c4ef4021886600846e645b19f4a1a146ad45a7865601c41ba43db810606240c54065916622d4451800b0d3a09bc01787a907b2020c0c481450316293c5288c971a4e2ac411a806507b60f7c44a87550c26185c2ea85490b4e1c2c330865b0b3a05fc99e85d28b4f09bc45188b511661a7401783d9031201940058083028a062c5278c7714a2349c558823507b60f7c3aa952d192e225430b8613149a22bc45488591ca6153c3f791510b4e16c4346d1f51fee36422d3c8c90b7e286c36b85df15f90f7e45988b50f52002c45184a122660f7c3ee92110a5e1f62250d1191bc6)) (q (ReplayFast.packedGroup 6 0x2dc41cc8ad8803b021c05b800b003a554c1898e9f17aa0ef200ec00b010e122437680b70112216400e83bd09ca2f5c5e783ff156e08d44f588471f9a169c8d385bf1fd6257c9d085650d5e2c3c5868e370c72165a00ec00b010e122437680b70112216403286e11e364bd44728ef914e22fec075801d02822f3c115822912c2286c11a8ccd163249d2043c0b7010e216450181f1004e0bd491e8017116a055c2dd87990a06312412a8bd717962a5c5168d891a2e319415483e7034639649918243060617c4ac0927c83e3021c50180b7001607c4aa98a511d3e349c558823517aa0f7cac641f1810e02dc1709133116a07c205bc0870016022442c82090dda122405b80270dbe225c0f98bd7179e2adc11a89eb1f9a0dd48cd8e0300ea3fac4af93a10dd2159236fc41105ea002c09281b1035a1b4c6ef912b040218a205bc00b0412122437680b70112216418984e5112e07cc8498bd7179e03e41ff8e71156e27ac89c822b02164e8452e81cc86271224376885903123b2c8498f1b256a2944442888f104e349c11a89eb191648148d38961162e49d2104c0b7010e002c044885914060c4c01382f51f860ad42dd88970f3222c44738bcd17ae2f2c5e78d0f1ce22adc68b8235241e4fdc36f8ff70b8216fc104856116b61a0c4d746df8112216444b88e7179e08d49fb8bcb1b122f5c55b8bcd1a1e22c436686e30fce2d6439a8b37216253ac0c14313810e02dc18988970dbd1bd626a8caf26851b7e005808910b24404473818917ae0bb41ff8fc722650c4e05b80870016022442c82b505da06247658a4f14a23a7c63b8d27046a2f541898ff723ea170436f85be8dd732bc28246df8312440478c95d3110a209450a8c8b1bb22c5ca9682450ea609cc0da85648627002c05b8087056a0bb40c48ecb1d3e2f545268a8d149e31dc04488590d9a1b5c37183128a0b1ea446786de86270bb40c491011e32574c4428313028e3c2c45885af142a322c5848b590ac21e3c123952d05521164282431391460bb450183130a2a1ea436fd2110fb90c4eae981890ab6486a05bc08705c2144c05b841102d61b7c71e917d024a047c02b80591d0e40e465d83fa816f002c05b84890dda022442c8313112e07cc5eb8bcf156e08d44f583751f9a17042df8feb12be4e84701856500a21ba622f8b0f15460cfa189c00b016e12243768513010e0b84044885909ca1b845388bfb183208ac8fb920504523fac4af81df1222043c189893d0f5a1b9e1ee8cfc8627122442c891311623be48e2831304e22a648588b1a8dc31224376808910b2094c69b8ab3144e3b2c6ed8d9903e62394ae9837700f603ac44281ce821f37bca6b40b7816e021c17082b5112e280c899800b0112216466e8bcf046a17042df8075021d18e6076813d031d08262bf8bef25ba4b52087ccdd17ae2adc1ff923d10b244049a5934f01fa03e458c8c850eca4b5446c87eb1f6a19cc2b240b78016021c17082b5140644cc0448859112e33745eb8ab702162f2c68b83ff179a343c37186d70d9a48f49a5910117c62fc433680fd0eca1f843bc87ad116225ec4e889d708b624943f492d8810f002c42c803b041218e4043810f0016554c05b8e9f17aa574a31cc08910b2122431c802720e21e245ca8b9310ea13ac51389eb0afa15fc2e08961004649746bd8885114e1ce489246398912022442c81d1068218e43e68e8f0c8a2f5c5ff81f313462582322c3ff1ce255c231ccb9b172a0ffc5138193032a36642e08139257512663c58645122a2fda043c00b041200ec0448859010e009c3c487cb10ea2e445cd8b95171e15f42bf858118ee343c7388a271fee170424c89f91f8647d43a684c72b6112663e58b8f1a2e2e5469b8b9b1ce222c446e8885111e126450a868517da08ac492848313a225f46ec40878016082401d808910b20d0404389f91daa0bdc272408790b202241a08ed10f162e6c5ca808710ea1dbc1ff8a27009604e40ca92bb0b810f561948f84849305ac289841109ca4f24522846707aa100c43d90408413002c01d808910b20824451863909121b9c28b86e1004e0b7445a841102d63cfc124832719f51b8600586390076022442c86e08dcf002c01d88b1004e1b860e886db8682139231cc209001600ec42c863913f21b6c01382dd116a3f0c1028ed48db7002c01d808910b20d04272874d043a319c0da8c7319f22e6c5ca8885111e0ffc51381951b3203ac0e746398412228c005803b0112216445888b3114a22ac01383410812431c19384ca8683225c1a0873919f1132e005803b09ca1d3410e8c67036a33e45cd888f156e1fbc55095d4849312240448859045608a40ef82cb0ef23a3c5fb8875172a2e4c35784610b02289c4f581ef0b823fac9d08a6300462c42104c00b0076022442c88e522ba2f5c5e78bd507fe39c455b823513d634a42e085bf18ce1f34355871f0e8a09241048027238a064c6cc8341003e02f46c3420990b2002c01d80890b7e1aac91d86391bb60822124c489253616c4115420985a6002c04488590b823eb420b8a45021611342d892d1044502de0a292f500ca071a02ac0b70ec6378c253840d0fa2280c37a87650eba187c02a8df9112e460c0ba942d0b9105d6074800b010a440487f8029016102de2538a031bc61bd43ae8763040201562248d44805b) (ReplayFast.packedGroup 6 0x31cc7988ecb1b4206e400d813d190a35745ac865927ed0afe32c81ca82b734bc37b412789d218243b2800b010a0b4c00e8127127a1eb47978e5726da1f845228897029222d4366899b02b621548e58325179a2f5c5e58bcf0ce6343c1ff8d89046a27ac2198639031e469c9fb85bf0c8203e4929872d0e4226aa0adc76502b5049e304800b010a1b6c45984e5148a225c22688e3179a2f5c5e78ef307fe28b411a89eb0e0e215437691a70b7e0afc09386391d72160464289472ab62b82093c4e11eba1d94186812705064314a6447078db622cc272889711c62f2c68b8d8917ae0ffc522844d0c121d94005808505a6280c89981490c72063c07c88d90ef23ed432186730afe16046428d5d17de15f45ac892526711b6e304800b010a0b4c00e8513081a3cbc7e288550dda139426a8a45112e33848798bcd17ae2f3c7798d0f07fe08d48d385bf057e0b5c2bd86db0c724fdc2c08d5d1c6e2d64587897b24ea269a36dc17d1bde3a9c71a83af07f5182630484e88d0b05243424609801600ec042801d0db6182428b800b0076021416984a7226e27e41a084d509c23e4c0fd920b0d1e243c9d887f325c91b6e36d800b007619e427246db801600ec042801d063a182642a86da863b1034289800b094e139452284d509c233841d9860906fe1fcc0c3831d075e02c40bb83fa8e0732bc1b746fb880e0e1237bcbeb135d13ae27587ee8dd305f497087b7119a2522370cc85128d06963b78e9f0f022f540d246df81fa3b2c1298e9f172a2f543e687cb0f06069234ec513055e05f4a6482c9140a1ed2342c00b007653da33cc8971166238c9f58bd717aa1df43c183ff1a5211bc2f4d5df0f9915966318db28a3b22a445787ee89d7221493c88a51b0112fe9c283e48933225c0f944338cf212fc3cf43f78f0e22c48ae43df974222821ccce0528761ee21b7c9f72b650ce66f787de83eb1c7428e869c82bb057407b94ba816f201c1bb408780f6190406380bd078501ee06180cf07850076005801d016e07d403d8027010e1d8c4fd82f50fce41643f186b7064a1ef49258628810f01ec01381f5001602dc24486ed003a022442c87891d1e13ac5ca8b93144e27ac8cd896100461a14404843723fd01ee0fa800b016e1224376808910b2021c67f9553293e29345288d431a4e2ac411a822b06ee469c03d84331eb61a142b28b0f162e38dc56c91511955021e0fa800b016e1224376808910b2021c0a3819314a2349c55882351fee08ac1bb8375234e395403a807b1eb61a149544087810e0ce428a801d13f61d8c0fa800b016e1224376808910b2233c15087a905da374c3ee81891d96244435d8325256a293c52886731a4e2ac411a89eb09ce399411491f71c3248141bb85bf12ba078412282ff1bba27944618139072a17a451a433983ea002c05b8489003a022442c84e70672422445883ed07763be219cc00b003a02dc0fa84e709d21224376808903123b2c8498a511112224c6938ab1046a3bd4461408783ea002c05b84890dda00740448859215e1264467851513ea0e64136895f1222374c3bc90e50342514441288891126021a136cbff17fa19146948e8e83eb007415781f5004e22d400580b709121bb404488591df231245eb8bcf156e08d44f5919b12c23d6c012826c83eb007415781f513f60b8419c85170f5a139c20d85471ec613a423483dd19ad0ce600580b709121bb400e808910b222cc77c958d17ae2f3c55b823513d6469c03d89611eb609b621a868323fd07d600e82af001602dc376826d04de13a205bc01d0016022442c80b706de009c1cc8339002e0f7c0fc950511d228f40fa82f523a507d60058157116a022442c803b0f12527c4978e490afe07d4ada88e1112628546ec83e7a7ea4bfc10d41f597ae2f5455b8a2d1a5207d48c687c487bf009c45a89ff07be1d8c17a8cac87bf002c01d8d3c867300744ff833903f254149d889b30cf50ee64ff8c2d12ca262219cc00b06de00744ff923d016e009c45a878706710dbe05b801d13fe002c1cc841b06de19d405c955303823a7c34e8bd518910dbe1cc80b7003a002c044885900760dbc05c9553028a527c0e08a4d14a23a7c34e8d43156208d45ea88b50436042c2e085bf2b6a23846ec88050afe28521b7c00b007602dc00e89ff06de09b21ccc01d09cd09b604488590672563497a91c5179e2f540a0813b046a34a42e085bf0f9a007c3558a1b29c102de00e89ff10b202dc013841104da0bd47b083138772151a136c2af001600ec0b281d58a2a27fc1368f6282cb22c469e40b7803a0abc005808910b202dc0c48195149a294474f8a8d1a4e2ac411a8bd503aa139c0858303028e56d40f888b10f3205944708c7f142217044028a151bb2091427d82a882cb1b8c42c80890312065474f8bd52b6a294411a93f7028e2ac45268d89151a293c63b82032b720594a75821525850c0e65791330ec627fc3ee8faf0413240499a41f18a2a541427789931971075600e82af0016022405b8189032a3a7c5ea89ff10b200ec17b8ed503aa145468f90af07ee277a05bc01d09d1021e8578c8b16fe2f04460878b0ede3dd407c81d2803b002c0448859016e021c3768489003a009c87388b5179a2f5c5e78ef9156e08d44f583d5108e466c9fb929b12c200946bd927524ba25fc2f18b0f110a))) (q (q (ReplayFast.packedGroup 6 0xbdcaf541cb803e036c022801d0826084c49e91c90396129c4a98df88397007c0c4804504261ea449e800b010a17ac74f8bd514a227ac11a8a4d151a293c687814510aa1bb48ca9093039612ac2df88a3115e223c591857b142a196c80385f702fe2e7c01f89110b2e255c4af866b0d56268c24093f52bad147e00e84a7003e01143ec85a48427007c00580850bd63a7c5ea8253172a051401d91c30f961f3463387850e8a1aa45ac81cb109645048a88bd081b7139c0058085003e084c0a3851f09ca06240c68a4f14a231dc693823513d639846fc844d01b6266c29d88550dda39548d393f705a247dcad7869b045e09cc2b08b15036a2fbc93a8c4a8a770074248850d2bba104c005801f0cfa24b48d686c31aa1036e0c48147010a06345278c771cc23a7c5ea8a4d1a2e362445887992b72068c06d857f0b021a6c3a9856122de27444bc89a10cb2237228fc01f0426051c0058085083a2e6c1ff824d849a0632109c01d2bba104c29d8df909a61434109893d119e330c80f887f132d084e00e8df909221434226853b0aa2007c27295dd0826002c28f80db026e0a4c1bf40db8dda21540c48085031a293c5268a511d3e31dc5468d27046a27ac5ea8e6123ee16fc18088dd110a25a41098e611bb22b8450a80db0b0e160c34d451f91463fc428f44bd92fa091427d90f5097a2a246158e6104e6095c65b451f914a1bb442a8189010a06345278a4d14a231dc5468d2713d639848fb89690a3e084e27d82450546084c1394551803a5774209801f094e44cc33e84770a562c1a29dc01f09ca0624005803b18ce1d345c88b9b18ee0ffca40827904fa551c0db92af1cd9147e3768855031202140c6851f14a214044e689eb1bb2255c475855a8a3f22943768855031202140c68a4d14a22a3411a89eb18ca469c4b484811bb2156c47585511e7513860058481090e2b6c7ea42eb82460baa26ccc072785123e092841512820274ae742eb85d644c220ec78900761f2a186c1d3032108be5ac8dd9037208ba130cd1f0e3a098216fcc8b0cb24c62167c03b253d09864de856c82832104425914122b24fac471877f0f0a2f545ac8d290e8a1f32093ca7b017f2f7c05f401f801600740938419028200ec16e8027003e0abc6fa909b116a27fc3c3885522b9007e005801d024e10640a0803b05ba009c16f8855091e098445a90e709b22f345e78bd51de6343c11a89eb1a52319c2728897050a0b3c0d38069159a466c9fb85bf1caa02ec16b925316b6155400f888b19150b3e42a90e7179a343c5ea8d29112e0a145e7823505a227ac5e58d8917ae28b477988b5026e307ca5f8011059e2a8450d830d071a107424083bf109e0c42167d27f059e19b2186ca1d14360e3403d83e50c7e15fc19e4261803a049c013841902820b7c42a848f001600ec16e851302d60c345e68bcf17aa3bcc687823513d634a4633812304c2369c522889700d22b34647828523364fdc2df80bb05ae007c929448f801600ec1fb42df824e0b7400e8419094e123c0938027003a138445a84190282002c01d878718060b7a218c1db1eb10b7e00e812708320504013878709c222d426c84a7001600ec16e84e50e9a4e5c63383f7110a2e445cd8b8f228231dc6878e711a2e0b7c9ff8069159a37e405d844d1bb206dc115843104ed138625384190282009c289816b279227e43c388b109c20f34275d5dd0895138616e85130832139426a84e10e35136600e81270832050400580e9024a2abc09142d180e641d2130c125081e05ac16881a709b22b34670851f04c10b7e20a9237034d05763a6803b11ba19342e0888f0afe16047838a1682830b7c71e8943012245f2093c15d02820b8400e84eb10aa049c4728ba5066a22cc1504127801613ac376885502ba049c042814105c200745eb8bcf07fe08d44f594271d96064c8d385bf01d603dc07e8a1b1cae2c6449e927512ae24540a49260866b0b8447288e711660cd2275c15d024e002c042814105c2007450191331cae052445a80fd03263c645278a4d14a23a7c63b8d431a4e2f54471913f112e45043b18f63089a13ac75c870289d72e0c53d8a65024e002c04281411bb206dc139827d0e4a1d5c12c86670dc6001493d444b9ace0fea0aec00b003a050415f86ed10aa103428982af024e0214170815d08962f5c1ff8ecb032603f409b95dd1cae0fec29d8d6688970b8469288e7066b24f444b8e5682bb144c157800b010a05f41868bd7179e0ffc11a8ecb1b32064c075815c861b239447388a3112e2ec215fc40d0a26129c5018e0a83eb223c9eb41d1937e25320d2c4a30dd10506093800b00760214186814110aa069407e8ecb25d629441298e9f0e761d1c11a8b9517aa16fc74786ab2561069609381410016021401d885503a2139a0a0c30d0016021401d8127066a050427381f501fa052476581a50d910506042874d18ce08746398b91172a06d40a0813b1a1e34dc6428f31057d0cd6186800b010a00ec09383351096210422586df09cd112e3a6821d09d631cc0da8141086704ec50d4335861a22cc0058085024e0cd478c874d25d10c3600580850076049c157830d10aa0742186c01d024e002c04282af176a5774206803b094e19f4186844a817f3e1c05f430d8e9a319c5c88c7729022e545138d3717360ffc6878085043a) (ReplayFast.packedGroup 6 0x103405881750162009c00e80db0016007c01d8789042610745c989eb051e061c451918a830f145442a840d030e463c14e819b1599061e23d818718f50a762068eee851f007c00580b1004e084c20e8b951a6e2154692421381b6007425380b1004e103401b8f6309c6338479b83b322961fcc9d541cb9082212c005803b003e48ec5c78d17172a34dc5cd8e7111621e2401b94d105be45045f681cb029a054c64281b500fe088c0f181e5053a47ca0e5c037001600ec00f923b172a34dca68914117da302c42582df167221045c78d17169a2e6c54b8e7111621e2406d95b9034619042da8237142213ec49289d10e5a2632058c01d01b600dc005801f010a072c4fd81e903123b2c5278a4d14a23a7c63b8a8d1b12349c11a89eb17aa084c0a380b110aa1bb48fb8e5527ee42242df95b5051e23844498a151ec61134854822f0e3e1c84792428f90aa56d400586ed0c6e284498a87ef16ca2c6c6c88be717b21594a9640b1803e084c0a3801d0396036c4fd81e9001600dc0c48ecb1d3e2f545268d89151a293c63b8763081a129c0f888b1040647c40d185d50afe1604147823b0e0202c2147c01f0f3222c401b800b2b6a23844498c8b167208dc27d8501246a4b0c12acb0b04e508de63292d6842700740e580db13f607a40058037003e06247658a51046a1d8c2068213234e152476d82370a2a233c6618993231e429211bc0db03961d8c005801d13f607a401b801f03123b2c52882350426469c2a48edb0dda021442a85bf0af6349c8fb8e9f17aa27ac5268a8d262a3c64a6288a305be266431490bf11d2460c00789570022272c4e681d322d9084e0e580db060502c601b800b0c4e18848c180351ea602c487f41e985da3cba0e5c00b0076007420680db003e072c0c482f71d9640f484d41cb81b613a20c3c1e912bd05768258ed081b700dc005801f003a225c06d802702ba055c04088b50152061c42a86ed23962f345eb8bcb179e3bcc6878e71152e28b46c4823513d6480c900821b03460b440e5893d042610bc23d8c7b240a257c4b084c51aba24444778cfd1bb22d643bc824708b1084e42a800b0dda0b4445a808102ae106427a8a7f04aa10ac193843d00d241a472a84811a41072e06d8027003e05740ab88b5006e061c8e58bcb1b12068c00e8081112e2f3468792011de6480c5eb8a2d0a06483c72c81dd1ad1061e06d801f006e225c013815d003a020445a80a905ea129c50185bb1fb210ba0aec01d01b610640ae817585ea44c48be80910195057600581750dda215406d8027006e225c00f841d17222e5463b8d0f1a6e289c46e82d102ba1d3491c947b2616060e64283d282eb007406d8419094e05d417a8a03226210bc8be8f4101223c0a0bac01d094e036c0138037112e002c00f803b083a1e245c88b9b172a31dc6878e71169a34dc0ba851513f23f0c3a6923928f626bc4d588e90306237442588411a8a343438a8673030e054c6428be10cb23e1c47d897f2a4239ac11241878c82068c11b418392ee228c1cc4175803e036c013800b083a2e5469b8b4d1722343c63b8789006e225c45888dd02ba1d34907923928f642c432c8b39190a16040c1415d803a048c17491308283100c3f987f111a1036e01b88970016007c0428141028a17ac5278a4d1d3e31dc7798d8917aa061c0ba8e09116a212c42081a301b6062490493ee81b7057400e80db006e225c0a0801f001602140a28187094e24f437a418790aa57820bac15d0282147c899415d8426050606d80370016021400f8897003a103428a8141239206240ca8a4f1de60f0c1e3838905f2424c0ae800b010a065474f8bd52202238c87f88a3030e0a3c200415d8a2a24f400e840d094e1bac2a341418a2a10340058085112e00ec5da90af0682233c0a0885f09aa291467090a481b700dc0058085003e225c02283ed01b6057442a86ed2126578447380f901da04fc5e78e37046a27ac58791a70b7e49d4930891512ad057600e840d006e002c042801f094e01548998fc5140614ac0c48195149e3a7c7798bd507860f1c471838905f2228c99f8387080205d40c3912b0c46193c9f040db8016021444b803b1da21e2c1a08b9b172a1dbc9f5884b07fe34dc09c813f114a50dc16f403789ce036c01381cb116a007c00e808102ae002c6fc849106c2144401b815d127a10ba01bc361003a37e424884df003e036c01381cb010222d40ab8125226e27e449682f50f122f145ca8b4d0c821754140896d21861a3c01b436186c2123c06d81250992009c00f81cb003a104c17a81b11f76037406f83d10c4e18943ae8f5286c337e4226801f01b6009c00e81cb0102002c1b08a0305ea1f4465643618f32140c45a8157178a1d345c88b9b172a2e3c6878a97145a2d3468b90b127ea428472c95b913b215fc1b0415d8dda21543c48bc50e9a3bdc5c88b951726223c4428c77169a34dc51389eb0346190c32082d10afe511c3f7869b0bca286c009815c891f002c376885501b6009c00f87990396140c00e8081116a055c5e28ef717222e6c5ca8b8f111e221454b8b4d144e345c71182a91cb20b440dc8a430aa6090c61c4361924a0d845f841cb803a37e4248850d2bba036c209848f089506664a081991edd036e273801f0016021406d85eb1d3e2f54022801d03962ee4253913709ca)) (q (ReplayFast.packedGroup 6 0x9da0d2c01d004e06ac09b81612b721b748114159894e0e0a03cc411003a0ba4a83921f02b100de03c801b001600dc17b818900764a7c0d289ff04c248bc25381bf881a3d842a341a580f2006c01b8189001600ec3a68897176a319c7cb806917221034ac290fa80f3006c005803705ee062401d801d08123b544ff874d18ce01e45cd84a72bba0ffc11c837f00d238c418a818d074a3d047ed40378036002c01d801d034a020c85781bf04c21db43c580371ee906fe00d800b007613940d28083215e225c0df8ed123861f2c3e6851513f2233c3bc87850e8a38145ad8b5912ee2f8489c8a4f1d3e3bcc6878bd529aa238c47384b510da0efc4d382fb11f506fe00e801b001600ec27281a5010642bc5cd8b9507fe34dc05e8193203a238c09b81d301d2228c703851513f227b43828567175a108c2e941a5834a103400d800b007642bc0349558834b006c0df81a509d106fe005803b1da21f2c28a89f9119e1de40df41a589ca225c00e840d094e180c005801b172a34dc47188a3034a14544fc857503872914103892d1aa106962728897172a34dc47188e71036002c00d8b9b07fe02f45c88d0f1de653440d2878b00162e6c1ff80bd17223bcc44b840d00761dbc0c881c300d201ac076841f21f6283c17c8ab907420efa0e1c78b17360ffc05e8b8f1a2e2a5c3b7819100d603b464285b31425069609c81d3157a322c3fe8801134e0efc0cec97d074105d690f81b08147007405182b68037006c01440db803a1f7c015d00d1f6900a600e869e8037036c005803b055e00a4451801b0056225c47193eb17ae2f543c083ff1a524d3c2c580bd23ce1f32015c00b00760abc00d84e502ea319c5cd8b9507fe34dc01541758812144c00e95dd04720b8c71840298052036e2088030805300a41578897001600ec00d80c101b6319c1aa80b081b7006c005803b00520abc44b80c113f20b4c79780db06a61f2a06dcb9b172a0ffc69b934b00910306458878727d502c644b803b269e162c05e8d5d190a286c0588c0b01821ce493f878127d651443e588a707a62e444c788011de627a2060ccf90f9a2e445ca8d0f1a6e26bc47187fd07a502f603b80f9032902c60258c85143649fc3c093eb28a21f2c1e98b910ffa343c4d3404b972e1f32024d4d50bf616ba014c01b00160abc01d8409006213940148c6717362e541ff8d370056129caee8fe68057020c2fd8f0b2ba6162c0ca81ff191500a6204803109ca002c01d82af003648ec5cd8b9507fe34dc014817702e2003c01584a72bba0c5caed40298036002c01d8409006248ec5ca8d3717360ffc28982af005200ac2724031803a491a015c8b10106162c1da81ff032900a620392e124da04a4251401b803a05f400d870b1bde00a43db85690bde0e5c32491888053007438586610cc617d46e085f70b32166c2ce85a91bc619c43fb800f120a00aa00dc17d003a009c157801b009200c48a687b522ce16746e085f7001e01a40148bb508c50126157801b112e002c01d851302fa007445187b711c64fac2b48bd50ef234a463382d3059651143df91030ce2167448284a880630abc00d8897004e002c01d817d003a00c447193eb17aa1de48c88ebf1a5237042fb859d18ce38c49d2846280630abc00d80270016144c0be801d00622ed4169801f0f7e030200fc01d05e2198c16482cb0bea16642ce9233041611cc8e0401b803a102400f90c7003657748a687b50519007e00e80b08037036c204800b003e00ec28982af004e05f400e90c7080257741d18c2d09ca1d3410e8c6718e606e40da8b9b172a2e3c1ff8d37032a48741da80e9017a006c50d949b16b628e402580490ee61a5458187bf188d036e204800b003e00ec28982af004e05f445190c708020c9caee8d15074613943a6821d18ce31cc0dc81b5036e2e445cd8b951a1e0ffc55b8d37032a574c05e8de123ae236c0e784cb06ea265c45586d08183070c1b240b18f6e15a40589307025102c600e9328806f03a451c4031803a01a46e082f1251e1efc9bd401f804e01a404181a50a6204a200ec01d003e002c01b80db016200c40ba80c1033a072c20c82f52135072e45a81570dda215404285eb125e29345288e9f1a86349c11a89eb17aa086c72a8e092b6a224c3f78b6517ce3ff46c88927090e08ac21b895c833b030400581750dda215406d80310ec600dc058801f004e0a84042814505da17ac5268a511d3e350c693823517aa47dc8d385bf0a92067410d88e11126222431086290bee04b40088ffd1b221fbc2c3882d097d06760058027010a05d43768855003e02c42f58a51046a16fc2bd91a70a9200c406d80c105420bb43d48763006e228c331865b0bee05fc8c18628818300c405880db003e011401382f50182415c7a4417581b600c44fd80b1006e007c00e84a702ea011420c8fab085d05d606d8031003a07e438e81c103a1030606d803113f61d8c17a87e6806302c4005801f007605d442a80c102ea2154018800b003e00ec01b80b1004e02140a295e1223e3e242f58893111222bc3bf878514a2454450a823513d62c8c0ce417581b600c44fa80b1006e002c00e84a70d5a54140ba84191ec626cc496867b22761adc7af4175803e002c01d8085215d00c6005801f007600dc058804511661e2c2d580272316072c01840b1803a) (ReplayFast.packedGroup 6 0x225c47193eb17ae2f543bf878507fe34a422185e8842300743df801d094e006c073800b007607c40f7814501c627e49f4948b00d238c4770876f0bee1de4242865a83e3225c63381c5172222bc63b8ef31a1e34220f7c0e3003600741698fad0836129c3df81fa81cf006c005803b01c6039c0a284e505ee1d3489b808318e5039e005803b003613946338b951a6e039c01784ec81cf002c01d84e518ce2e6c1ff80e3003627e425380e702923b4c2c58df901d607fc496837112d9076e3b1946a838b225c0d4cd8118cd05ce2fd84b4829f2e94177863e81cf038c3da80e7003a04a40b98dc1292e5042071c0e3029e378c0d482f5003a31ac36086bf14061d743b1870b0b92296c4b585691f1d053e00581c50352009c00d879902ae140c0718735116600740a7914e838b00740d480270016038c39a801b116600a416e803100761e1c20c84170f862e545a68d3711c6239444b89ff1ade1efc2e58f15038a506c7ae8c1f001e076ca61825f185a3f2a0d4c00b01c61cd400d88b3008a00a401d80550f9a2e5469b81a91ade29ac27680e7082604a40b990fb03de0c5c8624173803a38c40b985f72b8107be00d88b3008a00a4071800b0076015439a87cd172a34dc0d48a6b1ade13b40738129003a37043128567251e38a20ead28f218a38a20d4c01d0df216641cb40e3803a075407182f505c9038e0ea8027003622cc00e87870016038c2818157083a053e5cd8b95171e2a5c5a68d1705564284adc932303c6078441493c481c70754018841708320b74005803b004e1e1c00d88b3003a030491d915d112622245c88b9b172a210c83184b506fa39c45168b4d183e14a458b8a6702c6038c074917d007e06a40a78c8500fa06d4108822b0446157423e866703dd06a66fe8dff0c8636445068483036e1ac411240e3803a418c60f80270c4e06a4893809301c610c20b1c031083200740b1861483ab006c022800b005200ec0ea81f1245e19e427441f18016006c02280290076084c00e81f1025216743df839683e3006c0228029001600ec109826283ab006c0228029001600ec109801d094e075433c89ff03e2530407e928f04d206440ca813700d2370433090ef19d909a600d80450052002c01d821303aa19e40f884a7003a094c5ca94cf0f961e0c3df82da84c7007451c41d580360114014800b00760754109c787029222cc2b7923b01d20b1a0f8c0e7003a0c2a0eac0e7003a04a451c40e7803a0264789405ba91604a202ac1490f0e22cc005803b0d0a03041fb856f247601dc3fd8b95169a190c01bca090c81006e01b801b03e22e2c01b801d00360b64501870b0a2a14140ea86a3001644643d291a90ce2015402d80e70413460c9d28ca081cf00dc00e801b140651aa02dc515094e103471c8f9d1952413202ac0371406006c00e91a90c5204a400d8037003a44643d2867114061c2c650805b1ef5006e01b801d0d46006c0ea818900161c2c073876322321de42738055010608247d7814711622d1c2bd821323064e942e842138016075407384e700aa020c00d8037003a1a8c3b1911904123ebc0c4877904c5084617e81b5143d082600e80370ec63184385820883ab007401b870b05ea0b946f185cb0da60802073c037003a1a8c00d80e7112e04d40ea8de30b32084413441d581ce01540058083042600dc00e86a323064e940ea428d9a2e2a345f68dd9048a25f415381e519d509862808dd88427007401b91190ef21a8c00d828d1471015601b8a03003a1c2c253840d00aa296c89a94cd2231039e07380370fa237e2073c00b04c2020c01b801d0d46006c0c491190ef2039c094803f0426051c4588d731ac2447c5a38135149a210c4268885151a322c5068b390cd607942f880032525039e00e803722321de4351801b01ce0a360c48263828e22c47a68d6084c3102401b8a03003a1c2c00d84a72bba039c6a2837f08921ef457542318816049400e9228843b094c9978372842700742ce817b273e08469d787b683ef2ae41d041d5803a00dc7d386d5003a42020e7c01d21f9039e61b8876806f039c0ea803701ce139c00d800b004e10745c78d17172a34dc5a68b9b152e39c403c87890076007445881cf29aa3c2ca6887ef19162d945918be703a201c403e8a1b029a090cadc82a503ca16520e8c78923ea3fdc6c884fb048a367415386b31249073e01b8411003600740e740e78036002c01b8027083a2e5469b8b9b1ce22e446878c7700f21e2401d874d01ce225ca3d9239135e23a40e889f903ee535402483cd0b0a286c5ef81e100e23e1c11141f7806e104400e8027094e02ac30183851a1a45f41a285ad037a17342b5894083a3039c44b8037004e4e5c03c41cf894e02ac301917d0349039e00d800b006e009c20e8b95169a1e2400e812501ce073c4518ca90ad2314431285d5221e15ec31d41cf81ce00dc03c874d0036002c013841d1722343c00e8e4f02b31efcae840e7803a00dc0ac801b0016009c20e80e7026e007409284110356449c1d28d07035a009ca8490dd0a5607da073c037004e22c400e8159024a2e545a68b9b152e01e400d8789082219042ea81cf1a0e449c0498941074a039c12082a909ea08c413141cf806e049420881a50035072e5cd8a97172231dc208800b00d201c403e81ab143604dc12182a50422))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3400980690f021cd4a2186291b0e159c2e180bb233d00a600580970116007420395dd0a26066c7188028812f022c2ea857b004200745d3814724ca1072014c40700524b8403080df001e0c5cae483808117022c005809701c50466732892681c700ec00d88570042007431286270b86171439a8231116a34fa04bc00b0116008400d803b010642bc42b83f70912007431286270ace1cd49d88c3319f21f346398097111e2e6c5ca8143110a39c455b8d3704520dd4785845d13b9025e2928d6f0d8a4f1c4d889ee8117025c2bd801d0c4a189c2b3856b0b8a467439a802101c622d408c83ef026e057c3c4808b0f91046639a800b00761f345ca8b4d1a6e008405d80e3116a0524051863f0ef602da071c407074a437428d8446816f006c47288e3107e212424540a3916a052432140978af6008400d801d0f0e22c4005809701560fbc09b86431b163a3a04bc00b004222c43c3857b00363a3c5ca8b4d23e2190c09b814904c500a618a8ebc8043006c00e80270052215c01080e9025204642ce80b7012e084405188a30ba223943668bd722ba0ffc3bc8191026e33b2051c01d0b3a028c0714211803a3f8205bc02101d2006c0148857004e020c2448f1b256a4bac0ca910110c2209c7a28a5107be2ac405b40e3804e007400d865b0cbe1de43d781371c2a19c47408c14814700742ce80e9004e084432f8ebf0c36173400d801d00d2528c52f4021803600a442b801d014600848b88569247e19ba010c01b004e215c45188e517aa34a45eb8ab71ce200740ea85f70c92038c2e886cd1ada45743e6808309123c6c3be878304560ddc13886810041038e00d885711ca2f546948bcf13d62f5c55b8e71003a01a452f8f19007612240d087cd04560ddc4b090ed0efa19fc1388020814700a400e80e304ce0a3c6b6829d0052006c00e828f1ada122401380830d9a028c42b8ba704da39fc8c0945117ee25840a288611046200c8ac428f81c6099c2fb85f501460a3c00e85670ad615a4338800f0fee1ebc49a866300ba1b2a147c0e304ce17dc051801b0052215c013801d0c52173c39a806914be4bac619803b0912453467c826d174e13c44af8feb22be2214411915881c7028c00e828e814700a4071826701450a8609b95e08147006c42b8027003a028c3668d6d0106122414e878b008a0a9a14ec02700360a74314873519e230cc0be86628147006c42b802705421e2c02280a30076020c24482a79a7a3a3c740945104da2fdc45288ab173604fc4b08917156e200c4ee8374854300742e4829d803a159c2b5928f218a198a133c5f70bea007418f40e3804e0074a0886250ace15ac9478045283e00749784029803a038c01480e9025202642ce826902aa30d48b84155803a167404c80270036308432f87790f6a1ebc0bd8f730ce2094ca598c148053038c00e80291d9a45c2014c0e3003a0a740aa85f7005238c4133820682ab0074a0887af19e2055214ec0e3003a039c147d4110f5e19c42b3862481c7007401380e3025202642ce821104d233b414786b70ce20074acb428f803a522a134c01d1e0108460bd804502f1038e00e801b01c607542fa85f70052039c32486511c62565c2e687170ad615a4033c6bd001e1fdc1a5806683ab007401386270c4a159c2b585690f6e01140ea40e389ca0074108802901ce038c13390151841099e00e801b0b32170ca44862881c7007427282110bee38c42fa826708263d4418c83170fee4314071426782fa098e26f92e08423007401394110c4a189c2b3856b0ee64a3c1338045283d081e00e801b1842565c3d7871683f31ebc865815582aa19c20e3d08d07d5039e00e80e683831ec461040e78bea17dc7188ca281c7166cacf4029803a4b3a00dc01d0036038c00580e700521a8c2dd82f5028a06240e0806507b6293c5268e9f1de6350c5ea81c7040e08440fc876320d64462108c21b112e38247aa888b2712210c81395bd1cf9081e27380e701c600742dd82f50d46006c0058029038201940a283db1d3e2f5427641ef828a0f6c5288d27149a350c546808303122d1c6b093f5066e0f941959027141a1a948fa41c781ce00a400e870b01c627e43d487dd0942378c23b859926e50706071801d01ce16ec38589f9094e296c3ec8929223246a48d540e7803a1efc07180e72361067e0db8a3e81cf006c0738027116a002c01d81c1038a039c013801b116a07040e3803102ae002c01d8c67172a2d343c486430af619045cd8a9727ea34dc5168e7107fe2e446878c770e9a038c0cf86970b72439c2fd8abf01860e7c08683e5036a004c1b1822a833f007407189f90036129c0558bad05e608e46fc84df121e0d1c0cf896c838f002c01d81c5082d070607180e7004e006c00b801d0c1627e452285370f7e46ba073c00b0076038c4fc801b01ce1ab40e088b50292071c0f780fd0322293452882531a8636246938b9528a608443c482f70c8619043e287350e8e081c20d8312840f175400d80e30d5a052445a821104360704a82800b003a129c8d086f912c63d8c22686272306081c23c832707ca0e3c1c6825f1ad2079426c425f80ee01ac8df421181c60704a8281f9003a4ec41dc81f18f7e46820f7c0e709cd071e27480e78036002c01d80e7112e07c40f781450426228c45a8211038e020c42695e08427) (ReplayFast.packedGroup 6 0x13a04bc00d1dc203a4005801300360d0c0bb809702be32343bc8525016e07f426e82111146103479f40b7859a09fc165409782ee007404c859d009f09a4ace8cec801b002c00d80970306013c006815f0ef21e043bd80b70f0e22d4108862702e219cc38b86bd0d76064c2ff8c4f04b6148c166419390f221f429189ee82e3004c00d8b5925623a8423740b78016025c0af8779030602dc313415f802600ec00d8e8f17362e541ff8d37017a4d3c2c59315190a0f4c9f594b922b902de009800b012e06ac027800d016e0abc00d80130356060c10888a305a605c438b86bd0d76057a0b8c6911b6a17fa05bc52500361fd446281cb11021aec49f8ce1081a0ff2027c013012e002c01d801b003a01a471880bb02e222d40a48e7f0326447c63987810ef6294474f883f1092349c5ea92b1227e02dc34081c70446013c50641718026025c106801d1c6205c400d8013001606ac292825b017601a401d82310ef24424a288e7f27d603e441f88490286229c50b423185a60b22108c0130076006c44b91cb27d62f5c5ea878107fe34a405e934f0b1650fa08bc45707c9003600e81170ace002c04b8183079200348cf41178016025c0c1801d022e173a0c1c0130076006c39a8c2f05821f344248b9b172a0ffc69b80bd269e162c0c188e2822f15ec04b800b022e513c0e3c149116a004c00d80e30c7e20fc4248b511b120ffc5e580bd269e162c89f8a16822f004c04b800b0c4606ac29281c70f661b1c36281cb0bfe313c08b41cb918a21f44f741c7838e072c10888330b5a00342ff42118a4a332a0e5c343068a16b20e3c7f5118a22042d6834302ee3c7a0d5c03b041a03020afc7b30a4a27bc6f48996822f096c1664097803a025c0af80a51c62171c86285f725de045a0afc08b00cf0074005801b0ace15ac2b485c3251e1c5c8628e350cba019a04bc01d01ce025c05290c508fd025e00e95ef0ba5022e00e81c6806f004c07e801d003630848bf8599032230fc6b740218eda189a009c021002603a40928037059e002a01bc01b0042004c0748125006e215c040800b01064bac7a282ae81033b4c7508ba480ab100c20083511e6500de009812501d2008400582cf0016004c092812b01d2008400d801d00aa22d40a48ed30116094c74f8037172a2f543c0877b299e2e944718b59107e212404b40558252007404c8343080e05dc21e84071b8e4afc1fd40138042006c00988a3001600ec0af801d0042002c0d5878900aa055c00988a300761f2c5ca8b4d0c8600dc32085d50c4a159c3139019010106ae20980130042015446b800b0076228c00d801d029e06ac045814904a63a7c01b8b9517aa1e043bd821080ab002c01d80131146008400d805502bf215c047800b0036122442b803b0026228c010814f01060684472911f0f021dec5eb8bcf027a050c73889eb045208ac4af8461284501568dc801302be00840cc8147001600ec02a8ca924762e6c1ff922b00d209320ccd1b90a265774204801d09d605c471886fa82bf007405583ef07f2250418b8af480ab101c00e83192a120f4471883f2808f006c00e84870902251c6c88b230fde16542f185e703c2011c26c4029800a011c8344013804201543c480130036002c01d841d17362e545c98e711a6e27ac0148857091206847858bf707ee51444b088b5114e200c03c83df0b5e16147a381cb17da04667fb81188053006c0108055001610745ca8b4d0026105c01d8789003a00a405583ef036204dc174815f116a46049f58641107e21242ea88652b2e189c3b983de82bf007405583ef082e57747428c7b033101560a780138042006c00e8055174e051c0098e810015004e00e8055174e002c00d8021083a2e545a68b9b07fe104c0a382cf1cfe3aec2c580131b0e030c32088b52bba3a1463d8fe880ab008400d805510ae057c45a8149223e020c005415f80aa006c42b8021001600ec24483f70a4a057c5cd8bd717fe3a3c3e688e51e16239c4b087810ef6229c33f88031b85057e041801b0912215c1ff8ab703260dd409b83270812100a02ac02100360074005803b02be22d40a4841300aa022c01b87810ef606ac1298e9f172a2f54108c7cd174a238c41f8849012e2d64a67874513ea194a0d5c021011600dc3c08149003600742c58ed30b1a08c45ca8d37174a20fc4248a0d0bf6139a01bc149116a00ec00d91810f964fac3b7884917362e5403b83ff169a00dc769408b8042052445a803b003606ac3c0877b042229341298e9f1b122e545ea863f0f9a2e944718865107e21240454211804200ec0d5877b029222d400e858b1da616341188b95169a34dc108863e846300843c0801b28861392108c0c3016d06ae0518d8b0f95057e203801d2bba144c742819b18f653d204bcb21142a1654433804700a2064c6bc83e481170f7c14a8c8a8053008400d801d0af6022c2ea8029012e057c3c4800b1d1e2e545a6863b0c7a22d44588137081606ac893809301ca446c717852110760d5a0afc097029f105c0184097803600842bd808b0baa00a442b80e3001600ec244808307ee025c2048a2881c722d40a4814e812f0e948cb40298116008400e8029015610541f7806101be003c18b91da8053002c01d808b0baa15ec010801b003a00a445a81490c7e2d446c483ff171e162c76981931d1e)) (q (ReplayFast.packedGroup 6 0x22c48d2908917ae2f2c5e7834d07fe2adc68b89eb13f6063c31c8fcd06ea43b40a48a1b190a2aaca3893e711da19b4033c78d2671011e00e800d140200ac00e8ee10b3a00340238f7b1f5d011e006802b0eca0a1c3ef402b801a1d9400e804705da019c0158079002e0d343e980da8057003400e82ed05b2019c458801b0016004c42b80831e2e003400e80470eca00aa033c047001a1d9400e900d1f5d011e00e800d0eca0bb41ce4037801a00741cd85d08027003400e803705da0b6400980e9024604ac7708045013207a44fd8ea3011e019a009c01b001a007417682d9006e004c02387991162025c17581e9028e27ec27291cb1d46225c10e83ed179603e40768c2700d6362450d91f104062c946d1897b12f2097a04bc045002d023e00e800d1f5e167450085670b9d022e0068027008a1ea2033c01d013216740bd826919d9018e00e8c50808f003400e855e808300340e74037801a1d9400e834d05aa00dc3e98fb50ace010400680da808700740068a0080833b8404c85d2806f007400682d50eca0e72014c01d14020ce2010c59d02f233b2009c01d015a0034386876505ce1f7c9c085d30d7e42b2006c013001a006c42b802100521e24005803b091210740d0815f17ee0594a288b9b114622d445388ad1222225c4498a97156e28546458bed082201e428a851913ea374c65e87b9214a1a84193892706ea116c038807d242e3212014c0210026003400d8857004e002c01d8489010609b44b0803717362f5c014922d0f9a53546718c68806f020c01d83ff156e191480e837707765142014c01b001a215c005803b091200840098027010609b44b08b9b17ae3a3c91687cd11ce1dfc33f889704590086009800d0036215c005803b091200841028029004e0fdc15788b5034223943c0877b17ae2f3c5ea8ab713d634a44b0895f299e2d6c11f8bef0fd20bfca1c89268053004c006800b0076006c42b8021040a03f478d802f055d0086006801b0016122401d801310ae0b040148021116a068447287810ef62f5c5e78bd51ce228b44f58d2912c2257c3e6867f02e208b45ac8af11922058c94d8feb14c6296409b8c1f2426004422d81cd0085008603c800b0026003400d885701060abc0108897054100a6006801b0016122401d801310ae009c0418029186600dc5eb83ff1ce22adc05e846f0456042c52e8681039900de01380290026003400d8857003a535403188e4805300340058027010605f4010c00d0036002c244803b0026215c157851305a6225c0f9945117ae1de47388d4f05950036006801300360074010802701561e2401b8157116a002c01d8017083a023c9f583e717362e5441f8849111239c45a686410c8615ecacb85d10e2e1a845068047005100de0108027003a02ac00d840f00160104033811f022a45f44a083431e7e46b4462856919464234a44803680cf0074010840f001a002c05581bd02c21b7409b80270f1210745ca8b4d0c4a1754811863c808300340108027001610745ca8b4d0026010408f917d003a02ac2078941035e0d0c0138603212a14bc0a04041881e003400e80ab0349008600680210f12057c00540319b5e1902010c041001a004c00d800b007600840c48f7304a63a7c5ca8bd5245a40dc3e64021803a00340228031004217dc718806701161732033c01d0bee38c407385690b8645c410340218eda00740104031807600340228013003a084c4518097001a0114033801d008a00c4610859908c9008601080e91dc205548c491708083003400580410f12057a020c00d0026006c005803b02ba010417b80b1081a426a058c0130036071444b874d040a012c41f884910d24562020c8cf003a010404bc5f701ce38c410385c30117022c2ce8ee08083233c00e80410062019e07481551dc101069508c210b32432a018c01d03f100360068419006100de8da8716801b002c009800d01fa02c4033800b001a02c40208037007600743da80972222031c3258c20812f007400980fd012e04dc86281910ad6094c5ca92570f99025e3da801d00263bec67688a3012e45c2020c01301fa006c05b8b9b172a0ffc69b80bd032206542bb8041086502de01d801b1d1e533c784878302e102c6006800b016200dc006817d018e02dc8b340c7803a002c009801b0bea17dc888861b01ce04b4718959f211a1c5c019859b0d1e3f4205bc17d003a004c00680fd001600ec00d92ef016e1de49478e8f0ace2e445cd8ef307fe52f40c880c70786225c99040b782fa0074009866119da0bc43db8097838a4c1201bc013001a03f40058097006e019e0af8ed30f021dec1298171172a533a01bc0970026003407e800b0036007405b81170f6a189c39a803725d645c4034856900ce174a08bc0b7012e22cc08b40b7803a02da08bc00b0076004c00e81d50c4e29ac2cc81c0812f0034005809701630abc00980fd0036323461f80b0812f004c00680fd0036007404b8779251e44242b38067003a174a04bc01d012e02de2fb80e71c62019a04bc17d012e459a033c01d0016006c0338629211a522204bc1d50cc1013e2fa8cd30cc10036009800b0036007400680e91dc200fc04b804f02be22d40a48ed301021e043bd8a4d1d3e20fc4248d4317aa44fc6458a0d16ca2ce40e38aa50be21bf408b86f0809f007404c859d02f2) (ReplayFast.packedGroup 6 0x472c09a8bcd17ae2f2c0058ef31a1e0ffc68b858b1e360f0c9079201269e02f40c885bd0a2610341c48d5d026e2af45ac91990f26245442f819d13a1009e013840b024a007400682f502ea1322013c0270016007c3cc80130312051c00d81351d76223c4428a4f149a3a7c63b8a8d1b122f54101936b1916285459c823709f614046ec81b71cc20952013c01f1162006c009800b033212240418857234a3c6c75a911f17ae2f2c5e780f701d6050c55b8d1713d63574642837521da2d6455593e700cd008600e95dd1d0a31ec203838506fe029418a844e803f0074006801f004227ec9a8808b006d00860158013004e002c00f80650106006c2448857001a007475a8029004224f49a88189028a0f6c5278a511d3e31dc6938ab117aa39941bb886311be12ac4038c8b23c62d6c2b0824704e900a600d802b0026009c005801f00ca020c42b80fd112e1f1c46f8329065a45da010c01f004e01140168029007a008409481d4807b003400e801f004e01149a887d70bea186401e402d801a007c01380451bde00749a8800b0056020c00d84890026215c75a80650082023c99e80290e6a378c3ae86a10b324c247f7865b015e14cc2ea85f500222ab41c483b1095e00b4196804f111e221450a8e5d00862d62027c01b0056004c00f806515ad010e015801b10ae009c00584890106007c0098065005a223c44290271d5a23bc0db80eb049603442298b60805b0dd48b183e4805300341708028803f00b4006801f0ec627ec015800b004e004c00e80430f6e08240314043805a0034015800b004e004c00e8043003e00343b1801d13f6455a01bc00d0ec627ec01b402d89ce007e005802b004e004c00e800d003e1ea4467802d011e010e8c193a5210100b6006801d127a4d443d48027003600b401bc0430fb9007e00580270056020c00d84890026215c75a803701fa225c83d8ac305fe007c05b804716b252bc2ad8fcf1d42237a00fc013006e225c01380fd0036002c01580830912215c006801d26a237bc17085130d3a043c12081df003e228c46f8bcd17ae31dc738827904521b3464d401f801a37bc0be804f05c2006c00e93510d3a48cc289800b004e00ac041801f080a0c9c3e34037801a007402a87a31bc6445c015801d001a015450080370ef201e4204801b0016009c04188570026025c05680db0252385401f859d00b2197c71784030baa0e2427a8a55018e02c445589131602237a06dc01d001a417c02a40c7914a580c4bc8c408163004c005801b004e00ac42b8489010602dc65b8eb516b62aac0c48c8b060a23ac1bb9471156a2a145288a7304e643a41ed40ad812e004c01380790312011a04bc02b003a003402a8a01006e3ebc2b387a31bc61de400d800b004e004c42b8489010601e405b818908123ad444788850c4218a42ea864f025200fc02c8e2f071202c4455855b191639740ca8b590ac229341238b5c80ab006c0058027002600ac42b8489010601e405b818908123ad400e800d00aa228c3db87f90ad2280401b80ad0252385401f8d3500b2175430e87df0fba14d41fd838914aa02c446f8bcd17ae2f2c63b941907fe345c65b809707b502c6013802b0016020c0098a550036215c24480b703123ad400e8885097a02c47108b5b15e22d6465b8aab19162c746ae8591018e036c5428c25012d036e005801b0056122442b89eb105e0cc4af240c78036002c013802b0106122442b801307b6443452889a328e102de7328d7521d902c612387911cc21d044bd8b5e815b009c006801b005a18a202ac04300aa023e020801d0252385474540558082007400690df00f21024013801b005a455c3ef862918aa14d42b4912b00a901e6015800b004e00341708513021e010402b81290a66080462a4041801a0074554402b803a0034500801d001a039c0158de30f4616647168c21008207549b991708083007430f823c8057039c00e800d005643e47d7402b804e004c01580fd01ce0074006801b0fbe1f7417085350a8a24f44fd8045112e189c023804100d238c470a80bb01ae198432e83fb11461edc2bd83270ff202b446f883f00f202c405b8a81150e2a2468b8ac718360f0c1e39201060e023c7108ec512fa4dfa05bc00b002606d401380fd003648e41398753052e0a641488e23185639c41108955044502c60058013036a006c41f802701fa225c0238045031644345278a4d0ea631dc7798d0f1a2e09cc1e183c7048a0c1c762808f92f2269c4a2937e80f3006c0138897015a237c41f801301fa01e40e98a9f191625e40478a8715122b1c60d83c7134e23bc188408f804e074c54f801301fa225c023801b01620c441e38ac71832480404740b18026002c00d88ef036e269c139827d18220a5c14c87531c9901e60098027001603f444b80470036062c5278a5104a6343c9008e6b1456357403c8b58815b004c013800b01fa225c023801b179a2f5c5e58d3718ee343c1ff8d172402062c04781b5012f09cc14b82991c45023e013813f0026002c00d91131cd601e636c8797122a2d5a020c027001a1f7c17087dd127a039c022804080b70a944e782a2808f3984649920e8083003400e91890f6e4202015c041003a016a010c00d1bde00740104013803a003400d801310ae00ac074812302563b8401f804700160bb4244808305b2))) (q (q (ReplayFast.packedGroup 6 0x53e2fe800c826704cc0064143988600320a0c777001904b6463800c8257180400641299c8e0032092ce0f0019048e1d3800c823f2e8c00640ff81fe0032080c1010019045e303800c822b1d44006410d8e9e0032084c54b0019041e2eb800c820b1cfc00640fd8e7a003207cc737001903d607a800c81e703cc00640f78bbe0032077c5db001903b6077800c81d7153400640e78bc20032071c5d90019037e083800c81bb041400640db8ab20032068c54f0019032e2ab800c817b042400640b18e920032056c74b00190296448800c814722340064099910e003204bc8990019023e306800c8117184400640798c2e0032037c7550019019e626800c80c7184c0064055996a0032027c895001901063c6873113ad00de7b183c704fa11349314013801a002c009804106ce00dc5ca8bae809b280c46c4041801a0b8400580850026010407f8ecb1d3e2f5402688551406395c44c88e31166145c268404d801a0b84070833513f6395a020c0410087280c7dc4041801a002c042885501c2139201bc00d04a634dc01b806f1f1622448a8865911c900de00682531a6e01bc4738f8b0cb1009e16a87670fc50086006854d0a96370a009c00d00260404005808511320abc0108bb521260c72010c00d1132002c0809093057d007e1e38ce11651007603d83a08027144c009801b880e37e467084910895004e2038cf3062e134c1e88c7b07e20dfa007c00d0bb225e45b6400d801a003c4fd801d00260bd49e940138042003400e800f13f64d44022801b003e0084009800d003a003c4fd93511d7629346c481570ec622d42ea86410ef22ea200dc00d001e27ec3b1801d23521882007c00b003e008445a8013001a006c00e800f10ae122401382f505b200dc44b88df2c1a2f345eb8bcf1de6343c55b89eb24064804907803d8b4e43b46404037801a007401382f50042003c00f814f024a105c26481b123d6449c06f80dd003a189486e83d10ad20c8a013c021001e006c42b800b003e22d40a48083223d003e00d800b003e008445a8013003a00f401b8735001e055c01381891d7601045278a4d14a23a7c41f884918ee350c6938bd52a5a17ec3f78a15143a2afc02180691c6202ec02785dd07ca13f46ec833d090e57fa021c021003a003401e8037001e009c02284df14fe24f46f186f30ba21b146b54027801a009a020c021003e004c0c48080801f007c010803d029e0524006801d26a224f401b875d1bc61cd40058013003622d4020883f1092010c0c88a4f149a294474f8c771a86349c5ea852d0bf61fbc50a84df143a2afc4868ee3001e01a471880bb009e17741f284ff09f2376419e8487036e0134110404f873e12dc13c400f801a007437985d10b42003a021c03d003e003400e9351127a00dc39a80430ae217ea021c03d029e004c07580f70036212441f8021003e003400e9351127a002c3f78a15154204341878a4d1d3e350c6c48d17008613fc27c8dd911de121c0cf4043829e004c00d883f1092322c0ff80eb01ee007c0108149001a00749a8893d116a267469593ff0c7e1e341fa400f8042007c006801d26a224f446b87a705c21bcc00985d119b6167c36385f9001e1fdc1ee83ab1105010600f8021007a053c0a4800d003a4d4449e80370e6a004c45a8ba50102447c5e680f701d6343c858814f001601ac6428abd003e006c0108ba5179e27ac5eb8a2d0292003400e9351127a22d40208ec9057a20b427c82648083007c0108ba51796362400580e301461c9c12f403d803a003401e82f5015610640d881af22fa047c030805f186a425201ec021003e22d4009814901fa371201bc00d006e009e17a8026806f008401b801d001a011449e803d02520264650403d801a24f400e946a806f00740068a01001a0b8400f801d0fbe1e9c7da85671ef618a47ce85a3025100a63729206804f0074055812525c50086006801d004e008417a82d88043009c00e800d05b214f400f8013005200dc00d804110ae009c0058189256a0c9c00680210ec6007401e9183008623148788ca8808714540214041801a00843b18027003a0b642068041195215a403185390c42463c1c280d91c6101060138029081a00dc28a801f002600f48c180410087411479f40418042463a01ec00d004e24f400e802103b500de2738021804e00a428a800b0026062400f81470036008444b8ebb149e293474f8c771de6343c5468bd51cc20f0c90091cb0bf607cc98a8389114622b42068585267e10043f78b5903022afc0f2879501760a9412283a08043006c0068027005224f400580130312007420480371e360084aee88cb195215a477191ab26fa1a5437f87dc806f009c01484090036145400580130312007c0a388a3114e22b401088570912020c1ed92b51d6a44045268a51064e223c5468d271e7e066c2c287ef1cca060450e8b59007e0cfc123878f08b100a6013800d003a24f49a84027803a00340138028805b01c403e8c84804f007c0168799001a009c3b188b10036004c00e81470312002c2738ea5026a3aec41f88491112293c5268c8b142a31dc5468d891672080c2ea82370c42189c27d85010ad6376409681b701764b0c1fa402d855e009e00e800d004e00a617a8411005204548be802ba24e032a014c01d2441009e0098027112e007c458801b01fa) (ReplayFast.packedGroup 6 0x13c14482d50322065409d813700ee01ac6f7810f11c60a1c5e68bcf192e343c4f580630baa03243308ced297a52ac2cd88d310be0a5c17e410f85c237bc45188b30cc61034289810f0b3216742018ce104150b560278a4f04a63a7c64b8b9517aa018c17c88e30baa37bc178428982ba002c0be806f001e013c3da828902760b8449e8d7e8277064401d813b05b20324a5e42898a2e01bc0278a4f04a63a7c64b8b9517aa018c17c88e30baa0b8449e84d122cd05f60ae817d0162003c6f7873505aa0e720bec2df001e05f416b815d009e0a2447142d7914622cc2068f2d218d0a26007800b02ba013c144417d801e002c16f815d009e1ed4169851702aa00ec17c813b05b22e44206817d119e13946de85d51de645ec64795a10cc90a265e68bd717aa325c1ff8d2900c6064417c85d5026e0baa101c04f00760be416c8b9510d658120aac93d215504f63cc89130b1204f44e840fb8fda229c0a380e300c62d1459e83ff15163624267818d01e20bdc21680770b2a2c740038af101db090c0e740a585c224f4739400f80160b7c0ae804f001e051c05283ed11621e6403b806b03f22f5c5e58bcf07fe362468b89eb01f606448f8820301e203b40718a1b052e2c947648da31226162409ec97d182614044ec40a5809e02941488155027a103403791c8814b03b408080ff0826472401d9071215e2e54a558d37014904f60a3804f052205540c8840d149e29345288e9f07fe472463b8c97151a349c5ea952d03e6018c2fd80a511c60b6c424810701de18c42c294ab18160bbc477894f14223642007c15d05ae01bc08680fd051222c40fc8bcf13d62f5c1ff8bcd1de6002c16f804f01f6003c14b81bd0b160a440c89101027a01a403b90d1143611ec876866c801f22c40fc8bd707fe2f2c027885f001e0e240de829103221034289813723310c0e01283c085af057414488b103f22f3c4f58bd707fe2f34687800b009e162c07d90b1052e0b5c07f81f322020a1c09e807705fb286c58c84c705f7322c2b1891310390b5e0de800b02ba0a2445881f917ae0ffc07d8bcd192e343c85882970b162f3c4f58ef305be013c1489101050e018c0348077020e434423d82d7240d0a260ae82fb0e6a02c4170828885f7002c16f815d009e0bec4738bd51a522f3402782f905c224f473981010522029c79742fb909220fc02782fb179a2f5c5ea8c9707fe34a407d82f919160b8449e80e31cae040403142fb809e029447180fb116a293c129840d172a0be4170893d2392029c8dd40fb8b1603ea17cc03b033d03ee07d85bc85ef229c071863e8083041c3c6897b00822d82179cb41183226ba177c04f17ae307447189a51162263a175cdef25de560a173c72d13550b7e16f8275820209d2171c20d0666049216fc15d009e215c005808322010a263d6893d0511087e58c8ff480db01b410f42d78cee03bc50d820d16321a9c2b188eb12b107de1708e5680f7225c687807b05ae022e44b8ef300f60f1c0bb823f101a523a03dc8971de6325c0bb83c30116108403d80e303ed017602e8db8859b06dc73640a5859a029415e83d325390b6e47388e3107e212445387ee85b31f3464c8062859b239c471884907a50b1e13280f916b50b069b582bd11ce238c424906c857b029404c8c8a82bb057427442bb871a0f0a15bcc9700f10a9e0dc86e504550a862c28dd8853b00ec7cb415d82ba215c0058083052b0384273428994021f8201bc03700f10576144815d01fe02b409d41db916602b40ed88e30efa351a09dc00b00764bac3e6807700d62e6c5ca83ff1a6e064410e813b1436321414a8297907e2124645415d8512002c01d82af081a0bdc84d815d09cd0a5647288e7014a1472144c0ff13f60a2417082af1cae025c1478291916a3a24769428f85c227ec6f78d7e85130a2420684e7012e3d8c26b84e30a1a3384248828f1146238c1c28bd700d20ffc0ba428fa14a1fcc1d94289801627ec07f8045028a3dcc5278a4d14a23a7c7798a8d13d62f5410e84e7012e4c549438f9f11ce238c28e8b89107e22d450a8bdf051213d453f842b1b22078c24082ab05461cac3cd86670db2246c6184289916a1ea44518e7b1402019c2cc957c801b150400642879b260032127c24f00190236046800c84ff12e40064275ab2a003207dc0fb001907b60f6800c84e712740064271ab320032136c657001909a61ac800c84cf14fc00641d983b20032132c2890019098e1a7800c84bf181400640a7814e003212ac3a9001903c6078800c849b3ef4006424b8c8e0032070c0e10019091e2b9800c847f124c006423d879e003211bc937001908c61d6800c81430284006422d90a60032110cbdd001908767c5800c842727240064211a59a0032106d3450019082615d800c840f4b24006413182620032100cfdf001907fe307800c83fb1dd400641f99e4200320f9ce750019076e266800c83ab55bc00641cf97e600320e5c8b90019071e782800c838b350400641c195a200320ded555001906ae763800c834b321c00641a1aac200320cfd02100190676729800c83334a0c00641939d1a00320c5d5bb001906261eb800c830733dc00641819f3600320bdcb2d001905e667a800c82ef380400641759f1a00320b8cde70019058e800800c82c341cc006415f913600320aad0470019)) (q (ReplayFast.packedGroup 6 0x31dc7798c9709d227fc00580ad087254b404b922f006d0126000870b0172008c00580490106065474f8bd500d6274c176825f056901ae000802301721c2c024800b0106065474f8bd500d6097c273406b8002008c05c870b0092002c04181951d3e2f540f5827f14a2349c5278c971de631dc4fe905b09ce025c7aa94d11c0e285459c8b1716ea01ac39a83b70a725302035c07900c654b400185f31bb219ac33486ef1fed0126253823b09cd008e0118001001601ac041809f011a01241de81491b950126036802300d6002c041809f05da000415a808d14061c2c0279101032a3a7c5ea81f90092228c05281fb06de127c94c8760814b21341e98b170016020c0ca8a4f192e3bcc526804f028e08fc1e183c7038a033c1af862d14360784511406d804601ac0058083013e0bb400082b5011a013c458825f179a2f5c5e58ef3192e0ffc68b806d031e18e411f93890786286c5078b19157207140718633074212c4911409f801602c401d9050811b0bb4107406b809e008c000806b011a0a444fc800b081a07a41678652811b01ac005804f004600040aa80b100761f345c88b95192e34dc03c808d04ce1ffc67c408d93f2129c00588cf0a2a103430185750386194a035c001094e013c011806b1162023438582ed1406296c0f48149008a07e472b8bcd17ae3bcc1ff818f00d229141e3847527c9023603580778016013c01d80c080d7002c0278023000201ac459804511c60b4c5ea820f1a520be2035c0010016013c011840d1f8a02c401d87cd17222e5464b8d3700f2139467c88e329a2206c08740238002008c04f806b0016013c037808322020654421884d149e3a7c64b8bd500c6238c43589f900ca145c8ac80a70c6210245ed808d05c101ae0058023013e013c037800100d601dc47180af11cd01de027829100de2f345eb8bd5192e029c1ff8d2900c606443198bc5014901ae0008023013e1ed403588a3009e01bc4fc85171c0a25dc4d580af15d101ae027806f050e238c5e68bd7192e343c1ff806303220654064807700d6283c71b8b35161e02ec17385f281771fac43792c50ac5027e04f800a815f02ec40d80ae817721ac05d91d6813f008c027806f013e020c8808195108621345278e9f18ee325c5ea952d00c6238c4358a15181601948ac8107131e15e204fc04f00de0004072809f028e03ec75d88ad03e6043c15b8a4e813f03944518023009e000404f910103e601a409b81450189027e0728023009e01bc000881b013e00ec16c886b015d027e25389f90e161ea43ee809f028103960008023009e238c5eb83ff1ee606440ca8ebb0caa504c03480c5881a145487d84010036130422084f28047008c00540af821e217403c87fd05e5008e011804f000202bc458829103f24e5c5eb82bf07fe4072057c023009e01bc0578c9700c601e42ea80c5010606541298e9f172a2f5447188a305624da401d8c66818b152400080c51d3e2f5447188e71156229408740c5800206440ca80c900d252f40ed8fa6815f008c027806f0002293c5e68191032a238c4738083115622cc45294bd021e031403c8b45151609e2011c00b009e04d4027806f0046325c03c854918ee000407688ab114a04ec0419101032a08f43ff84b5149a1c2c58b8a8d0b92174c001859d015e00440e980e482771524000810f11ce44045ea80691a52453c7d3410f8ffe2172076c04f00de008c64b80790a9200044718bd717aa0ffc6948195229e01a47d340bb98322d040314023800201bc5c8914f0e16293c05c819500d2020c2538a03081a43ec2e98d450d321122001c0030045016e455855b04c22752011c0ed0ac5003e24891ec800309d405d810f001e002c0ae804f0002133c6608191032a04e403b94ab000e283c71b82c1163a2cd45878bcd17aa325c01187e90fd6164c02d85f300c604345ac8e6b0db224543cb86b480b719a407e897b0421008e05d810f000206540058191027252ac1608bcd1a1e325c77984cf00ee38dc587815d009e071402d80230275016e087800b0002133c0ca8077032204e471b8b0f017652ac1608bcd192e057402781c505be003c022865500d2016c5e789eb19163e6417d80fd11560a1a09dc04f10e60f0c272405b85822f3464b8ef3081a013c4248297038a21cc1e1829323720e1a011c06f027601e2000c10f0176002c0ae804f149e29345288e9f18ee3bcc64b8d0f151a2f5447388e326d60b0442488a50ab62c5c00080030272071406680cf01ee016c1e181e509ca073c5ad4001801652ac5918b391092349c087800f001605740278001027e074c2c9817d00c601e42f9802312f626944a78951045500063f78b23167203940008593029e05f607e810d1c422d640f286d90f2e2c120a7c0630be61e444bd8fa10e5e26940f182a911de13ec6c840e5962e2ce464281c503c23e842f940bb84ea043c007800b02ba05f449e87a901763b3c0c88f73026e504c28a8cc30cc2100443e80e5029d02ee0ae800f0016043c0be815500de1ea40278a4f1d3e31dc64b8bd500c601e447388e30baa21ac41f8849052e228c330865b22b22ce42ce817f017617cc335866903ad0556176815482fb013c058803b05f2080c9758cf9173601dc14b83ff0619043e13a810e827725e407389a51436087a087c00b02fa0574037800f05be) (ReplayFast.packedGroup 6 0x120460985bf042e4782011c04f00de002c011806b00c222cc281802910b20224ac691b7179a2f5c63b8d0f156e26bc4d583d512fa010407980dd190a2b8412784351df10106143827904fa034416640298002008c030841705ea280c5ed806b0a0622cc005804f00de03ec2538df909a6137c3cc8157089a11b4238802911ba2f345eb8bcb1a6e343c54b8d891a2e01044d782ab27ea068cadc8e950afe354c47c81b28053482c52d837f0e021122011c04f00de008c42b80591166237c5e68d0f135e26ac477897d00510166000802310ae002c244804f00de0bd420b802b0dda048c0448c9f01da016453a88ef01d213d460e80c9151654b2015c00101ca044c015900a8047000400582f5082e03ec091805f0045048e458804f00de1bb442a88dd179a2f2c5e78c971a1e362411a89eb023e26ac858920f05a2092c4be81ff0dc225a2087c00105ea105c5018fe28203120483340ff81e63212030c00114060bd4081870b0fce1f943de81408053000402788b30a06002c03780610912215c46f802917ae2f2c00a8e71156e345c3768089054e41a42d3825701e6027a030c04f1166140c00580610dda215446e8bd7179e2a5c11a824b01f6055c3cc916c81f7000417a8fff200a36aa030c00105ea105c081805f81563ffc0d891eb2016018402f800101560e0418c81c681db00040b781ac81cb000491040e180024042069c06f229e2e545138b9b1ce22e3c3c58089010a3fdc14640c980020bd4005848900de105c0278857005200540b786ed011206b40d780b71d6a03a4805803f013e23744518122813f2f345eb8c77192e39c40318ff7041100a60278799116223745e58bcf1a6e345c4f5804113b2275c12b891712f200a444e40598002215c17a800b0912105c00a816f0dda02240d681af01d2402c0b080590a92100c1fd89f311460f2c46e881727962f3a042c04f01122164116855b1ded01ae00082f50569008e00080ab1d2606c2010c10d01fa19b200ec3c300c6081c00e401f80de54b40114013809e34e40c94001813e13a401081010002002c0428013032a094c5ca803b015a1f32009c06b013e27fc0108001003e19d48b58013026213a200fc09f00d6007c65791b0818b03dc0f38fa0808b025c32c8b39057617ca00fc0010042002c04281751d3e2f5404b8cdd00020114010800b010a05d45278ef3013e0404035840d094e025c00f8f628173322c3f78b5b1b221b5c7fb40af8f5231aa04fc021020200040058085013e01ac05c80af01770bb406940b98042000400580850172216407040b9815e008408080010016021404f806b1406496c0f440af80de0084005889702020004042806b02ea293c74f8c771a1e2f545fc402189ce1394000800b004200ec0cf8b9b07fe091a010c02109c90236032958c8043008400584e7000203fc7658e9f17aa0802010c06b1406139401081f7015e139c000800b010a03fc0a2818d149a350c5468a4f192e31dc035806f049e013ca968063011a078c27e845105460f841f488b517e902be01084e50016139c000808501fe05140c68e9f17aa29345468a4f192e31dc037804f0172018c03c86d70b6e238410992c3042a3e82010c06b09ca139c010824f00de0afc07f80af149e31dca9692af011902be0358a0309ca3b5407f8001001602140c681370a56006a046cad915ee1232010c06b057e139403584a7011a1b34140800b0002023436b86e3009e01bc07f806b015e293c74f8c77192e343c5ea822100c601e42db814311ba22ac2ad8e5d00422f7c4d28f87258502be0058001011a1b5c027806f01fe0214267818d0272011c34d8055150e2d0403c408d809e03fc000800b010a02e40c680af011902e603780ff000202145278a5118ee325c693952d00c608ac2f68229036e078c0f081e5041102be02780ff0002021409c8047015e29b490285ed26c102be027806f01fe31dc64b8d0f2902018c8588f98814f28dc2df40a58efa0942040c0e300c501ae000800b010a215414a800b010206f40354095904a4562046c515026e504c5d84083844607840f28596810303fc035c04f2126000202ec2c900ba399a033c70b006e3d8c33d8495125a53b4835403793261422011c27d24c601e2000c275004613a40058067015a0a740118001006e129c0f8406780d6002c0418001004600dc033870b032a3a7c5ea827f1e1602340408291043a025c15e837d1e2a2afc53f8095014a0b843d691a129ca30b44c98cc6814b020c0ca8a4d1b1222d40a480f11a86293c63b81ef0f2a2d6c0e782450536090c1cf85dc811b002c000870b004600dc15784e7011a02560c291a0811b0004011803700ce051c0358083032a3a7c5ea8f0b04fe29446938a4d151a293c64b8ef318ee025c07088e300da229c1e98105022a0df45ad8abf03ca1e5415282ab0966090c1d083c280db025c103952d00c601e425a837d0d1a03bc33b8b171d8a0c0c2b1406b804600dc000870b0a4e264c212806700d60a4404b84da80d727c428d84ef198e33244dd40678e1627c43d4957d0b3224ac98191710a862644033404985c2335201bc03700460124274800b00760abc459823109cd012601b8023055e00044ff8675012a0b8438589ff094e530478a84d714b63ed4214893329c900de02480010046002c01d8ed11722)))) (q (q (q (ReplayFast.packedGroup 6 0x49c0a288b1017200a42538a030a8e13d47a085071a3210ac222897912fa02fc63b8c971a1e51ec13e9239044226bc3438f8724b239ac5ec8be11c6e2b646488b1b00b6054c36b892116aa0cec02940bf979a308c46e89d91222482a05cc00d1162006c05e88970016011c0378127028a02ac0728061010a04dc0898011006a02e463b8c971a1e09f403c9201135e4c2c21b8563161e2c5c64885b316d102e60068b49204656e2048c0e502de046c089407f92f223b497992068027158c8fe81a4801b024400d800d016202e444b800b0076063c42c8cdd01122f345eb8bcf17aa343c55b82351a52042c2e087c302121e0c00983d5113a26aa009c00d0162002c01d80910036225c05c818f19ba2f5469487c3011221645e782350b820424a4d8be10ef208b45eb8ab702162f34687801305a6144c7538191140a36da009c091001a02e43c5801310b2063a006c091003602fc05c88970016063c42c807f19ba02244598bcd17ae2f3c55b823513d6042c1ea804309121f1c376826321d63f342d38f670b824e149ae800d01ce0152066c15119bd031e1e18063019e3b1205fc00b0122040c044801b112e216466e8bcd17ae3bcc6878ab7145a042c03f850311660f548db823f270a06241e183e305fe03d4756935d022e42c203fc0910036225c66e8bcf13d608d45eb8ab7179a2164005808901720bb408780ed1f8a01fc060813f09123f34376826321da05ac01f83751ece37741ca80e7018d02e6048801b017202fc037800b00761f341188b9104de01bc00d80bd112e3bcc64b8d0f0786018c90781c112fa536a05fc0b90122006c03780bd112e002c05f94ff1166238c1438bcd179e3bcc64b8d0f047e05dc901888b00c6483c4d785f30d062cd459d8b7b0842079c56e81a4817f0b840a48513021e532409a808501aa05e205cc091003601bc05e88970016040c0448cdd008e3cac5e68bd717aa31dc7798c971a1e39c413e947b2a5a05dc9c48063135e42c43438e6b1eee02e43cb891d0dae160c35a407f80fe02140aa813e812302440d8409d828a4a9c5224091823a002c00d8897017a01bc048803b00961f3416c897912f625f45c88b9318ee325c68789eb246209e413e819d135e03340db85f3166a2dec2108b7f11f621140804091828a002c00d812702ea02746f78149010a05e404880d501b253241628ced0a1e52b204ec09d0016006c05e8897008e01bc08e88b311c60a1c5e680d101d631dc7798c9704fa51ec44583c700c606dc3d5409d824e05d408e800b003603ec0bf806902f2024404e80d901ae02fc27a8f41037604ac376815e8257126c093811d14061114656812b1a8a33c467693a70cc1057e037801b017a225c42a815f02c2042446e81b3179a2f3c3cb8c7713d6040485441bb81f6051408e88a3177a197c3308345203506ce00d889711ba2bfc71140bf824e05d400d817f02f2035c03480fb00de02f40a2811d0016225c05f83fb08020dec1bc87b70a8e280c42a86ed02c223742a48bcd1c86205a0d8c111028a05d4060813f0272055404240c38186023a0d7c0ab00fd06b646482431909069e70183310dc62272000c0011b4d061e0008186833300041ec41038002040a00ac0010029065e0008b9c823b000408e419580020d6a0c9c001070506460008248831f00040cb418d800210ba00bc001002d0616000824c82ff0004816417d8002439a097c001025d05d60008daa82df0004a83416d8002449a0b5c0012b5905a600093c882cf0004898415d80023f0a049c001012505560008168829f00040b34149800205b20a3c001183d046e000811a82430004090414580021062048c001012102ae00080aa827f000475b413b8002334209cc001159904d600081ac8263000420b412780020bd2091c00105b9044e000894082230004174410f8002104207dc00102dd0386000816a8183000408840bf8002333a04ec001013902ce00081a6810b00040d7407f800206c2039c1090dc6170202dc07f00e6321202cc04f056500ae083941880470004205802a80371394000800b004602cc058805900b6013c0258c6712f225ec4be8b91172a31dc6878d37144e26bc05f88dd116622c400a801b011202141168126817f002c3fe80c10cb2450453e80be8183000400580b301820052069c24f2ab503268f093f7042e43b202fc00105ba403a02dc00100b20b74011800b016602c40278a0518ce012c72b8b9312f225ec2448857280501660008023001602cc058914f009e2e445cd804b18ee343c7388979135e016402d805f11664494425865922822f7c7c3827704fa090c06e8c8500e60784111405f8002016c02c800b004602cc058804f0096453c5cd8e7100be3bdc45889c70036034c04491f480bf2164190801b800205bc6fc850d0035016e0008023009e02c4190810280b30004011804f0162002c8a78b911a1e26bc059804b12fa25ec4bc8b9313d62e3c68b8b951a6e34a43c59201023e23bc7588059116222ac02d89c7002a06640f28855090206ec5734059809e2374711883f12a214044ad402380461392020c6d7125d008e00082f5082e002c01180e1021e00a40b68def035e40240d6900b00ae4cca014c8550dda013c03788b111ba2f345e58bcf1a1e08d44f5811f135e26ac858920f240225f44b48eb124b2) (ReplayFast.packedGroup 6 0x1fc0128489001a215c04b88e7179a2f5c5e78ab7046a27ac87689610202257c4898061011216fc125822d02160dd48cd805101250186005807f007a00ec01288570142122404b88e7179e27ac4af90ed17aa34a45e58d8917ae2adc006818f116205943c382af04ca01843e185a701f2383431d80e3041a01f4a314085826a02146ef8178807b0034274802510ae002c244807f012e003405b82af1166237c5e789eb21da2f5c55b85a7046a2f3464b8ef3017a3e7c7aa80b901121bb41259491055a0f549c2803d014d02e6012807f012e215c00680b7055e22cc46f812713f6002c14780b91ab241f43af8fb4817301fc05e802510ae002c2448bcf13d643b45e68c97012e25844af80bf122601e403186831012049205bc00d09d201fc04b802510ae002c24480bd017202243768cdd19c602dc5e68bd7017e31dc738952d054e001404f40b9801601fc05e8097004a215c093800d13f612244738bcd179e27ac87680b90dca41f439a82728173009442b800b091201fc04b88e7179e27ac87680bd179a3bcc7aa8c9718ee049c00689fb12c2040405280bf116202e205fc02510ae002c5e789eb09122584876807f012e02f45e68ef31eaa003408281152712279205cc0bd012e54b4143806315c2202434181d6814b280461e40938212279407c80a480c30b1c3e1402581260184459807f004a00340058145024637d44fd803b0461029e0738b70807b02644c1803c80f7055c3768e490b0200c403d8a9315222d345138d2701e2092c1538e4a80f70aa49fa812920d217045138a70804b024c03088b3004a1e2c0ec807e800b0014a8f4025828a00344fd802500fe3eac030807f012e002c4598503001a01ec3cc815711c627841f3826b17ae2f2c4898917152e28b468b82ab18ca07744eb81e1131a0cf45538c0880f701fc05e8061012e00344fd8127001622cc281811d11c6421c42a8bcd17962f3c63b8ef31a2e27ac7cf825702020f1c1e1838f00f501860308093801a13a2030c07f00c2024c458878703b1024e00682af00c202b403f80bd012e00348a7800b00762e4416c8c771de6325ca9680791ec650cc13e844d29b6498c1e2408b817a10fa03fc00d09cd01ee05e90a9020a04541848ae280ef02f4854822f022a28545ad839315c10186006802a805303bc01440439b222b845f8805b27ee249201ecae108422d6c6048109022a18bc047403181de485c0a680308057103409389fb004a33a40df4025824e27ec2a384911ec5007644b8ef3192e05dc68e801c80430b8c1ba401f881a059c060813f0272053c0424013912e02c44d780bd004a131c138400d801a01dc009401b8016005c0c28ddf1f7605e409a4013803e002c006801b112e22c40fc8bcd17ae2f3c7798d0f156e28b411a802b047e01fc009885901124fdc1ea810b007a26ac0108a1b1b2213e4a1a403d81124fdc44b897d113a068437180748027006c44b801f001a22c40fc8bcd1de600ac03f823f179e27ac5eb8ab7024e002c0098735021a03f4172848910ae00f2009c061003e0034458801b03f22f347798897047e00ac6878c97024e26bc03d870b1406010c3f280bd1f6a01e49c48673002501fe07a82ba80f70034458801f003607e45e789eb0016215c24490ed17ae2adc5e68d0f112e26ac4d790b126163a6c4bd897d00fe0ab410c8adc80c300ac00688b1003e006c0fc8bcb1a2e1e6400b815727fe02f403781fd00c100ae00688b1003e006c0fc8bcf046a2f5c55b8bcd1a1e325c0058897021e00ac03d88590112042c9fb808b14063f140b480bd00de070423d812d034e0dd2045c00b003e022400688b1003607e45e7823510b24fdc4f588970dda04045108e550f8e0b44956802080f700ac28980e1021e0034458801f003607e45e68d0f192e049c005889701ca024404280e900de07040b6809300f226bc4be80d50d060b0c226808a8057007c00688b1003607e45e68ef3112e08fc0878bcf046a2f2c6c48d0f192e31dc0058799010e01ec42c808927ee029c7e280bd00de00ac0e0827d044226bc3438688814f002c00f808910b20034458801b03f22f3c4f58235112e1bb408080a70f8d01ee087800d1162007c00d81f9179e27ac5e58d17179a343c64b8ef318ee049c005889701ca0244074806f00560184a969201040e4e24063807b10ae388409e833116d5014e05e923904fa09e40318437048203bc53b8259089a29e453782c2804b02f47c3827c803f003403b800d017222fc00f81450016006c44b81f9179a3bcc64b8d0f017e014c2538a031f2a063405e806f1eba0f1c14389af044210ac012810906220d2447d40bf824e051444b80ab035e011c07481470022046c019806f21f60f1c9858287135e480421a83112566158a05cc01f024e051400580e1057e011c029c6ed001a006c44b88b110aa23745e68bcb179e3bcc687823513d60b44064824b0202034c74d810d004222745508a1b1b2207d407a839106220f12023c0ab0109007e09381450016003400d88970f32007c00b8fc5012222c4376885511ba2f345e58bcf1a1e362411a89eb05a2032412581011d360434010820d143600a60a68640803f00a400681570a0622fc00d80bd0f32225c0fc826b13c22f3422f8c771de6325c00f83c68053006c05e88970016011c037800d0f32)) (q (ReplayFast.packedGroup 6 0x2e446878007001a129c4fc804f016236fc0068bba804f01f48e84007800e002a00ec1ed190a0e441e14007801a001c451801d05da24f401388b50f523ec43f187610d761ae40d5823318f9009e0068515021e151c2728a4509aa119c2359114803b00340138007114600ac093893d00ca14540878547087612b4213846708d6407c0cd89e710fe0ebc00e84e68073037407f402b801a001c451802b127a0662015c00d004e001c45188b5081a24f428a818d18f612442628d7d09824a8c41c901e804f00ac0134033817a025c63b8ef3192e54b411080c6805700344fb80071146066400689f7000e228c45a802b024e14540878547185a1314260862a8057003400388b513ee1454253818c804f003405d4023844609f413b81e101ba39b2000c00d01c2149409c8001027e04841a1926d07f623141d7401d801a0ff44f383a3132d006e006872300a2263a003c00d0016049c49e80070036065c0528067006a022400e813110b2025c4708bcd17ae2f3c7798c97156e08d41ea80730046042c9fb87ad00861d9c0264023801602240ab8017017a01047aa8042803b003484e80a28037008c0068007127a049c00590d90e6a009c00d8131021e051400e80171f6500760448859112e23845eb8ab702160f545e68c77179e2f2c05e803d131645e413c90a915c2160c0d6401b801a009c0038127127a00ac00e8033003602ba019c00d17b63f04720401d801a009c005802b0112001c0938fad21b21cd449e851500d6151c44b80bd010a2164616813701f6238402084af179a2f5c00e8c77156e0cbc34d402b801a001c49e84a7031a29fc2228033195e00aa019c12718d5009e0068007024e436449e870b0fca41ac34a8693004d00ae006850b13c600e2013c00d0e163e048d540078056001c00685170f5a24f4093828b004e1f9466486bd0d761b9a015c00d001601840158017000e00cc093803510b6055c04480410dda122449e80470e6a041408a87e30cda2d6c3bc8e4900f615fc27b82bd0d1a202c70440478056049c00380350066216c00586ed00c2005c2448cff02ae02240208047026202f404b8ce31316058404f8e08808f00ac0938007006a00cc0248060806b00340a2909a8057003403080070066002c376893d024e1454087802b0a8e216c04484e909ce3d8c05e8085089a11ac2338137197a01048278ca9012e1fe44708ce3179a2f3c63b8ef3192e08d41e180311caa01da019c00d127a049c040875f140241ac3f24007800e008a014c00d0a2e05a407082cb087611a46524023801a145c3d6893d024e0a2c3f2868b028219c435e86bb1bd2348a007c05d19f9001e02780610016003c376885511ba2f345e58bcf192e362411a824b05a2001c00b815700de03c40d1817101e6286c65b8055271619b2003c00d0016003c376806110aa013c46e8bcf046a092c4f58bcb1b122f34779893d024e1454087854708f6257c4888d6b000e1d840f484e5148a1f8c044844d0ef216fc0438a370f8d001e006800b0dda013c42a88dd179e27ac08785150a8e11ec4af891112c223bc427823505a2092c5e58d8917ae39c45e68d0f1de631dc03789ab12ee33f43bc8029000e32145f38c0d153e008c0448ff72ad5008e0068e7318f60c4405e84af078a398422a400f80c2049c0078017021e0242007c04f00c2003c42b88dd17ae2f2c7388ab71b12008c500800d00c2055c078800b0912169c040893d024e1f943bc906b0052072c32186730d2615ec2e780691cca211c9124023801a24f4093800b0a2a043c83c8022801f0034040893d024e051473980ab035e011c0c281130a2a00d4019818d001e31ec26285d3001a33c43798cfd1c0a20c449f4081801a24f4093907e80c3003449e81270f521f8c3f280990ece332435e8061001a145c0a49269092d0186006893d0132018409387a90fca1f8c66486b902760204350800b0112216c3b384890e6a356467f84e7012e02f467188e102c2262c04fc109013d02660068127127a1ea43f187e501021a2c0058d5901320c9435086b902760034044885b0912013cac687c7179e0cac1968329046a27ac92491df0b7d02660068127127a1ea46bf4081801a1a2c0d881450282426a024c01b09cd00f60da826c804b15f436785be801b020401e800d001627fc01288b1009200ec03f823109d101fe09181311fc50126006803d004a0122021c0bd1f3e2b8c018c105020e018a012c00b010200c401d8043004a005a021c031001600ec006803d13fe0574012c0ad010222c43cc87cb172a2d340148b8f1a2e34dc5cd8a971ce200f4012832122ba07ac13f809906fa2d945f381d100fa5592018c081001a00f405281570a0622fc00b8799001601fc1f380a70062020405e802502ae140c45f8799007a025c42c958d13c209ac5e68bcf06520cb477982351eaa010a053c07f0102003401e80a5117e055c00b8799004a0f9c28181270016318404b87351992238c4f0826b0d422f3493e832918ee2f9c0458ada814b043c7b080a3824e27fc1894093871e028c1e14081807a0094006800b0102216403f8197007602842744081801a00f44ff800b031e0054030803b015a025c01280bd001a028411887cd1086213401788a517220abc63b8ef3192e54b40634061824e0292028c099010100f6005803d0076) (ReplayFast.packedGroup 6 0x25c00180ad017a0b643e68b951a6e2e4464b805101de004c46e8635115a1e2403c8c772a5a022c5cd8a971ce241a450884e11b2245b406d87ee8027001c01180bd015a025c001803b0f9a2e4464b807918ee54b40458b9b1ce2212441f8297142a2c5c6ec848103c641a4112801925950016003800d004602f40568097000600ec3e68b91192e01e463b952d01162e4c4f58b951a6e2e6c7388d0f10aa034489281431146061c0e0943328f6263c6048421141e12040024003806601040018017031d000e00380410046004c04b803b015a02f4017898b00061f145cd8b951ce234dc4708043071a0e3c25a837d005a1a32001c0070046004c0208097015a02f44c5802f0066000c4708bcd17ae31dc7798c971ce228b403c80630036011403892b90301011600387850efe008c05e80ad00761a34a9281b90cd9006e0038023015a022c3c280bd13161fb43f5838f01ce09a41e08045039e0d740234003800e00343c2877f0f12008c0098041012e02b405e898b005e00cc421884d00361fbc25a8b6516722c5c5f38923009a01e403185f3071a000c41e8a871b222b1c7aa404d800e02b40118b4516822a2c05a808b1b21006e011801b0081011e14d83e2808b001c3c2877f0f1200ec7fb868d15c22c94336858f019624246424043800e008c05680bd131600ec7388acb145a0f041af836906d60f940a590688083001c0068033002627e40118097021e057405680bd00822e4464b80630baa010c08180fb119e3cfc32f859d0b361efc1ab84952289010e003800d13f205740568023012e02f40208b91192e31dca968b951a6e3bcc0098051008623844569389000e008c05e80ad012e031a021c00d000e27e40ae80ad0046025c05e80411722325c03180ef00a22e6c7388ef318ee00cc0098843109a01b401684b48083001c00689f902ba02b4087803b0f8a319c3bc87892b5603ec0208f3e8067001c0118013012e00ec42c8089008600cc0228049008e2e6c5ca8e71156e34dc513810b11c208b42df85c1115e454450c8b231f4a020a024c183000d011e003804510b2022401d8023293e025c3e294fb0efe011c0b08109042619b44708bd71ce22adc516810b0b623644111829f0435011e003804510b20224019803b0046527c04b80f501be011c47088a90426170411b8b2f0be62adc5168b350216108450784f707160332023c0070046037c07a808900762f5c5e78e71156e08d408580730b8216c47358222808b001c42c80890076008ca4f8097015a02f4671802f02c2262c470810915c22f5469487c529f653e2019c033002d010e003800d0026022442c802313f2025c01d810f02ba02b405e820502c203ac01980fb119e3cfc02087790f8a2e445ca8c971a6e289c03188e10b7e21ac04a4041801a27e418d8f628067001c01180bd015a025c01d878902f61f1200dc007017a02b40498ac11592350c544827905360a640ee4013800e008c0a2803d017a02b404b803b0f9a2e4463b8c971a1e54b4019811d015608e413d918f0382004c00d8c0117b100ce0038023028a00f405e80ad012e00ec3e68b91192e01e463b952d01162e5469b8b9b152e3bcc16c822101a200cc020913f11c6028402291510a3a03dc642815101890106003800d0046051401e80bd015a00ec3e68b9118ee54b46878c97012e0b6407d88cf1e7e50cc8c781c1002621bc5ec8c01131d00ce0038023028a00f405e80ad012e00ec3e68b91192e01e4084822105b21e2413d805103aa03bc92c8041108200ca020c00700761934892805b07a5008e01184e68057001c05687cd1a020232011c007005600ec058804f0f9a2e445cd8b951726325c7388d3713d6008c24488571fd6257c4b0804d11ba208c47680430082040c1e98585162e2fb4023807d02c632142b180c2808f001c006848900760462020c00d000e00ec05887cd172627ac94d848912c22e545138b9b1ce22e3c0448041049617047328ff70456281c2d881c90efe03dc4c08b5c8087001c02780b100761f345ca8d3710ae23745c989eb0912257c4118b9b1ce201347f58b91192e31dc021810307a6229c01c87ef2a5a01e40b180190d19010e003800d10462e6c7388489009a215c5ca8a27007602247328ff7008647742df4023800e02c401d87cd009e04c4015803d008e040c01180650151008e003802b016200ec3e68047020604c45ca8d371722343c027802311ba228c7278007001a02c40ac4023800e00f4058803b0f9a2e5469b8b9b1ce2008c026804902e50136003803b00e23bd2024c007009e02c401d8049007203bc16c4049800e02c401d87cd173639c45c88c9718ee00e464280512a5a01f4346837c8047001c01e80b100761f345ca8d37173639c45c88d0f18ee013c23e848306da056c0114047972a34dc1004043972a289c116885900ea05ec01c83d28083001c17c8b9313d62e545138b9b1ce200ec044885b1fee08ac9d0824b2536355a015c4e7000e02c401580410086005c02c818e8087001c01580410076319c5ca8d37169a2e44687804f0162010c45a82b30205010e003804f0602237442a883f020602ac0ab8789039603c43218c8b0af61744acb809b0e2e1a845ad4041800e00ac01d8007009e02c467c88552372064a015c413005600f600681111f5900ae003803b18ce))) (q (q (ReplayFast.packedGroup 5 0x2f9c5f7801d15b5003e2728009800e02b40028001000600ec42b87cd172a34dc5d282af093200340038009000a00ec000848910ae02b43e68b9313d625845ca8d3703162e4464b8c770006145c09180e1055e013c7f588ed11ba446c1e9816d162e02cc07480791e0e158a004c007000a000442b80ad00761f345ca8d370316289c5c88c970006048c044802500563954039822d01c20abc0928135009e03a40314005801a000c4fc807f000a025c004804902ba22d40088007001a27e4002800902ba22d4024803b001e1de427480071a0607e2007c00d13f2004c007401192ee004425281f880270034001825d0f7e30b40fd4009800e00344fc803b000601fc00488b50461004600687bf006d0026006800313f201fc09180e1021e05a46f98c2d09860022007c00d0006145c091800e8013003400181230a2e065473b82c30012015c09980b2800b003400380010112000c4fc807f0076025c42c80050092057445a8e09179a2f5c5e78c97156e08d41ea810b0b7e170412582d1045a0094039857f270a08340b180f503da01545708c8b130e2dc2002c0070002216401d80a08003003400181230a2e0004006814513f2129c2a34001800e00340018123006a02c4000811d009e1ed40a4801910aa449400285170076319c5c88d0f172627ac45182b911d6454463b82c904820b2c025827912ee00e44f7803f1b710016006800300021ed40a480190a2e048c1648145119e4dd42004001800e000c09180350162051401d8001000a00f40278013179a2f547798d0f1a521f0c3bc8781002e00640a38011000e003405889af023e26ac14288ef11da2d6c6068a9f06220efc1c58454803300340a2851702460b2412d8139050602ca00bc00509c9004e0018123006a013c7888000800b001c0008003024600d401d88b5009e06a2000c00d028a000c28b812301c20014000906f13b60272002c00d000e000c09180350076067c5c88d0f192e31dc07080b10a2e013c02589af00be02f413c80310976014a000c00d081a038429282d30592096c12e80008007001c00680230076025c00180050026044400b818f10aa0acc473945101624adc07c8bd7179e1e1401a8e71156e27ac5ad848912be2fbc8ea4013800e025c056812f056609ec42b811c800b001c0018023012e00ec0028857030633e2002c0050222007a002c0070006008c01d800510ae0282002c00d000e008c05e80ad012e000c01d87cd1722325c03c8c772a5a022c5c989eb172a34dc5cd8a9705b2001408e878900a203bc00988dd0c6a006c00c916d09c22fdc4b0845b10120a8200dc007001a001408e803b0046) (ReplayFast.packedGroup 3 0x249a007c0050002005404484e5001a001c00480010912000c00287b50246145c0a482cb03be00ec0568d328013003400180050f6a145c091800113f201fc01480970012063c024885909d205f45228bcd125a343c8098cfc8013001c0068005000627e403f87b5024600a428b803b09a208c2002c00909d2001c0088005007600042448857001e025c4738bcf13d625845eb8ab7004e2f546948bcd192e02c47f588ed0f861dec3c0866d16b2095458a80f50ac6286c047807100410046003800d000a00ec000848910ae003c04b88e7179e27ac4af8bd7156e009c11a8bcd1de602240128e5505a20dd4085845f124e)) (q (ReplayFast.packedGroup 1 0x48c28b81490596077c01d8857001e025c05088e7031e2f5c5e780891ce22adc11a89eb044e009c085837500e616fc4af81cd08be20b43578a5917ca) (ReplayFast.packedGroup 0 0x16001c00680010012122400180050f6a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h32 h40 h56 h64 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2526 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z557,(R u96 Z3306 96),Z557,Z557⟩,⟨Z1198,Z3865,Z1198,Z1198⟩,Z1924⟩,⟨⟨Z157,(R u113 Z2726 113),Z157,Z157⟩,⟨(R u94 Z703 94),Z3451,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1404,(R u41 Z2124 41)⟩,⟨⟨Z263,Z2984,Z263,Z263⟩,⟨Z897,Z3594,Z897,Z897⟩,Z1572,Z2261⟩,⟨⟨Z348,Z3115,Z348,Z348⟩,⟨(R Z1038 u116 116),Z3745,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1772,Z2387⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2579 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z586 u16 16),Z3331,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3881,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z181,Z2759,Z181,Z181⟩,⟨Z743,Z3496,Z743,Z743⟩,Z1434,Z2170⟩,⟨⟨Z287,Z3018,Z287,Z287⟩,⟨(R Z930 u81 81),Z3647,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1597,(R u41 Z2281 41)⟩,⟨⟨Z391,Z3166,Z391,Z391⟩,⟨(R Z1068 u17 17),Z3769,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1800,Z2408⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z2634 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z618,Z3366,Z618,Z618⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3910,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,(R Z2001 u40 40)⟩,⟨⟨(R u1 Z200 1),Z2813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z769,Z3527,Z769,Z769⟩,(R u94 (R u89 Z1478 89) 94),(R u105 Z2208 105)⟩,⟨⟨Z306,(R Z3051 u121 121),Z306,Z306⟩,⟨Z967,Z3675,Z967,Z967⟩,(R u96 (R u94 Z1648 94) 96),Z2339⟩,⟨⟨Z477,Z3223,Z477,Z477⟩,⟨(R Z1118 u24 24),Z3821,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1844 u40 40),Z2436⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2682 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3420,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1357 25),(R Z2027 u104 104)⟩,⟨⟨(R u65 Z237 65),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z813 96),Z3560,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u96 (R u94 Z1538 94) 96),Z2237⟩,⟨⟨Z329,(R Z3078 u64 64),Z329,Z329⟩,⟨Z997,Z3708,Z997,Z997⟩,(R Z1735 u33 33),Z2368⟩,⟨⟨Z517,Z3254,Z517,Z517⟩,⟨(R Z1169 u24 24),Z3848,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1881,Z2484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2530 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z561 u73 73),Z3318,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1229 96),Z3869,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z1941⟩,⟨⟨Z161,(R u56 Z2738 56),Z161,Z161⟩,⟨(R u94 Z714 94),Z3456,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1414,Z2143⟩,⟨⟨Z267,Z2988,Z267,Z267⟩,⟨Z901,Z3612,Z901,Z901⟩,(R u96 Z1582 96),Z2265⟩,⟨⟨Z354,(R Z3126 u57 57),Z354,Z354⟩,⟨Z1042,Z3755,Z1042,Z1042⟩,Z1782,Z2391⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2589 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z590 u16 16),Z3337,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3885,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z185,(R u56 Z2791 56),Z185,Z185⟩,⟨(R Z748 u16 16),Z3503,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u96 Z1439 96),(R u41 Z2174 41)⟩,⟨⟨Z292,Z3030,Z292,Z292⟩,⟨Z941,Z3653,Z941,Z941⟩,(R u96 (R u94 Z1634 94) 96),(R u41 Z2288 41)⟩,⟨⟨(R Z401 u104 104),(R (R Z3181 u30 30) u64 64),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1076,Z3776,Z1076,Z1076⟩,Z1810,Z2416⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 Z2639 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z626,Z3384,Z626,Z626⟩,(R u89 Z1323 89),Z2015⟩,⟨⟨(R u1 Z207 1),Z2830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z774,Z3533,Z774,Z774⟩,(R u89 Z1485 89),(R u105 Z2212 105)⟩,⟨⟨Z310,Z3056,Z310,Z310⟩,⟨Z971,Z3682,Z971,Z971⟩,Z1712,Z2343⟩,⟨⟨(R Z481 u9 9),Z3227,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u94 Z1126 94),Z3825,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R (R Z1865 u104 104) u116 116),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨Z141,(R u49 Z2692 49),Z141,Z141⟩,⟨Z671,Z3430,Z671,Z671⟩,(R u89 Z1370 89),(R u41 Z2086 41)⟩,⟨⟨Z247,Z2946,Z247,Z247⟩,⟨(R u96 Z817 96),Z3568,(R u96 Z817 96),(R u96 Z817 96)⟩,(R u96 (R u94 Z1542 94) 96),Z2241⟩,⟨⟨Z333,Z3091,Z333,Z333⟩,⟨Z1004,Z3716,Z1004,Z1004⟩,Z1750,Z2372⟩,⟨⟨Z530,Z3260,Z530,Z530⟩,⟨(R Z1173 u24 24),Z3853,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1891,(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2556 113),Z35,Z35⟩,⟨Z567,Z3322,Z567,Z567⟩,⟨(R u96 Z1235 96),Z3873,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z1947 u40 40)⟩,⟨⟨Z173,(R u56 Z2746 56),Z173,Z173⟩,⟨Z735,Z3463,Z735,Z735⟩,(R u96 Z1425 96),(R u105 Z2147 105)⟩,⟨⟨Z275,Z2999,Z275,Z275⟩,⟨(R Z907 u17 17),Z3633,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u96 Z1586 96),Z2269⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3133,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1050,Z3759,Z1050,Z1050⟩,(R Z1787 u33 33),Z2398⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2612 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z601,Z3341,Z601,Z601⟩,⟨(R u25 Z1292 25),Z3897,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1991⟩,⟨⟨Z189,(R u56 Z2795 56),Z189,Z189⟩,⟨Z759,Z3510,Z759,Z759⟩,(R u25 Z1458 25),(R u41 Z2185 41)⟩,⟨⟨Z297,Z3034,Z297,Z297⟩,⟨Z945,Z3661,Z945,Z945⟩,(R u96 Z1640 96),(R u41 Z2295 41)⟩,⟨⟨(R Z405 u104 104),Z3187,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1094 u81 81),Z3787,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1820,Z2426⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2643,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z638,Z3394,Z638,Z638⟩,(R u25 Z1343 25),Z2019⟩,⟨⟨Z218,(R Z2834 u120 120),Z218,Z218⟩,⟨Z805,Z3539,Z805,Z805⟩,(R u89 Z1492 89),Z2229⟩,⟨⟨Z317,Z3067,Z317,Z317⟩,⟨Z981,Z3688,Z981,Z981⟩,Z1726,Z2347⟩,⟨⟨Z497,(R Z3232 u64 64),Z497,Z497⟩,⟨(R Z1144 u118 118),Z3829,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R (R Z1869 u104 104) u116 116),Z2465⟩⟩,⟨⟨⟨Z149,(R u49 Z2699 49),Z149,Z149⟩,⟨Z689,Z3436,Z689,Z689⟩,(R u89 Z1380 89),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z255,Z2960,Z255,Z255⟩,⟨Z821,Z3577,Z821,Z821⟩,(R u94 Z1546 94),Z2245⟩,⟨⟨Z340,(R Z3102 u116 116),Z340,Z340⟩,⟨(R Z1011 u24 24),Z3724,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1755,(R Z2377 u109 109)⟩,⟨⟨Z543,Z3291,Z543,Z543⟩,⟨Z1186,Z3857,Z1186,Z1186⟩,(R Z1896 u33 33),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z574,Z3326,Z574,Z574⟩,⟨(R u96 Z1244 96),Z3877,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z1955⟩,⟨⟨Z177,(R u56 Z2750 56),Z177,Z177⟩,⟨Z739,Z3488,Z739,Z739⟩,Z1429,(R u105 Z2151 105)⟩,⟨⟨Z283,Z3008,Z283,Z283⟩,⟨Z922,Z3641,Z922,Z922⟩,Z1593,Z2273⟩,⟨⟨Z384,(R (R Z3157 u109 109) u121 121),Z384,Z384⟩,⟨Z1057,Z3763,Z1057,Z1057⟩,Z1796,Z2402⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2616 113),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z614,Z3351,Z614,Z614⟩,⟨(R Z1314 u30 30),Z3903,(R Z1314 u30 30),(R Z1314 u30 30)⟩,Z1995⟩,⟨⟨Z193,Z2803,Z193,Z193⟩,⟨Z765,Z3521,Z765,Z765⟩,(R u25 Z1465 25),(R u105 Z2198 105)⟩,⟨⟨Z302,Z3044,Z302,Z302⟩,⟨Z955,Z3668,Z955,Z955⟩,(R u96 (R u94 Z1644 94) 96),Z2332⟩,⟨⟨Z472,(R u94 Z3203 94),Z472,Z472⟩,⟨Z1105,Z3805,Z1105,Z1105⟩,(R Z1839 u40 40),(R Z2430 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u56 Z2647 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z644 u9 9),Z3412,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1353 25),Z2023⟩,⟨⟨(R u65 Z227 65),(R Z2838 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z809 96),Z3553,(R u96 Z809 96),(R u96 Z809 96)⟩,(R u94 Z1534 94),Z2233⟩,⟨⟨Z322,(R Z3074 u64 64),Z322,Z322⟩,⟨(R Z988 u81 81),Z3703,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1731,Z2352⟩,⟨⟨Z501,(R Z3236 u64 64),Z501,Z501⟩,⟨Z1164,Z3842,Z1164,Z1164⟩,Z1874,Z2474⟩⟩,⟨⟨⟨Z153,(R u113 Z2719 113),Z153,Z153⟩,⟨(R (R Z695 u16 16) u30 30),Z3445,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1392,(R u41 Z2120 41)⟩,⟨⟨Z259,Z2965,Z259,Z259⟩,⟨Z883,Z3582,Z883,Z883⟩,Z1568,Z2257⟩,⟨⟨Z344,Z3107,Z344,Z344⟩,⟨Z1018,Z3733,Z1018,Z1018⟩,(R Z1763 u97 97),Z2382⟩,⟨⟨Z547,(R u96 Z3297 96),Z547,Z547⟩,⟨Z1193,Z3861,Z1193,Z1193⟩,Z1907,Z2522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2527 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z558,(R u96 Z3309 96),Z558,Z558⟩,⟨Z1199,Z3866,Z1199,Z1199⟩,Z1929⟩,⟨⟨Z158,(R Z2731 u118 118),Z158,Z158⟩,⟨(R u94 Z705 94),Z3452,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1408,(R u41 Z2125 41)⟩,⟨⟨Z264,Z2985,Z264,Z264⟩,⟨Z898,Z3595,Z898,Z898⟩,Z1573,Z2262⟩,⟨⟨Z349,Z3119,Z349,Z349⟩,⟨(R Z1039 u116 116),Z3746,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1773,Z2388⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2586 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z587 u16 16),Z3332,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u89 Z1272 89),Z3882,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1972 u104 104)⟩,⟨⟨Z182,Z2787,Z182,Z182⟩,⟨(R Z745 u16 16),Z3498,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1435,(R u41 Z2171 41)⟩,⟨⟨Z288,(R Z3020 u57 57),Z288,Z288⟩,⟨(R Z933 u81 81),Z3649,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1598,(R u41 Z2282 41)⟩,⟨⟨Z393,Z3175,Z393,Z393⟩,⟨Z1070,Z3771,Z1070,Z1070⟩,Z1801,Z2413⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u56 Z2635 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z620,Z3372,Z620,Z620⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3914,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,(R Z2002 u40 40)⟩,⟨⟨(R u1 Z201 1),Z2827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z771,Z3528,Z771,Z771⟩,(R u94 (R u89 Z1479 89) 94),(R u105 Z2209 105)⟩,⟨⟨Z307,Z3052,Z307,Z307⟩,⟨Z968,Z3677,Z968,Z968⟩,(R u96 Z1650 96),Z2340⟩,⟨⟨Z478,Z3224,Z478,Z478⟩,⟨(R (R Z1119 u24 24) u30 30),Z3822,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,Z1846,(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2686 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z667 u73 73) u109 109),Z3424,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,Z1366,(R Z2028 u104 104)⟩,⟨⟨(R u65 Z238 65),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z814,Z3561,Z814,Z814⟩,(R u96 (R u94 Z1539 94) 96),Z2238⟩,⟨⟨Z330,Z3081,Z330,Z330⟩,⟨Z998,Z3710,Z998,Z998⟩,(R Z1736 u33 33),Z2369⟩,⟨⟨Z518,Z3256,Z518,Z518⟩,⟨(R Z1170 u24 24),Z3849,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1885,(R Z2485 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2531 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z562 u73 73),Z3319,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1230,Z3870,Z1230,Z1230⟩,Z1942⟩,⟨⟨Z163,Z2743,Z163,Z163⟩,⟨(R u94 Z716 94),Z3458,(R u94 Z716 94),(R u94 Z716 94)⟩,(R Z1415 u32 32),(R u105 Z2144 105)⟩,⟨⟨Z269,Z2989,Z269,Z269⟩,⟨Z902,Z3613,Z902,Z902⟩,(R u96 Z1583 96),Z2266⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3128 u57 57),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1044,Z3756,Z1044,Z1044⟩,Z1783,Z2392⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2590 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z591 u16 16),Z3338,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1288,Z3886,Z1288,Z1288⟩,Z1977⟩,⟨⟨Z186,(R u56 Z2792 56),Z186,Z186⟩,⟨(R Z749 u16 16),Z3505,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1440,(R u41 Z2181 41)⟩,⟨⟨Z293,Z3031,Z293,Z293⟩,⟨Z942,Z3654,Z942,Z942⟩,(R u96 (R u94 Z1635 94) 96),(R u41 Z2289 41)⟩,⟨⟨(R Z402 u104 104),(R (R Z3182 u30 30) u64 64),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1078,Z3778,Z1078,Z1078⟩,(R Z1815 u97 97),Z2417⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u56 Z2640 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z627,Z3385,Z627,Z627⟩,(R u89 Z1324 89),Z2016⟩,⟨⟨(R u1 Z211 1),Z2831,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z775,Z3534,Z775,Z775⟩,(R u89 Z1486 89),Z2221⟩,⟨⟨Z314,Z3060,Z314,Z314⟩,⟨Z972,Z3683,Z972,Z972⟩,Z1723,Z2344⟩,⟨⟨(R Z483 u9 9),Z3228,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1127,Z3826,Z1127,Z1127⟩,(R Z1866 u104 104),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨Z146,(R u49 Z2693 49),Z146,Z146⟩,⟨Z676,Z3432,Z676,Z676⟩,(R u89 Z1371 89),(R u41 Z2090 41)⟩,⟨⟨Z249,Z2957,Z249,Z249⟩,⟨Z818,Z3569,Z818,Z818⟩,(R u94 Z1543 94),Z2242⟩,⟨⟨Z334,(R Z3099 u116 116),Z334,Z334⟩,⟨Z1005,Z3719,Z1005,Z1005⟩,Z1751,Z2373⟩,⟨⟨Z531,Z3261,Z531,Z531⟩,⟨Z1174,Z3854,Z1174,Z1174⟩,(R Z1892 u33 33),(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2557 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z568,Z3323,Z568,Z568⟩,⟨(R u96 Z1238 96),Z3874,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z1948 u40 40)⟩,⟨⟨Z174,(R u56 Z2747 56),Z174,Z174⟩,⟨Z736,Z3464,Z736,Z736⟩,(R u96 Z1426 96),(R u105 Z2148 105)⟩,⟨⟨Z276,Z3004,Z276,Z276⟩,⟨(R Z908 u17 17),Z3635,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u96 Z1587 96),Z2270⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3135,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1051,Z3760,Z1051,Z1051⟩,(R Z1788 u33 33),Z2399⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2613 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z609,Z3343,Z609,Z609⟩,⟨(R u25 Z1296 25),Z3898,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1992⟩,⟨⟨Z190,(R u56 Z2796 56),Z190,Z190⟩,⟨Z760,Z3512,Z760,Z760⟩,(R u25 Z1459 25),(R u41 Z2186 41)⟩,⟨⟨Z298,Z3035,Z298,Z298⟩,⟨Z946,Z3663,Z946,Z946⟩,(R u96 Z1641 96),Z2300⟩,⟨⟨Z459,(R u94 Z3191 94),Z459,Z459⟩,⟨Z1095,Z3794,Z1095,Z1095⟩,Z1827,Z2427⟩⟩,⟨⟨⟨Z113,Z2644,Z113,Z113⟩,⟨(R Z639 u9 9),Z3395,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1344 25),Z2020⟩,⟨⟨(R u65 Z221 65),(R Z2835 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z806 96),Z3540,(R u96 Z806 96),(R u96 Z806 96)⟩,(R u96 (R u94 Z1528 94) 96),Z2230⟩,⟨⟨Z318,Z3068,Z318,Z318⟩,⟨Z982,Z3697,Z982,Z982⟩,Z1727,Z2348⟩,⟨⟨Z498,(R Z3233 u64 64),Z498,Z498⟩,⟨Z1148,Z3830,Z1148,Z1148⟩,(R (R Z1870 u104 104) u116 116),Z2467⟩⟩,⟨⟨⟨Z150,(R u49 Z2700 49),Z150,Z150⟩,⟨(R (R Z692 u16 16) u30 30),Z3437,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u89 Z1381 89),Z2117⟩,⟨⟨Z256,Z2962,Z256,Z256⟩,⟨(R u96 Z822 96),Z3578,(R u96 Z822 96),(R u96 Z822 96)⟩,(R u94 Z1551 94),Z2254⟩,⟨⟨Z341,(R Z3103 u116 116),Z341,Z341⟩,⟨(R Z1012 u24 24),Z3729,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1756,(R Z2378 u109 109)⟩,⟨⟨Z544,Z3293,Z544,Z544⟩,⟨Z1187,Z3858,Z1187,Z1187⟩,(R Z1897 u33 33),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2576 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z575,Z3327,Z575,Z575⟩,⟨(R Z1250 u120 120),Z3878,(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z1957⟩,⟨⟨Z178,Z2751,Z178,Z178⟩,⟨Z740,Z3491,Z740,Z740⟩,(R u96 Z1431 96),(R u105 Z2152 105)⟩,⟨⟨Z284,Z3009,Z284,Z284⟩,⟨Z923,Z3642,Z923,Z923⟩,Z1594,Z2274⟩,⟨⟨Z385,Z3158,Z385,Z385⟩,⟨Z1058,Z3764,Z1058,Z1058⟩,Z1797,Z2403⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2617 113),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z615,Z3352,Z615,Z615⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3907,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,(R Z1998 u40 40)⟩,⟨⟨Z194,Z2805,Z194,Z194⟩,⟨Z766,Z3522,Z766,Z766⟩,(R u25 Z1466 25),(R u105 Z2199 105)⟩,⟨⟨Z303,Z3045,Z303,Z303⟩,⟨Z956,Z3670,Z956,Z956⟩,(R u96 (R u94 Z1645 94) 96),Z2333⟩,⟨⟨Z474,(R Z3205 u118 118),Z474,Z474⟩,⟨Z1114,Z3806,Z1114,Z1114⟩,(R Z1840 u40 40),(R Z2431 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2648,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z646,Z3415,Z646,Z646⟩,(R u25 Z1354 25),(R Z2024 u104 104)⟩,⟨⟨(R u65 Z231 65),(R u56 Z2841 56),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z810,Z3555,Z810,Z810⟩,(R u94 Z1535 94),Z2234⟩,⟨⟨Z323,(R Z3075 u64 64),Z323,Z323⟩,⟨Z989,Z3704,Z989,Z989⟩,Z1732,Z2354⟩,⟨⟨(R Z509 u73 73),Z3245,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1166,Z3843,Z1166,Z1166⟩,Z1875,Z2477⟩⟩,⟨⟨⟨Z154,(R u113 Z2720 113),Z154,Z154⟩,⟨(R Z696 u30 30),Z3446,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1394,(R u41 Z2121 41)⟩,⟨⟨Z260,(R Z2970 u57 57),Z260,Z260⟩,⟨Z894,Z3586,Z894,Z894⟩,Z1569,Z2258⟩,⟨⟨Z345,Z3108,Z345,Z345⟩,⟨Z1023,Z3735,Z1023,Z1023⟩,Z1765,Z2384⟩,⟨⟨Z548,(R u96 Z3300 96),Z548,Z548⟩,⟨Z1195,Z3862,Z1195,Z1195⟩,Z1913,(R u49 Z2523 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2528 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z559 u73 73),(R Z3311 u120 120),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1200,Z3867,Z1200,Z1200⟩,Z1930⟩,⟨⟨Z159,(R u56 Z2736 56),Z159,Z159⟩,⟨(R u94 Z707 94),Z3454,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1409,(R u41 Z2126 41)⟩,⟨⟨Z265,Z2986,Z265,Z265⟩,⟨Z899,Z3596,Z899,Z899⟩,(R Z1575 u32 32),Z2263⟩,⟨⟨Z352,Z3121,Z352,Z352⟩,⟨(R Z1040 u116 116),Z3752,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1774,Z2389⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2587 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z588 u16 16),Z3333,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u89 Z1273 89),Z3883,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z183,(R u56 Z2789 56),Z183,Z183⟩,⟨(R Z746 u16 16),Z3500,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u96 Z1437 96),(R u41 Z2172 41)⟩,⟨⟨Z289,(R Z3023 u57 57),Z289,Z289⟩,⟨(R Z934 u81 81),Z3651,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1599,(R u41 Z2283 41)⟩,⟨⟨Z396,(R Z3179 u64 64),Z396,Z396⟩,⟨Z1071,Z3773,Z1071,Z1071⟩,Z1808,Z2414⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2636,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z621,Z3375,Z621,Z621⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3915,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,Z2003⟩,⟨⟨(R u1 Z205 1),Z2828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z772,Z3530,Z772,Z772⟩,(R u94 (R u89 Z1480 89) 94),(R u105 Z2210 105)⟩,⟨⟨Z308,Z3054,Z308,Z308⟩,⟨Z969,Z3679,Z969,Z969⟩,(R u96 Z1652 96),Z2341⟩,⟨⟨Z479,Z3225,Z479,Z479⟩,⟨(R Z1120 u30 30),Z3823,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1848,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2687 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3427,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u89 Z1368 89),Z2029⟩,⟨⟨(R u65 Z239 65),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z815 96),Z3564,(R u96 Z815 96),(R u96 Z815 96)⟩,(R u96 (R u94 Z1540 94) 96),Z2239⟩,⟨⟨Z331,Z3082,Z331,Z331⟩,⟨Z999,Z3713,Z999,Z999⟩,(R Z1737 u33 33),Z2370⟩,⟨⟨Z519,Z3258,Z519,Z519⟩,⟨(R Z1171 u24 24),Z3850,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1886,(R Z2486 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2532 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z564 u73 73),Z3320,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1232 96),Z3871,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z1945 u40 40)⟩,⟨⟨Z165,Z2744,Z165,Z165⟩,⟨Z719,Z3460,Z719,Z719⟩,(R Z1416 u32 32),(R u105 Z2145 105)⟩,⟨⟨Z270,(R Z2995 u121 121),Z270,Z270⟩,⟨(R Z904 u17 17),Z3620,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u96 Z1584 96),Z2267⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3130 u57 57),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1045,Z3757,Z1045,Z1045⟩,Z1784,Z2396⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2591 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z599,Z3339,Z599,Z599⟩,⟨(R u25 Z1290 25),Z3893,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1989⟩,⟨⟨Z187,(R u56 Z2793 56),Z187,Z187⟩,⟨Z750,Z3506,Z750,Z750⟩,Z1444,(R u41 Z2183 41)⟩,⟨⟨Z294,Z3032,Z294,Z294⟩,⟨Z943,Z3656,Z943,Z943⟩,(R u96 (R u94 Z1636 94) 96),(R u41 Z2293 41)⟩,⟨⟨(R Z403 u104 104),(R Z3183 u30 30),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1082,Z3782,Z1082,Z1082⟩,(R Z1817 u97 97),Z2418⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u56 Z2641 56),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z633,Z3392,Z633,Z633⟩,Z1341,Z2017⟩,⟨⟨(R u1 Z212 1),Z2832,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z776,Z3536,Z776,Z776⟩,(R u89 Z1490 89),Z2223⟩,⟨⟨Z315,Z3061,Z315,Z315⟩,⟨Z979,Z3684,Z979,Z979⟩,Z1724,Z2345⟩,⟨⟨(R Z484 u9 9),Z3229,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u94 Z1129 94),Z3827,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R (R Z1867 u104 104) u116 116),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨Z147,(R u49 Z2694 49),Z147,Z147⟩,⟨Z678,Z3433,Z678,Z678⟩,(R u89 Z1378 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z250,Z2958,Z250,Z250⟩,⟨(R u96 Z819 96),Z3570,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u94 Z1544 94),Z2243⟩,⟨⟨Z335,(R Z3100 u116 116),Z335,Z335⟩,⟨Z1009,Z3721,Z1009,Z1009⟩,Z1752,Z2375⟩,⟨⟨(R Z536 u9 9),Z3262,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1181,Z3855,Z1181,Z1181⟩,(R Z1893 u33 33),(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2558 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z569,Z3324,Z569,Z569⟩,⟨Z1239,Z3875,Z1239,Z1239⟩,Z1949⟩,⟨⟨Z175,(R u56 Z2748 56),Z175,Z175⟩,⟨Z737,Z3465,Z737,Z737⟩,(R u96 Z1427 96),(R u105 Z2149 105)⟩,⟨⟨Z277,Z3005,Z277,Z277⟩,⟨Z920,Z3637,Z920,Z920⟩,(R u96 Z1588 96),Z2271⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3146,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1052,Z3761,Z1052,Z1052⟩,(R Z1789 u33 33),Z2400⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2614 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z612,Z3347,Z612,Z612⟩,⟨(R u25 Z1297 25),Z3901,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1993⟩,⟨⟨Z191,(R u56 Z2797 56),Z191,Z191⟩,⟨Z761,Z3514,Z761,Z761⟩,(R u25 Z1460 25),Z2195⟩,⟨⟨Z299,Z3042,Z299,Z299⟩,⟨Z953,Z3665,Z953,Z953⟩,(R u96 Z1642 96),Z2329⟩,⟨⟨Z470,(R u94 Z3194 94),Z470,Z470⟩,⟨Z1101,Z3801,Z1101,Z1101⟩,Z1828,Z2428⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u56 Z2645 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z640 u9 9),Z3397,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1345 25),Z2021⟩,⟨⟨(R u65 Z225 65),(R Z2836 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z807,Z3542,Z807,Z807⟩,(R u96 (R u94 Z1529 94) 96),Z2231⟩,⟨⟨Z319,Z3072,Z319,Z319⟩,⟨(R Z985 u81 81),Z3699,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1728,Z2349⟩,⟨⟨Z499,(R Z3234 u64 64),Z499,Z499⟩,⟨Z1162,Z3831,Z1162,Z1162⟩,Z1871,Z2468⟩⟩,⟨⟨⟨Z151,Z2705,Z151,Z151⟩,⟨(R Z693 u16 16),Z3439,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1382 89),(R u41 Z2118 41)⟩,⟨⟨Z257,Z2963,Z257,Z257⟩,⟨(R u96 Z823 96),Z3579,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1553,Z2255⟩,⟨⟨Z342,(R Z3104 u116 116),Z342,Z342⟩,⟨(R Z1014 u24 24),Z3730,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1757,(R Z2379 u109 109)⟩,⟨⟨Z545,(R u96 Z3294 96),Z545,Z545⟩,⟨Z1189,Z3859,Z1189,Z1189⟩,Z1900,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2577 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z579,Z3328,Z579,Z579⟩,⟨(R u25 Z1256 25),Z3879,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1959⟩,⟨⟨Z179,Z2752,Z179,Z179⟩,⟨Z741,Z3493,Z741,Z741⟩,(R u96 Z1432 96),(R u105 Z2153 105)⟩,⟨⟨Z285,Z3016,Z285,Z285⟩,⟨Z925,Z3644,Z925,Z925⟩,Z1595,Z2275⟩,⟨⟨Z387,Z3163,Z387,Z387⟩,⟨(R Z1065 u17 17),Z3765,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1798,Z2404⟩⟩,⟨⟨⟨Z87,(R Z2626 u116 116),Z87,Z87⟩,⟨Z616,Z3361,Z616,Z616⟩,⟨(R u89 Z1316 89),Z3908,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1999 u40 40)⟩,⟨⟨(R u1 Z195 1),Z2806,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z767,Z3524,Z767,Z767⟩,(R Z1471 u30 30),(R u105 Z2200 105)⟩,⟨⟨Z304,(R Z3046 u121 121),Z304,Z304⟩,⟨(R Z960 u17 17),Z3671,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u96 (R u94 Z1646 94) 96),Z2337⟩,⟨⟨Z475,Z3211,Z475,Z475⟩,⟨(R (R Z1116 u24 24) u30 30),Z3813,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R Z1841 u40 40),(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z647,Z3417,Z647,Z647⟩,(R u25 Z1355 25),(R Z2025 u104 104)⟩,⟨⟨(R u65 Z232 65),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z811 96),Z3557,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u94 Z1536 94),Z2235⟩,⟨⟨Z326,Z3076,Z326,Z326⟩,⟨Z992,Z3706,Z992,Z992⟩,(R Z1733 u33 33),Z2366⟩,⟨⟨(R Z510 u73 73),Z3246,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1167,Z3845,Z1167,Z1167⟩,Z1879,(R Z2482 u104 104)⟩⟩,⟨⟨⟨Z155,(R u113 Z2724 113),Z155,Z155⟩,⟨(R (R Z697 u16 16) u30 30),Z3447,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1402,(R u41 Z2122 41)⟩,⟨⟨Z261,(R Z2971 u57 57),Z261,Z261⟩,⟨Z895,Z3589,Z895,Z895⟩,Z1570,Z2259⟩,⟨⟨Z346,Z3109,Z346,Z346⟩,⟨Z1036,Z3738,Z1036,Z1036⟩,Z1770,Z2385⟩,⟨⟨Z555,Z3302,Z555,Z555⟩,⟨Z1196,Z3863,Z1196,Z1196⟩,(R (R Z1922 u97 97) u109 109),(R u49 Z2524 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2529 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z560 u73 73),Z3317,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1228,Z3868,Z1228,Z1228⟩,Z1933⟩,⟨⟨Z160,(R u56 Z2737 56),Z160,Z160⟩,⟨(R u94 Z711 94),Z3455,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1410,(R u41 Z2127 41)⟩,⟨⟨Z266,Z2987,Z266,Z266⟩,⟨Z900,Z3608,Z900,Z900⟩,(R u96 Z1581 96),Z2264⟩,⟨⟨Z353,Z3125,Z353,Z353⟩,⟨(R Z1041 u116 116),Z3753,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1775,Z2390⟩⟩,⟨⟨⟨Z61,(R u49 Z2588 49),Z61,Z61⟩,⟨Z589,Z3335,Z589,Z589⟩,⟨(R u89 Z1277 89),Z3884,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z184,(R u56 Z2790 56),Z184,Z184⟩,⟨(R Z747 u16 16),Z3501,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u96 Z1438 96),(R u41 Z2173 41)⟩,⟨⟨Z291,(R Z3025 u57 57),Z291,Z291⟩,⟨Z936,Z3652,Z936,Z936⟩,Z1605,(R u41 Z2287 41)⟩,⟨⟨Z400,(R (R Z3180 u30 30) u64 64),Z400,Z400⟩,⟨Z1072,Z3774,Z1072,Z1072⟩,Z1809,Z2415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z622,Z3380,Z622,Z622⟩,⟨(R u89 Z1322 89),Z3916,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2014⟩,⟨⟨(R u1 Z206 1),Z2829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z773,Z3531,Z773,Z773⟩,(R u89 Z1484 89),(R u105 Z2211 105)⟩,⟨⟨Z309,Z3055,Z309,Z309⟩,⟨Z970,Z3680,Z970,Z970⟩,(R u96 Z1657 96),Z2342⟩,⟨⟨(R Z480 u9 9),Z3226,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1121 u24 24) u30 30),Z3824,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,Z1859,(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨Z139,(R u49 Z2688 49),Z139,Z139⟩,⟨(R (R Z670 u73 73) u109 109),Z3428,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u89 Z1369 89),(R u41 Z2085 41)⟩,⟨⟨Z244,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z244,Z244⟩,⟨Z816,Z3566,Z816,Z816⟩,(R u96 (R u94 Z1541 94) 96),Z2240⟩,⟨⟨Z332,Z3084,Z332,Z332⟩,⟨Z1003,Z3715,Z1003,Z1003⟩,Z1749,Z2371⟩,⟨⟨Z520,Z3259,Z520,Z520⟩,⟨(R Z1172 u24 24),Z3852,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1887,(R Z2487 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2548,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z565,Z3321,Z565,Z565⟩,⟨Z1233,Z3872,Z1233,Z1233⟩,(R Z1946 u40 40)⟩,⟨⟨Z172,(R u56 Z2745 56),Z172,Z172⟩,⟨Z724,Z3462,Z724,Z724⟩,(R Z1417 u32 32),(R u105 Z2146 105)⟩,⟨⟨Z272,(R Z2997 u121 121),Z272,Z272⟩,⟨(R Z906 u17 17),Z3632,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u96 Z1585 96),Z2268⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3131 u57 57),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1046,Z3758,Z1046,Z1046⟩,(R Z1786 u33 33),Z2397⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2600,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z600,Z3340,Z600,Z600⟩,⟨(R u25 Z1291 25),Z3896,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1990⟩,⟨⟨Z188,(R u56 Z2794 56),Z188,Z188⟩,⟨Z755,Z3509,Z755,Z755⟩,Z1447,(R u41 Z2184 41)⟩,⟨⟨Z296,Z3033,Z296,Z296⟩,⟨Z944,Z3660,Z944,Z944⟩,(R u96 Z1638 96),(R u41 Z2294 41)⟩,⟨⟨(R Z404 u104 104),(R (R Z3184 u30 30) u64 64),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1093 u81 81),Z3784,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1818,Z2425⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z634,Z3393,Z634,Z634⟩,(R u25 Z1342 25),Z2018⟩,⟨⟨(R u1 Z213 1),Z2833,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z804,Z3538,Z804,Z804⟩,(R u89 Z1491 89),Z2228⟩,⟨⟨Z316,Z3066,Z316,Z316⟩,⟨Z980,Z3686,Z980,Z980⟩,Z1725,Z2346⟩,⟨⟨Z496,Z3231,Z496,Z496⟩,⟨(R u94 Z1138 94),Z3828,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z1868 u116 116),Z2464⟩⟩,⟨⟨⟨Z148,(R u49 Z2698 49),Z148,Z148⟩,⟨Z680,Z3434,Z680,Z680⟩,(R u89 Z1379 89),(R u105 Z2101 105)⟩,⟨⟨Z251,Z2959,Z251,Z251⟩,⟨(R u96 Z820 96),Z3575,(R u96 Z820 96),(R u96 Z820 96)⟩,(R u94 Z1545 94),Z2244⟩,⟨⟨Z336,Z3101,Z336,Z336⟩,⟨(R Z1010 u24 24),Z3722,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1753,(R Z2376 u109 109)⟩,⟨⟨(R Z538 u9 9),Z3263,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1183,Z3856,Z1183,Z1183⟩,(R Z1894 u33 33),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z2574 u116 116) u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z573,Z3325,Z573,Z573⟩,⟨(R u96 Z1241 96),Z3876,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z1950 u40 40)⟩,⟨⟨Z176,(R u56 Z2749 56),Z176,Z176⟩,⟨Z738,Z3467,Z738,Z738⟩,Z1428,(R u105 Z2150 105)⟩,⟨⟨Z282,Z3006,Z282,Z282⟩,⟨Z921,Z3639,Z921,Z921⟩,(R u96 Z1589 96),Z2272⟩,⟨⟨Z381,(R (R Z3156 u109 109) u121 121),Z381,Z381⟩,⟨Z1056,Z3762,Z1056,Z1056⟩,(R Z1791 u33 33),Z2401⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2615 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z613,Z3349,Z613,Z613⟩,⟨(R u25 Z1298 25),Z3902,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1994⟩,⟨⟨Z192,Z2802,Z192,Z192⟩,⟨Z763,Z3515,Z763,Z763⟩,(R u25 Z1464 25),(R u105 Z2197 105)⟩,⟨⟨Z300,Z3043,Z300,Z300⟩,⟨Z954,Z3666,Z954,Z954⟩,(R u96 (R u94 Z1643 94) 96),Z2331⟩,⟨⟨Z471,(R u94 Z3200 94),Z471,Z471⟩,⟨Z1102,Z3803,Z1102,Z1102⟩,Z1832,(R Z2429 u109 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u56 Z2646 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z643 u9 9),Z3399,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1352 25),Z2022⟩,⟨⟨(R u65 Z226 65),(R Z2837 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z808,Z3543,Z808,Z808⟩,(R u96 (R u94 Z1530 94) 96),Z2232⟩,⟨⟨Z320,(R Z3073 u64 64),Z320,Z320⟩,⟨(R Z986 u81 81),Z3701,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1730,Z2350⟩,⟨⟨Z500,(R Z3235 u64 64),Z500,Z500⟩,⟨Z1163,Z3832,Z1163,Z1163⟩,Z1873,Z2473⟩⟩,⟨⟨⟨Z152,(R u113 Z2718 113),Z152,Z152⟩,⟨(R (R Z694 u16 16) u30 30),Z3441,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u89 Z1383 89),(R u41 Z2119 41)⟩,⟨⟨Z258,Z2964,Z258,Z258⟩,⟨Z825,Z3581,Z825,Z825⟩,Z1567,Z2256⟩,⟨⟨Z343,Z3105,Z343,Z343⟩,⟨(R Z1015 u24 24),Z3732,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z1762 u97 97),(R Z2380 u109 109)⟩,⟨⟨Z546,Z3296,Z546,Z546⟩,⟨Z1190,Z3860,Z1190,Z1190⟩,Z1901,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2578 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z580,Z3330,Z580,Z580⟩,⟨(R u25 Z1257 25),Z3880,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1968⟩,⟨⟨Z180,Z2754,Z180,Z180⟩,⟨Z742,Z3495,Z742,Z742⟩,(R u96 Z1433 96),Z2169⟩,⟨⟨Z286,Z3017,Z286,Z286⟩,⟨Z928,Z3645,Z928,Z928⟩,Z1596,(R u41 Z2277 41)⟩,⟨⟨Z390,Z3164,Z390,Z390⟩,⟨(R Z1067 u17 17),Z3767,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1799,Z2405⟩⟩,⟨⟨⟨Z88,(R u56 Z2633 56),Z88,Z88⟩,⟨Z617,Z3363,Z617,Z617⟩,⟨(R u89 Z1318 89),Z3909,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z2000 u40 40)⟩,⟨⟨(R u1 Z199 1),Z2807,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z768,Z3525,Z768,Z768⟩,(R u94 (R u89 Z1474 89) 94),(R u105 Z2207 105)⟩,⟨⟨Z305,(R Z3049 u121 121),Z305,Z305⟩,⟨(R Z962 u17 17),Z3672,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u96 (R u94 Z1647 94) 96),Z2338⟩,⟨⟨Z476,Z3222,Z476,Z476⟩,⟨(R (R Z1117 u24 24) u30 30),Z3814,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R Z1843 u40 40),Z2435⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2681,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z658,Z3418,Z658,Z658⟩,(R u25 Z1356 25),(R Z2026 u104 104)⟩,⟨⟨(R u65 Z233 65),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z812,Z3559,Z812,Z812⟩,(R u96 (R u94 Z1537 94) 96),Z2236⟩,⟨⟨Z328,(R Z3077 u64 64),Z328,Z328⟩,⟨Z993,Z3707,Z993,Z993⟩,(R Z1734 u33 33),Z2367⟩,⟨⟨Z512,Z3252,Z512,Z512⟩,⟨Z1168,Z3847,Z1168,Z1168⟩,Z1880,(R Z2483 u104 104)⟩⟩,⟨⟨⟨Z156,(R u113 Z2725 113),Z156,Z156⟩,⟨Z699,Z3449,Z699,Z699⟩,Z1403,(R u41 Z2123 41)⟩,⟨⟨Z262,Z2983,Z262,Z262⟩,⟨Z896,Z3591,Z896,Z896⟩,Z1571,Z2260⟩,⟨⟨Z347,Z3113,Z347,Z347⟩,⟨(R Z1037 u116 116),Z3741,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1771,Z2386⟩,⟨⟨Z556,(R u96 Z3303 96),Z556,Z556⟩,⟨Z1197,Z3864,Z1197,Z1197⟩,(R (R Z1923 u97 97) u109 109),(R u49 Z2525 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
