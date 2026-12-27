import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298167940976811344028) (lf 57349) (lf 57349)) (node (lf 48932092846101) (lf 140204713140443) (lf 48932092846101) (lf 48932092846101)) (node (lf 8855301943827497320616) (lf 3359055) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1477229061188665352)) (node (node (lf 40134926082057) (lf 1892455) (lf 40134926082057) (lf 40134926082057)) (node (lf 52231030431767) (lf 141304224686273) (lf 52231030431767) (lf 52231030431767)) (node (lf 66524279119913) (lf 3457393) (lf 66524279119913) (lf 66524279119913)) (lf 61028197523471)) (node (node (lf 95117487743115) (lf 138554572898476) (lf 95117487743115) (lf 95117487743115)) (node (lf 1368103) (lf 3293461) (lf 1368103) (lf 1368103)) (lf 95509714830349899919687724) (lf 14564368533)) (node (node (lf 149534722342924) (lf 136905641074869) (lf 149534722342924) (lf 149534722342924)) (node (lf 1053944579064422538) (lf 3162419) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 175926223028280) (lf 8265118743802991411352))) (node (node (node (lf 2483200005) (lf 52232641437727) (lf 2483200005) (lf 2483200005)) (node (lf 32437539397643) (lf 1711436585662906428) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094074917) (lf 3473751) (lf 4094074917) (lf 4094074917)) (lf 58829979639883)) (node (node (lf 110511187435657) (lf 16577781927) (lf 110511187435657) (lf 110511187435657)) (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 3342711) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125297862)) (node (node (lf 7527046286980976582794) (lf 61029808201775) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005338443943) (lf 3244315) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 7986667543)) (node (node (lf 29138736029701) (lf 13798732086666477748278) (lf 29138736029701) (lf 29138736029701)) (node (lf 12684992677) (lf 3211577) (lf 12684992677) (lf 12684992677)) (lf 42336097181701) (lf 104576584825608357357895706))) (node (node (node (lf 2617368583) (lf 140202699612319) (lf 2617368583) (lf 2617368583)) (node (lf 981871590655615114) (lf 69826975227967) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1499191) (lf 3293533) (lf 1499191) (lf 1499191)) (lf 1679437)) (node (node (lf 5033385995) (lf 1925227) (lf 5033385995) (lf 5033385995)) (node (lf 15100780689) (lf 3383707) (lf 15100780689) (lf 15100780689)) (node (lf 8254906427) (lf 3416479) (lf 8254906427) (lf 8254906427)) (lf 114912724066449)) (node (node (lf 25840603750407) (lf 140203773452463) (lf 25840603750407) (lf 25840603750407)) (node (lf 92919941079177) (lf 3178789) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956063) (lf 66526426882121)) (node (node (lf 30238650343447) (lf 66528440164409) (lf 30238650343447) (lf 30238650343447)) (node (lf 11142328850567594852366) (lf 3375425) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 116561655931012) (lf 68725718605901))) (node (node (node (lf 1122313) (lf 15101321433) (lf 1122313) (lf 1122313)) (node (lf 10478164998020038606868) (lf 9445881521099197104318) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16577454263) (lf 3260771) (lf 16577454263) (lf 16577454263)) (lf 13758980237)) (node (node (lf 24740957888523) (lf 16846250155) (lf 24740957888523) (lf 24740957888523)) (node (lf 29139809902597) (lf 3244301) (lf 29139809902597) (lf 29139809902597)) (node (lf 35738222026781) (lf 1425454) (lf 35738222026781) (lf 35738222026781)) (lf 1794263)) (node (node (lf 113810124955787) (lf 2007157) (lf 113810124955787) (lf 113810124955787)) (node (lf 32438613270539) (lf 3195179) (lf 32438613270539) (lf 32438613270539)) (lf 105015911243935) (lf 123709622509769)) (node (node (lf 100615985488007) (lf 17249018041) (lf 100615985488007) (lf 100615985488007)) (node (lf 106114751783085) (lf 3375433) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559) (lf 139103322218715)))) (node (node (node (node (lf 1106053) (lf 53332690034767) (lf 1106053) (lf 1106053)) (node (lf 10330573028832560988180) (lf 140204578660539) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 483381) (lf 3539279) (lf 483381) (lf 483381)) (lf 14027399367)) (node (node (lf 92918464454791) (lf 7986798663) (lf 92918464454791) (lf 92918464454791)) (node (lf 10551960982613777399830) (lf 141303956119745) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023577) (lf 3178869) (lf 66524816023577) (lf 66524816023577)) (lf 12322920480632667160590)) (node (node (lf 112711552835723) (lf 62129856929839) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239321546759) (lf 3227927) (lf 30239321546759) (lf 30239321546759)) (lf 139101174472891) (lf 9003002018649834291348)) (node (node (lf 9731956873) (lf 138554908508340) (lf 9731956873) (lf 9731956873)) (node (lf 33538124898317) (lf 3309875) (lf 33538124898317) (lf 33538124898317)) (lf 12953575601) (lf 9150593986187708924056))) (node (node (node (lf 9463472261) (lf 105785658223678075989245982) (lf 9463472261) (lf 9463472261)) (node (lf 50031738740763) (lf 16980599005) (lf 50031738740763) (lf 50031738740763)) (node (lf 7852171301) (lf 3211609) (lf 7852171301) (lf 7852171301)) (lf 12175328519692063703115)) (node (node (lf 7379454317793297612932) (lf 16175128745) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953313437) (lf 3318163) (lf 12953313437) (lf 12953313437)) (node (lf 136901614182553) (lf 3473785) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125265038)) (node (node (lf 17043571204107) (lf 132507192090831) (lf 17043571204107) (lf 17043571204107)) (node (lf 127005338427527) (lf 3375389) (lf 127005338427527) (lf 127005338427527)) (lf 9298023808194401632412) (lf 16577667287)) (node (node (lf 10182836931263069331460) (lf 140204444672215) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 25841409253391) (lf 3506491) (lf 25841409253391) (lf 25841409253391)) (lf 55530505150469) (lf 14832853147))) (node (node (node (lf 4765048839) (lf 140202699514015) (lf 4765048839) (lf 4765048839)) (node (lf 15944730714125) (lf 14093884496544902529086) (lf 15944730714125) (lf 15944730714125)) (node (lf 7986421815) (lf 3318163) (lf 7986421815) (lf 7986421815)) (lf 51132458639373)) (node (node (lf 11476770955) (lf 8255266891) (lf 11476770955) (lf 11476770955)) (node (lf 15101075609) (lf 3522823) (lf 15101075609) (lf 15101075609)) (node (lf 94905178124558541550600218) (lf 3539325) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506252353737)) (node (node (lf 81605370723237347941498886) (lf 1974385) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416524455) (lf 3326245) (lf 12416524455) (lf 12416524455)) (lf 34638307647519) (lf 66526963769429)) (node (node (lf 47832447000599) (lf 13872496543863466033208) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015105904807) (lf 3506497) (lf 105015105904807) (lf 105015105904807)) (lf 56630151028807) (lf 68725987057749))) (node (node (node (lf 22541666164743) (lf 17248821465) (lf 22541666164743) (lf 22541666164743)) (node (lf 10537312397) (lf 141304359002353) (lf 10537312397) (lf 10537312397)) (node (lf 9076653869361651826838) (lf 3506533) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027432077)) (node (node (lf 24740152582149) (lf 16175161517) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528357404677) (lf 3293455) (lf 55528357404677) (lf 55528357404677)) (node (lf 68723570860061) (lf 1687630) (lf 68723570860061) (lf 68723570860061)) (lf 5973385285)) (node (node (lf 113811198697607) (lf 66528306045013) (lf 113811198697607) (lf 113811198697607)) (node (lf 10994736881380318609451) (lf 3326251) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551833775) (lf 119311441666201)) (node (node (lf 963870386419859607) (lf 69827377979499) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 97318524493969) (lf 3490121) (lf 97318524493969) (lf 97318524493969)) (lf 127008023109831) (lf 139103053766813)))) (node (node (node (node (lf 1089541) (lf 69825498701911) (lf 1089541) (lf 1089541)) (node (lf 14563877015) (lf 68727732084829) (lf 14563877015) (lf 14563877015)) (node (lf 1532085) (lf 3277139) (lf 1532085) (lf 1532085)) (lf 7969930299079227113608)) (node (node (lf 110512261111943) (lf 1958119) (lf 110512261111943) (lf 110512261111943)) (node (lf 10671579279) (lf 9482770506746634698944) (lf 10671579279) (lf 10671579279)) (node (lf 136902151184567) (lf 3309941) (lf 136902151184567) (lf 136902151184567)) (lf 122609439695047)) (node (node (lf 112710479126669) (lf 69826572574799) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540203047) (lf 3375385) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 7986683991)) (node (node (lf 14026940557) (lf 69827109511223) (lf 14026940557) (lf 14026940557)) (node (lf 1351104630041640972) (lf 3522869) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 17248559293) (lf 8255152219))) (node (node (node (lf 13221798021) (lf 123710025162959) (lf 13221798021) (lf 13221798021)) (node (lf 10404369013426366930954) (lf 16980549821) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416622757) (lf 3391835) (lf 12416622757) (lf 12416622757)) (lf 120410416455883)) (node (node (lf 1006739467) (lf 16712081609) (lf 1006739467) (lf 1006739467)) (node (lf 15100797081) (lf 3391749) (lf 15100797081) (lf 15100797081)) (node (lf 9150449853405299277976) (lf 3187075) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 114912858316945)) (node (node (lf 25839664226311) (lf 132507192058031) (lf 25839664226311) (lf 25839664226311)) (node (lf 31338833174565) (lf 3490077) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244527) (lf 16577650887)) (node (node (lf 99516071190661) (lf 140204310323383) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049810447) (lf 3309885) (lf 61026049810447) (lf 61026049810447)) (lf 11953940565910847266820) (lf 16846119115))) (node (node (node (lf 13355786375) (lf 53332690051161) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069837) (lf 140204578889951) (lf 51129237069837) (lf 51129237069837)) (node (lf 3691307031) (lf 3440993) (lf 3691307031) (lf 3691307031)) (lf 1495245658989871116)) (node (node (lf 11476885643) (lf 1958123) (lf 11476885643) (lf 11476885643)) (node (lf 1008911880251736216) (lf 3293449) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12819325083) (lf 3473791) (lf 12819325083) (lf 12819325083)) (lf 8855378520966094717072)) (node (node (lf 113809185431691) (lf 24696987758) (lf 113809185431691) (lf 113809185431691)) (node (lf 11342749833) (lf 3309863) (lf 11342749833) (lf 11342749833)) (lf 96114251522628260181950494) (lf 66526426865689)) (node (node (lf 47832446984199) (lf 16712130805) (lf 47832446984199) (lf 47832446984199)) (node (lf 131404458746023) (lf 3227973) (lf 131404458746023) (lf 131404458746023)) (lf 56629748359175) (lf 68725987057693))) (node (node (node (lf 22541129293829) (lf 876647) (lf 22541129293829) (lf 22541129293829)) (node (lf 17044242358287) (lf 141304358969569) (lf 17044242358287) (lf 17044242358287)) (node (lf 66524816023607) (lf 3391851) (lf 66524816023607) (lf 66524816023607)) (lf 8117504253868195217548)) (node (node (lf 42334217707533) (lf 16980517069) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348927599102173188) (lf 3440913) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738221912093) (lf 2064508) (lf 35738221912093) (lf 35738221912093)) (lf 7852499029)) (node (node (lf 7600842271574581174410) (lf 68727329300533) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 102816082665643) (lf 3457325) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548574) (lf 123709622493337)) (node (node (lf 13745439023113) (lf 68727732002875) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849681) (lf 3293515) (lf 132503030849681) (lf 132503030849681)) (lf 1035945575865442438) (lf 139103322218701)))) (node (node (node (node (lf 4630585349) (lf 69825498701855) (lf 4630585349) (lf 4630585349)) (node (lf 1269787) (lf 1711436586065756220) (lf 1269787) (lf 1269787)) (node (lf 4094107701) (lf 3490133) (lf 4094107701) (lf 4094107701)) (lf 43435877294091)) (node (node (lf 92919001325701) (lf 16577847527) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 3228023) (lf 106115288703145) (lf 106115288703145)) (lf 131405532717199)) (node (node (lf 112711552835717) (lf 69826438324271) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912192706764806) (lf 3490073) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 139101174472877) (lf 7986733143)) (node (node (lf 1220629) (lf 69826975162423) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 3473719) (lf 97318390292621) (lf 97318390292621)) (lf 9445602264933595545776) (lf 6376087579))) (node (node (node (lf 1543577607) (lf 123710025097375) (lf 1543577607) (lf 1543577607)) (node (lf 120407194837147) (lf 69827243663455) (lf 120407194837147) (lf 120407194837147)) (node (lf 16443220149) (lf 3178845) (lf 16443220149) (lf 16443220149)) (lf 129207314800843)) (node (node (lf 1812062219) (lf 136355549855944) (lf 1812062219) (lf 1812062219)) (node (lf 10537345169) (lf 3482023) (lf 10537345169) (lf 10537345169)) (node (lf 4094124059) (lf 3309947) (lf 4094124059) (lf 4094124059)) (lf 132506252353743)) (node (node (lf 43433863553039) (lf 140203773485263) (lf 43433863553039) (lf 43433863553039)) (node (lf 1333096278779019300) (lf 3440927) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 35738356211743) (lf 1777753)) (node (node (lf 954862087519273109) (lf 1144050110474928310) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 61027123585039) (lf 3277119) (lf 61027123585039) (lf 61027123585039)) (lf 117111478853765) (lf 1810525))) (node (node (node (lf 11208417415) (lf 193520556818524) (lf 11208417415) (lf 11208417415)) (node (lf 51131384569877) (lf 140204310257855) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819308727) (lf 3539297) (lf 12819308727) (lf 12819308727)) (lf 13758980293)) (node (node (lf 1155085) (lf 16846282987) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 3490059) (lf 1351717) (lf 1351717)) (node (lf 16845856923) (lf 1277980) (lf 16845856923) (lf 16845856923)) (lf 745559)) (node (node (lf 96217938927759) (lf 2105585) (lf 96217938927759) (lf 96217938927759)) (node (lf 1400875) (lf 3424553) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 66526426767385)) (node (node (lf 100615985504407) (lf 16712130745) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651726) (lf 3211591) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12027736550504854519879) (lf 68725718491165))) (node (node (node (lf 40134925950981) (lf 7852564549) (lf 40134925950981) (lf 40134925950981)) (node (lf 52228882915343) (lf 141304358772929) (lf 52228882915343) (lf 52228882915343)) (node (lf 35737953542185) (lf 3342703) (lf 35737953542185) (lf 35737953542185)) (lf 52232104534031)) (node (node (lf 42334217805837) (lf 138554573144268) (lf 42334217805837) (lf 42334217805837)) (node (lf 98967590600869) (lf 3178773) (lf 98967590600869) (lf 98967590600869)) (lf 68723570810925) (lf 7852433429)) (node (node (lf 9346855575561) (lf 13724918087123332661300) (lf 9346855575561) (lf 9346855575561)) (node (lf 129204227498123) (lf 3408175) (lf 129204227498123) (lf 129204227498123)) (lf 1441187619047702584) (lf 136904298930377)) (node (node (lf 48929945346057) (lf 13946306041455445884986) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607917) (lf 3440973) (lf 132504104607917) (lf 132504104607917)) (lf 1477229061188665412) (lf 121510330736797))))) (node (node (node (node (node (lf 90117) (lf 9298167940976811278492) (lf 90117) (lf 90117)) (node (lf 48932092846089) (lf 140204713140411) (lf 48932092846089) (lf 48932092846089)) (node (lf 8855234388183685070992) (lf 3408207) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1477229061188648968)) (node (node (lf 79790579942186610048679940) (lf 7986864231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 52231030431759) (lf 141304224555201) (lf 52231030431759) (lf 52231030431759)) (node (lf 66524279119897) (lf 3482023) (lf 66524279119897) (lf 66524279119897)) (lf 61029271330831)) (node (node (lf 112709673787531) (lf 1957999) (lf 112709673787531) (lf 112709673787531)) (node (lf 30239724216359) (lf 3326229) (lf 30239724216359) (lf 30239724216359)) (lf 95509714816837451367415836) (lf 14832804037)) (node (node (lf 149534722342920) (lf 139104664330421) (lf 149534722342920) (lf 149534722342920)) (node (lf 1417261) (lf 3195187) (lf 1417261) (lf 1417261)) (lf 175926223011896) (lf 9150593986187843240088))) (node (node (node (lf 4630683653) (lf 69825364418591) (lf 4630683653) (lf 4630683653)) (node (lf 50029725442059) (lf 16980599029) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094074901) (lf 3490135) (lf 4094074901) (lf 4094074901)) (lf 50033081278475)) (node (node (lf 110512261177481) (lf 15503777959) (lf 110512261177481) (lf 110512261177481)) (node (lf 8191210140077751713934) (lf 3260675) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288604825) (lf 3408249) (lf 106115288604825) (lf 106115288604825)) (lf 8191291231262545068174)) (node (node (lf 7527046286980775231620) (lf 69826438094895) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100616656707719) (lf 3277083) (lf 100616656707719) (lf 100616656707719)) (lf 139100905906333) (lf 103367511432038939215052822)) (node (node (lf 46730922074117) (lf 13798705064517816729654) (lf 46730922074117) (lf 46730922074117)) (node (lf 11611185293) (lf 3359035) (lf 11611185293) (lf 11611185293)) (lf 55531042054213) (lf 14967087323))) (node (node (node (lf 4764852231) (lf 140202699579599) (lf 4764852231) (lf 4764852231)) (node (lf 981886983952629915) (lf 69826975096895) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228325431) (lf 3342685) (lf 4228325431) (lf 4228325431)) (lf 51132458688581)) (node (node (lf 5033517067) (lf 8255299691) (lf 5033517067) (lf 5033517067)) (node (lf 15101075613) (lf 3424519) (lf 15101075613) (lf 15101075613)) (node (lf 3959775259) (lf 3441021) (lf 3959775259) (lf 3959775259)) (lf 132506252353741)) (node (node (lf 43432789794823) (lf 131407143362735) (lf 43432789794823) (lf 43432789794823)) (node (lf 11342766245) (lf 3227941) (lf 11342766245) (lf 11342766245)) (lf 34638576082975) (lf 48934106505241)) (node (node (lf 47830836387863) (lf 66528305946681) (lf 47830836387863) (lf 47830836387863)) (node (lf 11142328850567594819598) (lf 3408193) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 116561924366468) (lf 51133398229021))) (node (node (node (lf 13745036271623) (lf 15101321425) (lf 13745036271623) (lf 13745036271623)) (node (lf 10478164998020038606860) (lf 9445881518900173848766) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12282290327) (lf 3309923) (lf 12282290327) (lf 12282290327)) (lf 14027432133)) (node (node (lf 42333143932939) (lf 15772246187) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528894308389) (lf 3326221) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311931) (lf 1572928) (lf 68723839311931) (lf 68723839311931)) (lf 14631485652)) (node (node (lf 113811198697611) (lf 68727597867109) (lf 113811198697611) (lf 113811198697611)) (node (lf 58827831877675) (lf 3244331) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866543) (lf 136904298930391)) (node (node (lf 118208171532423) (lf 16711884985) (lf 118208171532423) (lf 118208171532423)) (node (lf 97318524526737) (lf 3408201) (lf 97318524526737) (lf 97318524526737)) (lf 127007486189767) (lf 123709890977949)))) (node (node (node (node (lf 1138821) (lf 69825498701915) (lf 1138821) (lf 1138821)) (node (lf 84628054252196339615170568) (lf 1135045110511911098) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 483383) (lf 3162451) (lf 483383) (lf 483383)) (lf 14564270279)) (node (node (lf 110510650499207) (lf 7986798631) (lf 110510650499207) (lf 110510650499207)) (node (lf 10551960982613777399822) (lf 141303419248833) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524279021593) (lf 3195253) (lf 66524279021593) (lf 66524279021593)) (lf 12322920488879339945998)) (node (node (lf 95117487743109) (lf 69826572574823) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628540153895) (lf 3277079) (lf 56628540153895) (lf 56628540153895)) (lf 103916399599773) (lf 1761367)) (node (node (lf 11879456911) (lf 2023543) (lf 11879456911) (lf 11879456911)) (node (lf 33538124849165) (lf 3326259) (lf 33538124849165) (lf 33538124849165)) (lf 17248559295) (lf 1794139))) (node (node (node (lf 10000343173) (lf 123710025195727) (lf 10000343173) (lf 10000343173)) (node (lf 50031738707979) (lf 16980598973) (lf 50031738707979) (lf 50031738707979)) (node (lf 7852171285) (lf 3277145) (lf 7852171285) (lf 7852171285)) (lf 12175328513094859710474)) (node (node (lf 7379454317793767399558) (lf 16711999689) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15100797085) (lf 3326211) (lf 15100797085) (lf 15100797085)) (node (lf 7084382990303170461848) (lf 3506553) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8781650092016033906830)) (node (node (lf 25839664226315) (lf 132507192090799) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981128999046) (lf 3391773) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9298010295745849426076) (lf 14967038151)) (node (node (lf 10182981046451145187332) (lf 140204444672183) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 61026049810471) (lf 3522875) (lf 61026049810471) (lf 61026049810471)) (lf 11953940565911115726917) (lf 14967070923))) (node (node (node (lf 79187223900077411688054791) (lf 8265145767599913156766) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33537051025429) (lf 14093884496544902398014) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309031) (lf 3342687) (lf 4228309031) (lf 4228309031)) (lf 1495245658989871172)) (node (node (lf 10403045515) (lf 8255266859) (lf 10403045515) (lf 10403045515)) (node (lf 15101075601) (lf 3178761) (lf 15101075601) (lf 15101075601)) (node (lf 12819341499) (lf 3359103) (lf 12819341499) (lf 12819341499)) (lf 123709085524113)) (node (node (lf 81605370723245044522893318) (lf 24696987758) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11342766217) (lf 3162407) (lf 11342766217) (lf 11342766217)) (lf 69823216672815) (lf 53332287332377)) (node (node (lf 30238650327047) (lf 13872496543863466033208) (lf 30238650327047) (lf 30238650327047)) (node (lf 96218744414351) (lf 3522881) (lf 96218744414351) (lf 96218744414351)) (lf 43435608825863) (lf 53332555767837))) (node (node (node (lf 40133852209159) (lf 9445746397716005191888) (lf 40133852209159) (lf 40133852209159)) (node (lf 14832607389) (lf 141304359002337) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 3539301) (lf 1515577) (lf 1515577)) (lf 14832738501)) (node (node (lf 42332338626565) (lf 16980467917) (lf 42332338626565) (lf 42332338626565)) (node (lf 55528894275589) (lf 3326223) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738221977645) (lf 1835104) (lf 35738221977645) (lf 35738221977645)) (lf 7852466261)) (node (node (lf 113811198828687) (lf 66528306044981) (lf 113811198828687) (lf 113811198828687)) (node (lf 10994736874783114616842) (lf 3375405) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 140200551833759) (lf 136903762043033)) (node (node (lf 963870386017198214) (lf 69827377979483) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 132503030849705) (lf 3539273) (lf 132503030849705) (lf 132503030849705)) (lf 118211393151111) (lf 123709890928845)))) (node (node (node (node (lf 872488965) (lf 53332690001951) (lf 872488965) (lf 872488965)) (node (lf 10268876937) (lf 68727732084797) (lf 10268876937) (lf 10268876937)) (node (lf 1532087) (lf 3293523) (lf 1532087) (lf 1532087)) (lf 1663051)) (node (node (lf 84122371432581) (lf 2023655) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819095707) (lf 9482770504547611443392) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 3342709) (lf 101717107875993) (lf 101717107875993)) (lf 113813078204559)) (node (node (lf 112711552868493) (lf 69826572574767) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628003266567) (lf 3408153) (lf 56628003266567) (lf 56628003266567)) (lf 106115557138589) (lf 5973401623)) (node (node (lf 11879456905) (lf 66528440279127) (lf 11879456905) (lf 11879456905)) (node (lf 1351112876580225036) (lf 3359031) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 12953526449) (lf 6241869851))) (node (node (node (lf 7231862348606289805445) (lf 140202833862871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404369013426501148682) (lf 9445872513900345000124) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622741) (lf 3473755) (lf 12416622741) (lf 12416622741)) (lf 129206509478091)) (node (node (lf 1812045835) (lf 16712081577) (lf 1812045835) (lf 1812045835)) (node (lf 12953313425) (lf 3416479) (lf 12953313425) (lf 12953313425)) (node (lf 1531963) (lf 3219847) (lf 1531963) (lf 1531963)) (lf 123709085573321)) (node (node (lf 43431850270727) (lf 140203907735759) (lf 43431850270727) (lf 43431850270727)) (node (lf 22542605918217) (lf 3522845) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244511) (lf 14430036119)) (node (node (lf 99516339626117) (lf 140204310192311) (lf 99516339626117) (lf 99516339626117)) (node (lf 34637770711055) (lf 3326269) (lf 34637770711055) (lf 34637770711055)) (lf 11953940565911115702276) (lf 14698504347))) (node (node (node (lf 10134610055) (lf 1585320401457348696) (lf 10134610055) (lf 10134610055)) (node (lf 51131384569883) (lf 140204578889919) (lf 51131384569883) (lf 51131384569883)) (node (lf 7986405415) (lf 3473761) (lf 7986405415) (lf 7986405415)) (lf 12249052438445024641036)) (node (node (lf 13624369291) (lf 2056427) (lf 13624369291) (lf 13624369291)) (node (lf 1008911880251736208) (lf 3358987) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 16845889723) (lf 3506559) (lf 16845889723) (lf 16845889723)) (lf 8855446076609772716176)) (node (node (lf 87420906365063) (lf 24696987758) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416589993) (lf 3326247) (lf 12416589993) (lf 12416589993)) (lf 106115691405487) (lf 66526963769417)) (node (node (lf 10256777044238889312262) (lf 136905775554777) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7010555477762724118670) (lf 3260741) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 56630687948871) (lf 68725718556749))) (node (node (node (lf 40133315338245) (lf 194620672491620) (lf 40133315338245) (lf 40133315338245)) (node (lf 34636696870935) (lf 141304358969537) (lf 34636696870935) (lf 34636696870935)) (node (lf 31339772715033) (lf 3457387) (lf 31339772715033) (lf 31339772715033)) (lf 1695823)) (node (node (lf 24740957888517) (lf 16980517037) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773348927599370608644) (lf 3457297) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 68723839311917) (lf 2080894) (lf 68723839311917) (lf 68723839311917)) (lf 6241820693)) (node (node (lf 7600842271574581174406) (lf 68727329169461) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218878664843) (lf 3506477) (lf 96218878664843) (lf 96218878664843)) (lf 9371806279240076607646) (lf 136903762026697)) (node (node (lf 31337759301653) (lf 68727731871803) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 3342667) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 123709890863261)))) (node (node (node (node (lf 1409392645) (lf 52232909873183) (lf 1409392645) (lf 1409392645)) (node (lf 17044376608779) (lf 14020088513050675216444) (lf 17044376608779) (lf 17044376608779)) (node (lf 3825639461) (lf 3359063) (lf 3825639461) (lf 3825639461)) (lf 58829979623499)) (node (node (lf 110511187370117) (lf 16040911047) (lf 110511187370117) (lf 110511187370117)) (node (lf 14966579351) (lf 3195139) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184565) (lf 3252619) (lf 136902151184565) (lf 136902151184565)) (lf 131406606491847)) (node (node (lf 112711552966797) (lf 61030076637231) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109417990) (lf 3522841) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 139101174472861) (lf 6376054807)) (node (node (lf 15944596496389) (lf 69826975031351) (lf 15944596496389) (lf 15944596496389)) (node (lf 11611234469) (lf 3506487) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 8255135819))) (node (node (node (lf 2617319431) (lf 140202833862815) (lf 2617319431) (lf 2617319431)) (node (lf 120407060603019) (lf 69827243663423) (lf 120407060603019) (lf 120407060603019)) (node (lf 16443154597) (lf 3195229) (lf 16443154597) (lf 16443154597)) (lf 129206509461643)) (node (node (lf 2885804043) (lf 136355549855912) (lf 2885804043) (lf 2885804043)) (node (lf 12953297049) (lf 3514795) (lf 12953297049) (lf 12953297049)) (node (lf 8254890043) (lf 3342715) (lf 8254890043) (lf 8254890043)) (lf 123709085573265)) (node (node (lf 25840603750411) (lf 140203773485231) (lf 25840603750411) (lf 25840603750411)) (node (lf 1333088032240467976) (lf 3473695) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 69823350956087) (lf 53332287348809)) (node (node (lf 954862087519248516) (lf 2039929) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11142112669538808283150) (lf 3309887) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 117111747289221) (lf 53332555817037))) (node (node (node (lf 13355901063) (lf 193520556818520) (lf 13355901063) (lf 13355901063)) (node (lf 51131384569869) (lf 9445881521099734106334) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416639143) (lf 3162467) (lf 12416639143) (lf 12416639143)) (lf 112713566560397)) (node (node (lf 15944059559947) (lf 16040943819) (lf 15944059559947) (lf 15944059559947)) (node (lf 29140078370853) (lf 3522827) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150619963546) (lf 1294366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 185823505596500)) (node (node (lf 113810124972175) (lf 1974481) (lf 113810124972175) (lf 113810124972175)) (node (lf 32438747504683) (lf 3457321) (lf 32438747504683) (lf 32438747504683)) (lf 106115691307167) (lf 103972048137830297584173128)) (node (node (lf 118208171548823) (lf 16712114393) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715618958) (lf 3260743) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12027736546106405347334) (lf 105180088500219139439820828))) (node (node (node (lf 22541666230281) (lf 7852564517) (lf 22541666230281) (lf 22541666230281)) (node (lf 52231030431771) (lf 141304224751841) (lf 52231030431771) (lf 52231030431771)) (node (lf 35737953542169) (lf 3375473) (lf 35737953542169) (lf 35737953542169)) (lf 61028197556239)) (node (node (lf 81000833945388945089052676) (lf 138554573144236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94569275629700) (lf 3195157) (lf 94569275629700) (lf 94569275629700)) (lf 68723570810909) (lf 102762974726248130400518164)) (node (node (lf 1224988445433233416) (lf 13724936101521842143284) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816082649227) (lf 3457327) (lf 102816082649227) (lf 102816082649227)) (lf 1441187619047702584) (lf 123709622395033)) (node (node (lf 48932092846103) (lf 13946297033705294348346) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030833297) (lf 3457357) (lf 132503030833297) (lf 132503030833297)) (lf 12101460469257547055112) (lf 139103053717661))))) (node (node (node (node (node (lf 90119) (lf 9298167940976408625308) (lf 90119) (lf 90119)) (node (lf 10330428896601853558792) (lf 139105067163835) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827363070096) (lf 3457359) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119310502125765)) (node (node (lf 79791760605869319544422404) (lf 7449927751) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10551816850382935736334) (lf 141303956250849) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35737953443865) (lf 3506545) (lf 35737953443865) (lf 35737953443865)) (lf 12322920488879339946054)) (node (node (lf 95118293049483) (lf 69826572574827) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841275035655) (lf 3162391) (lf 25841275035655) (lf 25841275035655)) (lf 106115557187757) (lf 16443482325)) (node (node (lf 149534722326536) (lf 138555110105300) (lf 149534722326536) (lf 149534722326536)) (node (lf 33538124898341) (lf 3227955) (lf 33538124898341) (lf 33538124898341)) (lf 12953575613) (lf 9150562459341049888920))) (node (node (node (lf 4630814725) (lf 69825364353055) (lf 4630814725) (lf 4630814725)) (node (lf 32437673615371) (lf 139105067245789) (lf 32437673615371) (lf 32437673615371)) (node (lf 7852236853) (lf 3539287) (lf 7852236853) (lf 7852236853)) (lf 58829174300683)) (node (node (lf 110512261243017) (lf 16712081639) (lf 110512261243017) (lf 110512261243017)) (node (lf 10671595673) (lf 3285391) (lf 10671595673) (lf 10671595673)) (node (lf 136902151184553) (lf 3424633) (lf 136902151184553) (lf 136902151184553)) (lf 8781587041621250719886)) (node (node (lf 7527046286980976582788) (lf 110621361574202983892762670) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005875314855) (lf 3293467) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 14967054551)) (node (node (lf 46731190509573) (lf 13798732086115580952630) (lf 46731190509573) (lf 46731190509573)) (node (lf 6936768500368374268044) (lf 3391803) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 46734143692805) (lf 14832853195))) (node (node (node (lf 2617434119) (lf 122609976598687) (lf 2617434119) (lf 2617434119)) (node (lf 981886983952621706) (lf 69826438225983) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3825655847) (lf 3244383) (lf 3825655847) (lf 3825655847)) (lf 42336231399437)) (node (node (lf 80396297311661228071944203) (lf 7449960523) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953264273) (lf 3457287) (lf 12953264273) (lf 12953264273)) (node (lf 8254873643) (lf 3473789) (lf 8254873643) (lf 8254873643)) (lf 123709085556881)) (node (node (lf 43433863536647) (lf 140203773255855) (lf 43433863536647) (lf 43433863536647)) (node (lf 97318121824393) (lf 3260709) (lf 97318121824393) (lf 97318121824393)) (lf 69823216705583) (lf 66526426882073)) (node (node (lf 30238247673863) (lf 1693419988264583256) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015240155279) (lf 3440961) (lf 105015240155279) (lf 105015240155279)) (lf 1630279) (lf 68725718605853))) (node (node (node (lf 22541129293831) (lf 15101305049) (lf 22541129293831) (lf 22541129293831)) (node (lf 10478164998020038557708) (lf 9408965512754617893054) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16577388711) (lf 3342691) (lf 16577388711) (lf 16577388711)) (lf 14832771277)) (node (node (lf 42334217674763) (lf 16980517099) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528088969221) (lf 3211535) (lf 55528088969221) (lf 55528088969221)) (node (lf 33539064438813) (lf 1638472) (lf 33539064438813) (lf 33539064438813)) (lf 1744981)) (node (node (lf 96217938911367) (lf 68727597867093) (lf 96217938911367) (lf 96217938911367)) (node (lf 58826892337163) (lf 3260715) (lf 58826892337163) (lf 58826892337163)) (lf 140200551866527) (lf 123709622509721)) (node (node (lf 819742003801809030) (lf 9445854497302812229816) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132503030849709) (lf 3424585) (lf 132503030849709) (lf 132503030849709)) (lf 113812943986823) (lf 139103053766861)))) (node (node (node (node (lf 1138823) (lf 53332690034719) (lf 1138823) (lf 1138823)) (node (lf 10330573028832560988168) (lf 1144052309766652090) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 168229171806260) (lf 3195219) (lf 168229171806260) (lf 168229171806260)) (lf 13490512009)) (node (node (lf 92919001325703) (lf 6912794663) (lf 92919001325703) (lf 92919001325703)) (node (lf 10551960982613777367054) (lf 9482770506747171700960) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94300641405253634983526424) (lf 3228021) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 12322920488879339913230)) (node (node (lf 112709673787525) (lf 62129856897103) (lf 112709673787525) (lf 112709673787525)) (node (lf 56627600613383) (lf 3293463) (lf 56627600613383) (lf 56627600613383)) (lf 139100906021037) (lf 6376071255)) (node (node (lf 9731940489) (lf 69827109511271) (lf 9731940489) (lf 9731940489)) (node (lf 11068316684945203691532) (lf 3424565) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12953559225) (lf 6376104027))) (node (node (node (lf 10000375941) (lf 140202833862875) (lf 10000375941) (lf 10000375941)) (node (lf 10404224882845128286218) (lf 17249050813) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 93091568025198314593222676) (lf 3342681) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12175328519691929477130)) (node (node (lf 7379454317793767399556) (lf 16711999657) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10671562897) (lf 3350935) (lf 10671562897) (lf 10671562897)) (node (lf 9150449853405433594024) (lf 3539321) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 114912858317001)) (node (node (lf 43431850270731) (lf 140203907735783) (lf 43431850270731) (lf 43431850270731)) (node (lf 1035927981531652230) (lf 3440925) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9298023808193998979228) (lf 16577716439)) (node (node (lf 10182981059645284720644) (lf 136905775308983) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34637770743823) (lf 3178813) (lf 34637770743823) (lf 34637770743823)) (lf 11953868503918762827780) (lf 16846151899))) (node (node (node (lf 9597689991) (lf 9371954918371161194654) (lf 9597689991) (lf 9597689991)) (node (lf 51129237069845) (lf 14093884496544365527102) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309015) (lf 3375457) (lf 4228309015) (lf 4228309015)) (lf 12249052438445024641036)) (node (node (lf 11476787339) (lf 7181262891) (lf 11476787339) (lf 11476787339)) (node (lf 864778000343957648) (lf 3227913) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 16845873339) (lf 3383707) (lf 16845873339) (lf 16845873339)) (lf 132506252353681)) (node (node (lf 87420906365067) (lf 24696987758) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879653541) (lf 3211559) (lf 11879653541) (lf 11879653541)) (lf 69823216672799) (lf 66526426865737)) (node (node (lf 47830836371463) (lf 1693419988264353848) (lf 47830836371463) (lf 47830836371463)) (node (lf 131403384971407) (lf 3547567) (lf 131403384971407) (lf 131403384971407)) (lf 56630687899719) (lf 68725987057741))) (node (node (node (lf 40134925950983) (lf 843877) (lf 40134925950983) (lf 40134925950983)) (node (lf 8117414155484147122316) (lf 141304359002305) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953558569) (lf 3359079) (lf 35737953558569) (lf 35737953558569)) (lf 121509793800333)) (node (node (lf 24740957921293) (lf 16980467885) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773132750418941878276) (lf 3375377) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 35738221977629) (lf 1966192) (lf 35738221977629) (lf 35738221977629)) (lf 5973385237)) (node (node (lf 6420178585566483398790) (lf 66528305913909) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 10994736881380184383498) (lf 3391789) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140200551768223) (lf 123709622493385)) (node (node (lf 963870386419851398) (lf 69827377979451) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106114751783057) (lf 3244363) (lf 106114751783057) (lf 106114751783057)) (lf 127007486173319) (lf 139103322218709)))) (node (node (node (node (lf 1409359877) (lf 69825498701903) (lf 1409359877) (lf 1409359877)) (node (lf 14563877001) (lf 68727329235005) (lf 14563877001) (lf 14563877001)) (node (lf 12483739828) (lf 3342675) (lf 12483739828) (lf 12483739828)) (lf 50033081294923)) (node (node (lf 92918464454789) (lf 1892551) (lf 92918464454789) (lf 92918464454789)) (node (lf 14966579355) (lf 9482761497348356702400) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 3162487) (lf 136901614297257) (lf 136901614297257)) (lf 131406606491851)) (node (node (lf 95118293049477) (lf 62129856700463) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628540137479) (lf 3424537) (lf 56628540137479) (lf 56628540137479)) (lf 139101174472885) (lf 52232775720983)) (node (node (lf 14026940553) (lf 66528440148023) (lf 14026940553) (lf 14026940553)) (node (lf 11068316684945203691532) (lf 3408183) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 17248559289) (lf 6376087627))) (node (node (node (lf 1105927) (lf 123710025162911) (lf 1105927) (lf 1105927)) (node (lf 87421711769739) (lf 2089087) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058213) (lf 3490139) (lf 12685058213) (lf 12685058213)) (lf 113813212455051)) (node (node (lf 2885787659) (lf 16174882985) (lf 2885787659) (lf 2885787659)) (node (lf 15100797073) (lf 3424517) (lf 15100797073) (lf 15100797073)) (node (lf 4228358203) (lf 3244411) (lf 4228358203) (lf 4228358203)) (lf 132505178595529)) (node (node (lf 25840603766799) (lf 140203907735727) (lf 25840603766799) (lf 25840603766799)) (node (lf 31338833158153) (lf 3359007) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956091) (lf 16577650839)) (node (node (lf 810733705035423876) (lf 1144050661371723958) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 61027123585063) (lf 3211583) (lf 61027123585063) (lf 61027123585063)) (lf 117111747322053) (lf 16846119067))) (node (node (node (lf 11208351879) (lf 1585320401457348696) (lf 11208351879) (lf 11208351879)) (node (lf 33537050976269) (lf 140204578824415) (lf 33537050976269) (lf 33537050976269)) (node (lf 7986405399) (lf 3490145) (lf 7986405399) (lf 7986405399)) (lf 1495245658989821964)) (node (node (lf 13624500363) (lf 1925323) (lf 13624500363) (lf 13624500363)) (node (lf 1008911880251703440) (lf 3391755) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12550758555) (lf 1179664) (lf 12550758555) (lf 12550758555)) (lf 712789)) (node (node (lf 96216999387271) (lf 3014769) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524425) (lf 3375401) (lf 12416524425) (lf 12416524425)) (lf 140200686117051) (lf 53332287234073)) (node (node (lf 10256777044239291965446) (lf 136905775554745) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8781505959783715651750) (lf 3293509) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834057990151) (lf 51132995575837))) (node (node (node (lf 22541666164741) (lf 1925351) (lf 22541666164741) (lf 22541666164741)) (node (lf 52228882915351) (lf 141304358904033) (lf 52228882915351) (lf 52228882915351)) (node (lf 66524279136297) (lf 3244399) (lf 66524279136297) (lf 66524279136297)) (lf 61028197556295)) (node (node (lf 42333143932933) (lf 16174915757) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413531813) (lf 3490065) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 7852433477)) (node (node (lf 7600842271574514024582) (lf 64328208916533) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129204361732267) (lf 3522861) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 119311307448473)) (node (node (lf 48929945346069) (lf 69827243630683) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318390276241) (lf 3375437) (lf 97318390276241) (lf 97318390276241)) (lf 48933166964805) (lf 139103322218653)))) (node (node (node (node (lf 2483134469) (lf 69825364451359) (lf 2483134469) (lf 2483134469)) (node (lf 32437673631771) (lf 1711436586065559612) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639445) (lf 3408215) (lf 3825639445) (lf 3825639445)) (lf 50032947060747)) (node (node (lf 110512261111941) (lf 16040911015) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819095695) (lf 3219847) (lf 12819095695) (lf 12819095695)) (node (lf 101716973658265) (lf 3277175) (lf 101716973658265) (lf 101716973658265)) (lf 122609439662223)) (node (node (lf 6346382602072256233604) (lf 69826438291535) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617059377319) (lf 3162395) (lf 100617059377319) (lf 100617059377319)) (lf 103915996946589) (lf 7986667591)) (node (node (lf 29139004497941) (lf 65427854778423) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 3522871) (lf 12684992683) (lf 12684992683)) (lf 46734412161093) (lf 6107521051))) (node (node (node (lf 4764803079) (lf 140202699612367) (lf 4764803079) (lf 4764803079)) (node (lf 120409073885339) (lf 69827243532351) (lf 120409073885339) (lf 120409073885339)) (node (lf 16443154581) (lf 3244381) (lf 16443154581) (lf 16443154581)) (lf 1053962173263995018)) (node (node (lf 5033287691) (lf 131956832010408) (lf 5033287691) (lf 5033287691)) (node (lf 15100780697) (lf 3547567) (lf 15100780697) (lf 15100780697)) (node (lf 4228341803) (lf 3375485) (lf 4228341803) (lf 4228341803)) (lf 132505178595473)) (node (node (lf 43432789794827) (lf 131407411798191) (lf 43432789794827) (lf 43432789794827)) (node (lf 1333096278779019272) (lf 3490079) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 35738356146207) (lf 66526963769431)) (node (node (lf 1237015) (lf 66528440393817) (lf 1237015) (lf 1237015)) (node (lf 11142328850567594852390) (lf 3326271) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 116561924391109) (lf 68725987057755))) (node (node (node (lf 13356032135) (lf 193520556802136) (lf 13356032135) (lf 13356032135)) (node (lf 10478020865789331144716) (lf 9445881521099734106302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292327) (lf 3195235) (lf 12819292327) (lf 12819292327)) (lf 14832738507)) (node (node (lf 24740152582155) (lf 16040943787) (lf 24740152582155) (lf 24740152582155)) (node (lf 24741763391493) (lf 3178765) (lf 24741763391493) (lf 24741763391493)) (node (lf 1548349) (lf 1376296) (lf 1548349) (lf 1548349)) (lf 1761493)) (node (node (lf 113811198713999) (lf 1974449) (lf 113811198713999) (lf 113811198713999)) (node (lf 25841543503883) (lf 3506473) (lf 25841543503883) (lf 25841543503883)) (lf 140200686117039) (lf 103971162662587912732344344)) (node (node (lf 118207768879239) (lf 16712114361) (lf 118207768879239) (lf 118207768879239)) (node (lf 8781505959233624260750) (lf 3293511) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12027736550504451858438) (lf 105181121517887267174711324))) (node (node (node (lf 40133852274697) (lf 6778560549) (lf 40133852274697) (lf 40133852274697)) (node (lf 34636696838159) (lf 141304224751809) (lf 34636696838159) (lf 34636696838159)) (node (lf 66524816023605) (lf 3408241) (lf 66524816023605) (lf 66524816023605)) (lf 61029271330887)) (node (node (lf 81000834017446539126980612) (lf 131957100478636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 98967322140804) (lf 3227925) (lf 98967322140804) (lf 98967322140804)) (lf 68723570745373) (lf 14832836821)) (node (node (lf 1224988445433233416) (lf 139104933028053) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129205167055019) (lf 3506479) (lf 129205167055019) (lf 129205167055019)) (lf 1441187619047702584) (lf 136904298930329)) (node (node (lf 31337759285257) (lf 13946306040904549089338) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751733905) (lf 3490125) (lf 106114751733905) (lf 106114751733905)) (lf 1477220814650114056) (lf 139103053652125))))) (node (node (node (node (node (lf 141837671120900) (lf 1826911) (lf 141837671120900) (lf 141837671120900)) (node (lf 10330573011789929414664) (lf 140204578791643) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 450613) (lf 3490127) (lf 450613) (lf 450613)) (lf 13490512069)) (node (node (lf 84122371432583) (lf 7449927719) (lf 84122371432583) (lf 84122371432583)) (node (lf 10551960965571011592206) (lf 141303956250817) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524816023593) (lf 3539313) (lf 66524816023593) (lf 66524816023593)) (lf 12322848423038629232654)) (node (node (lf 112710479093899) (lf 62129856929871) (lf 112710479093899) (lf 112710479093899)) (node (lf 56628003282983) (lf 3211543) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187741) (lf 14832803989)) (node (node (lf 9731956877) (lf 138555110105268) (lf 9731956877) (lf 9731956877)) (node (lf 24741897609229) (lf 3277107) (lf 24741897609229) (lf 24741897609229)) (lf 12953575609) (lf 9150593986187843141784))) (node (node (node (lf 78582687194285503361908741) (lf 105785658228184424664186958) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 50029859659787) (lf 139105067245757) (lf 50029859659787) (lf 50029859659787)) (node (lf 3557072917) (lf 3178841) (lf 3557072917) (lf 3557072917)) (lf 58829979607051)) (node (node (lf 6198790635083801870468) (lf 16175128777) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10671595665) (lf 3293443) (lf 10671595665) (lf 10671595665)) (node (lf 136902151184537) (lf 3449251) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297806)) (node (node (lf 1171471) (lf 140203907735787) (lf 1171471) (lf 1171471)) (node (lf 127004935774343) (lf 3326235) (lf 127004935774343) (lf 127004935774343)) (lf 9298023808194401697948) (lf 14564384967)) (node (node (lf 46732801187861) (lf 140204444672231) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 3473723) (lf 1433647) (lf 1433647)) (lf 55530236715013) (lf 16846135515))) (node (node (node (lf 4764917767) (lf 140202699579551) (lf 4764917767) (lf 4764917767)) (node (lf 1286173) (lf 14093884496544902529118) (lf 1286173) (lf 1286173)) (node (lf 3825655831) (lf 3293535) (lf 3825655831) (lf 3825655831)) (lf 51132458688525)) (node (node (lf 9597722763) (lf 7449960491) (lf 9597722763) (lf 9597722763)) (node (lf 15100747921) (lf 3490055) (lf 15100747921) (lf 15100747921)) (node (lf 8254873627) (lf 3506557) (lf 8254873627) (lf 8254873627)) (lf 132505178579089)) (node (node (lf 43433863667727) (lf 9372026984762366017742) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653543) (lf 3309861) (lf 11879653543) (lf 11879653543)) (lf 69823216705567) (lf 53332287332425)) (node (node (lf 47830433718279) (lf 1693419988264583224) (lf 47830433718279) (lf 47830433718279)) (node (lf 131404458762415) (lf 3473729) (lf 131404458762415) (lf 131404458762415)) (lf 47834058006599) (lf 53332555767885))) (node (node (node (lf 40133315338247) (lf 17248821469) (lf 40133315338247) (lf 40133315338247)) (node (lf 10537361549) (lf 141304359002361) (lf 10537361549) (lf 10537361549)) (node (lf 16577388695) (lf 3391845) (lf 16577388695) (lf 16577388695)) (lf 121510062301325)) (node (node (lf 15944059559941) (lf 16175161549) (lf 15944059559941) (lf 15944059559941)) (node (lf 55528894341157) (lf 3244303) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 1671244) (lf 68723570860077) (lf 68723570860077)) (lf 6241853525)) (node (node (lf 113810124955783) (lf 68727597867061) (lf 113810124955783) (lf 113810124955783)) (node (lf 32438747488267) (lf 3309867) (lf 32438747488267) (lf 32438747488267)) (lf 105015642808479) (lf 136903762043081)) (node (node (lf 963857191877664902) (lf 2056315) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106114751783081) (lf 3457353) (lf 106114751783081) (lf 106114751783081)) (lf 118210990497927) (lf 121510733389981)))) (node (node (node (node (lf 9262121092) (lf 53332690001999) (lf 9262121092) (lf 9262121092)) (node (lf 10330573028832560971784) (lf 2072701) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1499317) (lf 3227987) (lf 1499317) (lf 1499317)) (lf 14027399305)) (node (node (lf 110511187370119) (lf 13208400242012120989734) (lf 110511187370119) (lf 110511187370119)) (node (lf 10671579287) (lf 9482770506747171700928) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719529) (lf 3277173) (lf 106115288719529) (lf 106115288719529)) (lf 122609573945487)) (node (node (lf 95118293082253) (lf 62129856897071) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239724199943) (lf 3326231) (lf 30239724199943) (lf 30239724199943)) (lf 139100906021021) (lf 5973401671)) (node (node (lf 11879456909) (lf 69827109511255) (lf 11879456909) (lf 11879456909)) (node (lf 1351112876580225060) (lf 3473717) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 12953559217) (lf 6241869899))) (node (node (node (lf 11074117765) (lf 123710025195679) (lf 11074117765) (lf 11074117765)) (node (lf 10404368998033204142090) (lf 16980549853) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685090997) (lf 3359067) (lf 12685090997) (lf 12685090997)) (lf 12175328519692063694858)) (node (node (lf 1138699) (lf 15503794345) (lf 1138699) (lf 1138699)) (node (lf 12953313433) (lf 3375365) (lf 12953313433) (lf 12953313433)) (node (lf 9150449853405433495704) (lf 3162491) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085573325)) (node (node (lf 17043571204103) (lf 132507192058063) (lf 17043571204103) (lf 17043571204103)) (node (lf 1384489) (lf 3473693) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 14967038103)) (node (node (lf 10182981059645553156100) (lf 140204310323415) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 61027123585067) (lf 3244349) (lf 61027123585067) (lf 61027123585067)) (lf 11953940561512800755716) (lf 14967070875))) (node (node (node (lf 11208302727) (lf 1843297) (lf 11208302727) (lf 11208302727)) (node (lf 33537051025421) (lf 14093884494345342271550) (lf 33537051025421) (lf 33537051025421)) (node (lf 7986470967) (lf 3408225) (lf 7986470967) (lf 7986470967)) (lf 1495237412451287052)) (node (node (lf 13624270987) (lf 13355992209000575352874) (lf 13624270987) (lf 13624270987)) (node (lf 1008893188419813520) (lf 3260681) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12819325099) (lf 3408255) (lf 12819325099) (lf 12819325099)) (lf 8855446076609906966728)) (node (node (lf 96216999387275) (lf 24696987758) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416524453) (lf 3260711) (lf 12416524453) (lf 12416524453)) (lf 69823216607263) (lf 48933972287513)) (node (node (lf 47832447049751) (lf 1693419988130136120) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015105872015) (lf 3178821) (lf 105015105872015) (lf 105015105872015)) (lf 47833655336967) (lf 53332555702301))) (node (node (node (lf 13745036271621) (lf 876645) (lf 13745036271621) (lf 13745036271621)) (node (lf 1302559) (lf 141304358969585) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 3457383) (lf 35737953558553) (lf 35737953558553)) (lf 13758931085)) (node (node (lf 42333143965709) (lf 15772262573) (lf 42333143965709) (lf 42333143965709)) (node (lf 10773348923201055662084) (lf 3408145) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 68723839311925) (lf 2031736) (lf 68723839311925) (lf 68723839311925)) (lf 6241820741)) (node (node (lf 7600770206283894702214) (lf 68727329300565) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 10994736881380318601226) (lf 3440941) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 7084410014100092207262) (lf 136904298930389)) (node (node (lf 1253401) (lf 68727732002907) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 3260747) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575462789254) (lf 123709890928797)))) (node (node (node (node (lf 2483101701) (lf 53332689936415) (lf 2483101701) (lf 2483101701)) (node (lf 7969822186296669536392) (lf 1711436586065756252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 3391829) (lf 1482805) (lf 1482805)) (lf 58829174317131)) (node (node (lf 110510650499205) (lf 1892519) (lf 110510650499205) (lf 110510650499205)) (node (lf 10671546511) (lf 3162371) (lf 10671546511) (lf 10671546511)) (node (lf 136901614297241) (lf 3211639) (lf 136901614297241) (lf 136901614297241)) (lf 122609439694991)) (node (node (lf 112710479093893) (lf 69826438324303) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109426215) (lf 3473689) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 106115557073053) (lf 6376054855)) (node (node (lf 7674638247921714299016) (lf 69826975162455) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1351112876580175884) (lf 3424567) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 17248559281) (lf 8255168603))) (node (node (node (lf 1006706695) (lf 140202833862863) (lf 1006706695) (lf 1006706695)) (node (lf 102815008792731) (lf 69827243729007) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058197) (lf 3539291) (lf 12685058197) (lf 12685058197)) (lf 129206375243915)) (node (node (lf 5033271307) (lf 16711753897) (lf 5033271307) (lf 5033271307)) (node (lf 15101075615) (lf 3449251) (lf 15101075615) (lf 15101075615)) (node (lf 4094124075) (lf 3277179) (lf 4094124075) (lf 4094124075)) (lf 114912858284177)) (node (node (lf 43432789811215) (lf 132507191861423) (lf 43432789811215) (lf 43432789811215)) (node (lf 10920724715757726105608) (lf 3408159) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356211759) (lf 9076798002144061472918)) (node (node (lf 954848893111279748) (lf 1117028512710705334) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 61026049777679) (lf 3244351) (lf 61026049777679) (lf 61026049777679)) (lf 112713432342661) (lf 9224371956933029609626))) (node (node (node (lf 13355835527) (lf 1585320401457348696) (lf 13355835527) (lf 13355835527)) (node (lf 51129237020685) (lf 140204578693311) (lf 51129237020685) (lf 51129237020685)) (node (lf 93696104730989123407757334) (lf 3514795) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14027432139)) (node (node (lf 7453250302387237781643) (lf 1925291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1008911880117485712) (lf 3457291) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 16845856939) (lf 1245208) (lf 16845856939) (lf 16845856939)) (lf 745557)) (node (node (lf 113809185431687) (lf 1974511) (lf 113809185431687) (lf 113809185431687)) (node (lf 6789194545579406164104) (lf 3408169) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 66526963769369)) (node (node (lf 87421443301511) (lf 16712130777) (lf 87421443301511) (lf 87421443301511)) (node (lf 8781442908838841073806) (lf 3342661) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 56630151012359) (lf 68725718556701))) (node (node (node (lf 40133852209157) (lf 1917158) (lf 40133852209157) (lf 40133852209157)) (node (lf 34636696870927) (lf 141304358904001) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279136281) (lf 3285391) (lf 66524279136281) (lf 66524279136281)) (lf 61029271330891)) (node (node (lf 42334217674757) (lf 16980222125) (lf 42334217674757) (lf 42334217674757)) (node (lf 95119098552453) (lf 3522833) (lf 95119098552453) (lf 95119098552453)) (lf 33538661785629) (lf 5704818709)) (node (node (lf 1187857) (lf 13724936103172250566708) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 3359023) (lf 129205167038635) (lf 129205167038635)) (lf 35738356260921) (lf 136903762026649)) (node (node (lf 31337759301641) (lf 69827243630651) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751766673) (lf 3391821) (lf 106114751766673) (lf 106114751766673)) (lf 48933166948361) (lf 139103053717709)))) (node (node (node (node (lf 4630618117) (lf 69825364418639) (lf 4630618117) (lf 4630618117)) (node (lf 50029859676187) (lf 14020088513050675216444) (lf 50029859676187) (lf 50029859676187)) (node (lf 7852204085) (lf 3424599) (lf 7852204085) (lf 7852204085)) (lf 58829040082955)) (node (node (lf 92919001391241) (lf 16577781959) (lf 92919001391241) (lf 92919001391241)) (node (lf 14966579343) (lf 3227907) (lf 14966579343) (lf 14966579343)) (node (lf 136901614280873) (lf 3309943) (lf 136901614280873) (lf 136901614280873)) (lf 131405532684431)) (node (node (lf 7526974222789667537028) (lf 69826438291503) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218610196615) (lf 3195163) (lf 96218610196615) (lf 96218610196615)) (lf 139100905971885) (lf 5839052823)) (node (node (lf 46731190542357) (lf 13798732086666477748310) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 3178809) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 8255135771))) (node (node (node (lf 1543626759) (lf 122610245034143) (lf 1543626759) (lf 1543626759)) (node (lf 102815008776331) (lf 69826975227999) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424645268) (lf 3277149) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1053962173398212746)) (node (node (lf 2885902347) (lf 136354878521512) (lf 2885902347) (lf 2885902347)) (node (lf 12953297041) (lf 3358983) (lf 12953297041) (lf 12953297041)) (node (lf 4228341787) (lf 3391869) (lf 4228341787) (lf 4228341787)) (lf 123709085556937)) (node (node (lf 43433863536651) (lf 140203773452495) (lf 43433863536651) (lf 43433863536651)) (node (lf 1333096278779002888) (lf 3522847) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 69823350956079) (lf 53332287348761)) (node (node (lf 17044108140551) (lf 66528440393785) (lf 17044108140551) (lf 17044108140551)) (node (lf 11142328842320922066958) (lf 3350935) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 112163609419908) (lf 53332555816989))) (node (node (node (lf 7305658333200028598407) (lf 15101321437) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10478164980977407000588) (lf 9445881521099733975230) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292311) (lf 3228003) (lf 12819292311) (lf 12819292311)) (lf 121509793849485)) (node (node (lf 42332338626571) (lf 16846250187) (lf 42332338626571) (lf 42332338626571)) (node (lf 55528357437477) (lf 3195149) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026797) (lf 1409068) (lf 35738222026797) (lf 35738222026797)) (lf 1794261)) (node (node (lf 96217938911371) (lf 17248952497) (lf 96217938911371) (lf 96217938911371)) (node (lf 58827026571307) (lf 3522857) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117023) (lf 103972048106303450790821912)) (node (node (lf 118209782161559) (lf 17249018073) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524526761) (lf 3342663) (lf 97318524526761) (lf 97318524526761)) (lf 12027736550504854511622) (lf 123709890977997))) (node (node (node (lf 40134926016521) (lf 1603345245796859940) (lf 40134926016521) (lf 40134926016521)) (node (lf 52228882882575) (lf 141304224686305) (lf 52228882882575) (lf 52228882882575)) (node (lf 31339638497305) (lf 3441009) (lf 31339638497305) (lf 31339638497305)) (lf 52232104501263)) (node (node (lf 81000834017453136196747268) (lf 138554170245292) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 98967590576260) (lf 3277077) (lf 98967590576260) (lf 98967590576260)) (lf 95507501207548606221221916) (lf 16443449557)) (node (node (lf 1224988445433233416) (lf 139104933028021) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1053944578930204810) (lf 3522863) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 175926223028284) (lf 136903761928345)) (node (node (lf 48929945329673) (lf 140204713140459) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030800529) (lf 3539277) (lf 132503030800529) (lf 132503030800529)) (lf 12101460469257547055112) (lf 8265136760400524181660))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x384c2c04eb3803602cc12487b91c7d3ac666e8eaf916e3762756ccdd1d5722dc6724ea99702103271fce3f10ba315455d8bc90b0615fc237847b097e39062068deb97022e1454c8aa115f22c846f54e3f8e96080471f85831816303c5e48a9915422aec57c8b2118aa06bc42c827b1c8137ae6f581ae9d4f1d2c752c6f910ba34ac5104e3f84023a2471f85829d4710ac37c81af15f22a645c08c0b081a08a436d4e71830604bc1388007041a2a5c551841d15322a9457c8b871ce13a8657f8e9f9a6e001a59ecabb167924ce42189330d413a7629c81cb05193a6e42e88590dda20340d58e998db63a5e57c8cb11815395672a85830afe1b5c114841d088606ac74ac40d1d272be4748ccb1170124ae498892b10ed39562c1857f083a12fc72a4e8f814a3372746c8b319b93a2e7458e191c77160c2bf846f08f612fc71d822c9d171d2c100858317862acc65f8e8b081210ac1168a1b16421e7c5508c0f1d113a2e0d78af915322c74716822c9d131cfc3a586da9d0f382c2bf4e858b063a0e70689549d03122473fc7571cfb217473dcc5515762f242c14e798afe39de70581829ceb316472e857c9ce71b6c0d7879f0856286a738c40d1cdf06bc26386f9143539b642e8e6b830639a66298e6799062bca732c1831cc7160c705ce0b15e5398670e885c9cbf15fc72ecabd1795396e0348305041a396619e8e57962e2d6e6418b5a9cab08c46e681a89ca71d5c728ce3510b9393e54c8c0b0db5393669588589ab331546ac8a1c9c9725446f48858924f24b44934e498df2273a723cac119962932722cccd16ed390e04a800e9c83102420e82310afa38fe4068e3d9796216455e8c589c77103471ccb211c3f326c5c24dcf8afa387c5e18ab3197e28746e78a209c4b389450e4e3790b238d66f489549c67320c6404e31841a38be7028c509c5b131c50e4e2b99d224cc6764e29883a10ac713ca211c4b32fc5598e239786160a285c51d0a161052710c42b1441387e20e842b0afa37745104a6f94de33ba6e7c79f1b9d387662a8abb179215fa70dc4890eae15f470ccbc91576315442e4e178afa385642b8e139792384662b8c549c1f25542bf8e0d9902382e6418bc69c130834703cbc51c0b329c58a4e038df22884700ccbf156637fe5e1857e9bfb20cc52f8a6311b2282a6fdc9550602321c6fcc33d1bef2af45af4df5957a33226f9cccd199537c655c8c8112a937be63e8ded998232fa6f5c6d70461025e04b8ce49bd332046418c529bcf297c6794d2b9a5632fa6f2c7a30dfa1c943714de38126003a493c92710ed37865258a4d1106268a6efcab3197e28826eeccbf19822f0a6edcbc3156632fc50e4dd98c0633926ebc4590829375604f8cdc9ba731f44aa4dd1949a292c48589a29b9f1be411881af1b9b2c746588af89b9713d42bf4dbd93fe28046c589e512fa1b8c43b88951b79372641b894502ba1aec3544dc789ba13c46e2c3a519bd363648189111b1a0f626e1c4f30b0537064d388769b7f25f44bf86e3082a35dc41989a90ad2298a6cbc5631b2d36f64198d8e9b7729744d38d109b4f28046d347ed8fda1f843714db9906636de4d48a5e9b5336a46bb89a914b936d641b8db3928a29826d8c4f11b120bcc5c08daf99622d026d6cd7714b536ae2b18a0314bd36a64be86e31aee369e4168a609b4b20dc35d886a9b47148428784149b43367c45688769b3f24ec4ff8a5c9b3b366c43b4d8b8ec6362a6cdc8ab115a339403f8cdc9b33296c5318a031b2f15a420a4a5594ae29541ed4d958a6615e26c9c19b033e34e26c8c5a10b3a34e60038d390db5363e4d487369b1b05746744d8b8ede1b8a6c4c4ed09c210326c3c155029e003a6c2c40d17062e1454e8aa1169a2d8c6c283bd07820c6413f888b149d36161b6887111960c64526827f0785360e1b3813b0781360603d807d19ba22d46724d7f916a33726becd7319b935ee47288769af322ac43b4d779276250443b4d75802e0e5a6b9c8b319dd354e45888b31aa535c64b189ce9adf0e4c6b6cb2f1ad7320c5b84d699442273c65f8cc11945359e2ae8ce09acb215432a8d63989e35866608bf69abf05740cb4d5d928a298a6adcb311ab3315c6634d57902e33a26aac8a9114e354e66e808119c923c667888f119cd35464738d4f914e21da6a6c3590725352e40b88549a93318c4394d4786b60f02687c7d11a1e34146058cb11911351641b886a9a871f7c3714d41910e0c6269fc87b072d34f60038aa9154d34ee68780071a73304469bcc77154534d652d8cf29a671f3c3e888eb99ce23ac6784d3191a234be44888769a5b123c24c84149a5733046274d2999e2349e4728d25915221da691c92b19c134866278d1f99822caa68ec85b1a372cd46668c4c9a3324d46794d17893e125420a4d159156273c6774d138c222254688c8eb10ed18de31b80d68edb1d843b686e29a1f1efc3e586da856b0ad466a4d0d8fa22172685c85d10b61f2c67e4d099106115439086db181a304454e8aa5192e31844d2890510e5341e3bc877d19ca335c040820e9a0b1bc44bd4d038a6620341148289051600fc0e94d018ea62712190ccdd0642338267fc6ad0b6e1a8431a800e99fb202440786da99f71d4c2fc40cf819e18fa67cc6a10d52033c31e4cf7939e271422489a499eb180c2fc803d0bbd) (q (ReplayFast.packedGroup 6 0x71e12480b30036018c0bc81f1000e0a3454b8a9f0f322a645508af91642071c1184d4599d21ce46a24dcf89ba3bc466d8ce3049202cc00d8dcf097e14e47148e409df331245924dcf849213747778ce30166006c6e74ef791ea337a6e7c57f17862acc65f8ef5143a131c6e74ef588de11ec7168e409de704dc0c14ef1835609241558cd88d931b246724eef8356092466c8eed857a335a775c1ab04920b0666c82c119a9375e21784cb1bad3ba62be8bc3156632fc7378dce9bfb20cc52f84cd1bf93b9e5e08ee5999a2cd2771cac115d93b864768d789dbf1ff467380f11d993b7664b89a29d8708c476186da9db311a4762ccdd063a3382760c8e919bd3ace42a8c4d18a22b0455b8b35162a38ea6ecc8b11bb13a360328e8c9d2f368c2908eb29d170c141dd4e7193ca289c52e4e55953e001a71fceb9000d37460c18d5d9c1615e26a0cab915e6060a2aec5550ab21052117c3c11a820eea0d5c24919b2066406c82190356338c117851b04da1ee46758e3f0aba21746298ab919021ff467380f119be23cc4aa8cec8abb38fc117824919b2066406c82190356338c28d826d0ffa339c0788cdf0ff61fa437187b919d60aa466d82bb19ae02cc00d875703fe39c472a84070aba2034762455d90b231346298ac11572332c579818319de29f4385812f026a04dc13b800719c233a454d8a9f153a2a8464b8b2104621e7c4798ced1ba233cc4d4855d1ab9395600d824919d633640d58ce30576335c1548cdb1ce208bc71f819901b2086428d826d0f7202cc72a4e718e96102411481af1d2e3a22737c40b1db939ae00382311d822a7a117ccf1049233640d58ce30552336c15d8cd71c7e33ac059801b1cd608bc25c84231ca935466a88ce69cab395454c8af9035e1b5c3a5823110ba2c846298aa115722a7c5798e6e9cd733641548cdb0576335c3e487931daa3ae474486db000e204c031812f0a2535466768d5119c924a6494892f10ed144e735885a845f33c41248cd90356338c1548cdb0576335c71f8ceb0166006c11745078a0e144c20a4b27955a2c9a71dc1c1051a110c106422f9caa2a6457c8e3b10b22174406874b1d1206bc6078409045d38ee72a8a9915f2313c6288c5315662adc55c8cbf162a2bcc0e38e3b080e06bc36b823116422a8454f8e6f800e018c09781829cab2a5c605800700c604bc0c18af31572314c42c885d101a3a2271dc1c71c7610ac50d879f04622c845508a9f181e001c74480631ce138ee20681af170a1b5c117caa1045b2c8411841c7881239ba0d5ce3f02ee33ac12480b3003615d40e381ab03de0b54137822f1c7633c41248cd9016608640cc80d909ba12e4211826d045a1ff458e8ce7153203c45d6cbad0a0508be5e28bc9156e2aec58a8c551d161bcc3c98ed51d7208bc74486db000e2c7442d806315322be476f41ab81b2066410c824919b233ac71f81c719e202cc00d8cd7054a336c76c8e5517922aec62a8e9b0f721bcc3c9826d0356148c57e8cdf154203c476dcc3d0fb93b66678824919b2086400d819901b2137425c842304da06a43fe8afd19ce2a840788baf0a053a2e42c885d0f3208bc7618e889bd7326c60741c78aea38fc0bb8ed903de0b541378ceb0492336405982190036066406c8deb0f721f243c98ed51d7209b436d822f1d12001c26e81c7163a018c71d8a99178a2be455b81af162a3b6a6f5c01b016609242ba8e3f02ee3b640f782d504de33ac74584b9084637ac116840d163a2c842378a9915422be454f81af000e1d2c03181c51c622172745c5751c7e05dc76c81ef05aa09bc67582490166006c7454edf8daa1c6c0d78edb883a083276ccedb1db13b762638ea314353b6e1248cd919ae0a9466d801b016638fc67582190332036426e84b9084637ac13681a9081a1ee457c853915323a6c54b8b1d189a001c1188ac1025e072c4068b3505193b661248cd919ae0a9466d801b016638fc6758e5517822f245608abb166a315474d87c90f263b5475c81ab0db6001c57c8813025e073454c828d163a12fc1184e9b9d36204c42c4ecf980233345f04eb98f261bcc54b8ecf153d3ace4d58d989c7f092466c819901b20864759826d19d6335415c8cd7057e338c1538cdb1d7233c46d1844109ba02cc00d8e3f0de61e4c76a8e890db6204c42d8c5515762f2476bc5830afe11ec25f8e959d2a06ba76ac7930de6302c6078ecf95322a8457c8b211d9d38fe66c82a719b60afc67182b91c7e335a768c7550eae3af675e8ce49d7313747688eb89da712242428d7c9da30924059801b0f921f343c980fb15ba2b8454c8aa1163a2bf4767c231081206ba766c8f319bd3b2e040820c9d9312147464eb38492336466a82a719b60afc67182b919ae3acc6754ec795762f242c04ec59d1208c4761cc0f1d83326c5904d5d9086357275ec8b119dd3ae612480b300363af42c18bc3156632fc75c8e211d8132be6588cae9d73160c5e48abb18aa0924059801b10ae09ec6e7840b1d713b063a581af15f22a646058e891d7f1e7c50e4ebd88de11ec1008e411d73131c25f857f17862f245598abb197e315450d885710263a8a759c7b9049202cc00d8eb30972108c6f5840d0a7211bc75c8ebb9c3216026f5c423097237aa75cc74b040206bc57c8a99163a2e04118840d101a14e475bc8591d6b) (ReplayFast.packedGroup 6 0x1ee467581c7003633c440088030dca19040d68af915fa2a645508a97160a2e046058ae1081a14cc78580fd000a02c47878ac1166a0a141458f118e36074a787cbc10afd3c3647a8cec8e2b0a14145871503a53c2e2998255038e006c07080070afe2f045e18ac115662cd465f8a1d13e61b6c784c813039a0a22783cced19e23c1667788a51af53c0e66b82ad19a93bf66f489509df7254c77acde910b93bc62978a608a5b24444a945298a5a10442944eef912a17ba776cce31c823b266758df58402122467787b91d9237d2775ccdf1dd322b4476887686eb0dd46704ed785ea0e9476ac8d710ed3ae66588c5a91df23bc66f4e7386a20e9268dc2851a362172737c6a319d1390e37b81ae9c83335466c82b919ad378e0438de29bfb22cc6face5119d9054e0a9800e9b9f02247214dbd878636864a88ccb96ee333463d42498b9e18020e3c24919b206ac16181c69367244c4a6426b8aba26cc6fe41c78356092466c821903320364135886704da071c516ca2d19e1071e1248cd90332036410c826b0356219c13684dd0556336c7778ce31dd6332c6778df50166006c2c18bc3178a2acc55b8cbf162a071c25f82730a7239042158a211d72368400387451b9d071e1358ce3033208641248cd903563bac6658cef1bea0364433826d09ba160c5e28ab7162a36f41558cdb1dde02cc00d81c71df636847744dbd849233640d582ab19b63bbc6718eeb199633bc6fa80b3003604bc138817904ee001c1068eb90e8a36f26fac4891dd935162858cde999709ac7758ce30356092466c8219033203644dd8a7b14e233c467982bd0556219c66b8cdb04da150426e857f17822f140e38ac1156e332c58a8d451daa39e26a2c26b19c6092466c819901b208640d5886704da13745388cf30556336c2a0857f057a335c53d8cf10166006c6a28df49c53229443b4e2791ce21da700c183078214867228aec84d73bbc67181ab0492336405982190036066406c8ef119b609ac13687b90fc61fd43f78cf10dc61c2c2908e01097e14e47518e4109de389a700cce31dd606ac1248cd90332036410c826b04da006c0598eef1de2336c3dc87f519e21f8c3f786e30a421c2c6de8e291c021602724c8a91c7f23a443b4e299dde3bc466d824919b2066406c821904d609b43dc81ab0fea33c43f187ef0dc61c2c00d80b319c614847744e018972108c72081c117822f145608ab7166a2c54146879904622c745908a9915422be454f81af000e1bb46e7c063041936f67758ce3049202cc00d812f04e205e40038581152e2a8c5e18bc515322a945598ab715f2304465f8b15041a1bb40d784ef1ce51486385846f08f6390427184bf1c0239ba135cef119b63bbc7758ce30356092466c821909ba09ac2908cf30a8238a467784890afa2f045e18bc515822acc55b8b35197e2c5471f8dcf19e2148c66f80f119ce36f403e81f119ca0a3435f8807104a21ac674876d0c6228ac3db4dbd8a8236f271fc4dd0356092466c80b3003606640978271026e05e4003820d19d22a5c5518eb90e721d143a8875915322a946728af918221acc73986db10d633c43c588310a461b8c66f80f119ce16d451887089c53338c7788cdb0a4233cc2a0824919b209ac26e8eef1dd606ac4dd8e490afa2f045e28ac1156e2cd46658b151daa38fc678852319be03c46738ed700fa07c4672828d0ef21afc7144ed78a82374271fceeb1dde3bc466d852119e6338c2a089bb1c9213742be8bc11582332c5e28ab7162a3b546e881c797862acc65f8bc115822cd412480b30036018c71f81c69b431bcc3c98da09dab0924059801b025e09c40bc8279000e083454b8a9b153e1bb454c8a9d15422be464b8b21035e101c20482310db21e7c6f04e499376338c7788cdb0a4233cc2a0824909ba3bbc77580b3003611bc23d81fd0afe2f045e38ac11572332c57981831c82131c0978279000e292c5268a971536220c54c8a9d15f2325c0d786d5134537d6237847b1c8208a40f9854117822f0c5608ab3166a32fc1468ef510461bcc6d0ced50db535167758ce3049202cc00d812f000e15fc75c8bcb1bea3bd2290c24919b213747788cdb1dde3bac67180b30036373c6788da30882148429784bf0a7a09dc7208ce1083a10ac2138583178a2f1c55b8ab916b232945798d4519de060c0ff89ce9a8b26ac6d08cdd00f60cfa290ceeb049233646e78cf10a46337c0788ce719c609ac26e8ef119b63bbc0d580b3003615fc5e08bc515822adc59a8b15194a148467784891a8a36f403181f103fe001c1468a97153e1e6454c8aa115f22c8411884091c9206ba6dec4891ba1148600d80b3049206ac6718eeb1dde3bc466d84dd19b209ac6e78cf10a46337c0788ce70afe2f1455b8b1517822b045bb8b350a4235146e8807b00fa3ab26a2c13702f233a43578d448a4333646d189ab08821484235847b03e612147208cdd09863b5c670813507820a34481880714c6296c22f8dbc9daf365c6d04dcf89ba3bc466d8eef1dd6338c12480b30036373c3798eb9000e018c0978efd0a723b5a780c20d1dff32ac58ccc5716313b5e0c18e0b1dad3bf67788cdb1dd602cc00d82491b9e3ae4003812f1dde018c26e8e7919c53bee0e1857d17822f145608ab7166a2c54146870d0419351613881371a8a0832714c80710d5))) (q (q (ReplayFast.packedGroup 6 0x335c3dc841d003633640d48af915322e0470a86411d36313462a8ac115762cd45e48f3308e21034271857f0a6635ca799c41d003606a457e8aa115c22bec54e8ba119b2335c0e3848d054a111c2218cdb0afe0a14279812901fd3a6e66c8e9b19ad3cc603386010086060a70ac01b1c2a33b467587b91e5f336466b895519022ae46298e9b9d3635ca70ac41d003606a457c8a99152e339c06f800719d6316c3dc88b319de22a445a887719ca23043a9806710ba314455b8be50c02180c2e8859f10e5340e04f8ce300363374681824701da03bc12a8e151e5b339c795c8f719bd3c4e6f98bc09e1f060c786ce6910b138566738cdf19ba11b467587b9083a33c470a885d189e2acc65f8f0b1e2606b2785caf91d932a645c08ec89deb339c776cf0d19bd3a8675081ac9dd73c7c57c4ec99b6e103270acceb19e233742438cef08da1ee420e846b0e721bb40d68af915f62a6454e8b81181630a42068db711ea2164386875f0db617cc3c588010e0a279444988bc9a07121c677846d19ae33ac20e846b038e006c66c81a915f22a6454b8b81081a340c3fd87fd0fd2339c37180df0ed6001c03282a519b614cc0978f1b03061ccc701cee515d9340e20e846d003606a457c8a991702103467587b919e2340c42e8db789c6313c62a8ab3157632fc5e4857f09822872681c41d08da006c0d48af915322e042068cf109c633ac6058b0519b2335c3dc86ed1b6e1fe43f386e30e161b6c4f98a1d197a2b0459a8d031ae536de376841d08da006c0d48af915322e042068cf109c633ac66c8cd7038e339c06f8f151ae70a9466d409f99c63b2404f4d1199e6211c6db4d0b915a34423ffc0f91dd51ca62068aad1715027e7768ce31e06027a38acd7319d9027e7018cdb0f72027c3c587a30f4e3c2c66d8255083a33ac00d872908e21c52399c289051600fc0038a9715362a6454e8af9160e06b436a81d28e53337467788051cc103f659a828a813f03f466a8cd71c06337404f8cdb04aa1ee42358ceb038e066406c8d0b19be0fd43ff87f71c2a1b8c6768d571e1e33bc795852f0a8214f46798ce10e663bd43944f2b88e2107438a47338e721d4c10b8ce50e661b0430881970b6e361a3ffccdd19d6336c66b809f048e1ee420e846b038e006c0cc8ce70ffe038c36e86e50dfa06b410b8af915f62a6454e8a97160a2e046058ba1000e00d40f68441091a10347848b351582313442e8859101a2b7a685ccd7013e095420e846b038e006c0cc80f901c2339c3fb8e150dc633b46ab8f0f19de11c478a86ed1a16314c62a8ab9157632045e4857f0a5e150429e8cf30e523382787c76b1e363c7410b857f037a2f2459e82889aaf1c9439782168e53355c10b872914c636ce48189529aaf1cd46bb8a629a171ee442e40fd99aa335c7018cdd013e336c12a82470f7233ac0e3801b01b233c46d98cdf07ea200c6ab88010f161e8c3d380fd0a72111c2388cef100a21746268ac1166a0a241428817024e33a43588196900b10747948eaa81fb33ac3208255083a006c6858805091a2b7c42e8c4d189e2b045598b35197e3c4c0e3801b035a2be457e8a991542302c57086db01fa204c058828a95bf1bb439e8f24900b071c00d8b9f17422a6454e8b0515be2bec07e81ad000a02c436a81d31009355e3208cd519ba337c1fa8cd7013e336c3dc841d08d6071c00d819901b21b7437286fd035a085c57c8afd037a2a645508b8115c203f40588f0f088214e40f6828500a62cd40cb8ac10d6231346ab88589e1f103429988059e1e0a12401c8050dbe200a6d9ccf119b6095412387b9083a33ac0e3801b01c23cac400878b0f461e9c7968f150dda1be45108cbf19822f0c627857f10ae14bc2a0853d102e33cc6708db319d13cb620e8539088e15fc5e08bc315822acc59a8cbf0512288440986f91e493cae66b809f19b6107423581c70036066436e86e50dfa06b410b8af915322a5c003803503da110478a4e159152389a701c46d19b609543dc841d19d6071c00d8e150f461e9c70187e519ce038c78a87150dda14bc2a0853d10ba33cc6708c5314c22ae448189351902254c6764f298dda3c9e39d8f259d3206b238ac2550e29380e70a87a70f461b7c2368255048e1ee420e8ceb19e220143208e031a161c562bf87151c31342e00d852f0a66150429e840d19e633845c08b8914c22a645548903128a2b7457c8c1319d203f40d68817016e02c43768d0b0d16313478bcccd18013c4e37c8a208e2b09542bf8bc115822cd40e3801b0dda06b478a8af9000a02c454c8b050e29380e7018f0b8a5e150429e8cf319c235dc5304e038036071c12a80e11c063c5270ac48719de11b466b8255048e1ee420e846b19d6071c00d8f0b1e2e1b8c3ff870b0ed6190478d8f1d1c2a3c4c3768857189a2b0459a8289051602c401f8f2381fa3c860038add1e3f32c454b4f13803606b457c8a99160a2e04605840d1e1e3c4a70ac255038e006c0708f150afe1bb470a4f1d8a5e150429e8cf319c226a46cf89e51a5e289452e4f1b900e206440b8cf319d226a44f28a2514b624e46974f15835a3c5457c4f19999a2f0278bc46d04aa10740e3801b0dca1fdc0d68ce715f2038c78aca99152e2c145c08c0b000e10342998f091e1f2cd45608f0e9e1314cc7848f139a061b6a785c255048e) (ReplayFast.packedGroup 6 0x6f41428b351582313475287bb15be201467740a581f633ac67180a501de03c466f801b083a037c0308ced038e22c4244846f0402075c6788cef090a34767748cdc83af1f3442e8c4f18a63c2c5598ab9035e2fdc65f8af31902075c0c148b180c2336420e8cd703522be454c8a97000e35cc156c41d03522be454c8b811a2204bc0c18aed15e62b0455c8b3518a60a2c7a488511d49029607d80ef01be33ac67181c700363b4c05242a79a6e1032052c06119b2107466b81a915f22a6454b8b811816001c1538cdd014a33941528cdb1a2204bc1568f491d4a1eec79442ad989a31445608ab7166a2f9414582851026203402386db1e523b7a153c41d03522be454c8c0b17022c1466b8cd9090e11b467782a519b604bc0c18aed15e22b0455b8b3517ca385437686f71bb1065667688b119c903ee0ca8d1d19c60ab42428cdd040207cc2378cd5083a33ac06c8ed319da0a9c6738f3919b639cc67486b11abe3384795853d01f6346e12b82551cc103ee29e81c700363c6426f840d17022a6456e8af901f606bc0588d1a9abf0fa46af4f3984023ce47aac2571ca13d4e4bf82f50a3e10fa7a8c6b102b6065a7a7c34708d13d362bf8f4b978e0f6655c8c8112a10a9e6718ceb19aa0ab468e8ed319da121466e848919de08040f782a719b60f6420e801b1c6a3d2642e885b0de61eec4098e99035d3d1e59a8ac11dd731ec4aa4d1b8de6346a11fc0071dd606ba0a9c23f09b505360a681529e8b24f46704e939d2606ba739c817040207cc20e81c7003639cc42d80b118b20a1c7a1cabd167d2aae0038aad1555065667182ad090a337468e848919de06546858ce69e7f172c30047ff9552172c5538006832b338c675809f19aa0ab468e8ed319da121466e8dcf015e07f410081f308de07bc20e81c700361ffc66d8e7319d206541ecc24705a1065666a819519aa373c0a880a319ca0f641fa83e919be3d0c6704e73902e216c6268ac1166a0a241438d11028634da1ecccd919aa373c0518ce5033203640a883d919be148c13680d11ce524fe49f8cf287b3071c7a18ce107b2240c4a2895119e631ec40c854115822cd414443d999b2066406c8f3f0a5e0f641ed80d1063a368c1364f438a7a3cfc481895118fe320455b8ab917ca314c42e86490c053d0654e8bd89e7f33640e3801b0332036479f857f09ba137c136840d0476034c5c086a70d4a2a643958af90dc61b940d74f3f97822f145e48ac1156e2aec59a8be518aa0a2442e88070c921aa42e285fa8fff121466e848919de0a9e15387ff19b13cf62b384149e7710344398b871e3b31dc6304f1999aa071c00d8cd9054e336c29e857f17822b0459a82850162050479080fa9a3b3c746758ce3055a121466e82010912347412b8dfc9a3b338c68e8cf09d4f3c645bb4d1d890a3374244820103e611bc20e81c700363a9c0588f3919b637f43e487bd035e2be454c8b811816344436d82851026347279cccd91e6f0a9c66a4dfd9bfa33ba796cab917cd3a9e00d80fb15ba2b8454c8aa117022bf420681af09c61bcc7534f1d9e3a33b46758cf1055a08047964f2f816215dc1424f2d8f9a394275cc97910e63ae46444f1d99c63b4c1564d37800e34dc5c34d2787b233820f5c46703d50ab61568d269e3724544a942ad99aa335c1568cea94bb297467942b9954e312463142ad883a006c1568cdb12aa320455c8c531d4a095c15c4f0595fa326c5704db7956e2f943014d279b6e338c6768f051a4e3372782c4871e093c5670e8ea48c6f150429e86369e132cec776cc8318093b7e37b85fa9b6f36dc6754ec992f22c046248c909d4b216442e870d101a3a6e3768f249743255463e8c8115662ae465f8c53174136de6788cd519c636dc7204e159e1210326dbc25504ae006c6db857f1c2a0ab466d4e15883a34445c08a9915f206b43768ea4855b0ab466b4df5994e2f926dbc41d1b6d2e7e0d68af915322e7a45ac79714390ae615c8cd8916322d44588cdd090e33ba688c4430a661032681c52f0a7a14fc6888cda93530f7c1ed83d9063a0dc420a409f99d6338c6fa809e8e2b1ee4728448d800e3c7c5e741db9d922b720ebc6f70df21b5c7538951142e192c27188c30cf610343178b8519362fb207eccdd09121c5204fcceb19c6027c0bb87b908d6066466b8d0303ae123467680fd19de26a412380ef19ce1fdc3f286e303b6346467241db814a1da410b81db05a534663a98e5093531ee400d8f2e81fb26a466b87b9083a11ac0e3801b19b206a43fd87fd0fd22be467386e31532037c3b582a51d362a5c66d8c4d000e3c6c78e812f158203f2246c48d135303b40778f2c9007019c381c133030518de68c8ce0891b3b7c66c4379935233ca0ebc1c70036036470a824701da095406d880319be1234776824719d61ee47288471100633ac66b841d08d6066439c86ed0ea62b7c0d68f1519ca1e2c57c8cdb014a22bc4008a99042e21dc3818b81051e075c0ec8297081a12cc20a82f50066003c1bc86369e6b20545274f338c06180437b85cb1d4112366758cf1065e1ee420e848d0886372c6dbcbc317922acc55d8cbf18aa2e8642e88590dda06b457c8a990e1a2e7e6058a1d0f2e1b6a246c41d091a2e7c5d08a99153a2e0457d840d035a36dc376885c9d2312342068e91173d38566758cf1065e)) (q (ReplayFast.packedGroup 6 0x331455c8bfb0ca912c67748ce0895f12c420784ae9f2b2af458d4f93892220e27c8c21d04360a9a7c7c1c31ee93e3660886da91d333bc4748e289f1715046e54e8f9d1e335a7c4c1c30e8a08327c3c0ef1cc7398c0c24f859d0e06127c1cf6103093e063e2821f04c53dfe07a80e3000d38e64f489eb1c292fa655d8be898c7270c3014aa7881a38e41194a9d8a7e293218bc13702fa2bb45778ac115662afc59a8bf70ca2195430c86170b3e16844398e7318ba318c41085c7153a2aa46008b4d154e001c0e6804b051a112c1da83169de33bc46794f7d8b9218027bdc59f0ca93de62448ee29eef070c10f821b1eeb1b6c6088c77037e2a8c0034b018a9e2a6c5c18b01000e103410d89ed09d21322767c68d1d9e180254cc5c90b8e3bdc7398a9918053dce10f821b1b213dc62cf8f190caa3dbe6b08be29def1a2c77b868c9b5f26941798daf192928ce5198cf09b1323dc6c44f6d971231246094f6b809a05ba7b4c4f51ecf121c2c14f6587b633827b1ca97000d3a9e75383c0836b00ac21b81b48153002c00680a89e7b382c0bd492b925633822b0cce10ac23cf224bc497094210527b0cabd15ed159e2b38ce09ebf04e4732409d813a024400743d787ae338246dc6a30d52236c31e4f5d8eb2083c7adce070b010f761ee8ce09eb30a3414581bf1cd53d5e64d8a9e9eab07040df82a69e9f258c5104f49922e247443942ad954a0ab2056ce03051502ae056800901553d1e0ea8f398db62c1c794ccb318190ae643982b9000d3c4e2be8f131e153c7609b882518013c663ac86029c7f229c71f4b53955217ec55385a1000d2ab65568b529e2b10340ea8f11970632cc5834f0b949a293c4f489eb1e0b263c4c68e14980305f45768ac118021a3434585c91def171c7394ee986e20f4a771cba103093b7e29e828a9da7271c445831a9d8f3cb46544eaf82fe3b8c6004eab93d61f043d043e587ca33b2752c31b081a2d346598b829d2700a40074e8d811a02640074e738c2a185c70ac6db10e63c7460846438b36190c3848dd992c228826b9c83b14c134de40388251a3729846794d1189ea160a61ecef30a822e867638af4971722343004b0195362e0c003836708192bf627c839695c30c0c2a583c295430d6c2a283c095332acc5fb865091670714182847308ad20e6282851108291fde30a86191b221952156cc6110e50a4e62f8872851f20e467441d78b8e1a320d4c7f70fca1b8a07dc08f0136003a04fcceb19c603ec20e81c70036027c0d4846f03e608040fe81d719b622cc0c18aed15e62b0455c8b3518a60a1442e8d110de6095c7494239835e076e5548b0083af338c0d48201013e33ac07d81d719da3d542428cdd091233bc0fe8201083a006c0ed81830a262bc45798ab715722f94629885d0de61e340d78af91532302c36d87170c023aaa0edc48919de07f4100846f083a006c05881db0de606bc57e8aa115c20ab407f41db8162122467781fd040211bc673841d0036217411c8cdf01fe076c14942398162107400d82ac846f177c0038bd919662a6a0ebcce31da606a604f8ceb19c603ec0bb823919da075c0d4824705a506a666d841d038e006c0d48af915322c145c08d11171608dc0028f471a6d08de5c5841d003606a457c8a991702344457e8aa1187a2bec54e8c29152e071c11b828f000e2e8403380390de60a1459a8ac1178231342bf84f309be1f7420686d9101a11c43af885a971702c40bc828e83af03ec11c8ced19d6335c04f8ce7083a006c1528cd901da095c12a81d719bd22f619788bc8473338c67580fb013e339c5c58d1b047134de142828b088e3c4268dccdb083a071c00d80ed01ba06a457c8a99152e2c145c08c0b000e34440978ba10de6346c59a8ac115da2f040c1857f1d1a137c67784710819346e6888285088e38525d0c41d1a223a9478a8c4d09be2b042068b35088e0a125c5ccd7054a33640768ef6935b01fc0c148f7971622de36d8aad182922ce20e801b016204bc0038a9715462a645528add15f22e1c688840d1166346c07f48b3803603b426f81af0afe1bcc70c48b18306201657a8abb190a2552156ce510de606bc57c8a99152e2e046058007081a0ab40988ce919c22014297853519e621244a28a6314c2269c4698876900b137c70745bf970e1032285c00702962a6c6598ae486470d6c26442ad99fa04cc289428f883a071c00d81a9046e2be41478a99088e110c54b8007025e060c7018284852723dc678428f883a006c07681a915f22a6454b8b81000e3444206812f09be39e211ccef719cd08de00d80ff1e0a06a211acc9b15f9075e47b8ba119e102966fa8af0813f33ac67180fb02ee027c20e846b038e006c0cc80d90c8203bc06f80f119b2337c05282ad03de12242378485040207f46778cdd116633b40eb8cf10a463d4c13682d50a160a3c1498237046a08e419183df19c216fc0038a9715322be40d786e50dc626b47a745bf81e2337c06c80350262003c0c182f715e200cc55b859b17ca3aba1d2ca6319e50c8e1d282f7001e0c8c23488b70b7e27444eb89ad0e121b8a1d2c357074a0c7446b83808a17142c20a823704d90ab666c841d19ae06a457c8a99152e2e0400382a519b6344409782ad00ca00e466e8285166a2b046268cdb083a3d2466d8cd7083a11ac0cc8739042e) (ReplayFast.packedGroup 6 0x338c66d855f19e5359e6718d6719e5156e6718cdb0ab63382166c2470aea07bc0bb826f05991a863508ce88d531aa467446ab8d5633a26e4cceb19e633546708dc919d119be3378ce699ff339c6748cff19c916d667385b519c916ee2dd8ce68b7b17cc32085bc8b7316e467245b799ce16dc67246078c0e3392546ca0f1376213c51a894915192a4e4dd8949109e28d42ba8a929b1b33546c68ce093cb27946774217842e335a163ccd719d60b1c66a45998b32338a368c673129217cc32081770da11b3e42786730c8225242f986ce8da7213c4a485f30c8205dc369409199ca024466e40a399ca33540518cdc8137339404d8cd6842b085466b40a199ca33540508cd6812f025c66a409399aa024c66b409999ba026466b418983123352747ce8f19c9025666e809519a9022666a808919b9064e0c98cd4814f0cbc0f78177014d02ae19781ef02ee17cc0554403874e25240bb832f0706100a200c32f0aea0e9c1c1894908010bf619782fc85f70cbc1c182fa917f26ec2f9832f117d12be1978575137607bc25748bb865e26ec4a488ba9a0f33ac6838cee8cb7196c673463b8c7633a231ec6410c7918fe339863e8cb3196467346618cc2339a31acce70c6a33a232bc65719cd079e0f7826f03cd048e1c182470c82048a08ec247070605dc08e416f8ce605dc137816e82db0e9c137817702d905c61d3826f02ee19cc0b842a38546336a353c6a719d1170e32085c28377091c0dd41b7848e07bc0db45c18be617023c4c84f137607bc2f987888ecf33943b38cee8ec733ac3b18cee83c7078c66d4f2b99ce3cac67843998732337a1cec39d19bd145e6718cdf0a2e336228eccd90a3a337a291ccd919be148c678451999e2338c28c8cde822b337c08a8cd8821f043c66c411399ce33540898cde87eb337c66e83f519a90f7e6708cdf07be33721fcccdf19c60fe467643f799c633541fb8cde87c3337c67183e119c1046666f811919cd042e66a810b19bd0f8e66f8cd507c633820bac3a70ce609bc0ba4173874e09bc339817702e5065e0cb8cd48ccb1994673411799ce045c66c46b199ce33543588ce88d5f339c67586af19d1198e3318ce68cd319a4673410999ce042466f410399ce040c66a410d99ce043466a46c199ca33543608ce68d8b339c67586c519a923c64788cec8d87339c67686c319d51b1e6768cd50d8e339a6c5ccef1b1633aa3fec7fd19b1197632e8ce68cbf197c673466d8cda339a335c66b19cd1fee67887fb19b11fd666c8cf10fea33aa3f6ccf10fda33aa3f2cce70fca33c23efcce70fbe33aa3fccce70ff233623f5cce70fd633aa333c66719cd1fc66738ceb0fe233c2400c84f141e091c40047e999e21fa466c47e799ce1f9c66c47f399ce33643f98cea90cf219c675484399e6210c674483199d220c4675483399e620cc675484799e6211c66d482d99e620b4675486390c633aa42fc85f19d521864308cea9097213c1378673109521364278a3504de213241fccdb107e33a2422ccdb108a33a2424cce919e6212466d484199e6210466d4295852a336a150c2a119b50a7e14f8cda907733ac679883b19b50a3e675828f19b520d666d883519d520be66d882f19d521ae4358cea9523283c4278575129228d45484a8f941e26ec2ba8a3512922a3a1f7cce119c60fbc67643e787ce338a1f6cce319aa0fb467042b799c6336c15b8cea94e733bc6798a7319c52a266718cef151233aa165ccd519d60b2c6714fe98d4a218c355493d927a250c43b410f99aa043c66f4fe7944228744b389ed08193f963ab848910ba3f8e4e68a6198a2296e6538ca488c329842308a5a8ffb33c43fe8ce69fc30aa41618cdb19d63f7e40c885a94bf297c53089a71fbb234443b4771830a060403d813507cf33741f38ce08ecb1dc43b286e29fb701fc03d8ce50ef71dec66b4a6394c2298c4ff8dc09fb301f40c24fd793fe24e45304fd59faa20f442186e29fab1aa43538a630e6218c43714fd3884e06b2738c5090a2a10544d58e709fa304dc0c04eaf9d5e1a321edc3d307b623747e64fcf8936124420a4fcd9122251a7e5c98f131a3f262ee8f298db60c767948bd883b3076418e849308d13f0e4b289631e091a8e093813719d218c43514af582523f0a552c07b01da13f40bd8aa515772bd419e8abb16b93f1e4b2819f0ea22aca7e2c261040a2cac6608b129567083c77f89ce95531b6c71c8c11061a3a7a552c07b02f62bbc5598b2b04c6099410f821d033e067436d8c1118262a945548aa31712001c184840c9f87036c10d817b018a2bb46668ad29f830c1c18282b89f7f18d43514abd957a2dfa7dec66d021a040c007808b0bce18427ddc5411f7304dc412828c9f6f18cc3514fb58bc21a8a7d9c9531f6306047d7cc851f5b315c57a4fab84c6098407380db033a0a9a7d4cfa5138e2714241875111ed3e9e50e8a2113da27ac7d2c96512ce23da7b6cf6d08193a4e0638e929a871fac6a14ccb9122224c5324b3590ea22ea47bc8f7081923d63ab885a91e723cc47a8cf119ce2c563e688589583332c1e04ab786e2154c1ea41ab989a31445608ab7166a2c5414381ab040d3e8e02680cd001d3e8603e8ce51f3f22bc43b4f9d80f61d5c2894f9b87260e5c1ad835f05b60b7c79d4f99890e16027cbcf0d03093ba617a843e9573)))) (q (q (q (ReplayFast.packedGroup 6 0x91c2ba83830a4920de6758cf3106e33a22f0cce90bc2339231cc63919d118ce674863319cd1a463488ce88d2b1a5467446978d2e33a234cc69919d1179667285e519d117ae2f58ce882bb33a4670815d19a924be674892f19d938ae7158cf2926f33a4676893719c105ae6748ce102d6336a0adcce919aa056c66d493599e6338449a8cec878f0f1c670418b831633521a9c35319b90fa66708cdd07d233521fdccdf19aa0fec67643f399be338c1f98cdc87cb337c1f28ce087d7338467683eb19b90ffe6768cdd07fe33521f8cce119da0fc466a43fd99c633541fe8cdc8b27164c671458f8b1e338a3f1cceb0fc63362318cce70c6233a241eccf3107a33a2415cce9105633aa11dc23b19b119c63388ce69b4b33ac6798cd51b4a33a2689ccf119ce344c6724d8f99de363c679477b99ca1dec675476999ae1da4672476b99ae1dac677476199d61d84672476d99ca1db4675477d99de33ac3be8cd68ee733bc3b98ce48edf33ac3b78cee8c17182c67246058c0a33923bccce519d61de46774781909e07bc2f987808f0f213c2f989bb03de1e1a3c1c1ef109e26ec3c148ef91de339a517ca2f19e128a65148cf0946328c46784a2b945633c2511ca2319e123b666f88ed19e10e6e1cd8cde87430e8466f439f873e337a4abc95719d9239e67688e719cd239667688e519e125764ae8cec92b7256c6764ec19d8233b208dccd919ce046c66f411199b2339c0888cd487470e8c66f410599be041466c410199be040466a426984d233620c7c18f19a9041e673810719b11f8667887e119d53b366768ecd19e118263048ce48c1f183c67246b799ca335435b8ce88d6733ac67486b319c91a3e3478ce88d5b339c67286ad19d11afe6738ceb0d7e3392365cceb19ca1b2c66a46c999d61b2467646b599da339435a8ce88d7333b467586b919d11b366768ceb0d9a335235dcceb19d21aec66a46bd99da335435e8ce88553338c66d82a919b10ace66d8cd50566338a157cce319b60abc66b42b199b6335c1588cea9e073c0c66d42ab99b633641558cea9b83336479b8cda854b336466d82a519ad21964328cea8587336467182c319d50aee66c8cd70576338a15fccd919aa0afc67142c599aa335c1628ce28593335c67182c919d50ad667582b519b5084e1098cd6831b063466a4187830e3352133c26719b10af666c8cd7057a33aa160c2c119d506460c88cd493bf277c677495992b233b24f0c9e119dd29be6768a6f19e529c66778ceb14e233ca53dccef19e229ec6754a6b99e633ac5358cf0950f33bc6768a8719c52a166768cef150a33aa533ccf319de299c6784a7d99de33c453e8ce294db338c6798a6d19e129a66768cf314d233c2540cced19e22a046714a7799da33cc53b8ce294eb33b46798a7519d529fe6768ceb14fe33c2434c86919d52a0e6718cf1150633aa2cac59519c516462c88ce29517338c6758a8b19d929e66718ceb14f233ca4afc95f19d9165e2cb8ce2930f283c4dd8986930b283c4dd89848f0b26ec2f981ef0f092a564dd8a0f129215d44278a94917317cc4dd894911710bfe1c182fe824b0e0c12381770c82049208fc2470c8205dc08f4d8799c2361c66a440587060cbc0bb89490aea1012090c247070619040bb812085a7091c427826f02ee15d416942d583de213c2ba817704de0b52167c247109e07bc1378177059d0b5e123884f02ee07bc2ba82d69a2b345467249478ce6252451a8946937328d44dc48bd8be6252445e45ef8be617ba2f8c6730be126d64dd8a35136935ee6768d7b19e135de6798d7719c124061c18a0f1292190448048f9941e252432088f891ff283c1c1864111fd23ee5078383129223ea4c4ca0f13110be6197838305f11a963528ce89b4f33c46798da719d50f561ea8ce09af333bc6bc8ce499f3190467c8ce89b7333bc6e08cf291fb0e0c320894911f9282e5078a0a819f19cc0674a0d946a2832532ca6519e536d66778cf31b7233aa6d6ccf319c233a46da8cea8a4f283c12385750a4d090e123826f04850906137824704810b46427824703de15d413782d09b3333c46798d9919c1367e6798dad19c10f366708cf11b3e33ca136c26d19b10df61be8ce086ff0e0c1bf437786ee337a1bac37519bd0e9e1e68ce086e7337c1b98ce086f70dec6704381874e0e026ddcce719de33cc6dd8cf087a30f446704349869233721e5c3cb19c10f261e48ce086970d2c66e43418682337218fcce1063e3372195c32f06550d1e1a38cdc86530ca46704327864e3372196c3a706590c961928cdc868b0d1466e4573874e09bc51a8572936f26ec4db41ed84de07b20f4c1ef04de07a20f2c1ef04de07920dcc1ef048e06e2295c247141e0e0c2954d9799e6365c6704529941e15d412383830a5112ae0f78575065e12aa256c9bb065e15d4256450d99e2143466f450599be1414671437199c20dc466f450999e214246714dab99e633c46d58ce094132824679423d847a33622accce30ab233ca2b1ccf30ac633822b8c575146a09bc2b8455599c6155467943cf879e33821e2c3c519c1154e670855319c5155e671855719c10a6614c8cda853b0a7466d458b8b16338a2c4c58919c5161e2c38ce28b0b1614671456f874e15d4137856e8adb33cc66d856d19c1159e2b38cda8acb33cc2b28cda8abf) (ReplayFast.packedGroup 6 0xa8a800c4f10f9e39f273bce771f313ffe579820f19062c5a7fec117001d3fee093816b102a3c3a7fcc52f07493fde0cc820e9feb25ec4e54ff3827206023f4c7fb0fd21b8a7f8c1271a4d3fbe27885829fdb205440c815b1fd7201c40a86a89fd318cc3534a9d92462a727f0c42f086a0d5a7edc53d0afd3f5e40a853f1fab3ad442d4fcf89e23b327e6c9a71af53efe42186e29f7b091441e87b30d553ede40383a49f6b0dcc0808dc49f430c841ab88911b9e053c1b983d69f3f26e44f24f9386ea07ba7b5c5e50d513d4e4c68a4e98df320c637888e9e3f25ec0038f1f19113d462e386849d1b313c6298cc119062fdc6408e8c9e8b0a1434182889e2319542ce8ce69dd306f40f8805f0b8a180276bc5eb1b913a364a588c50ca139ce4678c7d198231c2738cb2f17f7320c5fd4d4f81f23702679c06b1ef933c629a853b0a823c52677ccb317061032676c1d31e221032675c6a50d4e1cac7774ce99a420992673c6550ca2167c7394ce3891223d453089ce99c313c447647738ece1dcc3714cd999d63fa4674493d99d224f4670446188c233ca66bccd91fc2338a52fccef14be33ca3b8c77119c51d9666b876519d533967ed8cea94c733cc6788a6319dd28d66748cf11fae33ca4a4cce719e63f54674467399e233cc6778e7119c50f6e339894919c228d41ed4cdd99de3f3c6714cdb929228d43398fcc83b3335c66e8ce103b2336a351c6a319cd337e6738fbf19d133566768d4f19c9091e66a8ce71f7a33920f7cce51f3e33720dac24703de06d2427cce319be3e4c67741ab909e06aa495c92b19d9125e66b849719dd0276672809d19b934966748fb519c924a6674892919d9236e6768d2519b91906674864111b523a667688e919bd249e679892719d9332e6658cf28ac3158466d4e3f99ba3ba466f415382a6336a55bcce119c62adc66f44b18962337a41ccce31072337a6b9cfa119b923ce67688f319bd350e6728ced1c7e337a59accdb19d635cc67940fb99ca03ec66b49bb99ae3a3466e45f399ce3edc674432f99ce350c675426f929226ec1978b3481530cbc2f981ef015105de0bb826f0ce63daa507ccdf1dae3372135ccf3141e338c1358cea9353337c67089a919b938a666e8cef19e23d4c66f4de399da38a467746378c6e33b26e7ccd51b9e33726abccd51bc6335a68ecd5719ad342e6738cf119ba342c677457599de337c68e8cf0813f213c2ba809e9a07340c6774eef8be63bba79bcce919b6339c7a88cd49bfb37f466e41eb83de07aa6afcce919ba33546af8ce08353339c0d48cf0829b33540a68cda926733b4679893319d1389e6768e2719cd3ac67588cee9dc333bc6728cdf1dc233c22aecce30aba33ca283ccd90a0e338a74bccd919e233cc6708e9719dd392666e8cdf1c9233b2768ced119d935166a28cd89b033604676493f927e33a24a1cce9128633824a0ccf312823382496cced125a33ca498cced1262338275ecf4519d124e6674893919e524ee670893b19e5348e6918cec940f281c6794a05940a33c24ffccf113fe33ca0d9c1b319b126be4d78cf294a329446794a5394a633ca4d8c9b119e5269e67989a719dd274e4e98cee93a3274467749d593aa33ba513ca2719e128965128cf087a70f4c67049ab99de26ac67941e183c2336a4bfccef12fe33c24c1c98319e126064c08cee848b09bc12241b18362335a0efc1df19ad124e66e849319ad08461088cd68d3f1a7c674469b8d3633a22f1cce50bc633a22f4c5e919d10de61bc8cee9b5333cc6788cef19d636a46704a0199e62804678494599d233844a28cf29b7f33bc6798ce119d636fc6784a5599e629546704a5794ae33ca52cca5919e5280e6798a0319e115ae679856b19b515a6679856919c1128e66b8ce30946337224accef092a337224fccef093e337224eccd7093a3372250ccef0942335a254ccef19ba12a466b449b99de126c671449199de124467144a799de335c2538ce293af275c67749db93b633ba1aac35519b922be67288af19b922ae67288ab19dd366e6cd8cee9b3b367467748ad99de22b466e49e393c633ba4ecc9d919dd27764ee8cee9aa733b46a98cee914b33b44528cee914f33b44538ce49aab3554676451f99e2147c66f451199be1444671451599e214546714da399b2368c678451b99e2336428d8ce28a1f33c42878cd88b1b1634671460d8c1a33923bfcce519de1dfc66b4ead9d7a33b21a7c34f19b90d461a88cdc86870d0c66e434d869a3372308c61119c937567568cee86af0d5c66e42f599ba0bd466f42f799be0bdc66e449999ba1264671448f99c6123c66e4d2d99ba34b46714d1799de345c66e4d7f99ae375466a44a599de33742528ce29afb35f46764d2999ca35fc67648a999ba22a4676497d99da34a466e45e78bce33920eec1dd19ad17b62f68ce8811733940458cd4811f33940478cd6811b335c0468cdc810f335c0438cd48d271a4c674469d8d3a33a20a7cce1029e33520aacce102aa33520abcce902ae33520a8cce902a233520b4cce902d233820b1cce102c633a20afcce102be336a0b2cce102ca336a0b3cce902ce336a148c29119b5058666d816119d10a5e14b8cda82b3336c670815919a90a6e14d8cda8fdf33ac3f78cd88eef33bc4be8cf08eeb33943ba8cd68a4b33bc3bb8cd68707)) (q (ReplayFast.packedGroup 6 0x1d2c3aa85b0a14307ec1408854a13f139c608c35b07250c8e57e909d18ee2e1c57f8c111c86081410781c11d1210343ce879b09ce150c191509d98c22a8c19f82dd05be0cf41828307000e187c439509b86be0d747e0833c95fb0b6c57e50999712103284bcaab17e54256734885ca12703c47869076a1233c34846508f9032421a4c4c98913c942360788184a11741e442e50899a6a0e942698a0aa10f04d42894cfd914a33f2842c19d033e25e254cca990d19420e29585989ec7313c6298cc119062fdc5f386010b92171c7884cfd9c4e03e467e8f071afa3ab46f18d5311823d8c16d847f15fa420619f907f96da33045ab4f638eaa03e427e87d11ec621746278c5919822f345958b6d17ee32fc5af826304ca0e4c32886552002066c1ad835d0f3a3f04553907b88e60cf27b1c75501f213f43e8885d189e31646608bcd16562fdc65f8b5f04c6099432a90011442087410d819b033e3f044bc833d191211cc754ccb11d5133f667e82c49e4f32c47b14cfd9a1e03b478384fd0fa23c9c83d8aef15e633046418b2b16da2fdc5cc8c5304c609941cb83930ca219543ce80c1033a066c0cf887d06be0d6c45985b10eaa21546f5823316422c8c64d8c77181e2fbc67e862e9bd7205c4098b1d8c5e1b6c6f58bec91672f3c5ea8cb11892316c54b8b8118162c745a38873000e103436d823305e215244ce88b2a0f73f647564f279e0e1f4427e80ed1afa3ab403f818515de33045958b6d17ee098c13283970ca219543ce86f700460b6c793907aa0fb32bc57c507b81da01fc0c28aef15e62bb46608c83199a2cac5b68bf718a62afc1318265072e0e4c328865510aa030437b802305be0b6c1af8f251d423f0438b871b0262012a83ccf8318b141de09a8180a0eb0d7c317500987860d7c804507382c21a9a70fc82b0dc50c5e09b807d02fa0c5c57786d519822fdc7884baf881a387c5d75071900e20644d38d34a0df194442a8613100e1a82836ca0314b941ae16f833ea0cf051c833506983860832833c8f11af622043aa8855189e314c6608c8317ee30140eb8f10a0cb20642a781350515418e52e897f0ab941865e2905f994e2d625bdcc8316f5417609383b70d4e201c526505b9d9a1f3477a50598f9a1f4408d5057848a09b282ac7ab0d49414e21d82fea09f154c82750518d521a943d5863ca09f155c20a47b59ace3d92267c3d71eca133c1bf438191c2135c1c041158f6a0912082c105022a003a826c98f11ed3a4e0268e92977b2efc5de504b9a5a155c2cc504986ea21da79ccf3903a53e8e1ea8fa31ec9411e77e88f4863b1b6c18e85dea08b2adc17a839b082a155c1ea504391ce236a820c1370d153d560bd8aef15e633046418b2b16760994131828d033a066c10d8f549edb0a2c146824d043a070c10786db08fe3db281fc56d07b940f600a86ed1d4140e603d83a3830a06467d78952824728cc69a83790fd903f6159818d056a3c0c0a680fd090a06448109039090a048c0078ee90201048e3e78485001a048c81e87550102217462c8c53179a320c5af8b1b17ce0e8a81ec7cf1ca21d5c770503b890a3a1281cc2b31e0603f4242819102263ba62788e849b1b244c6c644af841a0cf40de830100bd0e8e106820f067a0c04774419185663c0c07e83a3056a12bc0c85025890a39f2800c879144112be2578485194a23a48129000994b13d43e887571797217462c8bcd17963d9a257c4f50fa2121406c81130a52160c5e18bc51982329c5958ca504ca066468784af0eae10fc4b089ce9a1f22947134c818eae0204106820f067e27344e784550e42067c16f8d0f1e8e2dc6405885683230acc15a8f0301fa12144788f070eae400476640fd831e053415a818d03220acc06c8b71189e31646298cc1179a320c5fb8bcb190203f427a84f112fa0404089800f0f9e40d481d903905420a6c42489b3063e3d9434d805ea077003c81d8f1b063d40ee4a9852d1206245481450399b661a9a81ac6130ca12dc615a8f03206621740c682b51e06063c1d1903303220acc20b87cf0226040c278800f01fa2f0c5e28bc71982329c6418b6d194a32045b8831f06ae11ac24f89cd206a273a819c7570eaa37525b8c14d16e240cc4be87d11afa1d5c42e50379c561aa2819c417081e40dc44b8dd5065a1d5443b805d2066216c4a98807122a17ca81bc7570912273481b89cea0671f3c42e4b7186ae11ac24f8757139e40cc7078b70a06f217481ac0d90f9e044c69f8d0f0e32216a819c0d9082e14dc298840d170232c4644885d0f9e044c69f87d11a092dc6686897c81fb3c0c15a82b316e203f2818c9eb143940be42486a8a04f1d547284b718b0612246ea88ad0eaa21dc5b888eb1bfb1f3c7284b718fa237f21d1cf03056a0acc06c82d907461f4427a902705ea0e5c5b68b711982320c5e18b2f0b06099424482011bf940b642486a6a05714fc2bf50298ada3d9207ec0fd0b05409e27a87d1090a408c7688e7ca04b1d547565023890a408627a8e84a03f1ce442e501d81020cfc803c95316b2329c63f43a38566401c16c80d907460bd42789016a03718cc80cc5ed10ed405e1cb901596da33046e9501399822db2808c4891ba9403e4758876a01b2f0c805ccc116da0e5a1d1c2fb074540261ae8fc0a00f25f417d8ecca00b1d641635003900e) (ReplayFast.packedGroup 6 0xfe416250c18216003a85fcc130db542de4b38a2099cf0fe4760887711023bd476683231c92122c15f90b71a86355467382ca9eff20dc3544ce78eb21f647e3885d189e31646298c5519822f346418c5717ee2c6c5f38cab041a3e2430089cd038206fc4d28c97193e32cc6248a9b17ba3dfc67385dea16f3b041fc8e49057e21dc77a8ecd06460b2c3ec848b110220643ab8857189e316462a8cc1179a315c6188cbf163632ac6b88d55216d42f632886190c2e0ae285bcf89041e08340cf81c11c723f9c50b8a1d170e13a41258c771f4a31843d0861b10e542c60e0820c83571d5c42b8c59179a2c6c59f8c4f198232fc0d5828b1c76070c10e821f049e17567d28a2087f30fe415783f91d8221dc77a8ecd0646175449682bb05921f64077895b1a8642f43a9885d189e31646298cc1179a320c5fb8af717ce194430990b08bab0fe416483f91dea175462c8bcd15ee0aec0779077216e42f6724807f1a8542de4958ef50baa313c6608bf720b60fe462c8bcd15ee0aec07786510c26314c6418be706463b0443b895b216305f409381370d4a17142f187530c01302e4d8883887f30fe460582b69fcf3f9c27484fb08193b2614781670d51302e19183f91d8221dc77a905b0eae217462c8bcd15ee355415480ef03090fe6760887711023bd4766832318163b243ec80ef1b020fe4496895b19aa236c44a848b030a3d065778af31982320c5fb8b170ca23e243098f11160320dc35043f99816360477a8ec901de3b343ec8ec110ee22041fc832312ae256c66a88db112e22543ac8f7109163f1c58090b102fa2bbc5798af11982320c6538bf7197e2c5c5f28f89041a083c3008f111c7207040df819d0bbe28745ec84e919dd2c063ac80ef0fb204d40be8aef15e62bc46608c83194e2fdc5d28b1717ca19547c4820d041e18042d08f11038206fc0ce85df1e822c02858c127026e0f5c35486a506e620ac31e4ec998160b0a755cca9139932561068f89041e07040df8007152e2a6c6588cb315f2325c4d289c912ce25940d74c0b86463b3482d875710ba315462b8cab18a6320c5f38c59179a2c6c6278cc118623b0443b88811dea0b3c66a88db1aaa180c2d0859f0b3a122c1068f89041e273c4e681c1037e259c75181af15f232c462d8a971816325443980070db6269430f880d1d5534de03d8d72847f1bdc11f4a999a5a0c8455b4323864623a2543c6510caa185c30c859f0b420ae2452c87d067d175640c88f287df0dc46934323950e0c8c1f78d37094e0abc78382bb216613f454c85d51a1e255c6be8ead1bc6229476488d71a4e42c41ea4ec98fa2154c6b384151032105c42c8c4f19822cac5fb8cbf04ca195451086f7004606b42cf8ec8a167104c20785572105354e68f8aee9a6f34dc159832307de34dc68785d5057e3c1c3e88a991256256c7568de31aa61d5446a88d7216a42be40b8f6310a92c96119836f164a31245b34d378baa2a647838ead1bc6354c0c2875511ce2bcc3e68c8318a6217254cca99057e03e46874a9981e2343a2eac8a51c4e0b0c15b80f9059235f419183ef0baa049c16581370d7224dc7568de311aa235c85748b380f605ea2eac5d5165633045778d5321651756543832307de0b0c78384fd114a389c3ec826504c606740cd819f043a086c10f88b31bc6230469188d311aa235c2ea895b1d5a354c64d8bed0586087c10d90b7217a2a644128d671a6d42f62cf82df0caa0e5485dcbff21732f345ba50b78c5e19445ff8bcd15ee05f485ac15d215f0f5c352805d19d52a66161819f215e2a6485a8bcd17d62ffc32886550cea18043a18f7319ce00d448e8d6714ba26ac19583d4a16b2bdc859c17d059542c602a832aa15f300c856ccc116da0e4a855c3932153404c57748b386460b0c78384fd114a389c3ec8263043e086c10e8265033e066c0ce83590baa326c5b188b31182378a4cdc823051917561f78a9f170a303c003840d0db600d40df806906121104239832b13360f5449a89370a9a208c2ea828d00962cec6418ac4933714bc6b3882313360a3467ec4571672329c5cb48b38fb2098c10e821b06dd0c8e687832319fa22cc07880f9058133f619182c891670c8c7838cfd059622cc15b50a7860e0cf2852c2df210342041cb5009a0120f0284dc3c316ee33345aa833c916722cc7568e4389fa1f6403e8fd915de2bc46608ca716562db45fb8b5904c6099484f839707261954328821b043e06740cd835f10fa18bc5f68c9b170a2d0c20682f108e6426a459c13509fa1f647e88aef15e62bb46608c83199a2cac5b68bf7197e2c5c59d8b99157e098c132909f072e0e4c32a821b043e06740cd819f06be21f44598d530b62390c64d8cb52142248478e90a393fa2872850c1351e220c5c3a188211d1338ec7cd4e4398be2a7c5c28873000e103418a85c9037e012a41ac8350dc533f616183239e0e33f44528e2705760afc15483231af9352e37b8023035d0c8e078907715de33045b6909f0f9a2fdc328865515e2329c5ac8aed199a2ddc5798c8318a62cec58b8ba5026a01ec57e8d4b081a11cc181832305ba0cda6a5cb81170a2e1c5c48cb1193631dc6248af9179e2fb484e8c131c860d7c1ae8d4b0f2a42840fd88549a973a246a5862ea1431e743ca82869c870e4416e82df0662390c1dd90a1040e))) (q (q (ReplayFast.packedGroup 6 0xc8c30f8a771c4e24b46a887591aaa224c44a895707f222a4245888111ce23c418b82bf09fa1f440d58aa50312061c0ab81511502003c49986a1100e20f442b86e318b216ec5e6867116be1c1c19f8aa985b200ca0d5c7d109fa1d6440b814703552a9647887591c4e24b481b86a5100e210c41e86590cba215c3c386e3189e31646608bcd197e2c6c510820f12c206643844a9798b242e47cd41ab90ae313c62c8cc1179a2db465f8b3f1636287471d89e71f36297429781aa950318c434b908892af239c71383f91262187c53b89568c3f23c41fc8323062e389c15f84fd11020b2c2a9c75710321f4442b8c4f18aa330462b8cbf1956288450e896312ca27ac4f48f0510e6318463b8b871fce11dc4e6431787f20c8c2a980f1062e0aec16487cf0c3e04d483b8aef15e633046418b2b17ee32fc629865515022a5c6bd8927114e22543a98855102e41ba54bc7cf01e213f486a826514422174406802312ce2b7a540c8192125187e2a983f90c3e29dc321893511ca35ec4abc89711262a8230fc31705920aec2a983f90646187c6bd88a721ba22a230fc0f10f9e206442c8c4f19822fdc3288655189a333460d8c59179a2bdc65f8b2b09fa3d3c13182651442287410d821f0dee008c4b389e9212e3c147928adf1d4205f40e6803d0e450c5e1fc855301e20c8c18b8d7b1102255c09a861f115224b403d848b11662bbc5798af1114e22546608c83194e1d645b68ad5162e2d645f2820d041e0cfc30181c1037e109c0108f9b070a2a046a582cf04b23d02540caf915fe32c463b8a9717024274003840d044a031230fc3f912ae04d418b8d7b1102154c0788323114e22a46aa8759091622cc86e8aef15e62bc41618cc11906329c5b68bf718e22c5c5ac8be5041a083c7c4833d067e18040e081bf033a066c16f8f9b0c3e096478885de92af0c5c6bd888111ca2a041fc855301e20c8c49888a7112e22a44498d550eb2122c55090c721ba2bbc5798af1058633046418ca718e22c5c5ac8be5041e08347c4833f067a18040ce819f033607040df82df0636187c5a685df19663c7462e8f48862f154c1fc832312b20c5c321892715520b0c6c084fd0fb204d4078817b15de2bcc5788cc11906329c5958b6d17ee2c5c59d8be504c6099410d819b154a34a44ab8e42954b122c7c48aa495531f343ab8f6d10b9255e3ac8f7d2141190e1fc8f590646359c49a88ff11a6235c68d8a5d1d56119487343178aa60fe41918b7f05860c5c6c08642916f01ec6944643826a13f43ec80f102f62bbc6608b2b197e09947a7819b1552153c09a84fd02f62bbc6608b2b16da098c132909f072e087c0ce819f03363d541788823116e2d2218bc55306462dfc16187d907f23d64078895711fe235446b8b89117e01f43ac8643026e209418b85c9123a3b3a321c4fd0fb203c48658aef15e233046538b2b17ee32fc5f282650caa194430081990b8a1a8442f8861105620c432186e29713154c1fc832316fe0b0c47f88d711aa255c27e87d91eb203c4694807b0916420416e82df155205ec77990c896ff0fe42a983230eae0b3c4ab8f6d19ad2a8e5c38b8918ee31245518c132189154e1fc832311e2389c45388a900fe154c15d82c916ef03b43e8892b8ea6422a2a9c3f91c4e22a4453807f1126225c44a895712b2220447388f1064624ac3ac80ab09160b0c27e80ed214a154c550813502f62bbc5798cc119062db458b90b11f352a866b38eab14ba3d9406684d706fd154e27e848b01da420416e82d91f8e154c09a817b16ee2bcc6028aa88aa703b42a98137104a2a840bd455381da122c2a98b7f024e05a40b1880702f6003c3508af30cc219646418033162e3fda873c72d136d439609b881721a92c2664d8b08a1c703b43e88f0d1fa143861ea80cd02dd437e3a9885ca1bb01fc0788753030a39a47ef50db8ea6144a86cc163001d435e69a85e1136d43563e690d390b243467348180a19f122c19e50cd860e0c0c79d50cba0ee05f409383d7063e33aa864c12721912aa62458fc715e62aa46418b171f11432635283d71a4e17945c1c55706552aa65778af11982329c5958cbf16b2098c50e833d0436087c55449f78eda182c41586a08c3f2f645ee8cb31892317454d8b8316a221cc003840d06360d7c4fb89190c3e233a843c7cd10b93db60788c5918a62f346418af717ce431c45488db1a5235ec46a807d0f9a05f43008f63024e17143524eab9ace0f525e9cc7717a52dde4598aef15da33046668b6d16ee2b847cd4c058f8a24646418f051d552dfe07685531542049c4594aa189fa122c5778af31982320c5b68cbf162e2cec1c9820d1f120d640e08e3907ae0f5450e81270a5e1f147b6492b87f20c8c3ab8b7f10323f7c550908718b203b44958bcd15ee41da5bfc8e71c4e23c44969087112622544038817211218c43504aa186461d5c71383f910323f7c62c8c53179a320c5bf8b3f15ee3014843892b154224ba843c3230eae239c71383f911b6225c44a8d55210e3e7409381370aa71a947b283d70c6a154a84bc137025e425c31750c780f60612862c0070c3a1b6a861ca17137e292a7acc87511fd2a8609b88190a9e248c83290770d162a84059879d01d23d62673c725109920d61908f6507ae154e2a9837e87f30fe467382b2905f20bc41a4ce799ce) (ReplayFast.packedGroup 6 0x2efc5b44b0f977e2c3a61acc49217d30ce6248c46986331246204bf198922fc25eecc4917b92f566248bd495d331245744ad198922b42586cc4916192fbe63b8bee97b731dc5ed4b4598ee2d12567cc77159d2d9663b8b64969f31dc5a7429399360a4a5cccc9b1731103664d840c985f326c72a4c2599363262611cc9b19192f4664d8bd09687326c5a14acd99362b3260cccb318312e5e6598b96800f32cc0034c219966322a60bccb318752c7e6598b1e95f732cc57d4bcd9962305a5a5ccb116952c166588b0489932f342644457979a115a216cbcd085903165e680c480972f340254b33979a2cca3d0cc570f411c8e62b87229737315c5cd4ac998ae2b2255fcc57157d2ff662b8bfc980f315c6034b3198ae2cc260fcc83183d2b1e6418ac6956b320c55a4ba5994e2e9256dcca715b52b4e6538ad29563329c5584173994e05ca467ccc1119d21fe660887e982b330460a46fb99821bea5caccc117292b166608ac4804f3304013488f999a223a5d5cccd17552e8e6668ba2971f33345c74ad9999a2b62561cccd15852abe6668aae919f31c44674c1f98e6233a447cc6d111d21fe633887e983b31a443f4c1b98d621fa439cc6510e5306662e8872982f316c43947a1986a1e8260acc310f41303e61987a0981b30dc3d04bab985e1e82391cc230e452ea66108722974f30943914ba5983e1c8a5d1cc1b0e452e7660e87228df7305c37d4b9b98321bea36dcc150db52e6660786da972f303436d44c9975613225cacba509912e4e5d484c897232e9c2644b8f9746132222bcb9d08ad2e365cd8456970b2e6422b4adb972e115a56ccb9308ad2b5e5ca8456885b2e442164ad5971e10b2569cb8d085910365c2840c818b2b6c0624ac995b20312563cad701892b1656a80c495872b4c062404b9592012a55fcac700952ad6562804a95632b0c0254aaf957e012a013cab1004d2a6e557802682e72ad401340079536001a0b8c173001a05c26c2c54f1b093e861d9905c9eeb299c5314f5d89123d72540c63315013a5e40b90e28ce7299c3394dbb94ce36ea091ca67024509ae207826a98271b846094bf7826e2fda6dfca671b7d367e5338d9e94bf299c74b4a0f94ce297a21cc439141d3dbe1ef90449b53299c6d44d078e72341a4fbc6b313ed37ae05e909695330f7c54c4d4f8f2a37aa670c0f11a9d199e27a8ce0848f199c1234f6d8ea640127abc41320953d561f48fa09dbf04d476f4adf8eae2b7a6c1c5431b0536c62108db09c53121c4e7456783fe40f20ecc56703b12ade1f08ab69b4f29ac6d34db587c63ed224fc49f1c5132fe5388db498c300847e941eb8e6a07aa5c3c55b1a4d2dde2a98b7705652c6e40a87d10eae21546278c5919822f3465f8b1b143a28844f4896312ca21cc71c8c6118ee2e1c7f384771e9307241064f418f5a282a5bbc32311e20fe478e8b771aa13c762a982a89d13059400747f9820e3ff23f3c7f90fce1b8a721c5ed0d4938ee0b0800e9b033a4c3524cf38c6a1a922a9c95d0aa5335e35386a100ae17ba62fc3ab06713156181833c982720cc608c9af21112fde40b851297cf16d43714b6d940628ca595c9b114b92bce026816c95733e247ba820c9547172c0358600954313946084a9f86b6426253bcf65019a0dfa493c2db067d190e0e188130519187e0e6828c8aa7256c1fc8323062e06ac16282cb057e1d5c3e780f90aa629dc32188e51af625f44938881112635544538895112e2a845c4859d0b4242bc551861e9263280469a461f81f21f3c3ab88550c3e313c0938cc10d4a2fdc81a46438aa629dc0d583f9062e0afc07c82cb0f9e0b1419187570c8613f44988ab921be313c6298cc119062cac5fb8cbf17ce09941318651143a066c10e821b043e23244fe8cb5196e326c63b8c5f153e2fbc439800719e618ba498c4fd1eb203e43e787571262205c42b8c4f19822cac5fb8cbf04ca098c32886551e9e28740cf819b043a087c30b85b113fa32bc5e7493189fa1d5c7158d2919aa122c46088d311aa3014579880710ae313c4988cc100d22cac5b68cbf04c6427c50e821b043e27f457bc0071eae32d2579c6a108c2435a498c4fd189e31646608bcd16562db458d8263213e086c5ba455383560fe418b82bf01f20b2c3e782c506461d5c40c8857189e33045fb85531af6220445389310ca21954309859d0b4222a46aa889518261a94093861f02b924c66bd8819120624bc83389308aa71f3c3ab881910ae315462b8cab189e330459580f909fa2bcc2a98265131a34a457b81fd13992d866598b608a2b1454284841498271d4c7b190de980b01d416e908096bf098c1458ee516512ae62cf8ab91e9d2a8e4038d35140233e230fc7cf01f2122c42a8eb3189e31646608bcd17ee2d7c58d861f0ca20cf47c484f709ca0c145514be5833609925c4c65517033dbc3014b7f902e23d25bac20d041e07040df819d03360a9a57bc7d90eb220642a98857131a313c6298c551982320c62b8b2b197e2f9c655826315ee180410e821f08ee17347d447f78fee19425acc59d0c052cfe4728cd495472a8c2064af7943a28844f589e91f8627346568bcd16363e2410681c11f4d2bce24587571032154c42b898d1fc506ae18b81ab05892a9665189ce92af26444e641ab862e06ac165461f96ea2cfc58d8e888357)) (q (ReplayFast.packedGroup 6 0x3cc5f24785881e149a043c0871a1d03f626a837e810f021c0d582b2810f1e140d58f030eaa4444043892f0222044c84984f1006a03f40408583178a2f24702905f14b6384464040fd83560564849810d02220c7c07e85611eca348c46d4c81a23e32025b8c7bf16e12c6e0cf87cb04c91b1e43d833e810f06ac363892f02b237040cb80611e061e144788ef51c4e239c27a88811636021a497c7850a7e1b1c0d591110ea623c477a8e2709e640ac5e28bc914b638447eb815b125e39fc44a8feaa28f30a43af50318f7a40c28a2c9ed14953d4e48e8f52a27b11440e9513b98e60cfa896cf05224f232c1c941ab9aa2343c2a981ab0f0a44ec088811309e20b1c896912722773bd40d582c70f0a44f416084f1225b23c4412854109121d642be8bc317822f146f68ee51c0a44b489a91410db644ec8a1c13d227f086c145513d9dea1b1c89e815d032e01840d582c70eb2122416087850a8213c42be8bc51c0a44e4244854109e215f45e28e05041e067c10681c1223e3e245e18ded178223c48a08fa7186a2ae4126909913da0d845c7513d9a1e154c0d582c70eb23bd4478878503560b1c89f854f091216045e284f114b62f0c6f69141190644f28a0c7c5206144fe0d582c0a24f389c49791269f87273c7e189cca27b440c5e28e05178637b480984f1226a44dc36d913b891244e4555806b157144e60cd8077041d44de1ae80e1072544d64b287d7144144ce4bd85b322632f54648512f8436364a896c1c30b8e263c5d2512b8a8220643e888592253316472e8dcaa24f1b1c7218e26a24b393c57c8c61072d447e24180a9833a083a043c92f0d8e22a40438897015143fe36f884c9e27131c1184e7f8ea6215c3e487bd1152121c6b889cd1e2624647824d55890a1602499ce5d222d05d6004800b02e906ae3c286c711e23bd471388e7035624cc6f14bcb890a3f52499c4f310321d4c499492d85ba0e5a3c2cd510f0a0ad468790ff0f0a444477a88f109e639fc3e88dc08f0b389c49688811dea43fc47884f31a1e239c7b688a9112e121c3c280d90206424c01a8f6717862f148098a5b072e0e4c6b882dd030e133c1ae835f05711e1671386c7125a2f2c44b88a91a1e3db43c288e71dea23c487f82c71aaa049c0a38197015302a42674d55890e220427982c1058e3d9c6aa8bc5178e3f1c7028a5b1f1208341078d71139a07040df819b134a325c0038c19172e188c070821b06ca2b1a5e5c7851c4e3bd487f88f109e6343c3a988171267216c62c8e5d1ece22a23c2ce27125a239c4788bcb0d8e343c721893314ea20dc4358c1311260b1c84486df0f09390e330810d2126401472149339c4e24b44788bcb0d8e447c80289591126225434c89330d4219c441e85bb0dc5448e0d78208a23f1b1c87f8e27125a220477a88f11a1e065c88f9121801a441a88fc0610ea613cc6e78d57090e3d9c1688bc51c0a417c52d8f89041a083c19f89cd139e070416e82db134a25940d78b03194144765ee8c9e97972f2c77a511b8a6614e488cc7291942269288bc53d1f3139fe73f8f02a22b39742c1511382b640b2888c4891e05443e27984f10ff92f2e5e58d50a21b087c10e8b99196a428a5e5c7b921fe343c4788e27221a22a43a984f317954436713892d11e229d4609832ea217230c50e40879aae021c884c151220f18d467551058102083419e8451060e2692881c4f11fb5440616e833ea1ff154c15950fd97a616fa87dc86b21f320cc87bc82d0dc543d603f83a2a1e72fc45b350f195562fcc31645d78526175c61750ef9ace35dc69350ed9ace43ae6bb8f64a1d316d43b686e321cf20cc43550e380fa3c6286ec05500a611a2339cd2f0ce518fe31f88770f621eac665494787a6349c44e8946a1af349c06a8d2711c618fc3d887ab1a35435603e83a2a197178469287250c21432648789091a9143165368d671d8a42fe28a8598a15f1f2c3df86daa09b273c4e28477209942860b4808f0d5a1794636509d80c2310284bc009001a0472849c10d0206003a833c169063e3d9256ac2db033a11fc56a8b5b067d417685c8c86a09724fc49c8876a08b30d464f89a2a07b0e441c780e109ca0a9a81ac28b051a086c10e81c1054d40160ab8151001d3ff6492829318e930ee03d8c3a9fef206442c4fe78dea16ca7e9c6ad18d21a827daca7d1ace19cc2cc4fa99f1a1b6c74f8b0f0252086c0c08aed1dca0a2c143854d03a53d5e1bc88431a693956484895099c706140c180dd01d204bc74f4ccd905618c47374cc1812e003a659c7551df532c609a8ca792a63ebc0c14c9b912222ea64cc21f103a27ac12f8b3318192a963bc8a8910d521fe4b1887f15492e4e2a3821d172532364b18a16972713a44f68b92991722b443b4c838e8a31de4c789cc98e730d47c68d4905ca3a7a638c271040931b63528c6b8c62196c3bac7690c2104660848119001d1da63ba87690dc531a631981ee98cf16d43ba861090031e8c4004c658fa2409a62ec6a518b718cc6bc4c57894e29cc1d28599135620e2624c1691eca01743544c4781da3106402818498771d5c2458955190e32147ca8f6115033844106818304fe216a34cc699150130de3ab8ce284d729e41354c1390ea304a5dfc3e71ead2ece5df8bb295d72efc5754ae3977e2b8a581cbbf16052d265df8b4896d3) (ReplayFast.packedGroup 6 0x40d2918c847074948be2ee911d134548b64ff8de298ab11d462a522b8e523282914c0c702d9489e42386e2a44b2484183868b077e030c3164d818c1a3602911c98b2443296c4e640a793d2245c52640298052029a909ce0b1f3146be27992129e7b13cc79e8f66a2eb3e040948d3898ef1d0463b512192ca1d344e750438b8e263c3468a4f180e334a013c073004d27c64f89098a053382c0c04f5d9e163bd648f8d489d0f01cc74f4e7793fa286a713c35f0725354683c885a9a1f0b7c1cb4b7780fe24aa4f8c35d1a79021e0438ef491e301fc73b47858f0a15c2473cea906123c9a3edcf9104b91b0e243807f1cc51a6682f833c86cf1e641314317800e0d9c67740ab912e0caa043cd5116ee1b0c04383170156343c53a87db126a23c471388e71152225c44a889309e601fc7b38bc71cce1a640c18127026e40a234cc83722421a6435047db96ee343c04383171aa223c471384f3110222a47b3807f090e2f0c5e290131bda417c19f833d05ba0b7c18283031f3603b406e83871d3e3f048e78c3f0a6227c45ca8a19143a1e4c4b287da815702ac8214a3f86b20f5a0e2caab038a1ca2494c9cd139e28fc4b2896323bd233e09b85410c433a1c0c043a9824e04d414786a6815723c4687831709e63544043807f16ee121c7b38bc3178a2f1c6f6905f1cce0cfc16f8e271102188418b89591c4e22044738d51010e01fc24384f31ece2f1482f833d06020cfc16e82d9178e399c5e08df31c8a2f0c5bb86c312520ea48ba9121112a15048d7816902c605ec00780d901da1fcc46786590c621a5c43587651eba02ac0cc8032919f19c435085bb1c3d18869058e63188621cc076838713d2245c50c8a1d119e259431087daa35f0c0409381290082133c1eb8f651a7a0dec5a8857108820c6a890d121099d45d6147816b1f410ea619f82df05b60cf4183830322ea0ea27d0d1af0d4d0ea619f82df05ba14fc1d4817b2012037448c91dc87530cfc16e833d02560ea41db8fa123ba184c467521f97aa16ca90ec9e914390c5e5bb86c3010e0c5c15b521b93d61e4c50e5219985e3a742065155a2aa0c6290bc5b50cb21a8470fc8311c3d4856318876c95772aec0c152139ece2f1c5e48e671c22482c8e5880f241b45cc902920ca4174844905806500e22aaa908c0dd025a0602907c0af155548368e588090db5482e0c2818301ba03a40998aaaa05f05ac817520982d640b2903c127026a40b2902c74910b9480e4148c4597323112900d0a1023147fe22e832aa3fb1ee488791fb9cf621628fcc3d700ba184202acd2700aa0f528fbc4bf04c547d6005800d014d43660b490d8a3e7121403d8e62a3e3313c62c8d1f1cba3d84132858303fa06128f7c33d06023d928f6cb291dca0a1a8f5cf05138d47a6403881902d61a9a8f3cbdf0bb947964f68b9496ef2ddc6a851e38a9e293a8f0c72922e5477e1568e390b7e264452551dd867e0cf416f8fc0a3b72cf466951d992ce3cea8ebcea915f206b28eac73d23a71d247c651d187560cea8e7c2dd05b60a9a75cc0ed0fa20e4c1cb826514420d7c214887b0df23ae28e6c3c316f62cea8e5c85910b61cf48b951c981da1f448694845908a34928e3c75721154716298857ea38712942cc51c18ac226a28dfc53b0b0146f60738d3ca37725fc4e88d97079946e62c1857f08f211b48dbc535213146d607684f11cc546ce2bf85830a7614d423c8728a363010c30051af8c6a133a8d6cb0703a52a7e79c8c35153e3a2a054c47f015146ae1188b2717e546a629b91a8a34f14d48d351a984ca216442e86ed083a1c3440488f6a34f11ec84c4b7796ee343a8d2c80b10b145c642d917110b912c62588414a347001c69e8b072132074c4f6898f1495468600f8f20a33f11c42b5c5370b0115962b2856b0829467617a83569e433c8407f5111939a4444300519b8632320664081d2a333455418d5197867e417c578519596922f5a8c9c5bf232311c48c7c5390b0146362c1857f08fa11c48c5c5330b7d462629b88f6a30f262c4e651858dca1b8a8c1c601014a060a8c0c2d906b20e328b4c96722d145fe093817ca2fb1ca485750d1902e04dc868885aa2d312044e74b77810e45a4821807f16ed45ee4b189c4907f20fc42286e2a2f32f3c2d9517792ce45d64f689e91e7545ce3e487bd0db545c63e487bd10221b6a8b7c8791fcd45a68b48ef4a2d73cb43005169a086121c043807f0ea645a48b580e922ce2fac62c8cad11e2180430190df10b635c43e487bd0e2e16cc8b6cbd31f1945ae243807f0ea606144958ee315e2399c29b853120be37d4629833f0c02180c42d82db0e2e1bbc3c688f6a2d3410c243808700fe1d4c4788e2709e622047b38bc5178e417c6fa8a5b1cce0cfc19e89cd030a3cc416e8453063603748aa51679bee397419f838b0b05459618f81651ec9458e408880b11ed458606e8d3ca2bf166c301515d8b7e456e5a282f0a15704ac06e835d215606028acc57f0b06110c298847d2131455e0038f2717b22f3c2ef886d131a3f9c4e25155800e2d328a9cd71139e35245ea8fe6a2a3171c70a514f8f4621328a6c8131869452e09480dd030145267ef85411c3944b631a86a6a2231c744d24fd79ad62f1a0d5ca4d225a293a043cd510356021c15a4e7f83aa0c6c640cb4f16152f9640a885a925f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d1a6d5c0ed140b20147ec489d917a22666bb89a714b921066978a5c906b24440c8415382a60fb41f3845b05520abc39ac0ed25c90dee46b83dc85232104913415388b6156c15982a9055e03b4148815314fa3fa48e190c71f5a32141bd816b053e1cd426d852d14051cd626b83a70a5a346a1bdc55b02a629f48e182af08b60acc15480ed218e2bc482f859908d601ec8f780ed218e3eb46428db282a70a44159845b055203b415782b70e6a02bc0a992f9100a07ae0c08185006e052c0378c2f15cd054e0af800d0ab60adc536859903d6201c9118d2d06f6280c0a941eb88d629b42ad82a3037a07ac9758dab1a591cd614882b3055e156c15b889d082628141be84d725f620d497c8a6d1bce346c44c83a70e6a26da41ac45b055203b41578807053e23d49118c531c6614b422d855b14da211c6bb8835136e297297dc16b113a28141be82af0ab60adc14882b308b60aa407692fb11ea201c15181bd25fa4bfe24592eaa5fb07bc86a8903106a21da97dc89d140a0df4159845b055203b41578c591ec2431c7ec81eea5df17940074a05913a156c15b82910566116c15480ed055e136c5018a0525de2e1c4a3893ca5df049c0b58181102a399c976cc5311e922762ad82b3056e116c15480ed113a4bb4696859914da0abc97c816b25de2e1a978c3d307aa049c4818fb2a5db0abc2ad92ed12064b8418083d4913b227422d429188b60a449788b8711ae03f2304c6a70c121aaa97cc8151222411a978c55b056e4bc47f482b308b60aa407682af12064bb4696859914da4bbe48190d525dd4bde031806f1a794bc614884d51a622e1a977c90303de411c40a8ebca5d701ec3ab8185041a3814578522380f6433e3ab8d5081fb034407e489d91ae0dfa22dc2b325d60f842ad922325e20f4c5c3889d12060c0422d8a7d12a6321c6fb82af00f6433a22dc3010a321664154845b0656002400692ef08220bf408f8f2aa5eb417c16c833685fb0bf46e252ef8a321054977843101b23712978d2eb24460f8428c855b06e23fa4157904905660aa415b92f51eca4bc487652f586024b84979c0ef1e554bc64818943102a411a977cfe9055e4b86245807b25c20cf2976c2af056601ec1d182b2a5d7488c2ad83e111da21dc19088911ec9488e093816b02ca057c0ac800f24460bdc79588ed10ee2204974809d05520abc15b80ef0f9e35cc0be8aef1cce35846298f110eaa203c42a52e986420f841ab88911531488e0ac816b024e0f8428c855b25d63fa49748903122229b415792e709160a7c15b8af1074a1d5c91152eb82b205ac09385190ab60dc4157829125ce136c7d68a03190a14b2974c953190e3d8415792e780f6060a7f4ccdd14fa16627d0cfe91f414b9640290c6a5c7049c4a28f64a5c32d747d68184a5bf15047cc52dd8ea206ba96dc1c1037e3a9296cc7a50c7933b640c813520ca0a3425c8ceca47349dc07784e12472061296bd27701e2423426f9239830201cc91c85bea5ab01fc30152d39016204461a52d18a5e349a967c071054d4b36038806517862f1c5e48d1f1cce3844131818110b2217405c880b10221d2469c4e8982be3a22965c75709123aea964cb5b1951465e03882dd232e05fa963c0651a7929864298a611ae14b163b4860b0f4a1a8292ccc5524b1115e18184568dfb1bf43c152c388ea0c0c4c88adaa58321ac69a873913ce2dd41ad821d171d4926242833e8edf21ac92486a68b8321ac3b78d8b0c6219c42e086a70012002c0b652bf81c2086c13152bd89e2440c2c192bb89120ac2921ce27213e0e4c1ae9242a36f34f429d91b6a573448463b92b7a55a3e3295acded1a3e3e04959c265254e2882958c8cb14391cd639a82a2a55f19743534e3b82ce38ea956c7c524d3207493452318ada48c2955c55f24614aa619e833f060e0b7c6a4511d8bbe44744d252a78df210ac79252a59ec2060a951cf912132169461a52a180463a8294fc19b1d3d4a7640487bf10a94a6e29b830307854a6627585bea52f0c0c1de4ef193ce3bc294ac52f14c94a46407880925214a4e1ae83ba84473c941118ea0a2bf37d48af52918e8e30d2947c1390306399c5e38f5f0afe11b423c853121314a264b28cf68e571cac3988d348f571eac944528d81b62aac857885910ba20243a486daa517122473d88f4a5131ec469a528780f61d5c73652859a361cb452e528386060ce2940c46d08f2378429a85bea4ff03a469e527d828a0c141e1527b89be426293cc5c50d1949de0338131030533060458cc0a4eb03b43f35273824e060a938cbf11a91406692f86e30b764064007526f8eaa4092936c169001d49ae8b58c529c7b38f4815526993d6087c60a5267903204d4787526582c633ca931c0811e05498627880ed0c41497e2f48876a4bb178c43b51e58a8a0d6c27391e4a4b727b44f588f6a4b30cfc19e8305239d495e3bb86e2a4ab225443b51878e72461a929c5c70e861802928c21d0a860a2a927c32f10be49361bc83a4a49726344c8831aa49318c46c5524780e634f2922c08116e9490e69e8cb91a9227f4920c963143148fe39c886aa47b0b6c240833ea47704c491cc12b1d3d0e0e207838283c7078c02f52378e76478291acd1b12bb27fc66a408792ba021a919c5250dc526064c084148f5b28243d6841513560e9281ac28d037e) (ReplayFast.packedGroup 6 0x1a329fac6f700463c929f9c263050a09743ea8f3900023c929f8c907129d4fbe44b88bca7db322c4ff8dba8707104c1c151518b9245429f5cefd10b538be3aa80810916083c717885aa547087495153e98e32220c70a53e79032205c4a253e58e7a214a977c6a70d5218ec97753e3907e1a9c354863927c317843715051801a179482853df87263f5c2c153dd8f9a19529edcf4704094f6607784f51f094f5e4c7871b149d4f562428582a7a7113493dc4eb24f54f4603d8ee2a79f12242c053cd9c323e629e5cf8d17a616c284ad095218d0eb61d6857ea79314f409a8620a78f06fc034830502822afa9e2cc3519714f0e89b8aa104654f065e182d920154efe29e813524c12f465e88b208f631ec43d593bd88c226da760cec110ed415682a86a8a777344453f53b9841a09fc0c153b789e213d476653b5860a0ce29d7c553010e0a2c9d7828ca76713c42bf53b188f213b42be53afa75e31647b08e5d275a16042bf846d08f212e42df53af90b6216438987c70f7630d47c693ad1cce2f1c2c0857f08da11e425c9098a75b06040c180df2757019474f5329810e154c40c8f99178e2f247338e110302060c42d80df00ca1d245559328a753178c6bd4edd8382070c6778edc9843308464b51119efa444279fc06d1e7d4e9e342868b008617729d2c21d274730d49d0ccb913f94e7e57e8d3f12f14e7607c8e40a73742648e78d3d01ee0e5a9ccc4f51c814e5e2779098a72b037c69e539380e203ac0c2539180f64daa858c47321613b0e05f84c31d854e3e16f8390a71b21543748654839706b40ed936915fe4c94146828b0436087475081cd03954da62a69368a64b04bc9925147972e451a0e5c1ad1e4a2be457f821f1d521534144828b03964c929c5c26304be108c750538996ca0dba9c3d37719a94e163a992d4a70716843014027843e086c0778f731f1a009c74f5381825e019c0be52b3a0624aca1bbc37709b543ce06190f2a6ff1854328537d902e21629b6c21d26d94dee10f8c34a6f349440ce81f5050e0a3410f854911ed4dde1ba8d26a6eb01ac5ba537392323c2a8bbcf4f143a45dc5105349890611dc0fe9348a6e3247c8f14fe38eae3f8c47a536f8b8e070c5d1536d89ca098a9abc26326ae09929b5c13503054da62a3909894df020403f8a6f05894d9e3e793659c6a3fda9b1c93d07ad4d863e78e4aa6bf27c481e535da39a0a329adc41f083228829accf1726a14d5e20e8f90a6ab37bc4aa535388be10529a8cc7b129d417607c8f1b20ba0e5a9a7c7410b8e263c5d1534d8fb22554328934b97fa32129a4cf9104c13b9e1428ee71b954d1e44888bca68b1cec407885aa68737c459750c182024302948c859252221729a0c8152677387442c49f186b627c2999c7391ca14c7e26180bf054d3cbe29e8147051518de297853d0c6e4c7a72fcd6b198929be23c848708da01fc03680790102390478182c71cbe021c3e78f2f2676313c62c8d1f1ac23d0c72e933304aa027c2bf854114dd4cce7c8826309c215dc84c8b0d03b634f40d686d50dee074c32680bd05093cbe1638e411e06397c04387cf1e5e1f3c999533f90261cec42a53339f224cca72fcf911cbe4cfc7979333a66614cc2bb909904c2347c6279340a6673e4499884e1213234f49998c592683217442c870d101a30d2999cb331e86097c058828b050a20344098f389e5f3e4436a86d70e8e4ccc0e9932f10ba42646278c591a7a347c7a1825f1e5e098299fce5f1c6a4cee42e88590e1a1d1c4068f249cbf1f2c3df933b04b23c940d688130e762be442d8ea918b214cc72f533b8f7e1f2c99d8533267d4cee3df87cb1f224cec270933fa13230d4409873b267b38d442d533b8f7e1f2c2bf8bc317822f2468f8ee51c22097499c8f3910261cec42d533985120a144099337816234e2999cb07161e33bc8579332a66b2cc45e4533389c214cc998c2611bff347c6ff532f89c214cc2bf8bc31792347c70882611d362172996c885067e0cec22280490bbe245418d532b8f1a1bbc36d50f3919a18bc879836ea65320647ef873d10b21eec36d53279ec239740c28181231a019c039932582523a7a991cc871cba3f6a990c5411f0944564a99115190d4c7e6c383f11ec94c764e6931b9be232a2978ca5d250a26da347c83d0d1e210c3f386e30b7619c2975d2f125d63b141ea930986ea322a975c9a902ba4bac6a252f18a3a0e74693815d25d73ec4801c8ef10ed3ec609388dd81de116e7d8895487b7359c1f3859882bf244c488816a82a7054c51682af02a6146c22d815f07ce1cd41f6415f82a614542ad815f08c60a5c98d415f82a6116c28a82b70a360acc076858d0a12156c0af873507b519ce7da893b0ce50f6e762846913564c241ed893d1ec9057e9758ec525e223740af83a726120a7c1bf88e11a3523767b2890311ba411c07e9002a63734c47b2531991d607ba98bc77713c94c560c8817ea627057c00753118bc622ea987c98b138d4c364038e36a61701fc6205309824e05ac4888fb2a60f0bec21f52eb89161d5c03d90c725c2471c91192eb15e21c6c3c68451008a3d1c70293058de6083a981c20f260337c458b52fd8e6a0aa2450c7cb0e962172396c46511421cb44dc52fb912e21da913c905129d3c5622880451e293a961068b8b08a2011475251ef8e36)) (q (ReplayFast.packedGroup 6 0x45a44e38711137f30d44cdcc9f1349239e077808710de460c23a85c101ce03b4473899b129a321c7ca8df721e20b224cdca79010e240c4838909106e0b246b3807b0e8a0e947c4898b163232ac4e648e78f3617040778087226a21bc8c180e701da036c61a8f8d168e3a7c1798065067e2d7482f8b1918fe2534164910b037e49a223ac0ef010e17043cd80e701da036ca1c8c7d190e31ec6f68f431bee37cc23a886f13d2241489a91411432259c4cd898f137e3e349d588e69337291c5248823282d239e19e833f05e62d044738f271c9e151c0978045133543c603d848b28b60cfc5a282f288eb50e463f8a5b190e3e547b08c7d18f603bc2e0879b2306039c07680db21e211d25c7cc2f15562fb4a2786da8903058c8c244759de6060c9b58127025e4c946178d3d16c62fb41b5862b255a516c8c292b908ea12047c8909926d227b45c75185a30a03ec49e8762a8b7122c7e3945aa30b1abc9fd945f199a1db2878d43918f63c5c63e8ded01de17043cd918301ce03b406d806100fe05e4032807b19ca4614a3088250d1645048785461a7f6517e35f80870c22326c90b51858d7e021c481891312224612a2ec90b1299516e7c48f8ca8b3417c52d833d2496271a8c2c763230a181c90b54578b6e026c308544f8c564ab2a0bcc3526d14ade1798b4910e549a612b8204a30b1dec07d93110c211d8e35793fb24c91a8e7c48c348b8303bc043879b2306039c07680db15121704a28807f109e0b24357876312aa021c95b890512260cbc03f884f0d5e31f46438c7f1c663d847ca8df5135a04bc99286a324d220ac8c252b7865e021c03f884f0d5e254c63e8c8718f631fc7198f611f2a37dc6f98df5135a4dac09793251e4e001c5a08b4d0d46201c41586e30dca49a4438886f13d2505c526854d063549a66178bed16c634f41b5862b24d21d0c95b5269a16202a42df8f9126d227b45c846a390d61ce46c586010b8a1a8a3b1c7630e16514403f808715120b24418886b0f72513c4d68127025e4c946178bed24be254c63e8c871a3e37b47ca921d0c5649a47c68d930e9e09841388206a4bf240c35386a90c66497aa27c805010d22762f0890318b61a82427c91103223bca2e0d18301ce03b406d80ef01b2170441b882d109e514409b8a89010e26b47d68c851e360f846b385990a0a227445e88751415213e043846b109e129c66e807b1de62bc47d6905f190a0cfc16c8f1b28a91706a28944f010e26b403f8af11f5a417c64285c108d6213c66e833d067e12cc16c9455060a0c0c69e8e9f0b7e253c17190c8a8ab0f841b88dc48b835154043944f135a3eb46428a89129e3c6c48186af0b820cbc60988bca8ab2a241f08d670b3220e44d594539aee0e92a28c8ef1af1513e5448127026e04d4a0686af1ace493c3b7544d9a822c5aa25ca45129947368e682848f371e6c07791830592018c0979444a893412c2f18fd2a88f412c7e954459162021aa21c3d9167551060338cb0a87f321c4a6543d861a0ab2a1dcb3d05091e6e8c182c901b6039c69e80ef01da3caca1784e9185e2d8c12a824f03821e6c09a8549050a2cec59c8b7b1c0a35cc2228205286f23bc69b4d7387760f0c463836c8f37036c0738d3d01b203bc07684dd1ae63caca1781c109f630bc5f683e11b8a400ca1b83211ede240c6bb893d26d220947dc8b3b167a3bb46699041149a1e6c4f4862ca86f03b407780db01ce34f4795942f03820954a1d4d7381de03b48c180db01ce34f47938bcf04aa093c1ac8f2b285e23bc801839b05920704a1b83731ae650ee239807b040a2c5c719943981de50626b9d2e91ae6027464584770eb208145598b1712c63f9c79690e2a86f070409a8549050a2cec59c8b7b1c0a0eec18184451ae60812a1ac94d010d50ce4e3887b05e550c64dd92e8a85f13a427d9098a85b138427690989b3b0d5c0f78d9d05ee22e4007889321b950ae3e88e36a85323bc64554279122400aa12c3df1eca508e1909002a8430a2c2268286a83f22bc8015183a30603bc97987d110b25076629941b9c6650664aa8086a82f0cf419d841b05e550565398d6707c2166426e8839135629744f289e712c2286aa09c4790b05504642d88590e7642ba936c6a524ca49b2a07c7d11c9514362868414a81b04dc09a8944a5e703b4979540b9f5a50266428f1aa307205c40c904b10262034077808701ce03b406d8c3b23061d1c7c693251d3e019c458518381de03b461d881301ce036c8c18067155642bca03ce51010d315e1ef88191ace315a8c1c0ef010e039c06d91832812501a11bc88d009208daa04c0ef01da4ffaa03c813102e21747368c53025e38cc0038bd90bbe22144a946578d56195c354540590f233da62bc819100e315a8c1c0ef01da039c8c14c57859e315a8c1cc3b102620348c187cb0c0237d4a01cc5110b9460e7c693252305500627a8f2aa7ff1f4479553f987c243b261dc819102e201c9fe86310c6a18cc61d876901f607bc9fc925d19ff1ab4354861102d233fa61dc817100e4ff404393ff1fa630ec62d53ff902e4fea9fec6ad0d424fee2f19002a7f3021c3198d79262218d407d86310ed218cc35686a918ce05b437181dd10ee46b64d787368eeb1ab447788770bc61a8431886590ee90c5e1e183c106060c1498f8317235a0a129fbc911104a) (ReplayFast.packedGroup 6 0x26dc532519996762d6c19c47b38f6609128c1c5cb0b9246624d8cd7727d90c564d880ef062a460c0769417260151964d5850ca8770dc41ea5417810e505ca1493491e5611d431586af14e220dc4a282cd0efa21ac3f8832f0fbe0de48445417a82e50a2a0dc52f0a8224ec1ea5417826e021c40289aca69321d445e5301936203bc0769450a4d31fc41978dcb1f1620cc1bc852f14e224ec1d24b9b92222e6a8a2c903173635da7e2c47b0b05334e7a58dca936303bc043831501ce03b406d8e8313612b2e7938acb01092c066cb83d489031dec35f808711de400c2f194571f8a003c31a8cd31d1e12044a6891312062c027e2c77b011e334ea2f81ee936326c46698487283d3eae0df820499a750042c14ccf8a6614e42df4b9b904a41024f7cc8712a926c6795808709ea26c40338e9f1d0646324d8c08709ea506c5e3918d264a22c23cdce831ecd18ae7418f8a8b5f07b410b448d9b2e35dc4d483df00aa0dd41b88877082a26c424990dc88eb14f41b5ce831b950c568c1831505910d3e3e287d718690c568c1834f14f2519407780ed1e5611d407380db062a263c411874503860dac69e812f00c616bc59c828d050e15340e39269162212345d145af974a12362e7941e86d70c54a32874523060d3c53c8823131e03bc0768f2b06d62ce459e8a5b19a627342418c1d26d245121b5c3150386460c1a78a79104603bc0768f2b08ea27bc1b58251050e0a2409381370a5e24f4a12436b862a070ca32874523060d3c53c88230db203bc0768f2b0f360dac0e3821d183a08245898b191bda32ac90e8fc2862b03bc0768f2b28ca1e6c07380db062a1f5c4b2862b0b5e06fc0e08a210ea2067c6648cc716663e545cd8261043a3e449348c1d085a21f424645af8ea2067c3eb85af00c6302c6648b331f2a4d241044c0b92ca28822d7c751033e25943eb85ae8c571d440cf89650fae34f403181bf0b5f081c6ef8b12862b16bc8c1834f14f2039c06d8315103a087c3158d3d025e06fc143462b81de03b48c18f2b069e29e418a89eb043e207460585af28ca1e6c07380db06d606fc0e08c2f17da18ac145854726d23eac4b38cbd9662331c50d462b93d6087c40e8087026e4c0413e8ccf149a24143158bab197a45021b5d183069e29e4a32879b05120a1c2a3936902f230740ce8fc4862b302c2d79183069e29e4a3289ef01de03b4795879b01ce036c7c78c351f1a4c9474f8063282e0c546648b331f2a0984102821d18390c567c68e9f186a2d9c7c7921d06d650ec60e8205062a15347d35417838e06749b48284983b11dc2419098862b2c647d38a21143a264423b8b8d12c60c5471c4c0b8b5e460c1a78a7901de03b479594650f36039c06d87c504a2095c7c78c351f1a4c9474f9417050e018c2a68a3d0a8e4da47d28483040a2c4c6f68a188b5f460c1a78a7901de03b4795946513de11d43cd80e701b62cdc59c8ded1c0a16bc9808c0b103a3e3c7c68c1d1d3e27a490e80631432095c10389c304094c066f68137025e4c945c78f8d0f8a4872605c0ef01b6039c3cd80ed23063caca3285af167a334c59c8e05166e37b41a78a79010e27bc23a8c0b1f1e3e3460e8e9f120a27a490e8063148e286412b89bd040d16be59b8ded2269123603e8063091a16ba934c207223e06fc7c84c1d967238147c78c351c9e3e345b38bcf1d3e0dac031943b183a42642419268983b2d1c59c8e05167a101c2a6899108ee2e3418a82ed16ea35243ac89630b5a3072605cb371bda29e48a08f2a869f03bc07688ef069d2cae86e81e6869f036407780ed1e5611d44f78b2b1a5a16341a79454965727bc0769183059203bc0438f2b28ca11d41f980e701b634dca3488390b32302c29786e503de1d6459587c504ae3e3c9808206965703bc0438b2b12a94ae60df828ca2f33cb459d4b2b81de036c07680e723061e6c795847513de519459582c918fa31fc95c8ded1bea04bc51090e31e4e258c8bc546981da03bc795847513de155c5df887728460fcc1ce9468a877151c10e943b17253f9e4b2916d1fcd51a644883d498170fcc2cc904f05ea400c97489851c7e00ac0db4b2ba8460fcc7958d671aee2cac55b83d5105a34b41ba83a507b6302c43b54679042171c7674b2b9ace0fcc6bb8ab707aa34b41ba83db10ee282c5958838a8cb03b40778f2b08ea50a27d5c273037e3e3c3e28faaa8c72da436d545b9046070ca27ca4f23b60a32a22c0631d3d505e3e282510fae3e3c14253ab96ca16fa4f7c0ef01da460c795847513de507a95ccc871e863e5463e8ded226a45047c782852572071c23b8204a573321c7a18c7d1bda0a14146825110463e9a4f7c135059201f4a2248e785ee0d5a46cc9ab1bce0e9446c8d2e8b83502c0c1447581de1e6c8c180e701da036c2e0847511ce0b244f79418a4d30674102518590e635245558bdd0bb24f1a878c5b70ce127be245807b14f2321c63f8f611f2a37dc52d8ef3067a20dc18089ef07c2359c4a28dad1d560e9455b83751316282c4e3878b12c6259c87849ef891601ec6438f951f123d847798df7067a08dc19f8c7d1bda32147e393c7060e3f0463989630f8a2882473d1830b82239c24582c891cf03bc04393550f36239c3e289ef1439239e3cd85c101de021c89a887108ea239c20389671432230c4a68c7f14b6))) (q (q (ReplayFast.packedGroup 6 0x68e23f82e3067d02b645b802700fe0c5c043813503062bb478b8e451dca2bc42a7882512463ee493e90410d1a0a2c70080ad15c2185430b85c7098636441b68b6316122e642068c2f03a6068c17080eb02e5009e45b802700ce01cc18b80870a9e04d46008553103223cc77a8c591ec23d0c72e818105160a342c080df0972106422382a69deb300440c8317116e216c3a98d7c91e7021c2bf8621179203c470888f2815b04d405680df078214840c04c01980222dc013807d057933b620584092345300618b8ced116e009c09a83150302153c03e8e67178e516a013c317010e22dc2a7813518020c54676818315de2bb45788d1f1dca39146fa9477004e102c204821d24a20a144118ef527e613841644ef5810e06fc8328ef50c061d646be4ef58b3e36446c189191de90c3e3ea819f04bd009e09a854f18020c5c04388b703062bb4772947715e237d47228aef1ac233b418a9441004e51aca368823061e0a140e0906521310c3e41188070d723814043854f04ea513c84c923f28e2167c7b9830f15620f0c2e889191a9151c632a8086a47f021c3dc87d9049a29fc91f8206a8db0a340e081c3289e4262a35c317180233b409a81831cce2f1c2a7945b85924ecc724544f986a1f542ce86549903167c3274027826a153c6008317116e060c5768ee528ee391441289231f720a2c1e1802708a23202a20c3171c920c5c6008135062a153c27b818315de404c2a9839708363742640c8b7026a060c5768f171c8a3b942a7882512463ee434683c3008e172418c85c7190147ae173842923d5300618b8c011af9499e3a78602a11f11ec2758578a0cb30d43a78b5899630c5c04388b7026a060c7338bc715da3b942a785531032423c93390650b0215fc14687470e761eec25c8419088e23da600c1350a9e060c7338bc7180220646584c01826a153c18b88b70306399c5e390db057a4f3c2a942eb911a17f2013c087062a05f45768f170d1a171c2e5821b1b222bc46fa8aef0382364c301874f1802009c7c78c3505d64262a1bcd3d16cd4ebe6c9801515954dc63ec8a1ca6a31f64132532989ee0e5a869c6f50dd2271245bc3170aa604d445b83150302399c5e38317277e3e2c7664ced862a0c5c043813510321f3c86948b7862e153c09a88b70aa620649a89155265206043108aed1cce3b945e38c53275e0a342c08fdf0002111c389847919d94ca69a888b7062e021c2a7813501d64ca47565351862e22dc043935101e239229a8c3170aa6021c40c854f026a06043108aed1cce3b945e38c531c920a342c08fdf10b213ac26f84470e261f1c910c7bb11ed473601e8acaa2ab4e442428ba0916f0c5c7568317057a153c09a8cb1178e399c45b808702f603c46a1513d931e208c5274cb1857a4f3c1614add91a223ea18bc9130a9e04d4a3c8311a91e5224a388913026a32c41ad83112882254c7938c8715ba3d840c0831501fd0c4665884b709861024188948f28e251ac489854f026a44f49a8854f1dca39141458823062d44f609a913d26d6399c5e3857f059144f6565803b00724732658c9130a9e04d46de8311291e5204a3889130a9e04d4658803b185e001c5908b0712a6321c63d8f611e8637cc0c0831522aa4f5c89e4311a91e5204a388913286e0d7c188807b0916401c8ee5155850a51f41464311a8da50dc1ad948f2902244c2a781350622018c02291551df226cc6438f611e8605ec142828d062a51f28aacc1d129a321c7b08f951e86524c0bd4311a8da50dc1ad81350a9e244ca40948f28e234f460e83111556516c8aa8991289e20744a686db18fe1d449104311a8da50dc1af835b2902244c436888b26e2524418853719972244c2a793511be64dc4524881d13f550dea449437292a04d4489946b262a525e18a82c2a92b153c489948d2901524e14281c704090c4660e8d490622222c84c8967138d52461ec8ca8a91f04d405a89131f65522648981351f6651c4489854f026a0c5406f80f1291225446438c7b1ec23d0c55e8df326d60f0c01d8d3d185e001c5b38b21160e0f04a47840b098a130c5248a4d050a1c640e9548f86da232c5248a4d0e32114c40e81d304620a12a44c9130a9e04d4a449478a91b3d2c9e7548981be5204a3889130a9e04d4a46819112a2321c7a18285051a130ca44548d81be06440e081bf026a4e449b581f703f225446438c7f157a296c1e1915511162732a40d4811366321c7b0939126d601f46ea5489903a5222a45c07b1ba9522609a818126d60c540318e6aa90f067c0ce88f6a90b2e2c3008c1917b2177aa40c1351226520418a8fb2a90723ac6bc5481a8d60af2a3fc95126961952a3ec81d04614976475925ca8f70f6466854799b420f02a3bc21f103a0a2aa2dc98f28b551d62228451040906960d287d504bd51c64899474a8d7244ca38946b28eb0644a39c1350302004c9b554719032244c2a78135015a0f045be8fad167a06040599064815b02d405f80ad030151ae09a854f12262064a36944f28d60c140038b0712a64fac6438f611e864e44146946f8e26074aa36c9130a9e04d46de546b9032244c2a7813528d6513c8aa803b008a4dac701828ca89f114c228944ea8d7222ca34c953149e505e6f98c7a89ab29ec3d68dbe81a313540688244a7db122403e87591565302655e8c08a603) (ReplayFast.packedGroup 6 0x5be3e886d9206227ac27490c31496285c4de8928823f37ac31785a924e102661a883f305760b240e5855300b2128c04c84cd1d8a20e42cc8a8d0132412425183f3013213341a58ec510720c7ca118dc51a6223e445c90ef11a6031c08f816f005a14444dc8769042e07b436e8415130a38fa288c6e1107a4c02266c35711723a3a04cc3f306424ba404c88911f450d461f982bb0592072c3e8855300b2128c17a904f099a21d419088af21be31647b0889106a226a41ea8ab7024e0dcc20a8d9d02f9133617a904f07e60aec16481cb0fa201642a984a310ee0dd41a188b907a60f540938d77127a2a347fb8599189e316462984dd1962347c7b08eed04c605f49fb821b002a473221cc7cf1e550dde49e89a88397154c0e58f7307cd0d1643989910e51084e1b78b6910e5072e164855300b20aec0e588050425085642d88590e921efc7c64213894641dc7e881811ace431497141cb92aa32147088ff71fbe1d4c5a940598592154c15d81cb00b23ea4623405998ae1b841648553094629cc02c8a01042a0f6c83b8e671f5a314c642834512fe084a1a2ca730aba335c192ca011a3629743d789a71356105476a84da842b315c02c8a0114e6161428a89ab1a62297202cc05914e60b242a981cb18ae0aec2518e97188e20f4030821507ce359c1ed89451fc2468a10ad07715de3eb468f90131bda321475c42118b1e3f8202cca730592154c0e58c570dc20aec2518059081e08441f38d6707b60c7c862843703da3a5c623883d128a01841d289d7042d084602c840f14e6072c62b86e10592154c15d84a320ee2bbc7338fad1a3e404c6f68c53190a084475c897f0a2a084e51987a3247e1dfc69887a48423279c50087d1037713f450e405994e60b242a98c570576128c2ae821315da399c7d68e4518a6321410883db0b3204d41a280591b661eb202cc30100b21ebc41e8915077e0d6426d841513560c947ee8a5c80b31b7c6f389a713560cb400480590376085c39c8d0d141d084e83b8fd1128a20f48d142118aba29cc16481cb18ae0aec1088515082a416474b84cd100e412c68d4211882626ac192852b10ee28044688a5c8397315c36f82c90576128c1f981cb14e60ddc09a907715da399c7228c530422084c2ae8599107214644d587d1203e2622109c30114e60fcc15d84a3081e144417a85990a5e0eec1ac8dc5115a0cb48018009001a047a108ca7307e61b7c16484a30422144417a859906ae084c10a8c8b115a38fc21c8a0713a2234469a421194e615742cc8839042214621bbca730946359c2ba83db107214447628211935611a410889888397322c01385750592206462b86e10aa6128c4ef904f0396137441c85911d8a08444eb84688397009c62b86e113be413c16482bb103215d482c8c591e863d846278d611a3e1f441f9802706ea21d480188d111a619544d483d5024e3b140be841500320ddc10c825f04c61bdc27d81ca93bf009c1ba887505920aec2a988190aea41646298e3307e6128c207851105ea371480188d111aa37642cc80551a4e07b474980c7023e277c0d882169bb30b242518dd898af0b242a98c57057631047d4cdd51032019c0398fb9025206047338c531fee3f7c3e587bf0e763ea27dccdd500e62aac71a94109bb337641eb831f1baa252c369891119d537661e78e9306ad26e66e288d3018e09041bb459185920aec82c8c591ec2313c6f68d1f0fa2128c2c88585137237644f249b98fa209940cc88751f7220e44dc8c470e1600549594fb987ce128c76284672166085c1ba806122fe0f4a62bd2330592154c15d84a314e63ee41f38d6707b613743398c8b12764724403881718ae236468d83a5188e237c266837900c2016c20a8437042d472682c8c4f202637b43e8893b282a4724093839306b243ba339cd670ce541663e888588873201c1f98a730aba29644f2843912fe416442c4eb989fa3ae44878950a47f29cc4f289ab06f2322c6ea851513fe28cc0d488d111aa1b4c78d86a70d42015c77752338ed648ca66bc8d119151e9650087391a6a269c4e98a330f721e940d488550da6205c66b405b83da016c02986aaa3471eb468d4fb98aa63dce40290769deb1cf4409885a9d371ef4674c80d10b132c626e85170fa233a47fb4c0191da07ba5acc90307a92d4e69981ee91e7049c09b8e6e91e303ac038817e916f1acc41885e1193609bc67c47ef8fc61fbc371461f92224c52171c64f0ca21bbc2d841d38a82383a0d2ce831f3105ce16e85a102e502b637a85b0804f0c5c2a981350a9e0c5c45b802700fe32c40d280ad277e455415e41a5950a23c454540ad815a22dc013807f062e021c09a81831cce2f1c5788df515da39147728aef1ac2347c658854f05c60af418a94770c3e2d9c0e981a5000a3a2c18289191ae6102425b84c327e5074e2a78823051a1c4c38f8600834b153c04382bd0c3e2d9ca3b86b911e624640d2821d2132074c2a9891f88f215e20e9c4ed0591069614281d31e722c1c0d280069233102c1818d7291e7153c30f94770006086c1458285100e23cc5ac8f3915c2180c48c891f0b3e3522479c73910d60b243dc826304be13b474d461fa8ee187c479944e96131bb412f48f390460a2c146821b0e261c7c5a9461fa8ee513c411861e85c70c5c013854f22aa154a170d0991a92)) (q (ReplayFast.packedGroup 6 0x40c45018a5d1122403a2d2c9d70e720bec0438a670b4a06dc50089ff1b161dcc91988470f021ff43728f2b10824cf44aa84df09d6201c64383a51cba35dc8258581101e20248c445a594ce23ac26e873905f6021c2d28a011b1648cc3fe88418b062f1c5e48e331c22254c42d89031f6d1ff62428c8a8b4b23ac6978dba8ab320b46c542fb91d6299c81881751af214542ac8c8b14560bea1c2c54317210bee043934714b9079e16d91d082eb05d40f3424d860611cc72c90b083cf21046bc417590ee05d445641b7946642cc6f341758e7221dc8188a671af2278c44888950aaa430c4f38a011b1648cc0f386dd0e161c9495583a50a5e359c2ae8f2b02e3105c043808102e2195c40b8915028e3b3c2e58175129e321c63f8c851f2a3d0c55e8df51c2242c414583c10c0621543c989f10b4a3b0a0bac147082e06dc00890351e86321c78d4171882e21dc440824d02e205d40dbc1b7260d05d60cf8127010e0204004800b002205d40b686b10d42184c17d82df0ffa0c140df820716262c5c8098b5b16f60cf41dd8473070a0e1c7cd47fd8f96067c1988aab1a7a21cc864835f1ce6253a198c35d01c2086c5638b2f04bd0bee0cf808122fe2fac64386010c06253c2d18909219221cc5ee8aad0bbe4cb40238b5d1632081a0b8c7fd02e2002c0d9811720ad05c60938417010e020417d90ff02e210fc58b9005033242c4103820f135a06fc57883311bea1694301424d824e105c043808121ba066412681b321fe2c5c8588207041e06fc19882dd02e240144d680e915de2bc47d6901320be3214877417182e20afa198c12713e20cc478d8ac1922a2b02198c127200a26b45778aed15e2404c7228df50776180411b833101ba0e4287fce671c664dac78d9004849b049c04081b70012002c008817502da09343588f2d0d42180430991c9060643fa8e4cb5b06760b7c8e650dd824e105c040843f05b20bec004800b002200bc0ba816d048a1ac4350861321ba1ff41268b5b1e5a0cfc19d860108e643fe182823713e23e440708ac6a1bb437413641e79af2299c81888771122430c50092330102362c4f38555112a225c4f18739010e06a43c08f2b0dca1c040f383a50a5e157c6b3855d082e10fc16c82fb00160044017824504da45fc6438f1b0cae049c86ec24d1ad62d6c19f833b08e643fa126cb17167642c481a8643101a30d484c835b09ca08745c841e7810e02045008555100e295c2cc91c9082a110423481bd0536079c006803521ba0dfc1ee8403057e093416f82dd05b63e448e68b3b05120a1c2a1813b239d47360438e331e5a253c301921f2191093620182bf0102473412691d188fe02a472b833ea39b03cc0cd820716262c5c8098e3316b643be1c891d1129d093640390ef049a21528e4c807010e105c21f82d905f6002c008802f06fe43bc42a824d07da054c1ee82cf10961a5c347424d8102100c15982bf22fe2fac6438601129e468c19d8b5716aa2d748098ee5163242c49af80470282081c1268286a3470c0c18283b707560ed481e9035167a2dca8bfcf95217237dc858833b21ff0c149af50ef900e020462c8c531ec23d0c6fb8e330676253c8778915076e0ed42018849206a0afa877c3ed07ba049c4d650c39a6a28cc859c72503511556501855514b92106818808714ce342c4f28cdd2692280c2aa8840a063269c807484786f2021c53390311a161d5404093491d0616042c1852f096a34bc1d28807108e216c29e8c5918a63e546fb8f2d041e0cfc19e84271d4940c62428d0aa03f1b8436f87809fc324549f54fb99aee369a74bc1371d2e49847954e979d2e1224242852f0a8214f44d84e9780fa0c5474b4fa9833a07d484c937b050d3b562788f2a9d2f3a5c75cd1b51e553a5e27a8e629d0f10ec21a8a329c7f225c1ab4dd986ae225c45c4d9d883647aa68ece830b01335e2c089131e9532c685c8e5d072615ec238847d13e1315e27a862096a71abc3384acd89da48e2546c53f13bf254c706858087a331f44a543c79dde1aac1e883c706ad26f623891be937326240748e9e931306040c280371d0d26163a984f11c6a216c5228e0e92533d0c7b0812f030600e414647ad80e234f23d2c791149518967e986a70bca1fe40e546098f1e1e7412f459191a223e2288c5110482136a295ce9f0c4a0ab2266c12f00c605f2251c3e700aa0f5400783211d8a032c43b8839082a234c26d437785ea413c1bb435183020614037932483971ab40b1869302df43c4007409987220e4c21082f080b30b2415d855300b2072c3e88f73013213f40b78c4f18b2347c8098ded1ec2098c1328397226a060410d8427004204bc750416f89fa311c3e88e9b20b23bd442e87491f1a20140c0932504f2005c131811f9ada0e5a04cc3f305760b240e587d106a202646b38ff718b23d8408f832125d250c40308373112205f409383d6823f0b242a982bb03961f4404c8d671fee314c7198c4f1ac2413c2c2835107e60164251811f13760d5c1e89423063e0f241e7800f1b8a19444a5802d0c26244471f88b90c12261468e90fe823f0b242a982bb03961f4404c8d671fee314452d8c4d1be6314c7198c591e863d846278ded1ac2413c20b88190a5e016405790030caa1944746894b11722444485816f0c5e047c5f6817d051a2b3400c80390109) (ReplayFast.packedGroup 6 0x16d437185e1010e337c31a88430d4a4624468869f993607ba256c1a90b5e028435880870c22179484981970ce2344c7df84a191aa23ea0d4c0a10d621a7c3b481a9212619b42f2861083531a7c3b485af01421ac40438f03032e0b141638e411f7e197433590cb0c2206a437185e50bc61c1c47d88d311a2235c353914f094200cc00780d704861344208841303da085c1a984ad13c2276452e44a1894222ec1a6469f8b5e028435886310f461f943538e6f0bca424c0cb8fbf15ba021a2d7c6b1200a04342db85af28ae1da431886710f4634c496245afa00a16dc086815702ba056c05086b1010e17842f186930d3a1a7c3388775065e1f9c0d488c30ed21b8c383803310ee0b144699103178e38cc4a6891309422a549de8d348943375417c840f094216ba461c5e1200a04342db86b10d2619c419780870352056c3f3815d0d3a028434f877509fa1ee400881270f160b1429e910311862f0c5e08bc7179246246bc8ded1dca38cc70888c1144228744a6890f2472204c42b8713051948e69539331043a27f465a8b9912de0a4a461c4fd22062f0c6f68a1d24e2244c461890f247149c67a59102a47f35241568c35193a4a2291cc4fd1a3e37b45109135143a3d3c4b38d49055a076c65b81ad13fa131c130514d89fa31f46428ded1c2244d47a78857229a3522397cc670d521a9482a86e30e5e48e27dfc08707ee1ac40508e411e060f8c29e8f2b2006372c2f18bc718ce38cc4a689031226195c82a8fbea473021c62d8635001e179402f88971175487e48a8f56a3f7201c40b91eba09634d28e6ca03092d472624b89e4a36735dc52e4a27944e29728c4d1891c81457e40c854112224fac4a88c8718f6321472e8df31c2215fc2c08f35149a3fdc20c84490e221e4425d915ea3130b148e6918926ce1ac28c4d1b3058a47340ae88190a8247248f591891206487c9b391faa43f25546438c851cba38448ae9410a3f7316c35286a70bc2453c3038670a3d70b142a09367022647462788e0ea3930b148e691b30a8212a46bf8d5f26ce47228e6c911231147261f480d92126044c18f84f106ae4f042bf51b3858a244c8c48e40a3530fd40cb5189903215049f58951190e31ec6428e5d1be638442bf8581149e29347fb871108921e443e58d88a2bf1b9c47b515da36616049d884e12231268e1838303134544964608d78a0c311b4181858120c20ce288cc46d0e5143fe25b83bca1df45cc36d874710a536f60a083051b79437677e8b14a1872064859c91327d54176466835d0c59415e39c933ca0631f4472850178f923e3279dc81927d53b3e1cb90bb0ca93a5e1818307223139864bd8c351921384e27987cd23f52a5e07c8a97268609925afc5391e752a5e07c8b5f081614e454b857f17862f1c68f90131ac238cc1318397072619543288951043e086c463887d21e618bc5f890c896bf2d7c6b2cd611ba52d7e07c86550dee008c741857f0b0614cc20e91d7090a29dc80b4a9781f2101c29c857f17862f045e38d1f202635847728e3304c60e5c32a865112a2086c01086f70cee19ec81a8e9d1d4129de011842710fa457248fce5d17fd19ce25283db07ce19ca1afc147102e03e43e7835f0a7a150c2a989151d2e3c5c3458615152e35941328b2f1a3e2fec627938c86bf384c3e780f91d9e205c0a38b5f043608741af8305239e398453b855286bf3b3c3e780f9102e051c5af821f043a0d7c48f903104ca2ca45978e451ad60f0c4908f9aa063205c07c87cf1acb1bb437b8d649d9f39842a987cf01f2205c0a38b5f043e08741818b9106be2f0c5e08bc91a3e3b947088265051a2154376891e9cc31f3c07c8817028e2d7c10d821f043a2454767830307862de45be8d1f1ac22cf41328655051a1bdc7304ecf922a3a5c722927d239e417254bc147102e03e43e785490a7a154c48a8e971e2e1a34767870f0ba62a5c42a4ecf8db61ca416d905c9d2f31ec78d4e13828e205c3e7828d1dca313442c491f828e205c07c87cf04e639841e18921122a154c48f82df14ef29dc1cb491f855a21cc7c681cf0e261ca442a8e13123d398607c87cf16f22df468f90131c22099442a871303ea4492604c7bb26fd0d7e1af8e6118120eea730c61712361a2a72cc4eb05b6160c8308336957f2afc5c64dbb860a0efa5c8c46d0a6e15e20d3c26504c608cc5538b21034e2e6253bcb7320262cc47088bc30afe46a42c149e38d6e1a9c09390091212243c864887317e21ca431783032525211e4668d4e8ffb2f341b18ea8814b01f484680a50c0119a66e486bb0ade056c35445a588de16fa17dc7cf1cc10a664758db911d6169429782fb010e278c500829924661ff468e42998b4a278c52b8a03140223ac17d8a6713ca11ac22c8dd7092e345c6bc8415010210cc42387f110d61b1435786690cc61c2443b86e3112a1cdc14c8e9703ca09b40068244908f169429782fb0eaa211c2c081a90dc62f148af870893c723ac2d282fb14ce278c4f2846b1bae28cc3f88f2b10ee47f444888071a69278e39c88eb010e299c43b88911a6a201c99e85588f0327fc49c8a5c8b4b299c17d85a5206227942358781092e345c5338f2b11d621dc44883a5100e021c6bc88410102278a515ca7707a9278e0438955190e3d8472e91670b06061427882c090831d5499e478194ce)))) (q (q (q (ReplayFast.packedGroup 6 0x27dc6648cc31cba296c881923f12c627144c591fb0b1629924fbc4fd226a3d3c4df4933989e31446f68a5b247e13e64b18f4f139e33dc27384f908ee48aa37ec7570f721c2c0e188130fce1bf442b84fd0c22313c62c8c4d0b8a37b47a18ba314423d3c928899523b1089e3ab80870f72253464282271c22204c42b45ad865e27dc1d0c5e10c21089e6428e11190e2af463e8ded20261ee43ab8857100e206435085e10fce13f48a69137226a287436d8b99155632d418989fd0a860f0a112d0050b6e043404b801102ba056c0938d3103521ac40438d7903de21dc24588810bc6224c3088739152a18c434b876d183e1b8c3858ac7044a089c1d081c10b5a06fc7c78d3d193e24cc4a68c7f190a296c70889cf139a1bc44d28fed10ad24ce64f8cb902b606a480280970b6e1ac42f186111a62043454a86310eda021c34b8739112622040ae848b0022244c48490c9134a25a44e68ca3195a404c6f68df71cba24cc88b8f2b14da0b7c1d283390aba0eac15f8417207916b61138d7903de21dc35881a91a62401408685b70bc6025c3088a950c62307c371870b158e021c39c848b0b5a4c6c4e749338f92288450b84bb13f916b60ad81a9010e34c4093815d1126401404b85b70d62178c3088739021a2a5434b822507420704440848b1266445c5e28bc714b638cc4e685ad129924ce0ad81a9200a025c2db86b10bc61844698810d152a021c34b8739112622040ae8127126616b498e49bf986a4322499c087129a321c55e8d831f4a3cac1ae83c10a5e153c53683a48b5b244c48489a5192e2e5c4b48c188743122c1048b171622381458c8e331dca2f14655894d050a445c4e789130a5e150c2a483a51f4a29b2113c15b0352401404b85b70d6221dc2f186111af21ce40f7848b02ba066411386f9033e273c15f89331959089e802810d0b6e025c01982d910ee1ac40d48d311af2178c3088a95158e18c43b686970c261ce4449888103de00440ae815b024e021c11382bf0b5a2b22112c15b0352401404b85b70d62178c3088d31021a2a54318876d0e7205742458127137e206413d8275074202fc112821b057e445c5e08bc51c8a381452d83bb0412273c4e6842b1d2d0e860ad86b1035234c4802810d0b6e178c04b8611152a19744df827504f6086439c888102ba122c00881271f7e426c104820d0332067c37c81c700d200cc13682bf1a2a13741d08cb11959426e043848b162e2c647198b5b195625344e7890912ca25a479590c923ba41860348d3c9f7f122c36d8b9715562f6418280690bb22ae45578b10937f056c0d49005012e16dc35885e30c2234c40868a950c621db4043873902ba122c0088127137e153c489894d190e31fc6428f43157a296c708828d0782273c42b80bf0de23e3a4dfc15b0352401404b85b70d62178c3088d31021a2a54318876d010e1a5c39c8893110205742458011024e26fc15f821b043a3efc42b8c5918a631447ca8e3314b62dd44a689cf00d2242469e8aab1a9225a436d4fbf810e1f2c3e893ff215e30d47df8a6d15560b7c1d2830500d24324297909a937f122c88b853d17822f145e48ee514b6384414689cf139a215c0e086f1137d2b1e0ad81a9200a025c2db86b10bc61844698810d1af22a54318876d0d2e184c39c889302ba07bc093880d158e453c3c9885718b23974830514f901a453c772828b0a7a0afa8a7cbc120c3445c15f4ac7901a1efc10f8857158e31642a78f4328ed307e0ad81a9200a025c2db86b110ee178c3088d31021a35e454a86310eda021c34b86130e72224c440815d03de004409386e50e0200cc16c8227057e16b44a68c851c222b244068b71043e2b1a564c08709160b644a68c871bee0ce4181833f00d231fc52d89cd139e2af47a18f951592307c6c1906103861b6c7d287291e56105c17c506184120a14143819d0a9e204c74b4c1f9f1e3efc40982869593086c7c88f8f033a08222d6c08705b2089c24589131592087c10d8f8f1f7e204c60f8d3d155643245ef8bd70bb616b443f8f2b14da0be41d284170a5e3e4481a89951e862e9a60fc48b183d3efe36d8b9715562f6418285d906722b769e38b5c9593122c56e8813101a2b240028c1f860a01a419c8e5715712b76043891309162b1c56e81bf060a46641434add89162b240e18287166e2cec59c8ee520262d6c7028c4d0672082442b8303033a4d7c9ff4ac9810e1b6c7278c3515562f3c86485ad10fe3cac070835d07222b245b94ac78f7e215c6278c59182a3d0c4f392950515089e24591170a7a41845e08bc5178e3b9482f8a5b1c66190c19f89cd129a01a448989a5192e2e5c003880d044e0a2a54ac6a10ce227dc39286fc93c31ca464948c3850e2b1c59d4385a132307c1c243bd96f60ef23f2c729197516be10f87bf04c512b610081f503fe066c14491dd16b62cea0eecb99132e0a4a0d4c6b1010e02842d781a903ba18c425681970ce20b147df85b70eea234449e840103dd1dd682a86a70bca178c3d7800f10ee235c06b44ad83ba16bc31886b121261794737883d0dbe20fc6669055010e12b464d9188895b07742d786b12126179482a88d103dd07763b484ad0cde1da435880a1095a16d437185e10b6e16bc0438197058a3efc3ba800f03ba017c1a38401127a1cba3bac6b10b5e0b1c7818769095a) (ReplayFast.packedGroup 6 0x1e8e37c8264835729340d58783843e1e44131476782ba0f8c0cb470586362ab44394701867a0cfc183842700424ada37fcc45104d1a3e10f88f68c533d2c9ea404d809a0144737440192a610042fc44af8fa232ca200cbe919090e8629e8dca873f12149ea83859c0e083a198c20d052b3e54643424b919627f211cc19705a20ff2113cf4305110896539855d1a3506f60df8e5a836f2f0c5e28bc72026417c7198628835334c40d486b1010e0894125829b044e0a54309866118b618c446a8635032e07bc43b848b0bc6225c44986570c22201c39c872510c21e0c3728701036e3cac1f183f7073e3d9c0198bc5178e2f240078e0520be296c7198e1100be12bc6b89169129a215c0de807521924ffc11c8208836f195c39286b110c21e0c37f87010dca021c39c880710ee2204245819711f60cc40db84010b062f0c5e28bc72026381482f8a5b1c6627344e7894d070a370442683a105b20b7416f82db006634140078c9100be076c0de912287430e5c1c7833f118e02d40348075124a2aac63c43858916160c5e190130f7e0b4481782a1120a0f747828359069b0b7c1c741b790c21c9439c8807010e0fb415982bf0b2616242cb858f109a1efc0db855513ce12b41a682d905be0b6c019843f001e105401a844113e23e441d090c9070a35221d0cc3503860e821a6c34d082e067420a8469037a08245898b17202638cc5ad8629871e317c4a6434d895a0d344a68c7d190e404c6fb917f071e0ce4034830313e112b60798c04869b468c19c8b5716ba404c58c9137072e3e3c12b82088663122c42b8c4f18b2314c62890131bee39747198a5b0b0625344e783ed05660afc484913709ca47740348aab10e60b7c4b591a306710a56112824b0d6234c414d82270352021c86586a70d4a17142f285e30c16424c43b9003032e19c446088d711d6217c3dc87e70f46200437287070e0a0a54007803305b20d3417c88bb081e105c195833108020b4415083dc8663004442f87e710021b9404387a30f72201c0d486b107da0acc426868f129a468c1988b7316ba0ce4314833a866300443dc8b311c224f1c42b873f066204ec1dc8aab0db6087c25682608d1f31f464290131bda384489b8767143a215c39f84f8852b201c05780d704320a54168824307da0ff42c98597096622ec4f2898b09ca1a3c3b382df05b64334461894d18f6321444793c70571230e866890f21920ab44398d3d0b7e07149e384730a922e323b3c4e5071e1d9c1308b29165e3b94719894d076224ca3b3c19d0ece32145ae894d23460ce40fe833a8ecf067470893c710ae4d7c2a484ac8d1f2dcc8098b311c2231f41308857129a1cfc25683b9133d139616e80f3023e24ba14dc6070cb21a92125cd310d6233043068cf2844f0894358824b11d623bc11384fd0221092e12584dd044a34c40d486b11af207bc43b848b0bc6390c44b90550d4a195c30881970eda184c31a865d100e1ce4392800f0f0600d402f8701037a0a6c0f4841308821ecc13682d107da0fdc27b84e521320e8403a82dd067e395c10643a193e23e4469e813b01c2230a125c4dd044a34c40d486b1010e002c0088097021a16dc0cb82271af207bc43b88810bc6224c82a86a50cae18443b6865d0e4a1e0c38086ff00660e7c47d82f90822092c4248a0d05662a4c519424b873e0be420b841105b21db40d487250f061bfc38086e50e72201c32e86130916137442687b304da13c427283ed0b12165c0db89e70742050409d8d3d213207042a4830306722d545ae8ee516320a24125820887430be420b82d909160e848d1833916ae2d545ae90131dca384481a8857075e096c1c843a1810e25345648e33043e1efc60742278c6623ac47790cb0ce213f43f342259a6206a4358815b200a057404b810d0b6e0894460863311d623bc4698671044e1a3c27e87e70ece0e82347cdd5010e16dc33885ad0f720044093868f129a31f46438ded157a39745108fdb152a0f041e19009060a0c0c4b889f0952b14bc2a78a731a36297434e89d70c211a3e04385b70ce21ee40938913121e1a3c19886d90e7e204c42b8c4f18b2404c6f68f43143a28843219251075e27f41c78cb510f60a4a198c087121e00441988cc9198e42e46fb9137230a0b7c1c783ab06720cec23f862988e601a49af4331810e243c48987b900222874510833112de0b7c4b884f90c5230d440689f32346267c5b98b5d226e418419d499f96622cf4708826128423ea442b462989f232e464f899f0c5220344f991a3213211cc0e0854919fa5082314c4f91f1a1b6c4fe8bdb06b617641c78b7316624f1c13180e1155513e610f93a48663021c48789130f7216dc00890c9055a2fc45ee8cb7191e176427c908513fa18a426383308d1f16dc33887e70d1e27de2f086a0866309841988b2f1a7a3f040df86fd80d22ad227cc78b0dae1dcc4bc8611082e178417c86e30e0e00ca113c15b03521ac46989005012e16dc1128633021a19c42d687b9010e057447788d311d621d44608011024e22ec3ab82270db2203442b8c4f18b2314c62890131bda3d0c7198a5b129a244c48784f9055a21cc64e8b4919ee259c17886fd143a0e3c3cf8933875e0a2a37ed10f09fa0afa113c1a90d6234c433885ad0eae021c3dc82271226243c37e893310ae201c35085e10fce)) (q (ReplayFast.packedGroup 6 0x3c9c3fe8ac502760c6a11cc0871a6200c40d480d90226043480282cb09e20b1c0c7808103d1084647584ce83d312149ea8bc3178a2f1c809905f1c660e4c19e894d06b20c041d583d682a33b9c1a780898e360a2a018c1e9011200c4165408983d20afa018c1e907fa34c40d486b1010e02240a88031047205746af821102061cac2674239810e06a40f48089058a0acc3aa8031218634c4358832d208e254c409880d18fe32146fa8a5b1c2221744508e4f172e2f3c5ec8c971a6621dc4408e4319ea33dc11c88790b660044802432d810e06a40f482c5056600c4487875521864cf44aa8813101a31fc6428df514b638444508b97186a2f6464b90c9280a33d217fc45d08ca0e92018c031191508463588d5f063e424a018c1e9094a054404482b3058a0ff469881a90d6221d43198031021a424c0c389490d4a01742f5835720a60bfc208840f04220cb47b290ed0b162ab47cf432d8eaa021c19685990ae6319414c432da18629ca018c63303d205440d48089058a1d54159808707fa1ac411c8d5f200a055c19680310e2a19c2196c875094a1d541ab832d0826103c22e8465218629cc841878082a306a40f48089058a1d5415983fd1a621ac40898767141a40140a882f712da1d54801896b1c7e20642ca85870b1a346c1c08dc492db201c4b5d33d010d1cae43a88b8811334c40d486b11b9e02248844727900e4cf2334ce83279d134e4b18f4f14321e444fe4327837e0832150c15b0a7a05720f4c2a1056a134c2a081e908d60c9c0ae8581178e38cc393808686ab1d647e143538c6220ac353432783d211ac15082b509a6150469886b106a60d541a48197141a040c2c08bc71c66021ca1a891318bd07a60f48669158d07a669886b10cd207a4352808709a60a8415a8541141a0b04278857f1786404c0d48ceb064e017448983e91abe0f5c1ab80d9230107a615086690e561ac450684d3058e0ad469880870c6618d443b800f03d20fa44898326929334c43588a090d4e1aa480d800e864f021c26982a1056a15043588669141a24cc16041e98bda38fc19386a900be0bfc418840f03d11cae04384d305420ad42a086b10cd2283416084f10afe2f1c719810d1abe1c9e48994348cd30a8415a84d30a82021c1608127200a05740c4818b122619a493882f68cd30d5c18083c31c8a2f046e591031e55134e15082c1058e0ad469881a90d6220dc4b6894917d240140ae818b002219a439386a10c66134c69888770e560cbc3f8886990ce304a395cac9010d134e318853d09e2021c41b873910ca21a46c58489257a2f0c5e08bc5178e404c7028a5b1c66273c4e6898b074a34d4269856f088211741ab88b905b2253489b8881071e2424960806b155625ac4f8472797d2055c0d486930e561c9c777472b8cd22fa40c5818702ba401415082c1106e25b44a484f1056a34c43588c1f0fe21cac6ee83a0983f06a435880870ce236940188dd914e119a615082b517d2057429e8157058220dc4b6894909e2021c69881a90d6211ac2bc8bc3178a37b452d872b0cd23bbc39385e91b4a22e4538466988d620dc69886b1010e1a84318863311f629ac6d287391b1627344c583a51a6a116450186688e5720dc3dc832f0fe2219c6098a1d10ee279c319872b0d412fa615088370d6234c4353863324aa3dfa4b5c96b10e52b266d288fb14d5282669886b102a244b24b6cd310d6206248968dce92930fd408982a105820b1c15a8d3103521ac46af8a0d0a7a049c802801105ee2b242358a090eb24f3c4a48bc1178a3b9452d903505160a344e7896d1eed282641b8a711e56345c80188ef134e42245048d34929311ac0438759279e2f0c5e28bc71bda296c71989cd0e322534484890f1e5635c427a923f0f1a22d2150c1a90d62021c1508c1f0eaa252408983f518f20b446798be91abd33ce0d48d310d6201840c48dcf0c6a1a9c35288071086171442d87e718a619c4796859b0bf531e669886b122263cdc31a8dce929306a460f8755054234c43588c7905a2056c278808719e640c44a44cf389124a2c74085830f961efc5e2920314b6339e38c89cc92930a64533897f0eee15944a44c7998f2021c60f8dc10a7a25546438e5d0afe4f3c2798d0a99631ddc14c4c79810e307c1508d3103521ac40ae8c7905a204446af8dcf0c6a1a9c403884098f30fa469886b1222621242b686351892373c8498d5e983f021c69886b11afe3c0c7208c1f188a357c0ae83e92126040c18f8c5f899e235c1eb4c459d06440a60fcf031afe021c35881130ece0fd45f4ca0d0a7a401417b8ac908d63472564ce3f20050a8604381a90d620a846bf8f0310322fa4089876712262b2454a4be99e0620647208a95130a2b263a993ea854334c40d486b1010e0a845f486a70d5218d46e78a0d1592357c1f48fa100ba424a564c913159220646e084f1181f3d2c8154be983521d54043815b21860572150c1a90eaa021c40382a121660572150c807035234c43588087158e2b246af83e921260c7c7b2811105a20a82564c75521652b1e0d48d310d62373c0449106955b407c6734a95a3123c0a549d2d310b5283608991a8933f13cc7a6493389e23d32447c04900860f0a430c53f1b95209e3aa84850102254c6438c851f2a3974708820f27aa096442e43318662254a400c3070671) (ReplayFast.packedGroup 6 0xaca0bac32d0c0105c62428d1d02e205d422e885b0b8a31648178f951bee3974107820d067a4f54211871f008a33c20bac485100e1aa42e2860117d63e546fb8e5d041e083419e93d508461c6c25a8f1482e3121429f853110921aa42e285950c022fac7ca8df71cba083c106833d27aa108c0a4c71b1e29024e043808902e20be404986932679024e0ba8171010e0524358809285f305d40448171010e05240d486b10eaa024a0bac175011205c40188149002206a423c848508da10f43e8941d05f23a6c99f8747186a426410e932e887b05c401884851c810be60ba80890fa2501a0bac087035200c40448171086a34c42ff82f9090e299c0ba42f9829205c435881a91a6202240048087006210d417c85ff0d26024e0498e830b02160c29e843d1c811a4e4038087006206a469886b101021214741858105420a04354820d0b8a45ac58b45ff8d6206a46988089029200240b88087006210d417c933c887b13c43b342f98e721d4c3aa8a67196210c417c86e310860de47ab83a51b3227fc501856f10ee077c21dc5e90e6d10d62a08819086a3f543a98755231110d62438485231110c64bf82988373210c9264171811206a40b8888b280d05d6475887710320a64511907082e30b140d4808911161e1c3fe81a90112222c0a4800b001200c469886b114da0be4218884302e223ac32c90190d4105c635881a9011205243fe87b9057e34c4018888b001229b417c843102ea210c38586dd11d64ffc43b85e9135e1aa42aa83a502ba0624297817082eb210c36e8009037223ac2078437087a07940ba88770f1217a48d644318102021c37185ff19620664245930285f320f4370863114021a8469a889f0bdd05c6475867100661a4c17c8431086a10ec0b88e868bff1ee437185bb0bfe1e1e40c896a8bff021c658878712aa1c2463f8a5b0bfd05c64f381708ffb06a4044888b0ffa1f4415f488b8eaa0b123fed419190a384442e80888edf1d549f545ff996229b44b089831a0215744c58a2314b905268028949010e02240a481a9100e507442d90590ea61d5454a85eb908620f492b82988b9f021c33887b91c6d16563aa808108bb49ac42d41499c8206a4044900502922522196cdf518fe255215cc4850473150468e41498eaa25b2044c2c1058e1ac4698808902921fac70f92ae829306a41658031090a0204043814909ea4f545e28e050ae6417c19e833f178e38cc5e08ee51786347c15c82b5065a150491382391f0251dc00e80b100822e3a11cc149010e0b2c27a803127aa2f1c71981a9065a489c15a848501022f14702857314b6417c5e08df3178637b415c86b11a6202241a9823906aa362c22e45738e9e067c107445d810e06a401892270a820204242833d06020cfc6988c3508ba201c2b98a4f08a6222c8224573890a0cf4180833f1226242c6a481a305be21ec1f18a191eca0f5c92d8371088215c222ec1a9010e00c491380811a621ac450486a70d5218cc80c894d1226242c92f8d490dc6068c16f887b12920f8c3b38a1900560f5c92d870906e211044c0432d856a00c40d4808105961214043814909ea4f545e2905f067a0cfc5e38e3314b637d47028bc31bda347c15c86b11a6202247bf85c5129a0cb41c087591ae2273c2ff91391fcd0e0641b8a710edd0cb6443821f0f8a2874510910b04c227cc215887b0526433463a892485730ad4165814909ea00c40d482c7090a02049ea8743038638220e6c74320d102260a482cb09ea021c0d48031024e056c802815d05420e840088bc317822f1c8098ded1dca39147198e55286a244c48782b90db20734044821d04360cb45558cbb214502260448ee6865b087410d8251155634f44398d0f065907360368305039a173c55a432d99722d9c4fe8919143225c484c42b9810e05740a482cb024e056c80282a107422f045e38e33286a244c772801105721f143eb86ff051a0a2c10d8f8f058d0ae6043815d006206a40a482cb02b6401415083a117862f1c7199435121e244c72a8bc51c0a37b400882b90436087c10e84f51442287427c92390e9e121492242b982ba021c0a482cb09ea049c0ad82a107422f0c5e08bc71c6650d44898ee51bda0a2c9988a21143a1be43cb86fe82930b2c01881a9058e020424282b91e5613c407080f322ce160c6568bc51c0a417c19f833d05b60b7c0a48759041e0834714819f008a3c7a0a4cf2b006206a41638081010e121427887f10d6234c41968583178a417c19f82df05b60cf45e08ee50572459c643894d11d621dc44080f301c20d4c53d8d8b056a1dbc6d288071226150448290351a9201045748148865b00c40d482c70102121415c8087024e40140ae82a100223cac27880e10af22f045e28e4520be0cfc8ee82df1212402215cced51e5600c40d482b9024e40140ae82a100220b1c24280810af22f0c5e08bc52026391482f90a507260cf41d5900885730b1c3588d3106a600c40d482b9065a0ad215cc0310352020424280870fe21ac46c58a7b056a369443588eb0a82201c25690a5210221dc9ea82db11022f0c5e08bc5178e404c772905f1c660e4c81a833d129a231c05d804105710cb604084850eb24f540f3839f17862f140cf819b1a3e404c702905f14b6343c7c4820d21620cf471489cd037e3e44730897b1116098c644878f1696))) (q (q (ReplayFast.packedGroup 6 0xdd46e38dc5044a400c46888d51a66035c0cc81b1006614942de40d79b0e003c0cb8d2701ae1b3c26582430f5e1b841e341b18952322c1ba8d3311a2400c1128dc51b8e23046ea8199042e00cc0f686dd0b79066600881990362149c25984cb1a4e4bac093881720b2313c62c8c531a3e37b47a18e3304ca098450e8a211296038c10f8911121a27f465a829312e248621d7c903122243641eb422591da21da0e2ca3311a623f2062cec50a29022640c891328f6478a025c0890ce6012c4bf855d0125012e02587fb0ce60224025888b13560de44c586b714ce00c41fe87cf01f2412c68d82250a5e157c6dc8d67082e0b1446088d50d421a9c18985c5024e40140088dd5018a1f3c36c86d7101a40d459b8ee51a3e31343588854818b03141de86510c5e2fb45f9840d185e071418186fd075d0ef65ff8bf52172115c3fe91cf26bd031635b86a7024e00c407c87cf04360d741de80c517fe19421dec03101f21f3c18986b70d4e049c1ae83bd0436001480280110a920eec4f1830305be4e3c8d18b7310262cc4187843e8a93086c0028b7916fa2dec68f8b3d075e15221dec21b000a0ef41e08b7916fa347c5628b3d0a930c3c321843e877b152418183bd075d222e825888a8ce700c4044804b0ce6299c82580930a5e222c1bc89ab14a636e41fe89498cce383a1fec7e907f9222e5338d350ff727fc6bc467394ce25fc3bb904b0126159417c823d087634d450087728097022401887fb009625fc4a48093a096299c1d28a351b71012e04987fb0ce6012c82585fe8ce700c43e7902705f23c0a21ec52f1c1d012e44589a7087a00c404487fb012603e43e78a6711fa234445e88c1146a0894339852f0abe105c162804b17fe2fe46b08b331bea313c63e8855267e253c406890f137e3ac467a806b00ee2f645ef8aab172e086c18749bf8b3e16744df404b8f9e03e418986550ca2167c2ce85a1009607044e98a09190a253c487887316920bc41c8835d07622aac6a7806b1d65282659e8e1110aa353c10d813b0509274e5b990131c2231f442a933f129e174640689be86272a846b6936c80971ca475488731682243c178894f18fa321c809935f028201ac0df85d10626012a049c9d7012526065018de6812700c404480929293157417c85648ff7022453387fb12fe1ddc825823d074a15742b289db087508f63bb897f06f2269c4d586e30fd221dc46a8a23082a08f43db443ba0960e9469a8d9913fe2804501856f10ee1b8c22f843a9263299c4e9893124651fee01880890ff62524049496d9702192a4a4ca6706f226ac37187e91b46280451947fb94ce1fec04989a71356368c21e8a328127024c3c0ca6723d5022601888071092210c41e86e30dca1ddc04482f90fd2249482b87808a1f143c5b6478194ce27944aa8c87190a1e04235933d1cba38446bc85810b06216439d85390a6613ac910478193fe1e046eb8a32924b299c52889ab07fb368c51942f98f9e13c454b4089907a210c3718849100e00c416282bf07fa02243b9904b0d6e0be4802869d012e16e430843fd907a210c371877714ce12941fe892513ca379464589ff0f021614519492594ce29644d590be85f300c4421883d0dc61ddc15f87cf10920b1440380890ee617fc4c58a5913560be44d3873f11fa03e441e88430dc61b9442488071182235446b86a50b8a179419583dd0d622ca45978d1f17f635ac32a865115421a4c3fe89250a9211cc0e0830315ad249639490990b7e1b6c30e8d3d0b520ab4866890f18dd1ff60348141037e0c14557478989ca343c2d846b181f24db43c48bff0caa194435887fd118713dc44fc19d04c91ac62a4847303820c0c1d78b8d16b62c6459e93c70d620a34144813b043e2aac6c9807504091ff6394843f15ba1ac23c4c0f926da42e47a18df70d26115c3948cbb0db61ac44fc821f0caa097c5fa93791756050421f44578a9211cc0e084568d632f5c36d821f04be066c10081ff114a16c2349c2db265110fe39485bf0db6182430e929e875f152423981c106062e1217cc83d10861b8c3bb8031100e212416282bf01121dcc2ff89ab0a2a296407c87cf14ce21546278c5918a6347c8098d611e8638cc32a86510b36184c35285c50bca178c17c8707087a0cac6bc80f913160b1446088d707ba27642cc818f129e1a4c26d80d7082a003c20b843f00220b641d783908d2703e49b682190482098c12f80af09ee066c461938f075f0ec41d790348bff299c2aa8cdd13c910f64ff887685f303e43bb8a670e12066413284dd1466024e4ff88fc8113222c04087cf01f2079c42a8b89189e3164629859f1a3e35847ca8e331e5a4db432890b1129e180439488c5110a21ca018c08703520224018888b0e4e024a0adc08109163e24086d4850679024e049810d200a2522018c089012604440ad8031010e043480281a9086a0be43a98949010e201c421883d0dc650ac65842f9810e02243938089012604440ad811309e2021c01886b1035234c4086900505f229bc21e857f0a5e3114849818f189110f65e28bc91bea3844300885b0b8a0cb640386a885f3024c089811109e205c6742808682b7024c0869005011200c469881a90d62021c159815b1e0602040b8415b811206a43aa8f02812706a40438089006234c4358809302b6498c781875502e2) (ReplayFast.packedGroup 6 0x1552830c817122a392a397c6ad24ca03ec00781690e5d415e71a8fde9db72e6476d50539a02400a822c127281a3d92821c4310ab903367b280cd07a940f62da8670a05f4c44a2f50279222407e0c88a56a03703c4620501997e618ba7ffc007155634f45728873219224340a54fed8e2e3e327f3c073004a180a7e8c0db23793efe4888efc9f5323040f74f9f97b6177a7bbcd1f1ac237b41328655226a288421592a09ebb4dcc7ae4f3983024e4c91d4f378e721df43bf807f21153c1639490ee9ddf23244fd4ee79aa60612637c7cf01de244c4a88c7d190e32146b08f611c2219540c2818110ba216400c86e9102231ba759c3a312a6039c643923b25493ac63e78efa9d2f22548014e878fb2194430c8e9f1a7a16fca1790b69d0349e43084e7b939e2734214898f14861ca472fd0af10a5396e09c89151f65396640a8911281d395e48183d89c87049c22d4e3f9cbe2882710cd611bda195450b89630b61382639e8749186937be3e78e369bcb185430c8d389bbb06444d64dd99206244c68d4dc780fe1d4c42e8c531e5a18046288a5b139a1c7462c8df7125639b419e80db01ce04e411b4dbd876e254a6d1c0ef188136667c18c869b1f37bc5104c27a86e0dba5e8c2f116862fb25accbd1046516363ae8e4f184d16163ab885d18a638cc62c8df700f6122c943895308cb0edc19e4311a6da098c132821f290d06d60da82c3056e0b2c1648a7b0b1a279444983150646089443b88d111d6235c7ec81c515de13742c785150b0a404c1c989ab08ca0c441ea458d85920b2c03e82c3056e0c5453d846b0b2612942c68cdd0b0e28cc26b8a030646009c7ec8af11f5a417c642833d129e0c045ac41b59baa0adc16182cb062a0b241918a7b00f606d414c81851f5a32144a789030bfe269c4d582250a2a07120dac2cb059201ec19182b705860c5453d8027030a3eb4642894f12062444a4186b31ada2a9438488ab1af2089446b81c50b1e16140da8d270d3a18426c0c55d105a283a6b6ce1f1a2b1acc4354d01927e009c4a14cfd9a6a1234679c83d24ad33c6104820f007207521c3c3870ca9200661a8e61193e0b6c40089a499d7185c32844f789ee11e42c18fd70d25335e4048858999b13bc73d4c99827211ec7af818308463ffa63cc4ef1d9931d69b5807f1d5931be91d8f8c824b248c79a412184be067c131842311ed002e090800b024907a627981e88a23104c2884c6d90e24892632c31522e9317e93487f2983f121c9404c1389d64b5a312c6ad0c4913564bf84d497eb207c8214be988f2396244ec6ad113923c647893ac971b1f1464c4ad589ee2b520e5c6ad18d905ce02b81ca80f301e40b9432594ce0c925c4c53d22a91ec637087b0970b21e47f34a8ba7762a2a331c663242d2e06538924e96fb1afc8744b7b903247ea5bcc4fd26e12db609b93f695d303c49ce4add8a7a506a56bd14512792b2640f934e958f152c961460f8c1e360255ac81523d12abe09c9206875304e41d44aad94ce46ea54bc3e721892a562a0911a94df13cc7b34a57862a3f42135c6e104d51556536855486a71abc1a945058a0a5152504c94524111ece4a2902e89b31abc66640d381a61eca08ac4d90229278e2778e2093b7167c30149d386e6349a456cbc7122a0f621d7c913075d22662a489e4911714fc75b403391d200cc16347af89a20f5224bcf4b0af50ef648889de80670ef40198e41092e3c0a37ec9a704491ac629f8cd6892f129c24b846b2312280c3588581179238445338f2b044a1f3c4d391fb10b11ac65018a670a5e14f444c8224877b0ef472044698a7a16021dec033094e11ac81040d7a2162542019c0331c823c0c16282c711d2462406b8a670fa213d41de8955190e321472e8e111b96160c74d885d20b214cc29c84790dd6204c47b40d7858e23a47208f03058a462406b84f50fa210e44aa8c7d190e32146f68e5d1c2228746e583a120b2279c2978945100e346a21cc81728550ef63e884f503bf4d5451040d78066390478182c5058e23a48c486b112fe1ddc4e889db0d9e47ec0ef80d710ee46ec47587cf1c96240c48a883d1a69035e3c58891115634d452e883d0a5e365c48a80d712a6392c6de93eb0606321c3e5873b1e863ce429341df858e390478188e90066462435889d10eee25fc4ed86cf23f61b8c0ef8415044a224452e8f570872158a0efc0331c823c0c16388e923121ac43bb86e313a225fc4ed86cf23f6077c23488bd10ee46ec1de87cf1c96240c90f43bd835224541de4469912e22442348f570ad210e648a84391c951b3e4ff8a01140635e443b86e3082a4fbc44a81df1b1e295c23446b185321f3c2a4933313c916f64818d348a93224c11245278a7a051c1464525922210fa246ca67146510fe77e8852877b4ffc725424384ca09840598232806700cc6be41b191aa1a92019cf03006639020ccc5810afe106422284e11d2100ce16280330a7a22b47418dcb0449035e29e8147122a205c1e18b7d1c8a2cf47088bc11e5e2164129857e806712a46bf83f5058e2a5406b819902160bdc71f83571d8a00ca0ccc3f51afe12a41638a9501ae361c00783730332365c6988d26833335fc1fa84a9058e2a5406b800f0202103c17a8e3f0065035e18f835705ea1232019ce41058e12a478182c51afe0fd46ea8c8b1182)) (q (ReplayFast.packedGroup 6 0x1d5c45587cd233245d48aa429b9d7a1ab43198ab50536173a27fd033057e01ec76884570e961cfc48983170746254c6438f610a8a13fc8a28f8d0f7a202c725454580f6321c7b08183026204ac6fb854b0a8a0ecc87f833b08fe00741534fb59da2115c81982bf00f645aa22bced10eae40cc3aa88ab1af2115c15f807b044a406c47549d193560de44e883fc88af1d543ab8d7920663b4439c916d235223ac46888d301f246ec7da8f1b18fa321c8098d6108ae1a4c5508c091a9e42627daced122da1d543ab8d7911d646ec468873902a63ed416783ec88af418c4d585151ec2431c22b51bb902a37ba22bca7d20c6262c8dd85990566115c1f651bb8abe115c6b3506394fa418c2ff4b09828e2c228d6c911102a392a8d4c757234b1d5477051a3816e18b28b6c7570eaa22ac8b682249f2f1f3c0778f96a2db1d5c53e87551af23b448b6804b059e157c4248a34a2db40cc76887550e6a06a43e782c505651e2676887550e961cfc3e69199057e13f46f78dd301f2347c8098d6104c619543cc916d0f11466603d901aa30b01ec8c0c137116145fe48689071a910dee49e837b10ed3ace489874b0e7e01ec8bf880b1d663e328bfc913281d4536073818489ff3b44489807b09fe101c23f895121ff1d2c39f8c87190a3d847ca8e11030a060c8a681310db63e34587923b03aa45fa27fced1122601ec3a5873f0eae460442892d316ce2ec464f895118fa321c63d8ded1ec22af46f98185030602c48c28a49143a268c87f84fea30b27b44f4925b06da4a5a8c0c07b12261d2c39f8953190e31ec6428f611f2a37cc7088185030629345278859016204c492d9173155611cc22a917f803608128bac8191c6a2c528b5c84f1cb20aa28aac3e110ee24f41ba8ffb9ff62e1a251c2f705ea413c49e83770796128a355ca7307b518ee49e81630c761aaa8a7c8090f7a21628a6c7bd2349451689180dd01d244b691d8e9f00c6060a891c185030201bc91d50dda0ee338ca3980dd2889405640a8b149f6f30249e5865493331584a1d841482ff04cc0bf465380ce491a273c1b10592154c02c82bf006203e43ec84fd09ce26644aa8c7d1a3e404c6b08ded1f024db495f8393226a2de487988cb0ca60dbc3c48bd516cd2666273815d07da0b242a982bf00621adc1658def100e20649f386a90f6a29cc2f185e505fe0caa273c553202a06c42a982bf006201644cc82cb09ce37bc758880d1a9d26662a982bf059206c4018805909fa03e41cb82df1c4e35243ec831315fa426465c90c901f21f6418984fd129a31f46438d1f1bda115c7c08b79133227f2273cfb726aa139a7dbce351d35394e07b80e51a79139e72987cd09ce39446a7c74b0e7e30d2273c9090f9a32e486484e712aa25bc43c8c7d190a358470886550c9621640728d4e9ca7244c40c90dc85930b2415f4c6d8c5e18260cd8608859334a416580591baa1d5c16446c791ae37120d8c05900620afc16582b30aa606c43e78e528b0f279c69a41b18566154c1658031057e1f3c0d88c6d14e6412c4aa8e51190a1ce470886c710b2161c4ec8fb6836335e44558dd507ee1adc0ae893d06ea0f5c6938557065617940d846c79af223046ea82b30aa60b2c01882bf0f9e01646368a731dc225547288c7d190e32143a5873f1a3e37b46fb8e111d361b6c5cc8e4f186a32d46449123285e1b1c50e840913f9448e205845713fa262c50b896113c91b1e394942f043a2884130897903fe08043634c6d8062244c15982bf18da0b2a09fc73f0e9624542429123172e3e3461a8bef17b2254c0348075190e31ec6f28e9f157a397478b813f0b02160c344929b0a62177484c830708420ce2891c9150f7620247254bef890a1cfc3a58c3512a6321c7ca8e5d0b02160c29b85312132108c2108205066e01142348f46900320042038e609613321c63d8abd1e2e1a34345878f172e3e345ec8bef1611301e6038c84a23723446bc51139a8e249c88984730e51351e2a18d46a2270cfc19e82df05ba0c0c804910b8a861ca2493c47f124d442630a881b0d15426e52d8fc2a0bb37b46b0901309fa1f6407c83930ca233ac5bc80c3098a185479bc9fd16d32da41b744e7942e288427389fc83af20840eb4dbb902e503a4cac9951399366e3a487c710a531b640c936096d32da465d42c59032392c6f789110061016602c82c4961331b482e8dbb0bb9298e01884a7902e3f82164cdfd00610aee40b93ea855f35dc53141bb9ace024a02cd10900b2426c6cd82af0592154c71a8ff710b2359c40388170125016688484a72136366c15782c90aa60aec18a80591e6e38d47fb885910ba3a6c6b38a73100e204c9f38d1b13ce2c2466481bb28292c2618a8f611666060485b827916123e32884cd9b055e0b242a982bb062a0164883c95521df321c6428f611c2242dc85950e987c21662865ce930c21431646f86a09a5f23b46974d9b85760b246998877218a0abc2a983151b363102513c299135635dc51350c585920aec3e587bf055e154c18a805912aa321c6428f611c2242dc85fcef51f1942de0c0818500e24c92859cef510b2217440691d2a14b087412e50a3825e04a469e509b855e154c15d9083862a3dca838d3650f9245cc3de8aab1f1a25540328faf19c5337e3568cde8a0b141416c83391aee0c0455b50699316) (ReplayFast.packedGroup 6 0x453c42c8805040538369aa8a1c84071b6c706905308de080c7598183143a1a0c1ec8cc4a0a71c0c6ea886f10da255403d8c871882060c6fb80b1227538366ea848512aa3834802c5830b0213d475985391b813fee3818185030201bc7dac12d1a793ace27184ef0e510cde009801d066d0536008801303061b04051814d1419126e004874b0eae38d48a78d4f19224d5424d4d3387be459447c83750d8e349c17b93128e07018c3814bad921a241c1564ae59ac219443258ae51ac237b43258879142d2b9607585b0951b170448f892d89c64e5a48fc5c10afe469c2c1488b9b2e024a39acea917591b7e2428dd48c83412c5338f568b87448c07580df2259003642c8f0f18b2018c0378f611d3e037c0c040098eae1d546ea8ed112aa002403d81a9090a321c0068f611bee060c020833c8aab201c049449b942e126c50e429f90a2285c51087970976353c9d04157a8ba3522006c00900f606a4242829f0e961cfc6438c851ec237dc72e8e11030606149c993d50b0202c474f84b5000e3e3457287bb10b220340a58537076616fc21083368013155439c87570eaa0a7c35b87350012003404585e502ae18447568d790b861b7c320880712aa321470888590f9a23b239ac7550eae3ab40d487570eaa15546ea848521821adc496891f0ece222c5468dc11a6614bc29f8955190e397439a84f50125368e28f94649a671d5c3aa8dd503522fbe2428d1c961326cc9014a8d835212147418468923f24b43aa81a90eae375424286b7012e4014546888b123e1834354488b900e3adc445853d1091247e4818a8d0eaa01843ab8dd5123e24b4725491f923e202c8254a8d8eaa025c8028cc1125a06a42aa87571baa1adc1f18373015613749ea8bc91c222164403893d05fb349c1eb86a9114647fa055c37307c6401486082fd081e24f405583d6925b1d542aa8757053e1f34770491f835212144aa8c871bee39745f78581076a0cf23c4c97f0aca024a39ac6b727aa15fc1fa80a30542065a339d3d51ba9170623791be8aab15547689033053e06a43a5873f0eae12142e0901b0ce61cd461a92d30f7638da39ac955190e39742c1858109be13ac29d90988c1f03dc496460997862f1c6b08e670caa193c0c087bb017a34e22f9c4f30f9a160c48f86548aab1d543ab85551d5a1d5410181a90eae37542e0867312aa321c72e85830b0213c42a08dc08b8306a4279903a8aab1d543ab948a8a8b02f43ca8d38853f06a43aa875700620a7c2a28c5b0aaa08ec2a5c4f101da152a2aac7550a8a179414f81a900621d5c06c87f909e2152e8f98dd48477178c2f085e50d5a1f9c7ee86710b6a16dc43b86e3001e234c11d87750d3a1eda2a2c545053e06a401887550d5a1d5c6ea8d79090a01ec5c48633236a24f493286a10d4a201c0b487f9001e16dc2e74545853e06a43aa86ad0eae1ce46ea8d79090a18cc2a28807107e47f42da86110ce2234430745458c66021c2f986a102d6240c546904a8a0f38ec27fc83f1cdd131609388b0893710944bc41a98352038414fc7570eaa51420d4c75703521294025807b053e311c768449197aa30d430485b081c31d5c0d484a51da2012c03d8da3053d012e14f82b30096205c768942b01c1094e5018d77058903868d487570352126c159804b14fa124428a80e10aba337450182c512063b4440b829f0eaa1d2c39f82531c950b1668d8325250a212a129ccdd140612942488515102e1ee43e7848d13aa23ac43b855512062504584895081c3012c76889110eae06a425282b3102e0a7c66e84b30e961cfc4a88c7d190e31ec64290131e8637cc7088ff7215e1efc6a78f8d04a6038407982511f1e3a7c0a1828684a732e4349872926d20704526828913f6094c893404b85660a7c3ab8ed10eaa06c401884e70f9e0b1402544579a66392a14fc2a9057e0a7c3ab875508ae1314a4187570352129403d901b1da1131614f87570352126c7689481209e129403d84910a0e337423583e10536213c49e44578eae06a424d8ed12902413c252807b0922141c66e846b22ea213c22b83e120a60a6a22bc7570352129403d8ed10e7e310406e80e920e10a7e3ab81a9094a0afc03d8ed10b26126c2ae8cdd0eaa0d348c28945053e060c0938d2706fa35e214fc8051da10a6e1b88ab71a4e01541808127020a060c6e292f515e106a67688757206606a4539829b053e145c15482bf069a359c874434d900a4e4214fced108ae40cc4aa8c851c22321c7b0829b0e961cfc1548e9b057e3e3403d8ce2853706a476884570eaa1d5c6bc88c120661d2c3e8829b09fa255463e8c85202637b47088a21143a41643cb8d4f197232444fe8409098a0d344bc429b83523b443aa87571af240cc14d904b03620a7c402807b030a4e4407788490c664ff214dc1a91da2115c3aa87571af240cc14d807b053e0bfe09c85c0853f29cc6b38d7707c20dd42cc8d2707aa0b3c41c829f05fd0a6e21c82b283533b4422b90330eaa0a6c3e881a909fe244c7598e4b102a06c227fc29b1da2115c72c87550eae35e40d4837507c2115c14d87d11da240cc75e81b100f63fec40c942a83530a6c76884570eaa40cc39a8e590f1206a214dced10eaa1d5c6bc90331f6a0afc03d84ff0a8a25546208c8701b23d84939829a8a8b13fc81987551f6a0afc03d8ed108ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1884376803704451d5e02c87cd160a316442e8d7d08da21640ef8e471cce2f1c2bf84f5054a1c3474d8756960b01640ef8f611cba38fc5828e478b7e3a449c9923b11e138fe27191c49b3f49dc19b8d8d8302061409586529a9f178c7604b0588da35f23abc0591d661b6c3a38eac83bf077c3ab847b160a0b1a695c91307d23632582c75708f60af420c841d0fb22c1261ccd5314ad30662a089111e992d2e3ab847b0562077e20f84190f9a077c3ab847908fa35f2530c7cd01e238fc1cb4757883210743ab8a6105860b2c582c0ef04ca2cc4663935a94c301643ab800910ba34ac9ad49f5872e42a40c047578f9a1f641614755937a3acc2bf85830a6a11f4394474b8b9617f239fc74f26090bae6fa905f05d60cea03cc0f700f11b7e07984f68c4f347c6b082630c9a1e74119461b949a220c52543cd88da1602115c7cd09e603c40c0803704522ffc62c93dd0ca22c5484386e900321c342a24229806e42e472e83970726160c2bf841b002e02ec8db413f8012202c99e813e8343049c0c0815c827f068409f80091016216c6288a5b18b2397446d88c1045208ac2e0848925163f946b88eb3131a21ca115c80b0aa60aa42a98d29010e0acc03e8f96845306844be420380ee4e0a0d0c13f0012202c42d8c5114b6314c719848b139a273c10180810342255459f42218dae25ec6448bcd1e4e3aa44fa8627045630520d0c0091016216c09f8c5114b6122c4e689cf040602040348075132226346298e3314c227ac8b481a1044223049138cd4844331647a18f95189e1b6460c8d4910e62c1c69e872919e208ac2a3828b017a30520d0c9eb189e347c36b81a11a9221cc0ed8d3d0e5206bc11084e904c602dc60a4203932226342458c591bee3d0c7ca8c4f0dae1b64107820d067a0cfc215804510f60084101897b034230644398b07169a2d2439481d524960bcc11491e4840701144c886d70db232246488b0516963c9c0ed81d5249606bc2a7813b206906864fa8c531c66313c6b09227010e186c60a81c70ca104fe004880b0f7625aa006c08700124fac488803110b6314452d8c531e5a31647b0807d0c02436c79890e3030a02c400f915680131d5c3aa8009027e3b440068815122237544a98e4b00f631ec1e681a107463c5c0998791040506866a781a084070024768800d1222205436f81a90eaa1cfc3a5878f0a761a1410185dd1112254ca0b8a468407080c5ef4b0f825a1a2c05b8fb28e97160475b8bc10f22391a101c13f00120f34099812d026e3b4400689110dbe1cfc5878aab03aa006c10283d9162d068609f8009079a04cc0968137001a205436f81a904061d2c39f86db1c9e2aac61c81a1030a039c075801b0fba216475b8c590a763e549ed41a197622bc47338e05178e17042c18581215e3d1ca168535040a068428143cd80123b440068911194e04fa006d0331e1e1cfc3a590051f1a1d5c1018a67027e3b4400487550e7235e44ff82ff079a2ab46cf8d970ada0a644f28807085e04dc00687b9091940ce3ab8755291604fa787c757027e1d54a458f0f0eae269c39f874b200a393c61c813f1da2080c81987dd20360892819c757134e080c36f81a9206604fa787c757134e080c36f81a9027e1d54a458f0f206746d41124f0f8eae1d54101813f1da23c3c403948b134e08f4112901b05313c3e3ab89a70e961cfc80286db027e080c004885918b23d843818f0f00de2aac90882249e1f216462c8f61134e3c3c0c2812d155603a41125005827e080c00487570f162024819807b200a269c1bc86e319621eec8488224a00b04fc819807b001220243c5875704061d5480286e319621eec8488ee0a00b1d5c0d4820314ce1d5409f86df206601ec00490050306399c5e385810ff6340a802c137027235dc9184d0386f214bc68191b28dbf06a43aa87570dbd04fe802875704061d546ea8ead1af204fc47550058eae080c80287550ff6449c0d487570eaa080c756900514ce37546bc8aad090a35dc14c8955190e39742c093d50a5e137427892850fd20712893c75704064692803ca5d00aa0f544d389ab065504fe004891503521d54803813ea00b080c8028f2b0012401404381a922be401404381a9001224443aa87571baa3704874c4f10c51401600488150352401442c87cf0eaa1d5c756915f1b8142be2e0927b123d40160d487550eae316472e86df0b0616042a0900509e23702802c7570012314c719852d11d10cde075939484073b4410187d10e7e45cc3e681a90eaa1d5c857912521d213cc4aa8c871cba401419b8dd4a24b11ec2378728a15f06a43aa875709c642ba87fc91507813f1614f8fc50e5143a60d487550eae42be81d8dd48407080c00488171c6d0a7e237918e8407080c004829f122a42bc4a881a900121d2c39f8c87190a397470885830afe453c23d846f098223da857c009122a06a427184ef12a2321c6428e5d1c22453c6a7909908de15aa14fc20300121d543ab90af1426255463e8c851bda384442c8815224a0a7a857c20303521d2c39f8e8320e3160c2bf847b08de130492d906399de2ed42a8433780f606a42428009190e32147b08f951bee39747088703030606149ea914f01623c8427184ef1a9e006c19b94752131414e13081f5050d126e6cb89a8840706a400487550e961cfc3ab849b1c6a) (q (ReplayFast.packedGroup 6 0xbcc452864a834714f452d8e050bfe34f40d1828b050a201c0e181c11f1e364ca16857917862f1c68f8e6704c211cc3dc87d70f961f5437886e700621b14714882514ce341c43541a38a7a17fc69e89190346432470341a38a7a24642bc8bc71cce11cc5e08e45043a17fc69e8b67034625d418183331f2206740db846092eb0ce416f8d72923314f42ff8d3d16ce13c4a1689191c8a2f042c045ff860a01a419e447380f60c540bd41a3867a068c18185be88c3121429e8579178a087410d80691a7a2aac5b389191ae63e441998ad312ea1b6c7c78ddb0519056e53589ff1a2a34d423089b70ef104364898915120601648028251172a20dc165807b062a04d40bd8aef15da2bc468f8d611c0a417c6fa810d0bfe056c3ec86510caa33f430989f70d661a9c35085c50bca1ff40b680af1396068c45285a908e60a9a4e5c90300b22454489900504a22e54165807b062a04d40bd8aef1ac204345788e0520be37d42ff815b0fb21944309883713ee1acc35386a10bca05b40578d1f15da243c48488732192272c5f88c6c93ef09448028b9505960c54086805900f604d40bd8aef1a3e2bc4702905f1bea17fc0ad87d919fa358432a865115da243c4848f7b0b4221cc86489f70bea294e05490b10e5127de3fe860115561d0c30e906493971a9c35085c500ae1ff4907816c82b7244c48a883700b2240c35789cb02b621ac3ef832f06f24d2484449cb8d5e2a941978c5b13ed17fe0868059122a244c1288b95059601ec18a813502f62bc452d905f1c0a2bb47728aef1a3e243c484848b1f8e3e2419e833f076a0c142ff87c5043e3e0467e828504be13ec86681f51ae117fe37f913f18e5043602c8903122a244c8028251172a0b2c03d8315026a05ec5788df520be381441b810d0fe21abc435815b154a1db43b08a010c6234d423086a10bc626da0adc739122a1abc03d8913106e242448186030c0217143508f7f0c6a18c40b68d8b006a122c452815a821b09444818915122640145ca82cb062a20dc02c8909021a17fc6ec89a713560de428a89cb0dc61ddc0918a0314a608942018fe8939728046c0897f024517fe8028251172a245448982cb062a043441b85ff0ef20de468a45ffa00a09445ca82cb062a04344c5805900f604d40bd8af114b6417c702848b1f120cfc2ff87390eda02a410789cb0f16067c43d8e608bff245448988371a2a1b8445b410d80b201ec09a817b15e237d482f8e051226245441b8909120634d41d289ff1402157408685ff1bb21acc68a85e119f117fe4bf85fe9bb301ec09a817b15e237d4702875909163e2497089db037a5212086c909122a1ce46c5876d09163e244ed81bd02192e5648a8b95006201640d48dfc972b0164128807b0abf0c546204251a00a016448989151206157c4248dd9074a279c4c582b3056e06a48198a0104a1119648989151092157c049425180f6244c48a90a90f9e1efc3e5825110b6480c385871b0dc632c42458f011399094603d8c4f18b23d847ca8df7030a060c054846501b6039c12d825107720ec409884731a7a2e5484c50a9922624544248585012540ce02c8fed056d401602c891314f229b47f6c1a92061119623281829faf1c5c3004cfd89d228be10e826289a33974a0984d08f5b06040c2812b02621eb2268cf611cba06040c28b911c7e04ac09892ce887b121c242846b0d9e121c533846b1eae33cc4d389ab087a1ddc4bf88770dc6105441e86391a36134451787b6887b121c2358cf31356299c7ab829907fa1bf467e84f1087a346a68ac7ed1a2933f6424883705f21522679ca671eae27946798d348d9f27fc43b889314ce27943bb897f0d9d24c65338f5713a21fa467e476b8ed648cc3f4883d140224c42464f5b98a63cb462c8e5d1bee3e542428d1d0102083c9ea833d084612d41da8ea49e2b121468e80811d0618049ea8beb096a3e546fb820f041a0cf42118f149e9b2f145e38bc91bea38cc708860112a619f442d49b998822554728933d01ba321c63f87c91ec237d4798860113723fb2768c2850512050c4108d929c0f121424b478193ae1e026edc70d0e3609ec6ed821d104200c44098823100e1b6438582190e5232ec76887ed1e9a3d6c7034f4d890a12245388da51b1628043db863919153b466e58dcd178e27f47198e549c0f0834104801500763e426edc4ed033a11ec1048e070af1373627a87d91bb6372a63ac0f90fb2347c8098ded04ca098c1cb8b7914421e7c37c93c31b9a3182550caa11fae38fa530c4c3017e2a9a092c53f02490eb604380f10f9a13cc0ef8b05215631d40c08185006e0eb442e8ed114c2288400b8335198a2b2c5fd8f0f8bee1952768c9c31afa01fc0ca4c7589e62bbc73390131bda2f1c629909f144228742bf885d10b21bac3cb84430e1a23da1d6cc4f18b2404c72e83ad0725088e11183f9160b00243e681df08de217462c8f611cba38fc84c85bf224603ac19b923b00c639b2111c059044611c40ef8b05210e31647b08e5d1c7e42646cf8194960b1d4c6a1422380b21f340ef8b0518b2217442c870d1afa11b411185310a7a15dc3948e4715de347c15280ef26a2098c37687578f321b6a111c7cd00b22c1462c885d1afa216438681df0eae138c71f8bc3178e347c7339393044631d4152422380b203bc9a893d904c6) (ReplayFast.packedGroup 6 0x6a45fb8955190a38447ef85eb0375298e07490a2905f0c5450245958b2a0b2c2ca882f010e01640408a1fa92e31024a0c6af106e25145c0886a905f0adc2cac059010e06a441785951282298c1a680588b2b021c040848b143e00c45bf881718a631442ca8e2f1e5a296c2e385c90c06273c0119153170a241c3de8cb2943f122c04380812062219c4dc88f513de286e7b08f95277126e662c8c531ec23cb40c181851e62180c09491a0801b2064006898f1fc5250602c882f03522504018881712d5250602c882f010e06a40408bf710ce0f843c38a73128a359c167851705371664235829b19b923ce181907a905f20bc043486793721ef4728482f80b21fae0d48665a0620aa22f4c7f10fe6021c2f480311d7e1fc419785e9058e1f7c41988670cca219c19788330fe61fc427a80871aee23ec4698d351a020de2332c8ef200635dc60845e98fe60c543f884f50fd60cbc3dc80870cba19ac70688cf1f1624f45e385e90d42399c50f4243865e1c2c3f587f10fe61ee404386650cba39dc27a8ee704860c54706866b1f162f0c5e3882f0bd119ae043832f0fe61fc43f58e0d062a13d4335865d0cca1ee443382cd10ca17a42bf852f1c6e15fc297909d10d21844398945290d34c9c4f745e9862a1c2c5e18bc71a3e404c6f68e6719fa3e0413182651442086c9538a1b002a400c0bd8ef30bd223ca417cd1f1cce133444d42439cee1fcc77387f109ea1974332832f0486282448f9003128221a2121c087065e199432e87eb105e39dc3f987f109ea1c2c3dc82b102be254463e8c871a3e37b472e8a1d144245048388a8d13da1be4121415f920624440af86a6a15313d42448d1117862f1c6f68e331442450489a89631f1a40163b9894c9e0313d403f8955188231f464380e71a3e37b472e8a1d144245049ea91b913da4a9c121cef904853b9e15a80871d063b9c73b87f30fe213d416385830fe61fc427a8485091216f2773ce770fe600c404387f11d7f244474ccf4b1f1518a627a86289cef0b2c71282b69c6f35dc5c04e25810e0cbc3f987eb1c1a0c547128e2d900a295a712c0590cba19941978087100a3f640d08d249c1b387c8138832943f3f642f0491f810e1fc4197870b0fe61ee407682b123e638342c18dcb08de11ec2978a6115de31f47fd8951123e240c50f4a619a3e404c6f68263072628743cf8a609c1b03b45e18bc71a3e37b4733826304ca28749088703030a3f643cf93ae9bbf33042db8d87032d376e4888c5f8a82267a2dec85f10ce021c3f8832f0f720de42de8c5f191516f65e18bc71bda38cc50e895113ce16f2680c4891d09287e43387f1065e1ee49428b8113ce12247124a1b8726287451088cb0df2518c1b748d1a10a287a44dc26304ca3e04897469f91a21a7c6bc45078d5a00c43388fdd0b6a16dc44d8d010a0d22766eb866b0cba1ab450d89131bb20cbc418889c9bb32ad42e74a1b9bae1dfc3568059006219743358dd51af2253447588ef18fa321c64284f31bda39747088a1b0d4a515c71d80270e5d286e6ea87b90d5a183411d85ad20b239446e58a1b2371375e88d8dd900b237546bc8dd711d623bc29f899e9bb3240c4898dd51baf1ab462d86710c0e16dc3974d738012021c3e486f302a640446784773920a242c15646dd98b61ab437087730062021c36e86a50d42049c4038e1f108620fc004831702d2499400785b70c2201842894c5d8d5a31721e3c9a706f217ba1a5c94507be0f1c4dd837306960f5a1e3c94509360bd41ef80331ab2322c1ba8d8f1a4e15b46b9894507be12a424d82f519160dd46938d591baa20dc53888d311aa3d5c1e34d8f820a360628e86c69ae70b4c02c4d59863e4c241eb4d2194ba375c2464a3d8b06099420e856694374b4c51e86eb1435341e1328261016612fc3cc8aa698db0e8427a858305621f44636841f1bbe374c0434c6d810e13d42c18e3f10c20e846e5853705621f4484c8e91186625546438c851ec2384442e885925221cec01888290f2e1eb25cfc4f50fa2363a48cc7d1123239b2569c0091ca11e5e3cb80ef010e1f44706479781de1f4404387971c6d25ce53991c28e1b19ec4a944099ab221720d3c7d10b062f24708885d10b21c340048bc71c66399c5e18ded1a3e069c13082630dda039c077808701ae22d45cc8f25254e32d42048a1b147a27f20d3c70d04f61e6425f81a7038e036c5698243154e28f45908a1b12e62e620d3c1810172069a569c0ef038e021c12180d716422c9c5cc8cbb0dd639da4fbc40b080e1f442c18bc91c22217442c870d00122f0c6f68d1f13ee098413186ed01ce2e7a4fbcbc71cce27dc06d80b9030127de3e88bc91c2221643cc885d0e1a2f0c6f6823316422e644e5c6eb144125d63e88e2d1d7e2a9a48cc7d112ea246442e8c4f18a6347c719805909ea50e413249758fa23814a0149198fa2081c4ba827f1232348442a4975840e00fc10784470fa225d407380db1a7a30bc003942f164234345838c4f03aa347c6f686d904c238b41214975840e083c22387d11dce00fc12f8265017213a427d942f154e2c3436c81d492330c54138825e88c3410c199c5eb012506de6a586f71d31068e29e85ff1a7a2d1c0d1821f05160a1440d87950f1a0704a16857917862f1c68f8d611cce09841318473033a07c4018833f01f2))) (q (q (ReplayFast.packedGroup 6 0x160c5e28bc71792417c6fa8e671c220cfc19e8601046e26b21c2c385104e003476a82aa870b00346df82c50eb201fc2438087116a347447a84b51a220e1417593450aa20e2e78a8bb50cfa33bc210901c870b00346df82c5010e22d486f875900fe121c1c58d8304b20e121c5c00d010e0b146df88b511ea437c3c6848700fe1d6468e8d11096a209c1c58551176a2eec60b8c330fba1b544144dbf9b7e0ac2706c93d0d4d36fe03f800d058a121c04387531b7e0bac7a68f99096a34442a88bb519de1084212833f259238a26dfc2c50ea601fc00684871b7e2f145e38bc920be37d47338e11067e0cf430089ad030a08de42d8fe70e2e02c411b4dbf858a003404382a51b07121c03f87531f32344425a84ed19de2ed42a88955190e31fc6428df714b6384473d833e9a23112c227833d25922732622c00d0f360b12413c00d058a209c3cdc79b010d209e4138031001a0b1404384f5188a0b0455dc7531523205c99e4827801a0b14243808700fe344455d879b09ea138c27788271d522be415e87591522352c8718beb1ec23e5472e89ad041a09f46aa4d11801a0b14043879b188b003404382c509ea209c1554a9180fe121c3ac9302904f1d4c4aa8e5118fe285452d8e2885d7205448893ea858b0bac0188827010e0034162853d122a277c2428033188a3902162c2c509ba2a441758031104e021c0068c1914620a62162ca9105d6209c0069419190e39741628cdd858e35542a08b81853210c45c042c5a83232147088a9105d600c4413800d010e10d440b8a670862216c6bb8d970e72002416286cfa39a1b3a548c2eb104e021c0068a9112aa14f46438e5d1aaa00cc2798fda95232a441758031104e021c0068cdd20760b1a66ec81712aa4cf46438c850e76397470885830afe0f3474d84790a663c12548c2eb010e003427984f500662a441604b819b2e35dc5c042eb85d60cce643941885d733741758827001a3d8472e89ad0afe04dc2978541066533761758827182301fc043800d181e27ba26ac97f1406365c26a4c0f9ec239741e68f2b09d6137c67185be8abf12e43c988f6879b14e41e642eb904e01fc043855f010e0034413807f169e0bac81d8087001a209c03f8abb169e0bac27184ef0b7e50646438f611bee26b40c29249003a4c925a7c80526d50bae15e8087001a209c17594191576321c6428f611cba38444d694130afe0a0c299885b246e2162175c2eb157714e42368d1c85d713bc271807f0b7e2d3c4aa8c8718fe3d846fb89ad030a04bc992801d003e0cec175831a904f003404381bb1576303c0188c11056a002445a8be5104e24544014c11801a06ec55d9023010d303e043800d03762aec8118081090a3ae255dcdc1181e06ec006808705560fb6040848500122fbc1f683b9076a2aea607c1bb001a021c81d8c0f100606ec155838b801a021c0408485001222d468e885b1022291478a895321ea407464392a5003a0e2c05880431e41303e0dd800d010e40ec0dd800d010e0aac548c4ef09c60204242800912aa321c63f8f951bee37d4511cea5067922d60048c531eb60f620ddc1bb1e05200e65882990ada1e5e1488a23141d1bde2188565066516564898c0e837706ec03f8595010d06ee79581bb1e0516ce153868b08cb02ec0588392854f02dc061839283770ac40dd807f010e00341538f4d054a13d448c87d11a1a504c73689ef18a604b47b08f2d229a3cca153c1bb00fe021c006873b0e8e0a9427a89ef1ec239740c188031b96160c7b0818501ce13d4236847908ca02e425f82a68377021c0dd90310549165662382a48377021c00682a509ea3a1415287d1001a13d43a3873b037601fc23684790b2a31646649059116a480a2cac7d109ea3d845998e5d08ca060c0c28dcb0172071c4ba8d071c9911963e88f611666061413080e70f2e3c920ddc087001a2a4403f81bb054a24646868c591ec239740c2809f1a2106ee39d8087001a0a943e88f00801b0034165800d0062119402c81bb09161d642ca8081102e23d47178c5318a23cb452d8603139e008c37b8879085644ca006c46500b206ec24587590102021c00681bd272209345768af11c8a381482f8df5041e0cfc8718fe7084e229437b85b3179e2f547938ea92192360a006c00d010e0164232882f05850036232808700b206ec24587590b2a02045fb800d128a359c53689d5139a262c393c727074927566568cab1436384447a44658b2a021c0a984650062245402c81bb09161d64040901d1e36321c63f8df71bea296c30189cf114a00944ea446588ca0ada4eac4290edf1bd489944658b2a021c0a9805903761d641f68251055106ee04381bb08ca00c43b789d5057e0b2c02c8147122a02040d4881728ce253c6438c851bee2af470891131cbd275623282b2930329f466e89d51301119604381bb0b2a01642328c11056d119604381bb0b2a01642328c11a9024e448218fad28120cca232c059035206ec043859508ca0fb23b7c5951e550fb6040876f12a6377487a8c7f190a04c40958df51c22180c300885d003e1c5c555932a837716540dd803107da0b2c043815314fa01640d48c111ace10c46bb8a271fd2280c1624a279ace29f451385149823244479d4b819b4e36a45018dbe8377021c2ca815300b202042af82c30b2a021c0a980590102) (ReplayFast.packedGroup 6 0x2b1640286efa4ee3f446c640b18162021c3778c470f1926163b985be923330444a846ef80fa19fe15882ff810e0bfc02c81a9016240c437742ff816205d4043867f12321d4c2ca898505fe2b14098812b164a039c41383b91f092c963a98d3d155645645ef8bc5178e2f246fa8e331c2218044a9885b110a1c5c2ef4ac5830639b42898af10f7e1f2c9018df51fad26164c280db0256116a4c2c6531d06456248cc67f123205d44c284149527245478d93eb190e32144078f611c223fcc42e80db1a7526162ca80868cff2a4c04380b1186203b462080b101da1d4c043817500ce01cc4c28ac512a64fac7d98c85101e19fc0968e1108022aac99590de958b3a1423e847101da1d4c71a90df10b64a749a287cb0cee1a0c7c686db24c2060474f872915de12fc25e8ac4930b01cc0438175016226140768753123238d486f885b0f7e1f2c90187190e2e506463e8c8718fe404c72e8df514b6160c67d89c508fa34fc8994985930a1d4c4a993eb190e32144088e5d1c2215fc2c189bd21be14d423e917c95272464058817510062c9454980ed18612a4e004807d1fb2398c7c28aef1cce11bc23d85351a3e314c84c8b1b152530c648c8f2a964b24644018087016205d40068f2b01da30c48da81851f0a110c5778fad0a6a347c8098c851d22489c20d841d071a09741328793017e2c92618c0ed0f2d30460b88c86947b0bd42b04919810e02c448c87d11a312466058808702ea0034a148c4700ce02e60768c470fa240c44aa8c7d190e347c7b08e5d04c6060405c8a3c8f2f27bc0b8cf6104520602058c2a905561e5c0ba808701620a940b88595082905c624481708163021c3cb8175054a0024680880305d602c23cbc2ab0f2e021c1528829801201f4433482792a60e8c63f801f1b6d1e5e04381750f1a3404152478d801a50a239fc3df05ea15963638c8a82eb05d42b282b2895f24542574565904e05d46e0449395d610566588299086215943cb417582ea0adc0ba80590352105404384930ddf36ac79544939a1a39a403e891904aa3f6220ac1750551102e80b885c82eb209c155882702e90e1638c920282eb05d43a98087070a0a9403e8bbb08160bac6c782ff1e9a160425a90628817021c0ba82a5177601f43a9838509261bbc20584df1be22f1c58b8c53233e083486f88f50e521c6c3c68c4b1051102e377841502ea0a945dd807d0ea60e14205873f096a1cd25ddc423084a4fb239fc07d0b023f5475d8bc5178e1e347028e67041a1cfc93b91ee88171d4c203840b233e14dc6198503178a3aec5d88e050f1a1cfc61887dc8ddf124c20a82a500fa05d43a98087070a3cac27584df1be22f1c58b8581041a11348314493882a0a940ba8385188a3cac27584df0ddd1056152807d02ea1d4c0438385001a13cc27184ef082a360c0b589450ada509220acc4518210a56249849d082905d64138295010e05d4152807d177536f640a93ea82eb021c27184ef054a01f40048175010e0e146c7829497432e840c14d8f80fa30cc0048f4d0b0211341068b171cce38cc0c1868312a530ce0048fd510b611347184295904e0e1461986f7054a311479584eb09be1ca484c8c43001201f4043823710ba216c3c687dd12aa0a5439f4c45801201f429d85c11dc63f5475d8bc5178e202c4088e051cce0834107873f030600fc00d933698670e14043800d09e6138c2778c33054a01f40048c451b0735640baceb302e9356600485370b023f5475d8bc50f7a1f247028f49240531160b589450ada0f7c8b28f650936322c1a18d8e986713bc1c28087054a01f40048c3318233acc6084c33801214ec2e08ee31faa3aec5e288110f9238148b9820f1606006c0d749ad9aee45921c2c385091226b2377c753010e1ca45ef8c4312aa31fc6428df514b6384486f885b0f1a1f7440886ef0de233d44c689c4982f24244878872982338d48b84bbb95d60bfc4014aeb80120baa1c2c385001a342a058c087001201f45dd895307464fac6438c7f190a20447b08df51c223cc40c1860310ba02c49958aeb02952eee004807d010e242c4aa933d1ca2321c63f880b10223d846fa8f310c02180c2ef86ef1e5126b6152882789e250023b7c93d1ab10e1620c808709ea138c152807d08de0024892817582ea4262162c71b040d05d611b885d10b645cc38b8174846f31646298f611e5a060c0c28f310c0602c400f8d3c83773404163400d988a08dc043800d058a06ec0188abb104e3b5416042378376209c60841bb801a0b142438087046e00c41c28f1b190e39742c18087046e00c400682c5070a3c6c63f8a5b1bea24544138487037602043ac901d139e180c210887b004a1dba34cc753122a277c9f5919f21be4d14298880907171bc447b4385988a08dc018800d058a021c78182b50102121c3a98d1d1a220bac45a84b50aa2216c9a2838a846f00341628487010e08dc1c2807f0d32160a1c2c087001a08dc03f8827058a121c1c283ed0d320aac95e8f2a8f5b0b646e24385856208dc03f800d058a121c04383850d332f145e3905f1cce38cc19e8dbd13590e1611b807f001a0b1424380871f32467c1528dc7285a096c3d683a315e20ed434c4237801a021c16283851a020e1403f800d058a121c043823705621d4c7a68582846f0e1403f800d058a121c15887530d86)) (q (ReplayFast.packedGroup 6 0x1d64244900311020bb44a58c8718f631fc7ca8e5d1e2e37d452d91390afa2a8c62589cd1ae214e429985bf152a14ac4108f5085db00341c087ff20060c8447780f307ea1b1408982c709121d644d884f50162021c0188903120e2444592852f0a7214cc7b280cd1b0e0044121863f0ce2166c1768967033a312c6b48ca3195a1f5c3e28ded1f2a286410489fd03864f12176c5bf168a2eb4176887e964b03cc244875909ea02c40438381006215f45e08bc51dca38146fa8a5b22722a8c62589cf1ae245fc5ea8d3d22de04f42fc867d206926c61c082c10fff0e04079803101622aec04345bd89123902079c00d1a160e04018808701e624543c680b109e64c8c4a840f3801a03cc44583810162021c3c680310b7a0b042788c188b7b2bac8c440f3801a0e041f480870f1a13cc59280f301b2424c0c3831f0b7615fc29790ea8b772f0c5e390131c660e4c4a8835912060f5a079c0871d0602c4043800d070200c43c68b2517761b1416082c7136214cc29c84f307d2160c69d847b17e632842df9099168a16ec4a88c7d18f631fc68f90131bda3c5c6fa85bd01e6065c0938d8703ae00441a78d03257e1ffa681c0b10d1a1a2440d82a70c5903ce0308dcf015e03ca2dec871134216f41a781c31042171c3a18ba28b7b21bc4978a1d05e2232c1c740f3968a2d941b7925307260e3c1a780f3144221ec17845bb810e003405883810f1a2c945dd86c5136214bc27985bd14e2240c6db8d8711f6235446986711a06346c2dd90f69b6f0fa40438d2711ae23ea6c1c1431a792eee0438381006202c440b8841070200c405888170f1a13cc0068bbb20b21f4461fcc4f18b237b472e8a210afe160c20f85390a663a425ddc3811c812c961c080310162021c488915f1d320b02560cefd0777205c004885a87030eec1c080b1164a50646438f611cba4c9c8c680e901ba2b02592c3bb010e0e0405889ef09be13ac7b08e5d232216fc84c8ce32296194a442c07d0eb2122486a81850f4a398c7718af117d632b45dd8e050c0227347c4888515290eee1dd8f2a8bdb12748ce405f863e0f7c0b4805f052a0dc49b1405f82d2023418f83df06ae1cac49e887705ea419c1eb85ed06e24d4c02f43bb810e0e040588a6307752b0674f806719c5298e03e875913de1e962448f611f2a39740c1820d04fa4f3a1ddc3bb010e0e0405887a5057a0c5443447a58776021c1c080b10ea63a0c8c8857f0b0614cc23e8729267a39444099172877713d4043838101620af43a98955267a394464388131cba45cc8c88eb287133e342df819f21490e0605883810a7a021c707808701620e0409a87a509ba021c0588381062e0eec518853d026a498453189151f66021c48a80b1026a0e24560895094c7299c2188299196217ac825876b047b08f421d4a318a7a26c62798e0e87773cac0588381026a021c1dd87a580fa22c21ddc0b1070214f409a8087001a1e9459293c90afe39e415e8bc100ce01cc7728e451e4202d405983c107763b7c142890f102611448cd47a581620e0429e8135001a13d427184ef057a1e940c18aed1cce3b947228bc718a611a474d8e91088a111c1dd828d050a204c76187471b051e9627784e309ea021c4f7807300ce02c41c0853d026a00347b08abd1cba06042348f211d22111405a83ba87030e0400687a5111710c46cb89b0864b28c419247a59116021c0588c190f4a01f4427488b81620e04414888b187e01f4531833282af428c0ab4a639ec239740c1818514c642ba6d5d0a3030520a62188828987f021c05881d30f4b222c27882bd1116137c27584f1016215041c088191b5650646438c7b190a3d8472e8df31c22338c2c08fdf1fee30fc2df84490e8e1e943ee4dab8162206444584df09d6150400680732832321c63d8c851e8639746f98e110b023f7c7fb8e910892111c39d874714960a343c893251f19363609b81811cce2f1c5768df31e2e3b946c688ce9b1f00248684d8d8a8220944888fbb16da16045268a4f0b92106425d8edc91170e0479548298bd6222a1c0c0870162363c03e91811b1e01f4414808701621e3427981d314e21abc41b89451b1a21946c583810c62049c0b486a11cf20f1c7fc4d8f9052021c3be8d8d100a02c452b82bc9b1b20a404380b10f1a13cc0e98a71001a1abc41b85bd10d534ee7e28a498a6615fa00fc54100fa25546208c8718f631fc7b08e5d1be637d40c1829f151a15fc09790a317ba13bc00f86030bfa1d0c3a785df24b6242c4448a489053021c3c688291a75360e3e4885c9a77021c058878d1816003467dcc3112a931b6141885a986313cc63e8c87190a404c6f68e5d1c22160c2bf8e9b0a7214cc748841b083e0e3c1cb8a19049603745b4c8cb16d1302e27981d28e7f046c28e873e82eb0c841eb40b182ea02c41594ac5a2e6302c36d449380b206a4175417581620ad40ba8087158a34045628c31016200c42498086807700ec1e14bb5889e16fc67782ad176a26342a84c4b92ce11f44e744a1894219c2622c009122a25549f58c87190a203c72e8e111c7e160c42e912522e530c605882b5158a0024058808720623702562c0b11e050bfe5758f02816302c417f82b68cff37c45e38ac522b102c604380b102ea340433f4c118b8e17e2592c0871be22f1c71f857f0b0631b429b847b2132) (ReplayFast.packedGroup 6 0x49fc7fd447581720a9478184c90376200c3e884f101da129c27b8bc314c211b44fb4331a42206040998aca823f005400b811f04c906ee0588f03010e244440a940f037509ae373800d185a310c3af86d90fb902e604380b900b21fac0a940b9810e02c405c880304d6049c0ac84c1099201ec23a81831c160cc2260c4c1054909ae05c880304d613d426080091a1a316472e93d5099300346ea44c1810e50a474184a7810e200c27a80b11b96160ca09844320c6130471a8d0d0fa200348a79059101e451c37686eb197a341a135c0b91006021c05882a51b8209ac247c07b08ea3a0c198c48500124f542c084e309de418c226833088eb01ec0048475178e2f247338e1103061a0c42d447580f6121400493d50b02138c277906318661134341944d04190e76242800900f64f541078255030902e605c8009095e02c2135c73f238102e605c8f2a8377021c40a8911001a392c4a993eb0f7e1f2c63d8f171be6451c388870f1e6a291c34686850a6a3bbc0968cb917e2232431640b9854a021c72c80b181620a3c0b5800d0d5a24f462d86a681630034356893d0376021c0588059035202e2058c0b1001a1ab40ddcc5b141102c6043800d016200240dd895327d6321c64288111f2a397470885c110ba09ac8578b0d25a61bcc67884851ae509ae04380b1001206ec4a98c851c22321c72e85c128524f547958eb322e106ee05889030012021c05cc00d0d5a4cf462d8ab48163021c01880b903760e8c0dd80b10062021c15284f1123106ee058803101e703b415240b98162021c018800d1206227406c90a10ff231042788087001a00c46ea8d7900ca02e447540b1927a003404392011139003604380b101e60164006826b03760b2c03e940b26d509ae043800d01e6016405881a9094e06ee04380f300b202c4006826b006100360798475059611d4018800d01e60e740dd80590162021c0d485a70776314452d848f1aee1324235852b1a5913266b38a6d07ce166454b85090991169e1ce80f3001a12942478a270d55123e23a848e895f0bac0434475895e03cc02c807d016206a45fb80f300b202c4167808701e601640d4807d073a02c4006851b08ea415c536894507b611ac69689d50a5741a44e64475873a03cc0438059035202c482b8828873b03cc058808708ea00c41ce82bf122a36ec165439d81e611d416580f300b20e743ac808708ea00c40dd80b10776313c6298d1f1bda38cc796894b154614ac27e87d1125e4afc7a785a39a7a45fa295c0f3057d13263958a2a873b03cc23a82cb01e600342528475006206ec02c80b1010e06a41dd8c4f18a6347c6f68e33073a359c53986ab057e13743e8892f257e288450e894b13ce1f441dd8c531e5a31647a18c4f1a3e240c4838d1b250a212c3c58aa31a7a32e48bf89fd12de0874260936d1f1e4ce21cec087016211d401880f3073911d604381bb01e611d4257c0f3010e016403e8a1f016111d602c807d0352219a0ddcf2b037603cc16580f300b2021c0dd803108ea12bc15f4475801a03cca1181bb07e611d42648d2d27f2361c0c488e6899335dc55b447588ea06ec247c03101e602c41ce808688eb06ec07982ca873b24441aacac100b106ee1aa81ba8703281402c4355810e02c4079805904d701f45a741bb9e5603cc02c807d016200341f980870a5606ec09b85a706aa0c540be8aef15e2347c7028df514b63e041c0883908820e7413584750eb23df487192531546447c951889b071209741a78bd30336327c8b78cf688eb0034079848f0aae508c1f98059016226ac8768b2b1db10e7618a813700fa187a1c0c0b1062a021c09b80f300b201f40be8aef1a3e3e045788a5b1bea381400683811ace29e44b983db0eb2438c235925322722e144e74381826e0164488838086ab169c07982c283770034079942307e60d540dd8945073a3aaa1c0c31500fa4c521aac5a7001a03cca1185a30377021c05881bb062a03cc02c90d5010e169c3c686af016206ec18a852b001a03cca1183f300b2240c4828381024e3d941eb852f209e0d6420b8e9708ea1aa410e89ed172613244038b31167a32b47c0825d051207cc1aa4381920a1d6418a807d02fa2bbc5768af11a3e3b947028a5b1f02447c1aa83810a8e087414281f304b9169e05881bb062a03cc02c807d035241e4686452b801a03cca11805900fa02c404384dd03760c54176852b026e05f47d68c85106a29e41ed8d2d1b662ada295c00d016203cc0dd82ed09ba508c29585a394f225141ed8ab71a5914ae0798059010e02c40dd831521aa021c05880f300b206ec176878d0d5e13a427d83811d2e11d21c0c759062a01f40be838115e215345208a5b0b7e27144b1877288eb2414481875900fa049c09486a90d4a387c30986e508ea2dd45898b19255a32ac1aa44758eb20c5423b8c1d0b7e428c3b9819b12c6169c5c690e31d8e41321c0c9050eb20c5403e817d15da2bc47728df514b651dc871835508ee16fc3b989630b464132176c2cf00b106ee07982c3010e03cc006942300b201f405883f30376359c82288b0837703cc02c81a900fa02c44dc8fde81e70bb41c08031010e02c40798abb05822aec27881ba85db3cac04380f3070200c405882ed09e62aec0dd42ed810e02c44d88475136213d405883810ffe021c0798031058e)))) (q (q (q (ReplayFast.packedGroup 6 0x6d454486bf0ce62a9202ac0e902a22a240da800d0d7e2a944168b7d067602c43bc8d67128204dc02c82c307c237542398aed1e2e033c08c8d7912760dd402a40cf8ce2184c46a80cf15ae435a0dac15100b20cec12384c900f602c4074800d010e1afc3f88aa5036a213c70f41b5801a03a43f881510ef216d43bb81b48677054407482ca848f021c074800d02a20b0c02c80b1204e091c19785e1127a1b72123c0b90992021c0a8805900f6091c074800d0586425c01486bf154a201c27e80b1062a2a243bc8d6d0dca16d46bc88ab0c22230475e88d70d3a19ac2c9858906f60c04396832b13ca11044b08ad50676151c4a68c7d190e404c6f68f61072e286445989ed025204bc8e7454782a2016405c84c900f603a400682c309fa02c418a80871216198c094812f0ee621cc6a485bf15562f542a382dd033616ac3578a9a86770b7c687907f06751abe6f98ee5193a16fc10e89ed0512070c6f0466b9a4e2e0c1eb4663862a22cc5778aed20263b941cb86931a1e0b7481a87730a8e15342df4247801a03a435f815115120b0c3bc80b1048e35b42da8c5b0ce1091e813808682a30034074877902a219ac33186af0d8a091c19746c58172054433580e90cc60b0427a800d0d7e0b1c26493d51786404c35780d907260d640c7818d030e424c538877910d620b46bc8b7d127647e2357c15101d229c400687790d7e02c42f4886b0ce720b45be867111aa35e2335c0e91701198e04380e9001a1afc0a887790162198c3358a7110d638b441b4663899202e427980e9001a1afc0a88a710ef202c43f982bd10d601ec9ea8837178e04dc6a0415181d202c404381510062244433184c91e963372331c1510172021c018891118be02c20a8c0870162150400680e90172054409b891124c20af411d8bc71aaa375211dc3d9010d054600694830172021c05884c90476036433187f90a8213cc2bf8bc320260e5c16e8d0f178e38cc7338bc11dca347c4cf9227121621cc6a490a302f60194555821b02a24afa331c00d0bca05a449e8c5c8477021c05c84c9080a02c42a084f30afe2f1c733800d01d21afc2f48dd70d3e01ec11d831508e6049c0f4423b801a316c00686bf0476198c338429396c60dba0e7cc2f05d20a4a074c087016203a402c81cf0062152e71a83ba839f02c407480590352132403d8bf7039e1e1c41441cf816203a402c81a9010e073c264807b283a3a6c42d885d10261f247c6880519c50b464f6836e839f02c4074805903520034264807b17ee50747ef885b128a30ea074c0b1001a03a4018854b05a213c40e783bb18b2397433941cf810e152c0748031016200343bf9189099210e453382990862073a168c54b01d202c416880328a9703a472080b1083f00c420dd41d077503a605880e90012106c18a90d1083e20a419284850991107e00487d109ea47c4686441b801a03a405880090836522c5fb441b81d2002405880b9083e20a4279841b27aa121403d8bc5178e2f247028e671501107e0048541103245247ef832509d6137c62c846f0b7e42647b0892906a214248b0441b817203a400480b1001a13cc8a489450836201c7e985e10fce316c312441b810e03a41c7c00926790c962a088191fa903a6058800d0a96205c31680e9062a295c8688e6718a6416442c8cb1053210c43df87cb1aee365c8a3870b064a1b8a074c0b10a9618b4006877f010e03a453382990862222c0e7cd770d9e365c68d9285064a212a074c6af0162152c27981cf0d5e02c42a5862d026e205c043800d18624fc436287bd071e2f045e38bc91dca3c5c7338e11242206040c1885b01d22b2c30f80390d0e0a3414391a30a6646aa1c7c0870162152c40b86af0d8a1ef43168c3127e213cc09b85830afe14e42998e91083e106c4fa80dd0dd60e3c60146eb810e1abc05884f30b0615fc29c85331d22106c20f854b102e1b143de862d18624fc409b800d01d203741c78aef166e313c0c1885b1596187c01c8687050e46ac8d1438fa02637b41c78f3714311b162798c3f10b11abe058854b09923cac355c6ab039d199630f8858839f021c7418087001a205c09b81cf0afe504c29986648d57003440b81370d56073e29c846d079a3f5475b8bc10f7a1f247729147039e0a32355c08709de138c09b8817001a199684c918100e201944aa933d1a7a321c63d8c851ec23c5c70881811d36216405b861f0d0d18fe1e6857f2826462a316d15f010d187e38786e7228d152e04380b1001a1ab405c854b062a13c430f894510521f44623811f18b650ac40388130d4e4ad457781a08c3f02c42a580b909e2074c043454b927a00342a585a7a1421fe22a5c00d0efe132423a8c5b047511d600686ad28ae1cba058c0b1056e0ad400680b101720ac42a582aa837720ec538886a81730034a2840b1816201640d480870cca054a058c0b91aee02e448180b10376002423a41bb83760a9223acdbd010d02e623a82b30172021c23a815300b206a405885a71a1a39a426045a7855211d605c80b108ea00242d3861f09e218b45e48e111a1a2f94401462d82b2003436093d50afe028c1f4852f22ca424c0cb461f9b82169e04380b1094e200c295c8050983002490887030a122aac2608e508a1301bc0748184898345cc407933c894f00245f28c591ec239749088703215e) (ReplayFast.packedGroup 6 0x2bc4733846b1e2e3814629868b041e083442a878f0de6070c76d41a380f622c2074c95127d6321c642880d10263d8470890dd081502e605c80870026016402a834d099102e6043801300b206a402a803b1a1a314c71984c9172a254a01dc2a9002702c4006803b0d8202e43bc8a71002632c40dd4013807602e40098055056a14f40188087122a267a009cf2b00aa00ec05c80b114e20ad429e8031028e003416382c10ef2021c48a83a109ea2f0c5e08bc5048e347c7728e451c0a417c264848524fa004c8a1925101d22dd403a8e9f0345004e27a800d0d8200c4403881b104221ac3dc889b016a3c8c6c98013266209d410240e9816200ec05c82c1056a01541d08bc11dca003416380311e5e149c10f81c303f203a4419882d0dc61b945cb8c290eb503a605c803b0162003436082c714e20ad402a808705820e845e08ee50062149c0e1853d2286245472284c924fa2f1482f8bc31a3e13d43bc886b0f72226c791801d249102e602a8087007600c448a80b900120aec05c808701d208f4278903b099108f607480b900aa00ec0a6cf2b010e00c427a8c4481d300ec6e040b9810e015401d8031122a00cc05c927100763c0a05cce41007703a401d82cd0162021c02a80b901d200ec0a68a71001a1de435f853d122a1fcc4358807106620b43718b7d1962267c08d86710c2625446039040829b14f440b800907762fdc7ea8c5903ee3d0c293403b81d202e402a8087029a00ea0ddc7f121f50536a058a568077003407480b9057a00ec6ea8f2b057a205c02a8087122a41844a893eb04d6321c7b0920a8077021c02a80e90a7a02e448a8139102e1aac0a693c91cf2091c00980b50075053629e84e309de03cc07fcf4b08d103ce7488445088e4d72074c0e901621052074c0ff01d2021c02a80b9122a25446438f611fe6130407940ff8162003404386bf0ef206ec15582b10fe2408c6ea40e981d20b5c79580e9010e015405c8139122a03fc03d8ca681ff03a40048055017204e40a680ff1fe618847338531178e314c2c1914f10ba216c89287c9101e1b6a07fc08700aa02e411e806300de04e448a800d01fe02d405b82470a620a5c6438c7b157a397478b83bf0b061a2434591250e2e22348f3429780aa3c6c04342479d4e15fa11ec009027232647af85131cf239b4221880f0a6247820a6c087122a05340c88ff2829b021c48a8da109de138c09c814d01fe001405a80b721fe0efc29b8cef169a0c6444681519e36301c344414d801a021c0c8814c81ff002479080ff00c62b8c2898e6d101e45ca074c0b1054a10540068dd509ea1f440438055017204e448a940f101e20240748ff30c4213445778537034e05446648d1f08f2000c4ba826281d302e402a8087122a503c404880f09ea1f4400680e702a215fc0748bc3228e37b44e5415189ea1f4429b81a708f24d0c6838955254e2e7a01dc00d0afe39e45e08acb1c8a00ea05cc055001a0544123805502a204d429e80b924c202c4006877f052e299c6588299086217ac11e42978172021c02a8a3102a106d618a81b4848f2e246ea41b589ea4f220a8c00d0d5a02c442481510ef206ec197837918b6178439b82971089054605886f70172054488784c9010e212400686ad00aa35e44aa89390c66321c35084d10bc249d20b7c01d1e41054626480b10dee015405c84f302a20024242807b27aa35645e28bc7179238147338e11041a45140c1885b007e1c6c58581d482a302c437b80b909e61324043805502a2036426889ee82a3003435681510162212437b8087209623ec319907302dd04960069448816304940588247059502c6092805905fe091c0188055104a051c2a780b10f72021c489800d036a3fda17fc2470062049402c80b10f7201540438913056e06a440a843e848f049402c80b10f7201540438913004e0adc0d48efa824b015404380b10172443c2ca40b18162049416580b10062091c4128055028e153c043891305fe0db42648d5517823b947228df31e5e149c6a3927d21fe0f0c8f18a9d017e1e7c0e1830713463b7464b8b1f000e1b7c118436d848e0bfc0438055016200c441281470a9e244c2648d5517823b947228df31e5e149c87f83c323c62a7426180bf0386268c4658c9716c20db217fc12501620b1a123c12501620ad211dcf4b10c106d662c8c53189a3d0c7768df3051a190c9fb91e3038206fc444922e824b02c40928059035212bc0184125810e02c4018915f016200c417f80868163015404380270162016426492fd017102c602a80270a7e049405884c900aa04e4158807b090a2e82092c08700aa244c00680b1102a12bc0048e3510b208ec3738cd1024a2a743888791228d02c604380550a7e02c40138913001a13241238dd7036a05443fc833b89e216520a8c00d02a1091e043848513bd06d60588055004e00340438dd7023205460b3808f0bca316c63384fe81d344a468640b180aa009c043800d0d7e1ab409c84930a7e02c42539261054902c600686bf0d5a205402a853f099202c4067c009179502c602a800d0d5a04e435f8f2b00aa20540438913001a4d6477e868d17ca453c332405581d205440da8d671c6e03a40a8800d036a2a243bc8d6712820cec16180590d7e2a94419882d16fa01546ea80b1212e00a430888ab0be102c60748151001a)) (q (ReplayFast.packedGroup 6 0x14e0298087042a036472d81ca85332124006860b1fa5072e0e5800d00aa00ec00686ad0396085406c829900a5085602980870036085415280ed1cb50b5e4048c34842b072c029803b042a412c00d80ed001a1ab414cc087155e116a10ac8490076412c00686ad1fa61a9c2f08e3b0fce43c20e5c08700a6006c02c833b0549014e0298f02822713c4152405380a6021c00d8059001a0a9427880ed12aa31f46438c4120263d846ba833080a7003401d80530d5a2824089893d156a003404390a10ff2115c0f7411380a6036400686ad1412021c00d8059120642843fc84f112aa321c0b88c4080a700343568a0902d607e4353883f0b6a376200dc01300a6006c06c8113023602e40e588171b1e434452b8059283a1cf43a48e67090e21645e387bf079a36242c141cb810e014c00d80d9022602e472d92e5002602e402c8487010e006c0898119006a046c06c80530396254c1d189df190e31fc0388f611bee397452d81810b0604b427084ed1d3e34f42df8b47137a113ca19839c8397014c04389111206004c02c801b0172121c16b811902ca072c1cc903f065222ea0e5cf651a4e0ca4824401ba84e006a0a6d0b10395006e029814d102e021c1c78087003605340298e4108723caa0a6c01b05660854004801b00a6021c009814d053224548238953101e20246438c7f190a397452d8e11063238a214cc013010e006c10a8489001a1b0402983e302b20b5c0cb8d2706e633020a6c00d0d82028c5068dc1029a056210acf030037014c0438013001a006c61d813701723e7402c89ef00263974795813f283a472a09fd1911d660a647598a490e51006e0298087002602e400d891502723c6c6538c8718fe01ec03880651ec22af472e8a5b00b23fcc94d84871f32160c298813f27d62a4c4e7880f10123e940a8c4250e6904fe043801300a63c6c6428e1118f63c5c6438abd02722454006873d0e924a3479080b7016a2c3c0a883bf101222347e4401b810e02e4029821500120bac2b689ef00f6004c245800900a63d847ca8df71cba1c0c0c18185041e0cf4093812d00360c04790813f1ec908561bd896b010e08544f7425b890e3e642c1844f096a15444d28c25176d085600987490e7a0dec1c5808700a60164243800d1ec237dc72e8583077a254c7258c7b18fe321478b8a5b1c222c3c12d8133080617745ed82150549100e436888d11120ce419e89c7084201c450a8f1e84b7021c653818100e2019412d8f20877b021c006890d0d02060c0c0807100ca17745ec83bd000d0dee0098059090e021c029881506f6254c4ef8c8718fe397452d8583096a100c4e689cf089e10948314403810e0164009848706f6277c4a98c871cba160c25a8df718fa347c0298809101e20543a4885108061b6c0968133164e0a94555839d0466039c010825e86f7021c4f780530d06203ca0e837a8807014c404880f00261d2436d8f6103060604038806515560ef606d82a48717004c02c8487010e014c1c589531c964fac6438c7b0e7a1d246fb8f170d1a1a1458781330f1e1b6c55580710746007419f438b810e4cf402980871222243448380130e7a1d241c5812d0266507442c89ef00b2121c6fb8e5d1f32160c25a839d18e61efc152439d86720cfc22580710aa23a7c5dc438b80261cf4043941d13de0dee00980531ec2060c0c0807100ca4a34152436d961616fc2118cf0865b3e4c1ea431980123e649ea919f10ba14c4212838a85ff3c5c77542d78a5e0ef42b64151922a04e40a8429988fa160a0e5cf89134904fe1ce83e0811f0f7c5804053810e004c00680b900a6046c08c81090bca0a6404782d7193600342f2813f03950b5e00686ad18d50a6602980d9010e02e49728030839700c400686ad00261a843528807107a210c0938e930dc63e74633413f801a179401a80d9002600c4356823d0d521a9482a8feb0cb60a6430881cb0e4a04fc03d848b25c24bfc8e3884d1fc6114c39087cb1e8d0a66009800d00c2433c07d405383f2021c05c8031001a0a6416b8631052e014c3b4807b05fe2124262865685ff003402980310e72021c61d933c80a70b5c14b86350c6218cc14c80870062003435680530c22018407d800911624cf4093832c80a7003435685b50b6e1b8c0078877108626bc35480530e6d0b5e14c800d0d5a4ff4403883d10862f9c2e74299810e02e4018800d0d5a0a643188635052e196416b86110e721da499e807b098a3faa16bc087002625546428e11001a018407d88b111ea049c7f542bb801a1ab42da85b7107e38ec3544299810e00c400686ad27fa201c2e785b50b6e20fc18b926d052f00349fd4291a09609d600685e5012200c435680131fa61a944038849107a210c0b490770dc6399c9768c6684d700342f280910d5a00c430881ef0b6a3af4013883e847b05a4013816683f3021c006869e837720f442187e7207a1b8a05cc00d283d015649c81ee807700346344013810e00ec00982cb0586015402c82b709920434058c135032211ca01dc00d2906004c043803b1fda016201dc013057e004c02c80b9007606ec16780130162410c14c8cb114e6015400680870522260446c85151baa100c2cc41bb81723caa01dc0550162004c05c84610272021c48a904300b206a4539851b1e5600ec40b84c9080601ec9c8859915da) (ReplayFast.packedGroup 6 0x445c09a8bc5178e417c7338e33067e05ec72a801d016a03748ee40b580361fcc00686bf01a200c401582ab026a052415e807b0026445c5e38e6702f6121c5e2905f067e00742ff8bc11c8a14f41518f2123ea02d41e08903052e2bcc35440d1801a006c35f876d0c62141c33886050d4100ae0098149090e021c018801b0fe6003435f816d00562514198876d10d60af4535807b14de2f145e3905f1c660cfc19e894d05be221c7fe88c111f500ae0438149006205b420281bb0026121c00d87f3001a1afc2a080911f3218cc3188635178a1db482f886b057a2a3c03d833d127a21dc1808fa10bc605a467f800f145a00ac13680d10f5e09120b6c1bb00361fcc00686bf02da2514198876d10d629ac16982ba8663003400d86bf0c620d4c0b986a085770aec37142d382920a8c006801b0ec61fcc00985b516a60a5c32b8169001e00ac384898708221474069826c8577006c00686bf0fe621ac53582bd128a052400980870bc21a84354863302d222ec449873703ca117c2098a0b19950a8e00d8013001a51820b6c01b0fe6003435f8013010e0244318876d02da21aa0a4c01b02920b0a148c01b0062009c41b427580760242135c13708b505260a4800d01724c6410ac087002612242798e8483c335dc24d41bb80360aaa0b6ca8f1e55059e2f281671cdd056654793188293006c15e40538562006e043814902da205c1c780870036014c0098059090e05647748e4082b30564043416d8292021c0298013006205b4245833300f6002450d933c82db00c4043805902b327bc0098053090e052400d8f611cba0f347cc858314de14cc2758c0f213216fc03880651a7a037485b4149810e006c029801302b200242458149206205b401882eb0376054c48a904712a6203c4048c8718fe32146fb8a5b1c22273c4e688a1186a200464f886d05be4a0c4d241bb8292014c0ac8087003613c481d416d810e006c02981590012004c0a49031091603b403d9039236a2e540a941499b8205240ac82a90676202440780530026122c004801b02da46bc62c8cad10ba38a43788eda8293014c009815909160024043801b006201ec0a485852832321c7b08f951bee14248a2820f124e2bfc37981ae82db01ec7b09167218d052602981590062021c00d8013055210140b680d9244647cc97f92e109d6137c0a4416d82d60564029803100f6021c00d801300121c5424581f9012218cc31a8dfb099d0566009805300b2121c043801b1dd20a92065c52f0349014e0298087019600c40ac891506aa00c404389150036205c00983d927d62f1c59d8c530e7a1d247ed91911e5e2164275855e82b3014c065841f0196014c0188817010e4cf406583e9001a014c00d80590062085405186c10e7218b40ac8197029e377c689415987d200340819093030e0c7c10880e9927607ba065c0530036021c0098159026a032c40b89150676016429e821524c2507477a885b10b21d2476d87930f1e3cbc784868a81970564029808703c2420c0298027019600ec13a40cb8012014c00d808701d2240c01d8053004e006c135800d0d5a009c04381bb1fa61a9c2f085e50fce05b433880cb0b6a1b8c47d88d30f6d09d615180d905221fe20f0c05302b204d402c801b0a7a498401d800d004e078415180d90ff2015413a42a38376049480741e1803628c4043415980a6056420d808700a605640049057059e00ec4a2800d03c206ec135c0d904ea1fe20acc05300b205640e58215810e004ca0e8ef5241a3a0c09f415980b2014c169815883c720140d04159807600340ac894503c2169c0dd41e18c4a3f4c2f087e68377003435681ba82b300ec00686ad00a6021c82b8e350e723fdc3dc80910ff242842f2816904d639ba048c00d0d5a07e433885b50b6e4364352877527c1014e029801301220acc2448031010e056448a801b12a2321c72e858309e6072a0acc00d0122028c36080530036021c00983e902b20acc6e08197091213c406c90930b060c7c2dd409180a6006c04880ed03c2078c029809103c20a8c10a8661003603b40438e43001a1ab4825902c8547021c71a8009002623d44508b7110220cc20f0c01b012203b404380530026078410a8661010e014c00982a3100e0aea151c16b001a1ab470641e386763fcc40788091cce0cc462988a083c30cec407880903c2054c24484f1236a160c037806317862f1c68f8e671636484469c41e1803614ac0434165801a1ab40fc86a68123021c10a80d90ff2024472d800d00a6002404386ad0bca059c01d8e6f0d4a201c48193ea8123003410a87f900a6004c043831f02ca0e2c19d92f9100e15b404881e303c207bc2b68875127626dc81f88e114c9078e13382a2812302442f381e28717059400686ad0bca00ec352837b9d7a07ba198c08700363e344aa8faf22890aee71a88f4842b014c0438215001a07bc15d8915066223aa15dc053010e085400681ef00120bac2b682ba86770e3c04342bb9182021c004801305d623ac728933d12aa0cc43de87c9100e203c63f890d1f1a0aec52d82ad131645ea198c08700360024009895127d6321c642880f1ec2384428492110e062aac90641e3863e05940f1431994021eda15dc93b11a6299210ac03b001a1ab40298009010e22bc38a8fdd0ce2181c15d405380a63c0a0e5c00d2631))) (q (q (ReplayFast.packedGroup 6 0x7f40ce810700a3258c0284109803a13f401880ed005601640098961130e105c04d839316d635ac7728cc5143228e451d9034813700c4015805900c6009c00e80130136039c083825d165a2cc452d8cc7138e28dc50c410783fe07c44e78ca3195a37b47a18a1914720a1a073c21d0436309a04dc03100560164031801d002611dc0fe81f7263e09745948ee500ab0a1c5228284805f3e046ad9140805700c400e802f01ce041c84b8109005200bc0098487010e00c400e802b0036015441b85411f322f1482f810900c20cf41808107080a13c45e38e331786404c0068315013635341d7894c8213021c00d8055002600bc006882b0eda40ba083c0e7003a00c40158055003600bc006882b0eda0b3408340fb89c213b467740e7801a006c02a8831065e20ac3b6802b052200bc018801d01221a5434882cd08e90156009802f090e00ac018801d0036003402a87390ef61db4672878b0fbe034407384f127aa0e7c5e28bc7033e066c7028e67157204a423940e78c62006c018800d0d7e04642f284d90d4208f48254055805e0074018802b062a004c006801b00aa0cbc3f885e109ea3d9c166945f178e018407d8e6702f6049c66f405580aa004c043802f003a003400d86bf10d629ac27a8f67178e38cc073894d1206037633080dc820f0034151810901f5039e015801d0062015400d800d0d7e21ac53584f5062a021c009802f1ece2f0c68f8f81178e38cc7338ded20260b34073840507260e5c4a6835905ba240c0838135121e05ec0329242820f003400d86bf08ea17940b982fc81cf004c006801b09010156018802b001a006c35f80270bd200ac0188027005e007416680550cc224f406ec00d00361afc009808726221a8202ac00d012218cc49e88770bc611d2017c01b001a00bc018801d00560b343bd402f803a00ac017801b106e150404391d101710136094913e805f013401d800d00361afc017832f0cda17848658d24805f0134018801d0172425c01d802b001a006c35f886b059a01545358529005e07bc49c92290d4d00be092800d1d1e00c400e80b9212e00ec00d86bf128a3f4c35385e1018e0474017802d03de235c46980e7052a085c06e81ed08ce0f1453240e7928a007400985630a21037610b835708c607b202ac02b0062004c0068087004e2a3c49e925d1fa5013601580870062003400d86bf01b6015401580db0076003400d804c81b7006c4188291065e09d202ac32f0bd2178418b9446805700c400e801300360034147802b0e721dec3b684890f161f7c31880d101ba036408c84f10b062f145e38e0520be296c733805519ca0e7c0bd89cd041a0cf40cf8453007e1c847a340558056003406d80550531036e043800d003600ac3bd828f0eda1f7c068863101ba046435f815f010e004c00e8489016713c488a405180de018c1788b411e4e0d945e6402b801a006c35f80130056036c028832f0cbe17844228e9328bd0146009808701b600ac06c801b051e00c400e800d0d7e0ac4435807b016629ac27a8f67178e399c719817b024e01442028db303d1014606d801b0056003435f80b305460464028904b1d9102ce05980db8056003400d86bf0076036c197866d0bc2432c42240db805600ec06e811901b2006c147808700620074009800d0d7e0ac4435848901b629ac50484f50b062f0c5e390131bda399c7198aa11c4e44dc07381271c7605ec00880631d3e2aac65b894d09a6305a073c03b001a006c35f80552059037600d828f001a1afc0b340db801a006c35f828f10d6004c0ac80868057006c1478031003a004c006802b090e036c19787f10bc213d4a2f8f6700c22f0c5e2901320be090c8538c5501ba03b47cd40dd8036003419785e10d7e197480188910d41036e043802b00360a3c018801d001a1afc158886b00f6037453584f527aa2f1c7338e3301b603b4202817b129a049c48181e881b7004c043802b0062121c00d82b100f6007400686bf051e21ac06e8a6b09ea4f545e2905f067a2f1c7198e67178637b414b87b31caa400c4a6893f076e195c0bd829d01ce036c6658fc113ce490206ec02b016700c400d82b100f6003435f828f10d6021c00e8013151e3cac07684f127aa2f1c733817b024e059431988770bc61a7c354404d8d7e141c33886071fa500ae01d801b051e003435f816503f2058471d809d0b6e16b45a9401d80360aac043801d022200ac06c826a8057006c161800d003a1fe42f28117022203640a4801b002600ac3bd876d09b2049c71d81691166382c88b402b810e052400e811b02221014009800d0ff21794083801b28be03ec749804f00560a3c41b82910a8235541378bc71cae133a015c01b001a00743fc85e500260524a2f86bf0cc2013200ec01d00360b0a00ec01b058206ec015801d100e052400d87f3001a004c0438031051e20dc4158e1f052202443b686e50c6618d434a86970d2211d469b88bb1102225c0598405099d02ce0438013029215047cc8bc71c6625344828487178a417c19e833f1c0a3e247338bc11be63b9479580b3025e04a463989eb149626449258705169a0b9400340b385160a340bd81bf016605ba05ac087002615044888f4b1f31007600e801b058206ec015c149010e006c8c282bc803b006c16181490062006c15e807b0556021c00984870056) (ReplayFast.packedGroup 6 0x4da40e0945916720a2204dc01b0fe200ac541800d0d7e21ac3b6863124ba1a8202acf2b000300b400d8001106e251406e801b001a00ac53c82b7106e00c435f8e2501a221aa000c02b00b200c4016807b0026122c00e80871f8e000407684fd180a420416f8055013a00bc7c693250ee6064445940558056013e00d82b6800324f4016800d0036026c415876d0546201c02a802b07c2021c0098059006201ec00e86bf018e036c00081191d2600d42f2804f0d4a0f5c7b2861306b214bc57a8111020e242c4c694688003036c063801b013620c4197880700aa00ac1f08059006200b403d8087003a024480186130d2e220444b83d71eca0d64297904f15ea105c0888107000204bc2398e0320690446482922713d239ca083c01d005601640098031005a122c03d809d1b263f1c61a8b51062a35246398963067e51645ae8b2d15e22c6412e8c7108e5036e009802b00b200c400e8087005a122c03d8055013a3f1c0638c35001a006c04d882b0eda0a8c1f086bf09f613a4a1793691322070406d81191d2600d42f2804f0d4a0f5c309835915ea364c0888b17162238cc5ad8ad9244e0cfc1858c7281b701540158059003a004c0188087005a122c03d809d1f8e031c61a942f0382264427d936909d22e5c5ec8f8d001a006c04d8831065e0f8404890030c261a5c44088970bb20f5c1ac8af5019200040cd8111162e38cc5ad92272275032674f932506122afa063c02d001a006c04d882b0eda0a8c403801d0062015418a802b07c2004c02c807b09161afc10f87c513d600bc27d84e9018e046474985e5009e1a941eb8f650c260d642978bab181a2e3457a8b111e862dd40fa8288818f015400e821f003620c4197880700560f8402c8031005a01ec009848b0122400c30986971102225c5d58c0d1eca2d547a1852f067a4b6c144409b927a026a04ecf891dfe320a04dc055006200ac00d809d1c4a034404e801b010e00c40168055002600ac71280910c26026c14b83e100b201ec245801d1f8e003435f886b2006162c32b8897024e3e8c1ea847300220d645778af11f5a2e4c57a92ad1c0a417c6428f8f1f12044419e9227186a2e3c0ce83092131027604d800d00361afc08c8e931ed5026e016800d00361afc9fd82a3242a1a8202ac0551286400a02ac16b00360a3c00686bf052e1aa2028d0131bda0e4c50c896713e100ee0ce825c805b003400d802d0eda20ac01d802d001a182a016c00d003600b419788310bc200ee0fc8fd2805b003498c803b001a006c0168e1f00560a3c14883e70dca20dc06d880701720144030809d1d2602bc06480c70136171400e803101da021c27e802f020e253463e80552015041e0438905020d026e00d828f0522003435f837b24c9015663e8d1f1c66007427e809b05d20152083c031025e00740768013010e13f4017800d00361afc481890b0d4a349c2e2852f020e2ca45978b311dca37cc6b58cc70726045c1cb40c780360a3c41b8e1f0dca0a444038031003a03b427e808702f62bbc80983971f5a32145788a5b002600bc4a6922712063674693852f018d014600e8031005602e4076801b005a0a3c0098087106e003435f8e1f0b6a13f4017829107ce1b9440386110b8a1a6c34e81ef1182235c693852f209e105c02880c7025e04a40838b29165e2cc47728df31ad638cc6638393072e25344858117839e2d8c1b7821d13da0a249208d091495041e0188129003a00ac02c80ed0026021c27e802f020e066c12e821d04e204445898b17202638cca2e8108822308141038c1d0e8a30d2084c393072e0ba41094107806204a4097801d00560164076801309fa00bc02a8c651f1e35ac3a2898f07262e9c0738226818f007427e8013010e00c4076802b00b205ec5778aed1f5a404c7728df3190a0e5c81a828d0516253417481c3043a242c8ef4051803a00c4076808709fa00bc0289343018d0146018802b00b201bc043801d206a0144a2140c7806200ac02c806f010e04a46f8805480a300c4015805900c601bc00e84fd01da40d459b90130726039c028402d806200ec015800d00361afc43582b714f2009c048802d1d26383204dc01d006200ac02c80ed09fa00bc0098c7d190e31ec7198d1f1bda3d846f9913502f601540cd825d04ee09e47854055806204bc00e802b00b2004c6328f8f0e8a208c4c78ba8805b0074018802b00b202e4076801b001a1afc15b886b14f22a0c27e802f0076009c04885970b16021c009866f1a62184435385c503de049c06388c111ae04741ea8011060200b40bd8aef15da2bc47d68d1f202637b47728a5b190a0e4c89a894d0136097402a81f503e63f0a04dc21b01ce3e3c558402d803600ac00686bf10d629e401d82b70062009c048801d017234c435380c7023a00440f788c100b203b454184fd005e021c0098063005a253463e8c7f1a3e404c52d839301ce026a016c01b0056003435f886b14f200ec15b8031004e024400e80b91a621a9c063811d005a004433781ef11a6230409386110bc201640768a8309fa00bc00981090e121b8c3db821900a22dbc5b98a5b1662026e12e81ff03fa3f0a028c08712160074018802b00b203b427e802f00260e4c1cb810704ba2cb45988a5b198e44d46ce80510135041e018801d01da13f404383970726242c01580590026)) (q (ReplayFast.packedGroup 6 0x11ec06e40c9855603240298e0f0cce322a076c0d10b7d03762d280d1800220142e140c98002014c00d80d10a6e0aac064867e81b7000472e8f611b3e4562068c00100a6006c155867f1a3a11c4064c805159902d600080ef1cb5014e6be805314fe006c05a828f1c920aac27882b1017214bc29f8a3511b502e600e84891ab902d6000801b017203c415584f11fe6032429b85310562122405a40c982724982063c07d1ef102e60298ecc816b00045788e0515da3c5c5778d1f01de04e403e8759223e15cc106872919de2c1c05a86db03aa18543e185cb06ce1a1a05acaf11bea494a029cd7d1c92014c158409d8002167c2ce8e14810f0bd46c0401b8036021c000809b00b203c4502409b9afa25f4000805900fa03c43ac82b70f9a421c7b88c4f18b2314c6b08f611e5a4f740be85a12362000432880bd185e2b9c0a58f7d2179021e000801b01e2021c04d901b12aa01f463e8d61054a1f3c7878dfc8137021c00d8955190e3d8400e82b0810f22a46bd800111b6348c6be83eb003603c427980870f9a1d4c843892b189e31648098f6102e20e4c0c0856d06b23fc2043cd7d00360ac4029897c80ab35245e68b0d1912075420384551fe9014e000848901e213cc014404f854e0dba016c805003900a603e8e62803b000403e908c80370f7c724801b02a6089447683210052322c448889312aa321c7b08f951cba00b420b801d06ae0184027851f13760dcc6e2404f800212243ac8d01140a4f3c10680ef096a113439a402d87be15844d48999024e076403e818280530f7c17a82f70052158474484b080533b142b083df05ee3a248e083d31aee24f41ba8cda8037000472483df0036016403e859111f20dd415b8b870f9a03841548d0d02d603bc7b1401b800239241ef89550b2223e464383751cba00a400d8dc5147a34ca00dc51d003500a60008dcb1f624b4200ec001082e255463f8df5190e3e547b0846b093a01f4502875921c6037c07580ef041e3cc411f401b80020f7c2b091c107aa049c76288dd1a89004e00087590b3e35c47638f188003004c04e800100a9004e000804e801b3d2c88b4001801a021c000801d00360ad448a853d058e5234009401d803a00a4016401d9e560074000800d0272004c00d80ed20524af2016c01d0002003404384f5115a160a014c01b013a4aec009400d8036014c16580291aee004c04380b5001a00a400d802d14d6014c04d818d030e063c84981030fe20b1c24486bf003a3cac2788583178a296c05c876d16fa1844137805d099d02d6014802d00a6026c0c3818f2126040c795831f1aee084204dc013003600b40298029058e1224043801d1e5613c42c18bc71c662f1452d8d77017202d40c9894d0312026a05cc01b14d61fc400686bf002620b4500886b230e34d205ac01b14d61fc400686bf0eda2df4689409b8026021c01681cb0052006c3f88d77001a014c53582c709121afc00e8f2b09e2160c5e2905f17823b9415a8001032e018404b8cc1067a0cfc18082df07ae3e8c8bf88d701aa03f4297867101362df44038318805b007401684f50f36004a016c0291aee02e402983e9003a13d4009801b005a03648498155063e0b1c1eb848906b24f7a016c0870172014c1f4800d014600b400d86bf032e17a46c385b7094100b6029802c8163359c87087b480a7014c04ec01d000238b4043405380360adc00d8029107615b4000801d001a1afc029809d09e2247c10a8a6b10d63ee43b6409d9e56021c009801d00a6122481040298036027401482ca8137004c00e8001228648f48808d83206900a604380011222026c2a0801d126600a4795409d8002026c0438911203e007204dc02d010e00a40a9801d0002244479584f101da02464a8802b92323662014c01b005200ac04882cb0002376c0434091805a00ae00e802909fa00040438911002603b44a8902718fa321c63d8053202637b47b08df300561c0c81c8393228244d4908850903023fec2ad83e706b23a7c0938b671f1a251c40f898f11820b44523402980020034014802d00aa02d4a0f405580360b2a016c01b056900a60008087003a00b409b8315104a00a402c809b18fa321c63d8c7f1a3e3d847a18f171be6296c266817d16da2e6c037809100aa00747c08001104a021c4888013001a320c44d87d71f96291c50889c681230004412801d09f613a40488f91285e0a1c69e81c30c460d3c090409b810e14b40004091800220940438911002600742a68991206a476c5274055803a004c241847703fa07dc7c891ed04b900c64c68344805b014c027802b803a00040438911002613d424491148053007418a8001026e150462b4001810e00b4015801d00620164000810d003602c415b4001803600040148837128a026a014c93d00aa006c000802b005a0164018801d00260034043809b10561db40489097005240ba048c00100361fc4006809b1c3e23ac0158a830dca201c009805900620074043802d091601ec0a9809d00aa4bcc04886130c6a1a5c43b8881112e133c2c7858907ba0d641bf8af50966135c519896115aa0344063821f186a2e5c7c68f8f26d242645ec89910bb20322063c07b018e04bc0df88b31c060a1a068c055003a00ac018800125e60164016807b0026122c88082dd16ae404c1c840c789163a7c69e85bf16a2) (ReplayFast.packedGroup 6 0x29ac41b86b3069214bc93081271efe1a9c1e7c5e10bc61ec43b68d14869320dc3598a351b4e151a151c4f101de1e5c99041e59206251448c9320818b0adc84183e71c5a031428a85571d8a24f41b38f64818b38b4841893d21062a0c1a48bbf180238b406283e7054621d446b89b503ca0d9c1eb41e5a09e2a0c5df86b300b20c7c1e781e50ac20a8c0e288d51306387c353437d919a0dba1a4d083180238b449e83e715061664696834907aa0df4151456190be1fb443285e10e6d03161f38a831ace20dc4a28dad146a158450180c5145515866b38a83177e0f6c2adcd2d14064bc443a82a28a9b14645df8d6707b634b45018d7715324bc22a3c76d02da178468a400198ea0002295c609000114a6a3f800083bf077c000452196960002289cf970001144658280008a0f4d4400042238446000227fc5c3000108ae115800089f737340004337866e0002274ce5300011366723800089af189c00044d1a7ba0002267cd9f000101e603c800089934d8400044c58be60002260cae5000112c66cd8000895f405400044a7a0ba0002250cfb70001120e88480008407080c0004481a036000223ac60f000111ce8ba800088cf25b40004387870e0002231ceb1000111866fe800088bf276c00044579e72000222ac9bf0001114e7108000888b3794000443f9eee000221ccceb000110c66f78000883f3a1c00041c5838a0002005c00b0001107646e80008837240400042f985f2000220acc0900010c3e187800088274194000440b9902000217dc2fb00010b8e1718000880b3b3c000440396f200021afc35f00010f667098000814b029400043d3916e00021e2d05100010f069cd8000877f4e4c00043bda10e00021dbcae900010e7e7bd8000873b23c40004399a7b200021c5cb1500010e169a6800086ff2b34000437ba5b200021b3cfb100010d96609800086ab3d8c0004353a11a00021a7d06f00010d163fb800086773d640004333a17a0002198ca8700010cbe84880008633439400043158c7a0002184cce100010b96746800085a71b4c00042d18da20002162cf1100010aee47c8000854723f4000429991fe000214bcef700010a467c38000850f191400040ef81de0002078c0f1000109d6323800084e3192400042458faa0002121c7d3000108fe2ce8000847b1f1c000422f8c2a0002113c7c3000108663e08000842b1eec00040e581ca0002071c0e30001084630e800083ff186400040df81be00020fcc59f000107b630b800081ef03dc00040f581ea00020f4c5a9000103ae075800083b3168400040f981f200020e7c7cd0001072e3e780008377192c000418f8c9a00020c6c64f000106263ec800082db33e400041678ca200020b2cd910001057e00080530556002c72440fd9be64f5c56440e187e614644b940b985e22d0c59040538002006c02c805301c20aa407787cf10ba31647b08fd880a70adc00dc0010036014c05c8df1165e2f1c62980fd01de1f3c86f885d10b21ce400488070952057c27884f502ca06640b38a6702da1e240b9c6fd13c905b648a81391fe614841e141678002202c6374165800213d43e790df0a5e14fc29b942d2522024a0afc57f0b06099429b8531083a3a4207ec01b017203f40af84eb09be059406e82a482cb02e40af801b00a637c45e380fd0b0214dc08d82a482bf014c05c8df118a6057c00080fd02da15dc20c81670036014c05c8df1178e314c6548165162e1eec3e382a500fa0024237885b0e6a12dc0b78a6702e62bb45788e451bea03447eb920281a304e487f409f800237c458b87bb0f8e01f4629800910b605cc5788df50c92027c06885fb040e1c7c7c64173800200242e181851f1a027c162416f9be2314c42d8913102238047c68827247505b60b3801b00a602e46f88bc701fa2c5c2c085370a621cd421182a500fa002410741678002014c05c8df118a61f340af416580021d4c86f885b0f761f1c0b089cf139a1ac421286990709058624482a482a334744e7853102a1057e42e815980120a9207ec01b017237c45e385830afe14c407e82a48297000427887cf01de160c8da8bc3178e2f2403380731ac2399c076ce1101da060205cc00100a602e43e7801b029635f486f8c591ec239748cf8acc8297000402980b90f9e006c6be814981b6316486f40b9817235f2092c6550001046e000807d09be13ac6098ea919de2bc457c8b071c0a37d4004820f041a04646a581d5008e17ea08cc20f041a352c38f85fa8173000405c805300361d4c08c85370a6215dc08d84eb182642645788e6714b6314c86f885b0f761f1c090cce71869046e000905b21be31647b08d9f18f2426208cc1190235047600084df09d6304c67785bf13e22bb45a6923b1c8a08ba08dc0c7054904660008053003603c482d90df18b239742c082231d9902e6029801b017235f4088c0010a6214dc3a980db17d6316486f885b0f761f1c82d8111000201cc03380f101b632b485586531556456484c86db178611f438c90131392045e2148396822300040788e6308fa4264083cfd71869040e244802881db000442e88590e761d1c2fb85450c9902e61528053017235f2064c0010b7e2d141cb86030406167c17840b9a59602e482d40538036014c15580c90a6e14c408184ed01da0ac2081c2b1000214c4077802901fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48d212dc1cb01de350c278858317862f1c5e48d1f1cce3844131818110ba21643cc873d0e9209e49014131819a00ac09889ef02b7121c0778f611cba115c2a34131805601240e580ef026225546208e5118fa01c4032873d0e9235842228166826300ac02480cd090e072c06280ef026231040388065100a06040ad886d04b62d5c5ae905f16b635847088c7f178a32a442e885912a60f3c39e8749110615144e3818f12f644c42d8425b81de00ac0628049039603340988487188201c403288050302056c438886d053a254c4ef8c8718fe397452d8583079e13848318bb50896096c19c429d81de00ac0628049039603340988487188201c403288050302056c438886d110e220c7ff8339017a096c14e8ca284b703bc01580c50092072c0668131090e31040388065100a06040ad886d139a271c39e8749085225ec6488c8f17aa2d142d882f30a560b3a0adc48704b64c6c0ad425b92aa3944643873d1cba096a0adc9cd138e1cf43a4815b12aa21e463e8d610249056e0ad89531c9631f42a2829d9ac2059a0adcffd118a155a098c1cb01de441a066c049039600ac07783b900b1015e35a93a902d90126077802b018a012402b80cd0262056c7f98aef2026399c5e382b100f6121c578905f214e3b3407784f117223e6a0adc6c9107629ac7158349053a40dc66a88a70bc2056a098c487056201ec9709039076a3b8a066c02b00ae0124077853d242641da02bc02b0092015c59f40b1833e1d44107405780b201ec077810d074501260628a6b005603bc02b84870162033476684f102620ac452b8aef1cce347c8098d61178e15e429c8533009201c40328177048a0e5c16d91d70fb505de13192bf0872473c073838c8093295c578905f15da3c5c5778d611a3e04dc3bd86c901de05dc3dc824510d6201c91e833d067e465c2df91d705be09747c8830d00920ab475788c50d0d05de95f8439247a0cf419f85bf05be50f48e7413180ae031453580b11d9a13c40158487126a03bc03d81851cce2f1c2bc852f0262257459a4131859a015a066c9350d9229ac41b83a9059a1dec4358d150fc21784472816c816300ac0588e2d026102c602b802b090e031453580ef106e1acc099852f1dc633944358d150fc20f4a02bc0c514d600ac077805903ca359c245807b02a606149708af10602381482f8f89067e04cc2488227048a015c4318d7700b203bc03d81851f5a321461a851f0a85015e6bb81e500b203bc03d81851f5a32146b38133186a147c1f08aef1ac2054c6d387b5019a02c43b68177006a015c30882250b36253c440818d120e07fc639451f85be45fc4a74491818a03bc015805903ca01ec0a9818515de347c6b08af11c0a3eb4642848b20be0cfc6b38133092229ac28f88631aee150e6b385490749147e01580c503ca016407792e100f6122c0c28af120be0cfc0a98aef1a3e35847028fad190a359c0998491060235dc1f08d67026607940a980ef1b4e1ed406680b10eda05dc02b86110b360492248c48b1f124db416f8167024a253c8bf81ff09221d445ba4133928a04ca062c02b018a147c2a18fcf090e072c0778583259a398a2c2c8190a823ada2a1c02b018a072c07780590352425228fc1cb01de0ee402c84871d0a03bc0e583b900b2147c0c2806503020efc2a1942d1a7a158605e855792aa4d2c0b345438a76069228fce671f5a2f1c6298c851f32512c42c43b980f6471a1d4ca7f0d9224dc0b5828f0d5217843058d14818b031459f432d8c3635220f2c553056d031601580c501a204c615880ef25c903462a081a4818b03bc05ad2e500b100ae0158d288123150c25b80d08057024401580b501de072c0268805030a060409581311d0645642bf8d3d0772006429440b581de072c0268805030a06040958131016a467c29b8bc32596358406240b5a85a34f400c8d650249013602c81a91ca100ae04881cb016a01340f28c0101de13c401582cf17862f1c6b08e671c66059c386818083cb02d404881cb01de08a40f242cf89e20f3c2bf858308e2418c25f84bd1ade098a0f2c93d07be01340b580b5012207948e08e8f0a3d08a62788dd31a3e404c6b082630726059c261879d21e5013604881cb009a205c7868a56809b02d404882f907be01344a281e51d1e0cb428f8d9683cb0f7c0e580ef00124b2c42e852f18b23d8415181a11ec901360e580ef10323fdc2a08513189e31649658d611e8624a402680c59596006409240b5812201641678152812303bc06281e5012202d41d482292095151e8cf83cf0b0214c42df43cf88fa13b42c143a98d660a3c1148a6b02660ac429793cf178e399c0c0812707520f3c35443478f621db2114c9130a7e3d2c9e782b0826729ac1a440919802024406280ef09e208a4481895118fa321c8098f611cba0e5c0c281812422160c00b813309122b2a114c0ef018a13c40f28091005615b45358b3513fe07ba015c52d122200aa048c1e50d660a3c048893d02d61aa42f182248123031404889450a8d024606284f101de08a448180908453031427881e501de0d1c29792611f0a08a44f743478d660a3c0b586a70ac20d1c2ab83dc8ac3349c2abc8e303dd07960778f731c5a079228fc2a30bd90cb61ef82a30659079606281e51801143628f850c85470c8411241e581de13c40f282a30a8f) (ReplayFast.packedGroup 6 0x347c8098ded1f024afc67e839308062da4125405189ea06240778fdb06262f0c5e38d1f202637b473382651f020e4c1cb8403226a0144125907d18c1047e0158d43023e29d40ac818901de069c49a856d059e2cd45e189e71bda100a0d3cd4302b200ac694817b89ea06240778a6f17862f1c68f90131bda0004733826308ea100c459923b0f3e2c8c9e1411f82b200ac27a818901de05ec1d683e50302061408f81a7059e4c948c641a7806e13d40c48bc31792347c8098ded1c2209942328d0d13c6159a0bdc15902f634a4077802b090e0c6412d417b82b200ac0bd83db1a5213d40c480ef090e3d9c4fb8e631792069c03280711c22188475b836d229e04b44078d3882f713d40c480ef044627dc2c181a717862f243108eb71a3e384409c82631a1a0db43cc873d2405056678e802b02b20af42448d4309e6160c5e38e671a5203c486382bc80a303c48098397072637b409a8e27213e0d740bd88b325ee018c0378cb9168e134c178840712ce01445108791049505660158d4302b234a407884f307ca0604243827905060f620accd4301e200ac27983e50302049c1d68935039e15b41f586b510921a9c3098159068d0fae07884f307ca060409381cf235e0fac693835907262dcc5fe8e1102ce10a633c885887cb073c5778e671bda2f1c6298a210b06270c1de43ad89e603c40e783ad0b062f0c5e38d611cce059c7f981810c261ad47158aae87b71ad46a787b287a713bc66743b9839e002497b885d199a42621dac76121cd0db611e9204805700ac59f42799f322f1c5e48e671c2242dc13c42cd96a20c6a099c00900f6083a062c0090419021611781ba809314bc2a081328057012401580c5010a255463e8c87202635847b08f431cba467c1b693cf0b023e642bf847d059a1cd425c82a5026a0a1483b936b28e600e406f8aca86db0124062808512aa321c72e8c851c223e547b0802b0a7a0a94298853d233e122400484ff11ea160c1b685bf0e36108c10443919dea07ac3a48c35042a33a20f5c85b10ba20340f540998132216a166c0f109be0d4c7f98181213216fc0958bf12476006400b8125031a0e4410a9074810b00ac166808505490ea61be8e0905a90df610a8cd685ab216c42e8809101e07ae11e8c34810b0b5404282cd018a01240158955190e31fc6428e5d14b638440f54349889e273216ac02b010a0b340628049054a122474189bd279e160c29a80090e6a10944aa8c7f190a296c70889c9148623d20f5c48900124f3c47a858310ba085411e81eb19ce1b6a0f5c4b517662ef428184070aa102ee00488f50133217411e92d2810b3a0c078804901324f3c0d285810afe11c423e84df0b7e2b3c4aa8c871ec206040c280370176021204cc2cd0056026415240bb80060b5204cc0f1059a0314024802b091200242c184eb09be20140c085090132418c227844d017602f40f586790cf64faa05dc00909120d1c11e895518fa31fc6b08a5b031a272443c85b117a602ea1a3c85d1ac6059a05dcc8f15fe002411e8d05035e272477f82088133142407890c7030212242c184df09d62bac4de81eb1d5202ec05e8955168231f48098d610722026443e818c84f33bd413c42cd868e0b340788049034a30021a3ce83009214e416680f101d60d24097932521463004667918d16a2121c4aa842508420d1a1a4c049059a03c4402853903063004243839d00ca160c6678337084a10845a88955068f321c63f8df714b63b4c19c42cd859a03140248805030206141a3834906fa3e64600437d809203141668805030206141a383491792384477a8c01216e09e6859821504f10d26094812f034a2b2c00c80170692137c806857e869304dc1a4837d1786404c6b08391031a049410a90f286fb464494c918c868f01240628805030206141a38c01216e255464290ef1c22085411e90be868f0a0c2998349068e2f247088ef510b212c410a8f8c869304a499282d58032005c16a4347999e13ac8c642d596ca255463e90131ac20e441be818c859b031416a8048834714f433440c580561fd406282cd14d60aac16b81a30579031601582ab018a0b34535802b0fea116c16bc127026e503441b86b31efe1a9c43585e3068d0b3601582ab0056012415e80cd8a8219a2024c0490056033478e82a9053b01647b980df01d62d3c0318e9f12aa321470888f521663bd44068279847a3e32024c0490056033478e815b80b206a403d848b02a627545fb89cd131604c45368d67128a1c9a098c0590352415a066c02b058501260158f1d00560124062c0f11801015e536854c8093054c16180590352146c868804914da359c1ed89450a9a2efc2ad404980b20b0c0d4905702a500ae077802b0092072c0668487077209e40ad8c5910ba216439e8749018a160c8cf805705ae50b2062c0ef17862f1c68f8e6708ae06141df81811f1a019409587992715015e06281311c56012406681cb005609e40ad8c5910b2201c42e87490e7a29a488b8f99240614bc3c58a3500ad09e6062813114d20124066802b039624d414e8e67178e314c7cc827910b10a7601580c5009203342438131053a0194038825b126a072c0778a57030215b4093812d1d3e0b34278858317862f2468f8e1104c6217442c879923a90b361f29386853b24d453480ef0a263b8c13cc8070a5e)) (q (ReplayFast.packedGroup 6 0xac6ea4063a9160612028c00f063e0eba01ec16313a500ae031816b00ca0144043808f062e0f9c01580d901e203bc28b81ef1d7a1b1c2518f6e8057023c031816b007a00ac0288279099a0d440c08185025201bc0038c2f1e4e25545ec8bed179e31f46428d61019a21b443785db01aa18bc0b382431f1a3e3c3a2898f10461c8a06ac6d7043227ac22940cd80ca3ea40318051007a09e4266818500de06040948f27179e023c97b895518fa358401582e318fe296c6a48deb04ea08644858528811f021c01e802b00a2023c07780d70585023e043806302d600f4028802b01ae1acc53c883704f21dc40c09077024e503416b8d671b5a1a9c69387a711be035418a408780c600f402880cd02fe03bc0158051007a018c0bf80df051e068c03280f107be03640b58945044606cc093816302d2060c00782f7052234dc1ba8087011d0a461ef8ec5079635146e241b3906e1acc1ef89450d4e1aa424d85e10bca104417a851d0fde034c6e2826d06e606cc007422381d6037c2448af11cce38145e39191279e160c29984ef21324bdc111428f8912073c9658009027e14e42998c5907721e920bfc03d00a2018c015880506a23a0c244858307a64f3a031c06301de05fa13cc80500a1035e0e78ad280c700ac028803d02fe40cc0c4848909ea160c7318bc3178e01bc0318d1f1ac237b47338e3304c6059c7a7818112a2035c0608ffe82ff00f4015805112aa3214708813f055505ae0b5803d005601440bf827901de0b0c71a8b7e84f304dc18c841d058509d66a485b1131a434a0bfc16b007a00ac0288955190a384409f82b682d700f4028802b02fe05aa12dc085151905fe2448955190e31fc7b08e5d14b602142c193cf09c613bc50a9099089e271a0b5c03d09120144015895518fa321c63f8d611ec2397452d8703010a160c9e784e309de426422789cd138e1d443a28a1302fe037c0758aab088a05aa0bfc12502ce061400c8444810b1c0c042413f80120ef2042c3371ff500f60158275051e01640158279057a03bc27a803d0a823e2c3108bc3025e04a421f403d851e00ac0288059007a09e415e81b501de1acc41b8945070a0d9c30986a6807b0a3c0bf805100b201940158137100a0bfc0c0818301be03ac565803d00724fdc115895518fa321c63f8d611bda3d0c72e8a5b027e32ec5eb825b0522258c4b285b1010a1b6a148c9cf1442285c2bb84e313fa206c146428f80560a3c0e782b0851f0ac413cc17f1ca201420bfc02b02fe09d60e78189057905fe13a817f00a2016401582790dae2594374895518fa321c6b08ded1cba04940dd8a17027e037c464901884f3016413c895518fa321c6f68e5d0522270c147858285230164510828f89ea0af213cc73d12aa321c6428e5d1c2204fc74d86da84eb05fc0288065005604dc71a81e5100a06040c180df01d62b2c01c803d05fe09e410c824304ea1634410868684f3016417f822b27ee38d40f2895518fa321c6f68f431cba04fc65d8c2d04b61d7436b89651442285c27189fc84b732ec11593f70db22084346828d121a14cc43989fd191908ae48381ed0d1107960e7937c82ff05fc07782a482ff0ac402880590056073c3a4817f12aa31f46438c851ac2397470881e502cd05fe01581cf00a2255463e8c87190a35847b08e1102ce10a40c04065805601444aa8c8718fe3e546fb8a5b00ca122c03d833f067a05fc8b48d71139e2594620820b81be03ac07880ef05e62d045a38f2703b601140d7820a82ff01440158955190e37dc032848b00f60cfc16c8f6104b64e441df8481030a08ac06c80ef0a2e05fa12dc065001201ec0288c4101de0aaa118c1cf1ca1019603280ef0056014402c80eb054a08ae4aa8c871cba3d840d28f6709de333c992839c83cb216439e87950db61d54901406580a200ac0328059056225546438e5d1ec242dc0d283d31ecd01964aa8c851c22321c7b08c7d1ac2073c728836d10b20efc0c2818102ce1cf4032854482ff0f8436382ba82f70cdc27184ef089642620b5cbd709810566032817e80a30144694411f93d227ac31740519a86014401581e501e201640d481cf21290146694822b0056350c27980f1023e121c0bd8cd5118205ac2c18bc31a3e404c23a839300a2062413180e7025e019479e40519a8603c401584f3090e047c115817b02d6160c5e1901307260e5c16f847515fa2f1c7338bc51c0a2f046f980510a82056415e416b99aa24dc07886c9051e05ac35386a925de4f8c47185e50c1a181c30582ab05fa002c4af82b110d601ec3838aa921010566078807b11664c948518aff02b209fc0e085bf13da0d8c196417b8056350c08f8051004e05ec155422b9a5200ac6a184f3023e0144118822b0555092e8098d6115fa0e4c0c6840d054e07b41494231805613d40c480ef090e47cc7b3829117862f1c0328e67030204b421f422b826e20942a084871ece233c61e8bc31782037c075807b00ca37b47728df3185e3eec1458b21243633b411842238b7e3aa474f8af9037e056610292dd0419047e028802b1a8613cc1f2822b06a5014602881e502b2014402c802b031203bc0d48553077a313c68f8d611bda0fe427e892f09a2100c7a7826316360d1c2d884c70f3e03045ac405182b203bc01584f51a86047c02881a7178629bc69441a78312) (ReplayFast.packedGroup 6 0x866015807d0562071601581c50ea6082e728933d12aa08f410a8813190e04a67c68f610251071610581c50579082e135802b10d2255427684e1190e3d8472e81292325071613588850055021e015807d030a2bc47d68e0520be37d4642820f08be253c48487008027071400980ef04320aaa009c01312aa09d410c80870549004e10c802b00b201f43ac826b01b2014c24589550026321c63f8f951bee296c19e833f22d24484105426b870200aa10cc26b00b225546438e5d2322086406f80eb053622c4851932505250a6e8c8802b00ce194c74f8293925a463210cc26b00b200ac4aa8c871cba46447b0886902520862135c02b14c609ac0e282c284eb2814015426b905e00aa118c02b0eb201f47028df514b6083c1019121035d04a60158181025226220e2c02b0ea608c20bacd6109ae07fc0c74133891a283c3bb90f8825b0bc45a48c16821310bc255407ba1f201ec77040d587260dbc109810916c60b9c90c408584ca29dc092407b8eee071201bc153090a3d847ca8e5d006e02140998d5527aa2ec421184b50a0501be004807b01d6037c5fb8945051e121406a823d042a3e3c0628b171c0a399c5e28c5125ce31b46aa403f80b23d0c72e89290afe3a7c39a8b0b097251bc1444037890a01ec7b08f9525ce031401f850a805700dc078802b04e90196488943f0a823d847a18e5d1de63eec0fb8580809b0dcc0ba402b809a00ac756404d806e03bc037812d009a01c4152806f025a00dc032804d01be04d41354071839e002470c8070809b073c026412d80ca01bc096803701de0aac5c482bc825b00dc07782c280e338fc0e780090a2221742c0858318b214dc2778f6109fe16fa037c06f006e03bc06f8065025a0a4c14d8071091e0a92038c13703ca01c462c429b80b206a4154807b17ed0a4e0968065006e03bc06f82c3055604dc135c9ef00e33d8472e8070825b0194037803701de03ac06f802b128a09ac0e7828f05260a94242807b001221740968e6c852700ac01b806f00ca251414780eb01be3a0c13e880500e30f341ce81830c7e01c4496427d879a428c992892d0c7d0356242807b00123aec736885d04fa0352147c0ef01e2016428b8a7307c2359c03d829a84d71de453888370d6621ac3f787e30bc20de47ab90c5211102d61ef851714e6359c8e1406f80563ab4015806f016a009c489853f12a2321c7b08e5d00ca35542c08e3f0a4211b426c40b5816a09ac7df84ae84d702d4037806508e600dc07780eb01be0a940c8c1cf090a01ec0048e6d077a04b6285803f01ab31647ca80c4816b02d401b80cd81de0af205ac06f006e03bc15589ef01d6037c7b08e5d151a4bdc6d5406f806e03bc1618473055100de0158ead016a396c0378037054a09ac05a40378056033401b806f0ff602d40968a67039638b42b680d512064c3468d40d58396118c2648529101e202406a40b580ca02d40968037019a00ac0ac877f051e064414982a505af41dc70584688527412c21e41918efe299c4a281910fd23b841498a5f0126365c4bf81c485271fa4533883d0dc61ddc287892523910a3e0158037025a02d4066828f1ee62124049852f129235e2147cee105f221242b6809283231dfc53386cf1ead0566004848500f606cc0c28ee3047a08545788e671c0a314c106885b0e360a04901412d8056033401b806f057a04ac71682b082571de453388370d6621ac68a87e10bc2412c32089ff02d900de01580371d5901c603892c6813304b40ff8686811f002404c90ae806f00dc4888191006e2444149881500ca023c066802b030a056403d8cb912a231ec6428f171be638441be8be510b208f430f91470d0a1c440f68f35148e14d44fd4037900a00da031ce6718a62f1c5788e0500f612148f980090b8206cc771820f10b608f429a842322c500de0328293011e018c0c08185077e00dc03d82d7122604ac69e828f05490b5e01b850b054a072c2b0429380ca018c97282b082b306041df81591f690a3e4a88c871cba46e414782798b02160c29d942c811f018c066805902a6023c0d4849300ca06cc03d823d042a06147338fad18a6321442d88111611023e15b8063900a09e40318065059e0a4c0158181216e04a45918c2b05ae11b423c85bf193a150440c8955267a321c63d8f43011e37cc25c84bb05121c4c60f42d78a8220642c283250b0208f410a8bc10ebe3b946f987130e220a247898a4a859f002424283248527018c2a0827903963fdc62c8f611cba15fc27084ed00ca42dc1e685be80c709e4015805903523f7c62c8f6100c509e605a854100ca09e415e848527a109e6032827901690a3e236942c84f325546208c8700e23d8472e808f03020f34851942c84eb00ac77040cd80560334756424389e6073c0928405098a2ffc19a8f8282ff13cc1cb40cd819a01940bf81cf03660a9405a806502fe073c0d9802b04862ffc62c812510ba216474d86e91026451a121cf611cba023c85b83cd0433138c27785be8367002484a417f80ca033497282bc82d729c441b81b90fde21aa06ac6e9228d02d605a8064819b00ac75680cd00ca4b9402c8955010f13d40c48c7d190e347c6b08ded1cba141c1318167143a372c2c189e30182131c3cf8086819b01bc02c84f500ca27bc047cf611cba42dc31f408788862a9a037d2e500cb))) (q (q (ReplayFast.packedGroup 6 0x1142bb811c82430114015807d00b2036c238807302e2019c23e89f1005201fc02980d9099e0d948ac90ad1785036e0b88045005601f402c80570ea6036c5788e6714b62f1c629919f0b06437c42d836d24f6085409040db805200ac03e807f00a60364022805900ae01cc3a98007030248ec0e2811101b605247ea8cad047a05f20e2c02b00e60114014807f00a6036402b807d00b2060491d81710ea60d948cf8537178a2f247ea8a5b1c22437c1b6817d842a339c7c64171805200ac022807d00b2015c3a9800720b6217462c8f611cba086415240458056015c3a98029008a05f4078817100fe1b0c0c284871aa2137c2758af11dc6296c68889cd1486418a0b8c00712fa01140be80f100ae00ac3a98029000e073c1de84f31256313c62c83e502e20d1c03380732026060449a856d054e0fac285417d808a001c7248ecd02bf121c015807f00ae1d4c0e783bd279a316411b8d111cba24b47b3409ba0be1cd4210833e808b00ac02b87530052001c02c807d02a203c404d90c715e2029497f92e11bea1c7c0228b8b08a239fa066c80b0441015e0af80cd00ae121c015807f236a00a4155415f80520aac00380cd02a200ac03f80ef038d054600383f8819b00a4003815f0055015e15b8029805200ac02b807f26d6399c5e3911702a1015e02b8029037a03c483b8e67178e3f6c0a84057838a00a409a80070056015c3a985530302399c5e38c53233e0e4442e927b20b5015e00380cd037a015c15e416d90421b6a066c029026a001c015807d0eb205f45788e051bea06f402b82c3091214f410681c1037e080c08e405789e2154a014c02b0052016402b80eb02da01fc2438231019a160c7328bc517924c946fa8e11216609c49c240cd8052033402b4231800e015c0788ecd0052016402b80ef057a00ac3a9816d00fe03ac27781cf279a39b49928cce82db001c02b80f11c91056e06f802b02ca180a02bc02900b200ac0ad807f090e06145788e6720be37d452d8bc718a60cf496f80570ea60e4477a89cd171646444cd415b82da00a402c80070056015c3a983bd18b2056c9934177813a180a02bc02900ae0af20adc05909e6392202bc02b02b6072c5bb800700ae25f20b6c00712f9015e015815b005201640e590df18b23d849c08c4f1a3e13d402b826282b700a402c80070056056c03f8487030a2bbc5788e671a3e404c6b0905f1bea2f1c19f833d1ed24b7c0b6823109e241ac91e82dd0af214cc29c8729213205dc79f830d0e9a1d044398c35044e10e20bbc05909e205dc7c8824523ae0972118c007005201640ad802b00fe071e0c28e67178e3da476641a18a72333c7c88e9f03fe2b0a0b6ca8b00b224dc35c8ecd106e13c42bc852f1b4e28d41d2876502da21ac39887ec82b7001c4be802900b2001c01584f50312056c0d08137038e11c4118806700e630e49ab423180b211c40ef818909ea00ac0be8aef15e2347c6f68df519fa088c6318a20838f016427a8e49094e388a0d0c93509ea1ae441b8e4911b6069c46a8aef03421a9a0adc02900b213d40ad81c72641088e015823f03b2016427a909923ae428c2838d5302f9071e02c84710a82062427a802b00ce01cc6ff935682b701642a0818909ea00ac2be8bc3178e347c73382632702015e10d843e8053001c02b80f102b63b340038553091203bc09f8c5918a23974081802882b7001c02b80f11d9a071c02b800701e20544077802b00fa056c111893525ce3bcc09386b91efe225476041c780ae071607881bd800e39220adc15b0a822f149e7415b891203bc07580df00561d6403e8e051bea083c7c4820d038e06fc74f8aff0c0609c414381651a9620744f589e30f42331a02bc057091600ac3ac807d02b606149708af11c0a417c6fa90b1041e083419f92d5171606fc213831b1a962bec5a6415b80ae122c015875900fa05440c292e115e2399c702905f1bea2f1c858911f22720cfc22f8ea51b62365202bc00700ae25f20a8c0070aa504be10e828a820714cc271857c80af001c2a98007005639242798102805300ac3ac807d1c0a296c10689cf0382259c7548af90461004e2df84390559001e01480ef00260aac003802900561d4c4aa8e5118fe09c46fa92d4802700a40a880cd0056001c03f80570ea6069445882832679001e01480d90056015c00d815101d6037c066875302b62fdc0098bd9000e04bc458415b805600a406c805700360544066875301d6037c0338aab17be2a44009c02b002600a406c805700360544066875301e208944aa8e51267a220463f8271102637d467a415180ae298c0154057805203bc154805902a2122c02b802b0eb201f401480ef01d6037c9b581bd15e23a7c702905f1bea2bfc107833f0c06109c6a5415180ae00a407780d90056014c14e82c280af00a4077801300ae056c16140578026054c01580590eb200a407780f10586415c02b40298052031e985802a805309ac06382f3038a0b8c24082a504d600ac6f88bc7233e32a417980130eb212240a8802885c7071413580c705c60bce6f88bc7100a08668cf802b0dde0dfc8ac41c59ee6031e179821900560714029826b030a0e8c2408fad12060f7c0828c8522ca14bc2b680c70a5a017a179c219038a0b8e015807d0549086610c8c408537072c495421980560864149c1cb1a31) (ReplayFast.packedGroup 6 0xac037807f030a2bbc7338d1f202635845e3817f07262bf4064857908da0af400f80f1031233f404d40c980de019406482bc809f0e4c0b38439009d032602a85390a66007c078802b00fe0614577901315fa13cc1c9817f1ac2062404dc223070d01be003806500aa007c27980f11afa074c4aa8c7d034e0af2032c055003e13cc078802b00fa00745778aed15e2399c8098ee51bea2f1c03281350a7a427c6e8908f224a11bc24280c903f61d3c3a1828d0eae0a12032c02b003e00b40038d7d00aa007c078802b003a2bbc809817f1cce2f1c5788e0515da3c5c03e84f3090a2bf423a82df0af214cc29c8ccf1d5210349928af9191232d404d824b047e01946a58205041e06fc0e182810bea11143434065805601f4032801f00aa00745778ded1ac2347c27980f103123e04037809f887227f204dc01f01e200ac02a801d15de404c57e8e67178e13cc24285790a7214cc7548c8915f24264297817f05be00b403e8065126a2bc46fa8e051bda347c0038a850d7236b44f3806f02d61ce46c581190f16104a037c00703122344283406580aa007c27980f12641007e003801f11d100a60c484f51135007e015802900fe460403280ef01d600a404d8523003e00ac04f806f01a6240ca068ddc81a7026c02a80070ed610f4015807f00aa25544588c87264a37dc72e863f067e16042108cce80df001c1a6806e813f019407780eb0052026c291801f000e299c06c8055106e23b482588770126269c69a8a031402362c04f856f081e116498b843a813f299c41b87f5134e34d45008d8b1406365c26a89e50866225413680d3022a058c66c409b805601fc02a89551162321c72e827c805300a406e809b1c6a079204dc0dd00ca03bc06f80d9003e001c04d809f016a01540158df1178e11a46298b3b0a7a04d400381cf1c1e138c277885d1d364cfc7488747088e2e641168284813f12a41ef834b02d2058c00789bb05ee0a441ab409b8056037402a8065003e001c03e800901c2299c04d81351be239b45e3809f08d1026e0778523000e251404d40e181ae037603280ef057a0374015807d23010376003806501de15d415e802b00fa015407081350a7a37c473c8bc709c613bc06e858081c30154015807d00ca03ac00f894512aa321c7b08e5d03060a7c09390a3264a24b424d857f082e333a032c0c700c9036e0c680a58cea17f2048cd8b14021e02032c01f00aa001c032827501c2036c16b813520ee14f49e4841915da13747228107014a205c48a809101e5041e015907715da39145778d6100aa37c46298bc70a7a04d400381cb0332217442c933f073e0f0c3a385d081b7007c00380e114ce09d4254806501b6434439c8c8b155a2262070c27500ca007c18c8f7301b7001c0f1834a816b148c052d04b0137322c4ff893080cb001c2ba8275057a015413a801f036a38b40038367069500fe41b89451ee9007e02a8541003e206404d80df01d603bc03282cf08e6415c052846d08f200fc4f740a58472015204dc02b188201fc032c01f10320194014408780563fdc6278c5918a60b946b08f611c660e7c0ab818080cb38d41c5401f803e031c07782bd0572015200fc0070aea009c1ef80550a82001c043809b01b2007c11c895503be321c7a18e5d0afe13742718e91088e3eec03288b1024e322c1ba8ebd0d8e0d0c1eb406581d6037c02a85410056019c0bc828d050a2074735401f80aa00ac032801e8137021c15e8055000e00ac6c6801e810f01542a0802b01de06246e584fb09ea0e645e189e913d618840398d611bd6059a02ac007064600ac02a802d00b1015e6a48873186a1ca43a190b080ab015c154805503960fe402c8ad300a9015e02c8055001200ac03e80070aa6015c04d80b5014a021c06d939115e2399c7d68df518a632143018271129e215499f880d08a9036e043800700ae026c05a80a51aee0a3a043c02b00aa154c0038057013602d40528059001201f40c28af11c0a417c6fa90b108be036c043847f026a00ac004807d030a2bc46fa86010b8a180c7d68c851cce314c5768ee515de35844a780e1182e442c32140e180560b4c78d894f1206115410a834e810f002404340db814a29f428b83e11ace3fa42cc8371140611ac26d82670a09029628b83f301c2157424f82f5014902d602a81310aa5029613485648137015404d84730aa5026e015805900fa01540e7800910ba31647b0936b00ae001c05a806f0365015e1768055800e0c8c161805900a700ac0778a04808b001c6be40298aea001e014805301b6058402b802b013603c4003804500a624ac10a81851cce314c1b6875310b62f1c8cf8af11bea398c083927a80a7015c0158753000e011404d80f1030a399c62983bd15e2296c6fa905f15de3584014805900a6122c853845f25aa4bfc47980a50bfe08fc38f8f4703aa015410a8b0b08723e7a029c02b013600a4029800b0551026e003804500ae00ac0a881bd090e026c0888271270a2fac7b08df71cba060c19e83b31f3104460a881bd090e00ac0228057000e1d4c42e8e6d279a31641d98df8813705440de815f090e00ac06d8045000e061477186c315e214c429b809a81b7015c003802b01de0a6a003c04500ae001c015807d00b204847338bc701b604442bf40db805601f402c80db08e205c4039806700fe)) (q (ReplayFast.packedGroup 6 0x1c00d80450066150427a806f031201fc4128911129631f463d8d1f1ac237cc01b802b132e293a037c48500dd01fe00390c102aa0f8c3b74067800e1b2c00d80671d7e001c1f187671d32022c05180971982240c055803d09961e12033c007008a006c06c90c1030e3afc2f28d79070a3af43098cd8808b001c02280671b8101f60038f0280e7225c76040718a7e244c6694067800e0114033801b1e0613d40e78489001234342048c5113d227ac84d4067800e0ad4022c0450036019c0038e41039e15049654067803644ac02240638912002470b4045800e0b0400382c7003613d42a084890afa2f0c5e28a5b008a01563ac8ded0312320c00f8fa6808b350c022804b800e0b02022c007058e006c27a81890a8212242be8bc514b6320c854404198a227a44f5848b213500de003818901b2430401a889a805b070c104402b800e036486080350661007e23b8956803b038c69e401b800e0afc00382b3000e01640c4800b0aa6012c728400b8596001e00e801f054a018c01b802d00aa001c0788045003e00ac00581cb0296006c23c807f008211b41a98f8515de418c68f91f680c7001c00e801f0226015201bc063000e007c02a802b001600dc00d402d803a007c152800701e201140e5805509e200ac00f800b003601fc1a98aef1a3e098c7338bc7029600dc7c2941308da00b425f90628083011402a802b00fe04e40c18e67178e010462981cb252250b4947404180aa11b42b5402d80aa00ac03f801d008a007c07781cb0a2606145778e671a3e3584629885d0e761d1c90187990f2a098c12f818f09da13840ec91d708da0102003c063005600b403f800701de31044744063803e00741524037808a00ac0e5805500fe03bc0c28e6718a621743a3873b178e144c40592d30db609e48dc857722b900b600e801f054a001c01588e900aa007c00d80d9188201140e58007005623a400f8055003603644aa802b00e6019c0228c7d190e32146b08f6101d9009e0e591ac803b01540158027003a399c5e3802d27aa00ac03e804500aa009c0168485006e031c078801f0082046a016c007005a35f2020c5371dc500b6015802d004f010402a8027006e011401583ed1d99010602a803700e2011201bc02b00fa011402a8041003a2bc47028063090a03147338c53178e03c401b800902b247cc6aa82d527a5018e015804100fa001c2408d7c808300dc00f856d008a002402a80070056018c0208a671d9a22d442d8807055d01060318055008a00ac00381cf24de01044744063806e007c2b6802b00aa006c1ef80c7135a041201bc045001200ac03e8055011a00dc29f809b090a018c6aa8fd5178a2f1c40588111bea399c93b815a8137026c0228055011a00dc063853f001200ac03e801f003603640c28f851dc6399c237847b18a61cd442e84b7047a08540b7905a8137015404680370a7e011400485111d6a0ef2046c04500aa00ac00e8e67178e314c0474037800e23a404d808d00c603ac06f8045018e007c01b89ee80c7011402a802b00fa018c0c2408d808a01540638009005601f400f801b011a04145788e67006a38146fa8bc718a6170442e885b047a08544088f47018a081c301847b036d031e0228009005601f407781cb2115026e0228055001200ac03e801f039e0ef462c8f611cba02340d9825b077e037c0c8408d803e0154015801b01b20612022c01f008a0ac2043c1df149a293c4f684491d2101be741857a808b007c02282aa80cb13cc9ea404580aa0114278802b003a399c5e3801f00164f5400d405b83fe34f2029c17503b208fc8eb4045800e23a400f82b100a6007c155404180aa1214015807f12aa22c46208c871bee397419e8d55008205ea013ce49003e0154015801b01b209d200fc045003e015407893c900aa007c27584f109ba0194046808700de00ac078804520ee399c6298bc715da3914772853d026a009c02d800708d20f342358099102e43441be93450a4e1d1c54f40999f9a38ac3b5922d19e50236022801f00aa021c07890771cce2f1c29e8d54810f001c6be8065808a007c0788f72808b001c03280451e0e01be00f80f1005601fc0c28aef1ac2404c02d805509e6073c1218393065e059c11f82a7108d01160228065803e00ac032807f090101960378065000e021c53384a900b6015400f82f901e2322c10589ff155a1ce44e889e4810f01bc032805b00aa007c0038cfa80cb016c00f80f10056310403980650e761d1c4aa8087190e08540944065a0ae016e06482bd003e03c402d90771cce2f1c881805480b7001c0328f07003e031c00380c90efa019453d8055003e00ac2548d7d057a13c40698c8b11822ab402d89e505a204dc52b837915da3eb43f68ee5190a21ac4a7880721f22434372808d025e026a046c02b00aa007c52b8aed1e2e3b945778d612026347c07884f1026e27d42998539010a035411381ff0132102c8a8405b800e019406484a90efa35f400f8055057a13c40698c8b155a27fc53d802b106e00fc4a28d970ad23d5c6798123086e235402d8217137602341e3863a81a7074c02a40c980de01940038f06818f03c4063409b826e007c078805515de404c1c983971f5a32145768ee5129e0a2c4868907017e0352037c01f005a00aa032c055003e03c427993c900ca015400f84f301e2) (ReplayFast.packedGroup 6 0x323c0a28bf512f102b600d816b016e00ba053cfa722ee207c7a94025803605ac2798025014e404c6b08ded143a28844f6811700ca11d457e90fd0159045e00d816b09e60094017800112462e445e08e4515c2051c09840ad824a34fc0564025803605ac27980a7202635846f68a2100ca045c01240a7803605ac017853f09e62f0c63e857b13660652032c0f9009500961cb812510f61bd4012816480ab26cc6be402f80aa073c0b5801b09e600bc0324087a026358457e93ab009d0196032807d02f2029c032800100aa20540e78171003605ac279838b189e31646268d611bda3d0c72e8df3143a15f44f681df010e3a4448e8447051a050c1db8330814f000402a8815039e05c400d816b09e61d4c4298c4f189a35846f68df3143a28847a780a71ea625948bb8d491c722b240e884e9066105e6032816b0a8201f2032c01b02d613cc0008055039e002420489e913d620541c58c5114b6019406b8d7c80cb00242448fc280ab04dc02a80650095015609b81791afa05ac025801b02e213cc02a813082f304c400d8c0b02d505c600d816b09e605c40e78179005f030c017807c82f334a40008171102a073c00d816b09e624444a9915f18fa321418490131ac237b470884d11baa05fc9f284b120020094250417182e2012c09b80658312006c07c816b09e6000403284e509ee2f0c72e8d1f202637b4131826502fe0e4c8a08a21098602fc37c82df243a0dbc5b18c230bae10345cc81dd273e207c0e48745174d05c60b5817502e234a20bad011026d05c60008911003605ac4a98c871cba370a0b7c1f905be1012072c0e506ba0e4a0b5c0b90002002c40a81cf00b206a4292416585e246542d8411f827a1a2a060d2bf04ca098c8eb8ea10182050474e40c186b2034c055893701ce084c69383d7006a22048ff40b789e62f0c815407180da0edc1c9812506ba0592017c8190a824cea000c01b016e000401781cf00e213cc060807d0187002481240c1859e037205cc55301d501c600080d480830e4c0b380c3042500be0258001803613f40c4802f017201040008041016e006c05c811f1786019403e404180e200bc0c4801b09fa02dc02c81a906462174020840880e300bc060807102e1030605b80b9005e062402c81a910ba118c6278251023d02e60178189003613f405c88190aa638f41c5811f189d00be09880c10312006c27e80f9016e154c7c5854117862f0427b802f1a3e404c6b08ded023e37cc95f826508ea389c09281671442400437c862f163a2fb45f88823046a308c7ae90850359047e0c4801b09fa03e48098d611bda0e4c0b39141080627b487940c1826202e631580b70036062427e80f900b2058c0408955005e139463e8c87190a347c8098d611bda3e5413292bf26da2bf468781671442487437c8f8f163a015c41189970e86173439140b78172026c0b7816b016e150440c8e1d071502e60b781cf02d602dc00d811f017200068158bc317920004708800910b902e608f816f02d6006c07c81cf016e01f4004885d068e102462789eb13da347c8098d611bda43cc1328263125e1344800839513c6030405c823282e3006c07c81cf0451047e0b7816b003603e40e780b7103200bc71e838b189e347c8098d611bda099495f936d09a2059c20189e300464004879811f17a20e520b7c131009605ac2a080b706d634a46be813700ab1504244857d17862f1452d805482d703540af8059016e006c07c8189001606a4204885d068e27a44f589ed189e314468f8d611bda296c58d826304ca0e7c51080c1033a18bc5f68c23081a007c4bc40b78036011627984fd01a9006e022801b11d100ae05b81ba8037006c02280d70065006e00d804511d1006e025802b122608ec00d41698ffa086c69e402b808a23a40158130800f001c2de4163800e139a0b0c0070361057e00382c882bb001c695415b800e18da0acc007218100ce003803282af001c21a4155800e1d9a0a8c0070541053e00391888297001c6604149800e4e6209cc007216904de00382c6826b001c0c34131800e0ad2097c0071aad043e003810e8253001c1fa4123800e0f8a050c0070141028e00380a28243001c0c9411d800e1aea08dc0070d95046600386b6822b001c3664113800e1af2088c0071ed9042e0038dc8820f001c0c54105800e357a080c0071afd03ce0038dce81e3001c1f440ef800e0ffa076c00707ed03ae00382b281c3001c6c340df800e369206ec0071c81035600382be81a7001c1f840c9800e0fea063c0071dad03160038db4815f001c7aa40ab800e057204dc0071b81020e0038082812f001c0a74095800e0402037c0070215019e00381968057001c1608007008a00cc00d854109ea019c015806f08de11ec48888250312252c63e8c8718fe37b47a18df5143a450c4f690990116494c92d808d847e499a045c07700d634f2037c911003613d42a084968057001c033802b00360114019854109ea01bc1f186bb0ece01846e78095015e0dcc045808d18fa254c1d78d2b1d8a0d042b884cb1b69023600380450066006c23d818909ea35846f69141243a287451089ed224a2fcc649862f037607e411f89788117001c0c4801b09ea011401985410afa2f0c5e28bc71ac237b47028e332282487450e857313da2dd43a18b1d1f1a06ec0fc90048057)))) (q (q (q (ReplayFast.packedGroup 6 0x1640478027029e0a941db84f7039614ec29a909908c210c452292d30dd214a2013c0cd004e0162047c0cd00b2011c003800100663b34242808f01e7026c00d80cd80b2011c00380010262150409b8d55178e38cc4aa8f06817b13b444f405f89c228ba02cc04700b20c8a023c0bd00fa03cc02380bd0135011e02f80b9000e02043a984870002072c86f8fe5189e31646298c51132226344c78f951e5a296c89c820d0162447c22f8601139e398402380cc81e702dc05e809b017a01f400d805e817b017c05c8541000e02f440c848700022cfc3a98fd480bf012c098811f01e6017c09b8007017203e488b8bc3202639742788153090e2f1452d8d1f028a31dc00080810eb2045c18881e7139e089c73040f381721504003811f000203cc243805f01f213c496f8bc317822f1472e8d1f202635846f98a5b18ee04ec4128f53028a054c0ae89171a9230d411382c482bb02e400392df178237cc5e190131a3e13c407c85410355054e16f8d3f03f2306a0a2c74d048a1e8c4e7413b81a602ac49b8d7b0726225c51f405f81e6017a027c4e1009e50b208fc0f3016d045e0e08ac681fb0564194822481e702f409840d189e2340205ec00701a202e205dc0ab02aa056413783c48173016405c40b780022cfa02cc059001602b60d4846101a9029e027909881132ebc2804007800225f4003807d000e026c0038131003700242304007800e006a02fc0011d99013644489c48063244c40c814f27d602244e086b0800f00c406e8031000e244c02580091e7500c6018804d103204da026c031000e244c26481368063001c489803124e2017c0188007122600040268825104620746ea86b108f611bc4a9859518fa31fc270942d1bea44945ee8c3519261d3c122819f047e1bec67a886d12ed0136003803100be029c6ea846f08f6244c2a789530b2a321c63d8c7f09c250b47a18abd1be637d42df804d012a3a7c6c2820305121d3c3a1937a814f00c43588006812b04ec89f408f80120c9203fc5e502b1017e00380311226153ca4640318062154a02acf2d162d01360a092b8808700149ba4031801601640d490c3000f001c00dc00112f9001e003801b0135009e4aa8c87190a3974708808e803f06fc104401b80362064003801f004e0e3c0a740278a823a0c9e780dc803f0354003c01b004e006c0e5800701f2000400f822902a5007e00d81cb000e03e4078800105f23fdc02c81a902be313c6298c51068e347c8098d611c66296c9b68125073e003c00f84a514fa00c42cc84dd0a2a16bc132844121e629dc1ca403185f201640d481cb1fee314c71980f9189e347c6b0839f001e04940ec8c591e860d1c40c852f206a02f44a582e5121635240458d3d0086117200fc94b003e2612007c0f91185001e02a800f0136006c007800100fe00c406e8541000e0eec73a800f00fe150400d80010062205448883bb189a37cc5268f350976264439a8425186d00c607888ed10ee0c84055893d1eca0f5c1b8809b0ae211641cd80ae801f006c013800f003601fc018875305f6006c03f81cb0062437c6298e33009a02544a54031809a01fc03e803109123a0c13c404d8156003c00d81cb00fe03c400085411fee316472e857d08d624f41128321015e0e6c1eb400f8036072c8d6800f0036072c03f804d00be02565208fe500f90136007807f009a017e334807c809b003c00d81cb00fe14eca1680311dfa437a018c01b00fa01346f480ba801f01fc27684e10036072c00088190a823fdc6278c53189a35847768df3001e24440178f351ea644f45268991285a1ca45ee8cbb00621a149d385cb1a7a076407a818e806308bc777400f98a638cc03f801b01e20004055804d1296240c482803100be23b443b832107ae0dcc1b8800f052a0bdc05740318ea6314452d8c531e5a122400f8fe5190600c2026c119009901fe06a801b0396000403f851901e2244404a80ab209e0ddc24c80c5054603cc1ab409581e2240c488815d007a02ac1ba80f306ee4ba443b407f80b206a417580591966057a00dc001003625f2038c0f906220e2412282ad186a0d8c84c402f83fe047a00dc02f0016006c8e8804a805f00040178ecc80cb171c3a181c3174901360518155012a01bc0264031931a42640188bdd03f233d2017c02f00ab00042ba402f805e006c2968c871cba002c028d3cf026d013e0458b75162e3cb455182031a7900be000800b0036047409b802f0cd201fa026c0f103de254c1ba8050805f02ac078893d02aa23b4079804d10ed0096027812502ce2d8c11f822f1731006e00585410261000600d800102d613cc017853f004a073c9a04025804a06240254025803605ac017853f0002248c2798055004a02b48098ded08ea039450e8a2113d227b405b8bc1178a391482f927d0782473c0ef89711f820ce2012c0550002009400d816b005e14fc49184f3080e11b45c8830317862f045e290131ac237b4722905f08ea039450e8a2124fa27a44f58e9f1a7a323c9548339010201c416f86d501fa25e202ac00102d600bc29f801b09e602b46f68065016e2f045e38df31c66029c02a40b7803605ac279902b005d019600d816b09e602b46f68a1d13d628846b09013004a101c032801b02d613cc01780e5000214fc4918397073e04940ec823f05e22d045a28e4f1e4e) (ReplayFast.packedGroup 6 0x347c8098d611cba3c5c1cb8393276634ec25e852f199e3284042803f16ca089c12286db00ca20844d085b310e20dba079c00114e2014407984951a2e14342b183711406136c09980c5197e36a43d4824107f903ce02880af044902fe025800b017e02dc1e840bf809600040068dd5001600cc53884f50312254463e8c8718f6347c6b08ded1cba3c5c50e85830afe34ec4f381df0a5e14cc65d8ccf1b5a045c07a80e31d3e050c2e5822b090627f2053c26104e60812047c00501c60cc2032c82100c901c600280e304ca39c41984061831213d451089e313c2421202cc27b04ee0a5a028c00105ee0bd407081e0806f07cc768401384ee075a006c131006e014400584870026003406480d3026e1d6402580810a7a0162006c051001a004c028800b12a6321c72e848702463fbc02540518262004c077894f190e397400580f10a7a014201bc131006e012c59f8061001604dc009800d21d2048a030c00b002603bc0789271025100de025800b006e004c27a8f67178e38cc4a680c901a603cc0984017802e00841074037802603bc20d8128802704c40258001006e29d4535800b011e0004005803714d6062453a8013129631f46438c7f1ac239746fa8f69014e20dc08e80ab0216251435381370b8a184c3ac860102ce018406c810480270004005803714d613d453a8071002604dc05b84891c4501c60008037017e29aa01bc03702610126610897a8087121c3ac8eca806f00dc0058043009201c409b804b167e02043ac853d090e3b3402cc0f909e201e42bc8bc317822f1472e90131c8a381402c8153041a09fc80440718096000401b8049126a3b344728d7b112e224c07e8d97082e14bc59f889502162204021800b090e03e4278857917862f045e28e5d1a3e404c6b08f171c0a054c1c9802706b20f5c09381d7026e044404090b100e103f6000906d145501260058043090e03fc024400d801a002a024c04b026e002c021848721d201243ac8081203a254c4ef8c8718fe14e47ca8e5d1bea44e49ea845f1b6101260058043090e01244ef40e98f620c52024c00b0086121c4a98c871bee39749ea84dd009201840a5833f05b20312024c0010016010c01b804912a6321c72e93d509ba31ec78b8df70a5e121c0748127026a038407e816b074e369c0b8885f1452346a0b8c0010eda046c1da86e310d616e44038e8082d700046bb83d481fb0c041e587ad067103a6000811b00ce03f48754043806e25f402580e90016254c63f8a5b190e39747ca8c7d1a3e00dc1e79191026e12243ac93cf0b0644e44e789cd0a6650b402187291f2234f464980e3061e25ec43681f9152a1c742004139800235da074c00b01d204e40258f4b257904e601b8c0081d3002c0258137091202cc0058037026e12244ef800103de22bc4ff893b06ea04ea066c00101d2126a01bc131001600dc066813902ba012c005853d090e13d40c48f6917862f045e28ded1c8a3c5c52d8f4f224205ac0a382470786075c2418307186a4ac46a4416b800220dc71588bf143a224c2c3415d8002121c49a88bf10ea0cec44b8895112604dc085808102ba14bc02581658eb213d40c48fc70afa047c5e18bc501ea038c6f68e05143a2dd44f98ab882bb00041ea8a5d074a0dc47a040cd8016033409c8e49029e012a0abca21143a25949d1414f800213cc0c4910301f22f0c1898d1f202637b41328f811c4e05fc2018f4f13c6008417889fd195e2d0209cc0370e560aea066c001006e002c0668115126a22a4724804b09e6062407c88db11a6235c46a8139027604dc08fc4890eb215f45e18bc51a3e35847028a5b00be010c08f89cc827700042978add1d8a4bc205bc00109e602da066c00b006e252c63f8a5b1bea321c72e8f9518fa37b46b080cc823f0cc44c98344814f002c4a58c7f1bea321c72e8f9518fa37b46b080a7026d045e0008783013d029e27a81891442259c24487590afa040c02182030a72029a066c001009604dc27a818909121d6450e857d0206010c625820313ce14bc29c8dad014f029c071841e806f002c01b80bf019a350c02580f3800213cc243853d0af62f0c80980e508ea2f047228ded1a3e062407c84031e9e0c4c3c18e27201227f40a08af6819b002c29e894d190e39741d08d55057902fe000800b009613d47b38bc3178e38cc4a68d43016f03e40d34037806e002c694804b011f3d2c1d040378002002c02584f51a5204dc244801301f2160c0d38bc28027002c09b84890236012c0c484f5014601fc4a58c7d190e31ec6428d1f1ac237b472e8f1714423d3c50e857d0206259c29c80131042206c7d2401380021ca465d801300ce049c241868b03da27f2009c18901b200dc00989930e8a070c2e9872280ff0004051811b021601fc0824079890a13c407c857917862f045e290131dca417c02c8e27010202548ee4059833601e2023c08111e500c622281ba804f089c1178166800f03e4132826318c20e341ad835d046500060038059008e009c01880cd00023c1c0ab807c804f011c000808f004e3c1a047c0cd00b2001c018804711d2055c0794031816e02fc04780cd00b2009c018807c817f001c02c808f019a011c7568027029e0a941db81cb09e2045c2bf8bc3178e347c8098e3304c6343c1c9922728ba02fc2618212822f011c0668ead000e)) (q (ReplayFast.packedGroup 6 0x241c48a806117d63e546fb8057067a0e7c96d8012805f0204242890d120e2454481802f1a3e358402085330a7201c4047806a80e3000468f881b043e08bc1308c15033a1f944fc406b80aa01845f58f95014e2dd40ce874311ed0186929809d014a06ea02ac57300aa0232020c907121a0204242857917822f147728e0520be37d42b9833f24a60b1407a80e3007e206c10f822f04c20a240fa8086807f02743a58c72805f02042428b1316ae2f0c5f18c030ae60cf42bc9253060214bc29985391eca049c0708011005e0b145ff8b33017a1a3c131402f81c6460c2fe8287013a206c34340298002011c538800d120600a441b800b025615d401f802f09e203e40208d1f20263584497800f072e0e7c096404181f20c4c29e84f117862f8c2bc846f224a305c0fc839f080a2ffc1748b3326ae0994188806b0402092201fc001008e00a42ba812b0016047441b8a71001a240c055810b007e1a9c2e2852f0c2600ec017c7b901be00bc6c5403b89e203e40b38bff17f22ccc72e8df504ca15e410081fd0c0100a6023800d122a241c486800b01e603e42788041044e09146ea80611a3e404c6b08393005214cc0b58bad0426333c10d803a805313c407c802917822f147728df5006e01dc03580e704ba07c47a24037a4a6027406d402989e203e42bc908f08de00a403b806b03fa1f6a014c4f101f200a4892816d00e100a607c821d06c20974100803722f200a2038c00108de44940388ca10db62f844d0874326dd0186000800d122a241c4868047001603cc0208dd5048a089c27880f912062f8c030852f0a6614e47ba880700e201dc03580b303f203ec3a18c1081f730d4222909908160b9c5ff90b9072d02ce000890d120e45fc5d69151186a32743a181c313422e72038d253186a02746a490990bfa0b9c33a83972176102a030cbc3166e13c42bc908f08de018403b806b03ee3e447a2406197c62cdc9298029186a02740fd90990bfa087433e82888083011c0068915001603cc48689071baa13c46e980f91a3e404c6b0936d073e0102023c00114e200344818047001620dc0594047808e408c00540478016000427a800d121a06246ea80fb21f21b940238e8500d601dc23d846f03fa3e4403893311d3e333a023c4f51d0a000427a890d120e0624237895518fa31fc6f68df5143a494c02389f309f208bc27a81891a3e35846f68261037607e403040fb8002003453889030167255400084f5031231f46438ded1cba28747788dca810f119c55181f90b45011e0009253011a0624014809d0bfa19d433e868103762ffc5fd8b331e8633148869052805f000464589d7140e34d2014d25302ed0036006813080270954102400d826e0004005800d005e021c059853d106e0454474804b09e203e40098a71090a15e45e18bc51a3e381482f80290256020403c80470ae602fc43587b90fda1c2c18840bf80021ce46c5820d0f16070c37f402989e203e4242853d0af22f0c8098e271782391468f8bc503123e040bf8afd213e11d489b826505be3f040cf90091f1e05040148d3d078235244ce8ada816700047158837022a02ac35388d51bc5021e09b8001001a00bc005804b002629c478388e909e612140c480f909ca009429e81470af22f0c5e08d1f1c8a003c131927d25363e42012c00111d212140c4813501f213cc06989351d5a378c0b788d311ae401c297857917862f148098d6101fe021c01281c1133a0c2c56d402f826e004c005804b21d20004017811d106e004c005800d14e218a409588ed00ca037c3f6870b010212144a78c8718fe37dc6fa833f067a0c04048853d214e23cc2ff8e0701f62f642ef85fd03b207e46d840918002048c055894507ae1a9c1b9837a80cb000441b8090805f012c0058013090a02cc0058013090a00bc29789de805f000400580130c5200345388065017e20cc87c87ed0dca054c4ff8d7902e2220444b80010102201c242894f190e31ec6fb8f17067a00bc09985390a7a048c52a812701c21a340089182826702044a78c7f1bea494c2428c871bee0cf47a188071c0e138427681731e5e17fc479855f049e04ca0b9c001100e048c96d8a55024e0a320b8c6290449054e00089d913ba34bc69040bf8002003400580130c5229c405f82248267253c9a5834480cb0004006806514e204cc87c877702e504ce000800d00ca054c53880bf0265054e0008a710fda0de465f8a2513c904ce0008013001a29c443588bd023502fe00089a711220e92032c00114e2362c2ac87e1140204cc6d18de68027004c0984059800224ec9bb4013801a35f4025800b00b249c400940598026002c29e8059001a15d202cccd30015004e0258059002604da02cc00d1ba9004e0008065001a02fc079800b09e2004c01f852f092d004e2788013048a253c63e8c8718f6404c6b08e5d1e2e15e40b5815300b209ec13b85c90d1905ae27880f9072612f41cb886f05ce102c66782a72711016602c815381f213c459990b904ba0e5c0ce819b22b6333a009c0f909e204d44a78c7d190e31ec68f90131ac2397478b8263004a004c2bc413581f213c4299936d266a15e207fd0131ac210e4020406581fe019409b40ff82ea002a042c7b901be362c3d586391b710196005847b08de000400680bf01e603e400584f112a231f46438c7b18fe) (ReplayFast.packedGroup 6 0x3e24858820f192a06dc751880d042227cc5d540138006154c0e7800910ba314c719894b18a2296c24589cd110631647ca80251ae2313c6b08d1f0026058c8bf8907000a21cc67e8125066600645294013800600044418c591f2a122c0128c531e5a00240408f892162004c88e8600804b000c0048069064d004e6298f2d08be3cfc1aa800522fd003e0018011090a003c006813f18b2397408180131a860086001813f18a2296c6298f2d18b23e5400480812162083c890820322d23a52009cca5000500460018011002615d42a9802102be0a4c06a40138022004c29e80250cd23b32012c001002200944be80b50053006c0014025802635f4001881700123f82009c00100060044094800900a2004c08785231d9a23b46e280c510ee35dc1b880af112a00840558fbd093610cc72887b904d90086001801111da07bc76688171081004e00180110012072c7288ecc80233924007c0d70005003600181cf001239444744003826204dc0258003001e25f40128021006a003459f80f909e2121429e85791786404c7138bc520be381468f8043010207040e192a90026089c188400d801a009401080350006003c4be84850a7a13c42bc8bc51c0a3ab40178079010215cc05f400d804203e4012803509e2000c007897d090a14f42bc8bc32026389c5e08ee5001a24840a384750d260e5c7cd903505be070433e8d4902d20a12007c04b0002008401a84f3004a14f400680f9031200a418984e5005a12142bc8bc317822f1468f90131dca3e040078265257e389c1c98397033e3e3c1d583b105be0a349f486ff0e2e2b6c0089098806b000c2a9402d831213f427280f9028e248448d853d090a15e45e18bc11a3e404c7728f81001e099495f8393072e3e6c81a819f1f1e0eac16f93e915b100a60128021000635f40a78552804b0004010800314ea003448180d30aa60094783897d167e23946bd84891102224c44a8897021603f4297804b01f213c401b85791786404c6b08393118e0102012c00100060034481811500420a6446a804b004a20dc05586a6804b0004010800314ea154c2798029004a3d9c05b8bc2805300040c4802101f20034481800314ea034c14c88d311ae0cec2a984f31afa34a409d811e804300040018a750192350c4748e490eb2122c0408ecd07f23b040ae8881049a445c5e28e0520be296c1078f89067e27346b89169004236ba001c1370262000c025401f8e6a108c2128ab2802f005c178400b83b603dc27481af003d000e001800a802702c4351401184ca098c0cd81688007000c0098011003b3a0c88b40118002003400980030022047441b848b1206042c00e852f1dd202ac3538123007a312402c8f6502b20c5445181550dc217bc0a5401d97de000a008c48b122a241c068903b09c213b40d28539199e50b45b28bad06d2255463e8c8718f635847ca8df70022009c00e824504b230d43a2802c803b059c092867b114a07a403481a08023095400280691f55001607a801c8007002c00181a30025000e009800301a2000441b811d001a240c05586a70216014403f8d0109ba13d40628a6b0e56225407440038026000c068800a8007002c0088c01002612240068907122a1d6401484e109da19a429c8ccf009e25545b28003000a038c09e8c7b06d20682014cd0100250046000801309120034486818909ea00a408d801112c63d3c6b48cc919861d143a88b331cba296c2be89c70a722a544d2819d192e098410f8b96802300a405184f50312122448a80f1121a241c8bf8bad179a2f5465b8b410022333c2be8bc31782347c6b08ded1dca44d450e803500be045a01ac0d901ea019c2d88127037619dc81a401189ea0624244841712ce06740668a2101c2332400882ef085900a627a818909121d646b4896312ce45fc5d68ccf02ca047c071808a8027012c023801300520194017c001001629c4006890301be1fb41bc81b91eae280c512856f08b22792014c001008e004c095800b023a20dc0148a71001a240c055810b0d4e184c0178085000213c407c85c5090a240c09a803b02ce14bc29c8bff074a00fc01a83c6805f0004055811d106e29c4006890311da019409180df0fda02440dc80c707920bf2009c0010052011c538800d12062454483890d0016121400980f909e200dc01787790236015c3dc886b21f201ec3bb8383021227944558d7914a2296425688d7200e041c09083dd06020cac01a805d0c22166c03090131ac2343c0c6805b22fd01865ab8bc3067215e416f82db0a662d7a02bc00d122a002c00984f101f200a4242890d026a015c8098d0f01fd015e014800b002613c45e193d4807f2ccc85c92bf001e0f0201bc21f044e009c73882628027011c7708029008e003448a800b090a243448380810026089c01f802f09c213b412c8dd31ac200dc5f58f951bee081496d833c805f12140408055121a241c48a802f1ac20106242808100aa010401b8bc517d615e47ca8df70a6614e417081cd186900fe113808100aa03d407182571f1e081458b8b5b1e5a0cfc929803e8083020482f8df5067e494c01b80e3007d00be040848516ae2f0c5f1833d067e15e4929803f0a7230d400282cc8027000448a8123005e13b42708485120e374c6b080131036087c1178c15037627e40fc8bad196d004e0408055121a))) (q (q (ReplayFast.packedGroup 6 0x6c68f901300460d7c0128bc91c220db442e837d0e7a1b6c5818b27000d006e05c8003001a006400884f11786313c00d4019817200040108011001a13c400c8023004a2f0c2538b3e8047000c002800101720064008800d01f213c40e5897d0012079440b8037189e316468f8d611bda3d0c13292bf00be10e4268840313c610fc01189fd0286486465a4021800602e40028011001a03e427881cb21be313c62c8d1f1cba099401280212206467c1e791590afe3be42988052804b3d9c05c4021800602e400680f909e2072c00890df189e347c1318ded0042131c20180248043000c05c81cb001a03e400890df189e13c468f826518a2296c3a9802108fa10ac4e74021800602e400081cb001a13c400890df189e314452d8c591cba1d4c013857d00420d248314021800602e400280110396437c62c8e5d001a13c42be80f9189e347c1328c5114b614e46778c97028a008400a91d6804f000c05c8001001a03e40e58d61087237b400884710e5232ec0128403004e27f2012c01912f90046002807d00323c1c00180b90002003407c84f10396079401b8c4f1a3e35846f6826500be134421c84031442278c37c900113fa00444bc400d8006006482d8009000a003406e4021800600043a98c5114b6314c7969110801b003462c8e5d00323b3405c800500663da4724401f800a02e40198101025e121c04b837325a215f200cc005000600640e580dc80370ea48ac4019801238d4006401790ba000a009c00501b900369be8002801301f4002c00501d6001404d80030396002442e8c591cba00a40068485276e160a006c00501d6000c0028009001a026c00181cb09ea21746298e33001f25544be400d8006003400284890012026c0e58e7c801b0034002809a801b000c00d8d7c801725546be4005800600140068553001e12240058017222e2f0c5e290131bda38140128019101a204c0098b3f09e6000c562801d88ea039455540138006000400c8813001e00342a9800b002e445c5e48e11178a296c82f8e05091200241c880128033000c005800d0aa6005c29e80ce802f000400680171c56034c05580190a5e349c7b288d725f500660008003001a002c4ac80171c56044c0558553001e12240048f99178a296c4e6898b0032201c5bd86a70d52237c92a4019800600342a980cf0015005e001800d0016154c002800f0912002440b83bb003a3f549458c5918a614cc29e84eb1f2a37dc7968b3f0102288a005c00d1a52000c0058813101a0014006855312fa13cc0e7800f21be386c62785330a7237b42ea400b8002000c002800d0aa600644be84f3039e38ac077800f0912002442b8063189e316429785330a7214f40a890131bda3e546938f4f14420d644b38965199e42645a2800b002e0e5200cc019003b000c000800d0aa6003c1dd8c591cba3e546278ded1ac212240028009039e13cc2048a210206386c4b389650a72103484c8cb50016105404f400b800600342a9800f0912001400480f900150066006897c801f003400c8f07001a154c0078004803300346be4013939a327c8824011995e3222006c003001a02b2007c003039e13cc061400d8006001400489551ca24cf46438c85047a08544098e5d1c2207ac36d829f24f634ea002c00d1d9a000400180110026035400c8161000a359c5ca802c800b0004001800f00120044245800d002603540e5885d18a2296c4e7801902c2205c7f1898b18b23e540128c531c66313c6b08a6d003a01d44a58903074a2974500884b0e16001443c896900610016001890d039645fc0028332803b000c0008011001e122c009800d01aa00640b088171fc6262c00481cb10ba31647ca802518a638cc6278a6d015242c41078f890162066c2228f911296240c4868a5d134a279c64b8c15172d006600180110102003c245800d0012072c02a885d18b2314c6288f951e5a296c054860108be27344e7888900920082009c011001e00a40878019002600740918001023225140aa814b019600f200cc0030052003c008848b001a002468e8081207614cc29c801e801f23a4001800d0012003c06a81cb0032058440b885518a638cc78d802a805b2b04001402b8006000428c80ed14ce359c7f4841104a5006600780d5001a004400c802b021a3bf400180010022003400780190056035408680810396002442a933f100e20341128093129e22042978c8718fe2af46fa8601011a223c18e402b800214640768d67015625141f78fe88033000c00080110102003c06a81cb0012205c42a8c4f18b2314c68f8f951e863cb405490b104063cfc7c880190a5e359c0a39034803300040018011001242c407680d50152072c006851914ce3fa42cc84b308d602245ba80e304c5003e0008011090a00a4087800f0026046400c8c591cba1604234852f024625140aa803d02950066000800300260034008800910b6201c049852f17dd004e2a58002801f000c000800d002212140048d1d116a14bc1dd855510b5003600180110012073c007855310ba313c62c8c5318a235847ca8e3314b600342458d71139a273c012894b11062594009801902c645fc5d68bd5193a008403a83331a7a16c401540218006000424580090299006600080030012073c42e8c5114b645a424589cf18a63cb462c8f95189a020401082030c06) (ReplayFast.packedGroup 5 0x347c0028001004e03e49b6802500da09944be840300f634a46288a5b189e37b46b0807f02ce01a4464800c800b000c069895b0272010c0008ecd1a86018c02a8c591cba007c7248067004601bc00d807300f1000e0018c531c662554000800318b2397402b8c531c6600147968f43189e37b468f8c4d003234a47668013003a3d3c00d802b005a236c460800b012a004484c872915a221cc00a85d5003a087c0078f80802b04442e689930bf218045d181d9007200ba008c01d043a33f4007c26101ea0102005c001003a313c6f68f4f0222314452d8c531e5a347c014803100e2002c11f8965009a17e2005c0310052007436d8729043a33f413080f5007d001602b8059008a003a001c00100aa00146a1800312aa321c72e805b00be019400940058002002c0098005010e25f2002c01301f2009c02e8bc32026389c68f806d04ca4afc9b68bc514b6417c5e08ee51bda00040058055004625640028cd524b200dc00a8011002e00d401d803d1f1a0b6c9da8e9e802300c40358061261d001607c802700da4db40008f4f226a2bf423a8393002200c4002400b800625546438e5d00b6017c04140018016313c62c8e5d18a638cc0048001002600cc03a80851e0d0006019805900ee017426e804508d62554000400b8066002400580270025021e0a780b8810b02dc05c4007800e02ea002c0050172001c0604001800200140038098810749ec05c40038722000a040c0050bd901fe268800280fb000424d407b93c602e203cc15b017100ce002803280ef11a405c407581720be40014071800248fa036c5af000501ae5bd800280d300149fa4065a85a02e2031c005029202e2030c005254d017e8cf80b880bb440c05c405ba2b202e202ccfdb0171015e88b80b880ab437c0014053800a1272027c0050141012e00381188093001c0824047800a0402021c007015501060028732807f0014792403d95be000a01dc73d000500de00089fe806b1d2400140319026000a017c005010500b623e80b8805711c405c4029901a000a013c4f10171008e24380b88043072c001401d89ea02e200dc57d0171006629e80b8802f214c001400b800a00cc0058ead000602e417c80128017001405c8003003200cc7ed8bc71c66002c00b8bc520be2f047228bc320261cec3a38859101a1b6c00e80b90a7a050403683051d162fa419e835b22310066002807d000602e4002803310b2201c00c8005000e00044a280ab0066044c78386a711aa0a6200cc2f901b900460008156801b000c00080b90db21d4c5108a1d12ce27f465a840d08e22652003c00501ba02e40018005001a072c27880110032)) (q (ReplayFast.packedGroup 1 0x48c09c8043008e014403e8053010202bc18f8159009222e40254005800600040028013004e002c02a8d29004a2f0c0428b3e8017316472e8c4f1bda) (ReplayFast.packedGroup 0 0x130042002400080030272001471a80550096013c0098075000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  intro h16 h24 h40 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z581,Z3134,Z581,Z581⟩,⟨Z1249,Z3680,Z1249,Z1249⟩,(R (R Z1843 u40 40) u52 52)⟩,⟨⟨Z161,Z2575,Z161,Z161⟩,⟨Z743,Z3305,Z743,Z743⟩,⟨Z1409,Z3829,Z1409,Z1409⟩,Z1996⟩,⟨⟨Z276,(R u118 (R Z2786 u114 114) 118),Z276,Z276⟩,⟨Z936,Z3418,Z936,Z936⟩,Z1522,(R u105 Z2147 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z2988,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1094 u81 81),Z3553,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2271⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2400,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z626,(R (R Z3184 u54 54) u64 64),Z626,Z626⟩,⟨(R u25 Z1293 25),Z3721,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1885⟩,⟨⟨Z185,(R u113 Z2616 113),Z185,Z185⟩,⟨(R u80 Z760 80),Z3322,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1436,Z3857,Z1436,Z1436⟩,Z2024⟩,⟨⟨Z297,Z2806,Z297,Z297⟩,⟨Z969,Z3445,Z969,Z969⟩,Z1545,(R u41 Z2186 41)⟩,⟨⟨Z473,(R Z3021 u57 57),Z473,Z473⟩,⟨(R u118 Z1139 118),Z3582,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1725,Z2300⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2424,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z666 u73 73),Z3229,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1341,Z3747,Z1341,Z1341⟩,Z1924⟩,⟨⟨(R u1 Z212 1),Z2681,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z818 80),Z3341,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u25 Z1460 25),Z3875,(R u25 Z1460 25),(R u25 Z1460 25)⟩,Z2069⟩,⟨⟨Z317,Z2831,Z317,Z317⟩,⟨Z1018,Z3488,Z1018,Z1018⟩,Z1563,Z2231⟩,⟨⟨Z518,Z3062,Z518,Z518⟩,⟨(R Z1172 u24 24),Z3614,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z1762 u97 97) u114 114),Z2337⟩⟩,⟨⟨⟨Z141,(R u80 Z2468 80),Z141,Z141⟩,⟨(R Z694 u16 16),Z3261,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u89 Z1380 89),Z3771,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R u118 Z1960 118)⟩,⟨⟨Z255,(R u113 Z2725 113),Z255,Z255⟩,⟨Z897,Z3375,Z897,Z897⟩,⟨Z1503,Z3903,Z1503,Z1503⟩,(R u105 Z2106 105)⟩,⟨⟨Z341,Z2946,Z341,Z341⟩,⟨Z1050,Z3519,Z1050,Z1050⟩,Z1593,Z2254⟩,⟨⟨Z555,(R u116 Z3096 116),Z555,Z555⟩,⟨Z1229,Z3652,Z1229,Z1229⟩,Z1796,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z588 u16 16),Z3147,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u25 Z1257 25),Z3688,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u116 Z1850 116)⟩,⟨⟨Z173,(R u49 Z2589 49),Z173,Z173⟩,⟨(R Z747 u16 16),Z3309,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1413,Z3842,Z1413,Z1413⟩,(R Z2000 u40 40)⟩,⟨⟨Z283,Z2791,Z283,Z283⟩,⟨Z944,Z3425,Z944,Z944⟩,Z1530,Z2169⟩,⟨⟨(R u80 Z384 80),(R (R Z2997 u114 114) u121 121),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1103,Z3560,Z1103,Z1103⟩,(R u80 Z1640 80),Z2275⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z634,(R u118 Z3192 118),Z634,Z634⟩,⟨(R u25 Z1297 25),Z3726,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1892 u33 33)⟩,⟨⟨Z191,(R u116 Z2661 116),Z191,Z191⟩,⟨(R u80 Z806 80),Z3326,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1440,Z3862,Z1440,Z1440⟩,Z2028⟩,⟨⟨Z302,Z2816,Z302,Z302⟩,⟨Z981,Z3451,Z981,Z981⟩,Z1550,(R u105 Z2199 105)⟩,⟨⟨(R Z480 u9 9),Z3031,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1160,Z3595,Z1160,Z1160⟩,Z1731,(R u105 Z2309 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z676,(R Z3233 u64 64),Z676,Z676⟩,⟨(R u25 Z1345 25),Z3756,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1942⟩,⟨⟨(R u65 Z226 65),(R u49 Z2698 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u80 Z822 80),Z3349,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1471,Z3879,Z1471,Z1471⟩,Z2073⟩,⟨⟨Z323,Z2840,Z323,Z323⟩,⟨(R u116 Z1024 116),Z3496,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1570,Z2235⟩,⟨⟨Z522,(R Z3075 u64 64),Z522,Z522⟩,⟨Z1185,Z3618,Z1185,Z1185⟩,Z1771,Z2341⟩⟩,⟨⟨⟨Z149,(R u80 Z2480 80),Z149,Z149⟩,⟨(R u80 Z708 80),Z3292,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1392,Z3782,Z1392,Z1392⟩,(R u118 Z1966 118)⟩,⟨⟨Z259,(R u118 Z2764 118),Z259,Z259⟩,⟨Z902,Z3388,Z902,Z902⟩,⟨Z1510,Z3909,Z1510,Z1510⟩,(R u41 Z2119 41)⟩,⟨⟨Z345,Z2960,Z345,Z345⟩,⟨(R Z1064 u17 17),Z3525,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1597,Z2258⟩,⟨⟨(R Z561 u73 73),Z3107,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1233,Z3658,Z1233,Z1233⟩,Z1808,Z2365⟩⟩⟩,⟨⟨⟨⟨Z35,Z2388,Z35,Z35⟩,⟨(R u80 Z598 80),Z3164,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u89 Z1273 89),Z3703,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1866⟩,⟨⟨Z177,(R u116 (R u113 Z2602 113) 116),Z177,Z177⟩,⟨(R u80 Z752 80),Z3314,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1427,Z3848,Z1427,Z1427⟩,Z2014⟩,⟨⟨Z288,Z2795,Z288,Z288⟩,⟨Z954,Z3432,Z954,Z954⟩,Z1537,(R u41 Z2173 41)⟩,⟨⟨(R u80 Z394 80),Z3006,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1118 u24 24) u54 54),Z3570,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R u80 Z1648 80),(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2413,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z643 u9 9),(R u118 Z3202 118),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1316 89),Z3735,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1899⟩,⟨⟨(R u1 Z195 1),(R u116 Z2671 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z810 80),Z3330,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1446,Z3866,Z1446,Z1446⟩,Z2060⟩,⟨⟨Z306,Z2820,Z306,Z306⟩,⟨Z991,Z3456,Z991,Z991⟩,Z1555,(R u105 Z2210 105)⟩,⟨⟨Z499,Z3043,Z499,Z499⟩,⟨Z1164,Z3603,Z1164,Z1164⟩,(R Z1736 u33 33),(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2436,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z680,Z3249,Z680,Z680⟩,⟨(R u25 Z1355 25),Z3760,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R (R Z1948 u40 40) u54 54)⟩,⟨⟨(R u65 Z237 65),(R u118 (R u113 Z2708 113) 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u80 Z826 80),Z3357,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u89 Z1485 89),Z3884,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2079⟩,⟨⟨Z330,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z330,Z330⟩,⟨(R u116 Z1031 116),Z3505,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1579,Z2239⟩,⟨⟨Z532,(R u116 Z3080 116),Z532,Z532⟩,⟨Z1192,Z3635,Z1192,Z1192⟩,Z1775,Z2345⟩⟩,⟨⟨⟨Z153,(R u49 Z2495 49),Z153,Z153⟩,⟨Z735,Z3296,Z735,Z735⟩,⟨Z1401,Z3803,Z1401,Z1401⟩,Z1972⟩,⟨⟨Z263,(R u118 Z2774 118),Z263,Z263⟩,⟨(R Z907 u17 17),Z3394,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1514,Z3915,Z1514,Z1514⟩,(R u41 Z2123 41)⟩,⟨⟨Z350,Z2964,Z350,Z350⟩,⟨Z1070,Z3531,Z1070,Z1070⟩,Z1602,Z2262⟩,⟨⟨Z567,Z3114,Z567,Z567⟩,⟨Z1237,Z3668,Z1237,Z1237⟩,(R Z1817 u97 97),Z2369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z618,(R (R Z3180 u54 54) u64 64),Z618,Z618⟩,⟨(R u25 Z1289 25),Z3713,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1875⟩,⟨⟨Z181,(R u113 Z2612 113),Z181,Z181⟩,⟨(R u80 Z756 80),Z3318,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1431,Z3853,Z1431,Z1431⟩,Z2019⟩,⟨⟨Z292,Z2802,Z292,Z292⟩,⟨(R Z960 u17 17),Z3437,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1541,(R u41 Z2182 41)⟩,⟨⟨Z459,Z3017,Z459,Z459⟩,⟨Z1124,Z3577,Z1124,Z1124⟩,Z1654,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2417,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z648,Z3225,Z648,Z648⟩,⟨(R u89 Z1321 89),Z3742,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1911⟩,⟨⟨(R u1 Z205 1),(R u116 (R Z2675 u114 114) 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u80 Z814 80),Z3335,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u25 Z1453 25),Z3871,(R u25 Z1453 25),(R u25 Z1453 25)⟩,Z2064⟩,⟨⟨Z310,Z2827,Z310,Z310⟩,⟨(R (R Z1011 u24 24) u52 52),Z3463,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1559,Z2223⟩,⟨⟨(R Z508 u73 73),(R Z3051 u121 121),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1168,Z3610,Z1168,Z1168⟩,Z1753,Z2329⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z2459 u16 16) u40 40) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z690,Z3256,Z690,Z690⟩,⟨(R u89 Z1368 89),Z3764,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u118 Z1956 118)⟩,⟨⟨Z247,(R u113 Z2718 113),Z247,Z247⟩,⟨Z883,Z3368,Z883,Z883⟩,⟨(R u89 Z1492 89),Z3897,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u41 Z2090 41)⟩,⟨⟨Z334,(R u118 (R u116 Z2877 116) 118),Z334,Z334⟩,⟨Z1042,Z3510,Z1042,Z1042⟩,Z1586,Z2243⟩,⟨⟨Z544,(R u116 Z3087 116),Z544,Z544⟩,⟨Z1198,Z3644,Z1198,Z1198⟩,(R Z1786 u33 33),Z2349⟩⟩,⟨⟨⟨Z157,(R u49 Z2530 49),Z157,Z157⟩,⟨Z739,Z3300,Z739,Z739⟩,⟨Z1405,Z3825,Z1405,Z1405⟩,Z1992⟩,⟨⟨Z267,(R u118 (R Z2781 u114 114) 118),Z267,Z267⟩,⟨(R (R Z931 u81 81) u114 114),Z3412,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1518,(R u41 Z2127 41)⟩,⟨⟨Z354,(R Z2970 u57 57),Z354,Z354⟩,⟨Z1078,Z3538,Z1078,Z1078⟩,(R (R Z1627 u16 16) u24 24),Z2266⟩,⟨⟨Z574,(R Z3127 u57 57),Z574,Z574⟩,⟨Z1242,Z3674,Z1242,Z1242⟩,(R (R Z1839 u40 40) u52 52),Z2373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2379,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z585,Z3135,Z585,Z585⟩,⟨Z1250,Z3682,Z1250,Z1250⟩,(R (R Z1844 u40 40) u52 52)⟩,⟨⟨Z162,(R u49 Z2586 49),Z162,Z162⟩,⟨Z744,Z3306,Z744,Z744⟩,⟨Z1410,Z3830,Z1410,Z1410⟩,Z1997⟩,⟨⟨Z277,Z2787,Z277,Z277⟩,⟨Z941,Z3420,Z941,Z941⟩,Z1525,(R u105 Z2148 105)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z2991,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1095,Z3555,Z1095,Z1095⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2272⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2401,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z627,(R u118 Z3189 118),Z627,Z627⟩,⟨(R u25 Z1294 25),Z3722,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1886⟩,⟨⟨Z186,(R u113 Z2617 113),Z186,Z186⟩,⟨Z776,Z3323,Z776,Z776⟩,⟨Z1437,Z3859,Z1437,Z1437⟩,Z2025⟩,⟨⟨Z298,Z2807,Z298,Z298⟩,⟨Z970,Z3446,Z970,Z970⟩,Z1546,Z2195⟩,⟨⟨Z474,(R Z3023 u57 57),Z474,Z474⟩,⟨(R u118 Z1140 118),Z3589,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1726,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2425,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z667 u73 73),Z3230,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u25 Z1342 25),Z3749,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1929⟩,⟨⟨(R u1 Z213 1),(R u49 Z2692 49),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z819 80),Z3343,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u25 Z1464 25),Z3876,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2070⟩,⟨⟨Z318,Z2832,Z318,Z318⟩,⟨(R u116 Z1019 116),Z3491,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1567,Z2232⟩,⟨⟨Z519,Z3068,Z519,Z519⟩,⟨(R Z1173 u24 24),Z3615,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z1763 u97 97) u114 114),Z2338⟩⟩,⟨⟨⟨Z146,(R u80 Z2470 80),Z146,Z146⟩,⟨(R Z695 u16 16),Z3262,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u89 Z1381 89),Z3773,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R u118 Z1962 118)⟩,⟨⟨Z256,(R u113 Z2726 113),Z256,Z256⟩,⟨Z898,Z3380,Z898,Z898⟩,⟨Z1504,Z3904,Z1504,Z1504⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z342,Z2957,Z342,Z342⟩,⟨Z1051,Z3521,Z1051,Z1051⟩,Z1594,Z2255⟩,⟨⟨Z556,(R u116 Z3098 116),Z556,Z556⟩,⟨Z1230,Z3653,Z1230,Z1230⟩,Z1797,Z2359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2385,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z589,(R Z3156 u121 121),Z589,Z589⟩,⟨(R u25 Z1261 25),Z3697,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u116 Z1852 116)⟩,⟨⟨Z174,(R u49 Z2590 49),Z174,Z174⟩,⟨(R Z748 u16 16),Z3310,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1414,Z3843,Z1414,Z1414⟩,(R Z2001 u40 40)⟩,⟨⟨Z285,Z2792,Z285,Z285⟩,⟨Z945,Z3427,Z945,Z945⟩,Z1534,Z2170⟩,⟨⟨(R u80 Z387 80),Z2999,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1112,Z3561,Z1112,Z1112⟩,(R u80 Z1642 80),Z2276⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z638,(R u118 Z3193 118),Z638,Z638⟩,⟨(R u25 Z1298 25),Z3729,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1894 u33 33)⟩,⟨⟨Z192,(R u116 Z2662 116),Z192,Z192⟩,⟨(R u80 Z807 80),Z3327,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1441,Z3863,Z1441,Z1441⟩,Z2029⟩,⟨⟨Z303,Z2817,Z303,Z303⟩,⟨(R Z986 u81 81),Z3452,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1551,(R u105 Z2207 105)⟩,⟨⟨(R Z481 u9 9),Z3032,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1161,Z3596,Z1161,Z1161⟩,(R Z1733 u33 33),(R u105 Z2313 105)⟩⟩,⟨⟨⟨Z113,Z2430,Z113,Z113⟩,⟨Z677,(R Z3234 u64 64),Z677,Z677⟩,⟨(R u25 Z1352 25),Z3757,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R (R Z1945 u40 40) u54 54)⟩,⟨⟨(R u65 Z231 65),(R u49 Z2699 49),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u80 Z823 80),Z3351,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u89 Z1474 89),Z3880,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2074⟩,⟨⟨Z326,(R (R (R (R Z2861 u40 40) u52 52) u54 54) u64 64),Z326,Z326⟩,⟨(R u116 Z1025 116),Z3498,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1571,Z2236⟩,⟨⟨Z529,(R Z3076 u52 52),Z529,Z529⟩,⟨Z1186,Z3619,Z1186,Z1186⟩,Z1772,Z2342⟩⟩,⟨⟨⟨Z150,Z2482,Z150,Z150⟩,⟨(R u80 Z713 80),Z3293,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1394,Z3783,Z1394,Z1394⟩,(R u118 Z1967 118)⟩,⟨⟨Z260,(R u118 Z2768 118),Z260,Z260⟩,⟨Z903,Z3390,Z903,Z903⟩,⟨Z1511,Z3910,Z1511,Z1511⟩,(R u41 Z2120 41)⟩,⟨⟨Z346,Z2961,Z346,Z346⟩,⟨(R Z1065 u17 17),Z3527,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1598,Z2259⟩,⟨⟨(R Z562 u73 73),Z3108,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1234,Z3660,Z1234,Z1234⟩,Z1809,Z2366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2389,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z602 80),Z3165,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u89 Z1277 89),Z3704,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1871⟩,⟨⟨Z178,(R u116 (R u113 Z2603 113) 116),Z178,Z178⟩,⟨(R u80 Z753 80),Z3315,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1428,Z3849,Z1428,Z1428⟩,Z2016⟩,⟨⟨Z289,Z2796,Z289,Z289⟩,⟨Z955,Z3433,Z955,Z955⟩,Z1538,(R u41 Z2174 41)⟩,⟨⟨(R u80 Z396 80),Z3007,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1119 u24 24) u54 54),Z3572,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,(R u80 Z1649 80),(R u41 Z2283 41)⟩⟩,⟨⟨⟨Z87,Z2414,Z87,Z87⟩,⟨(R Z644 u9 9),Z3207,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1317 89),Z3738,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1900⟩,⟨⟨(R u1 Z199 1),(R u116 Z2672 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z811 80),Z3331,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1447,Z3868,Z1447,Z1447⟩,Z2061⟩,⟨⟨Z307,Z2821,Z307,Z307⟩,⟨Z992,Z3458,Z992,Z992⟩,Z1556,(R u105 Z2211 105)⟩,⟨⟨Z502,Z3044,Z502,Z502⟩,⟨Z1165,Z3604,Z1165,Z1165⟩,(R Z1737 u33 33),(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2456 u40 40) u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z681,Z3250,Z681,Z681⟩,⟨(R u25 Z1356 25),Z3761,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z1949 u54 54)⟩,⟨⟨(R u65 Z238 65),(R u118 (R u113 Z2712 113) 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u80 Z827 80),Z3361,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u89 Z1486 89),Z3885,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2082⟩,⟨⟨Z331,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z331,Z331⟩,⟨(R u116 Z1033 116),Z3506,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1581,Z2240⟩,⟨⟨(R Z536 u9 9),Z3081,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1195,Z3637,Z1195,Z1195⟩,Z1782,Z2346⟩⟩,⟨⟨⟨Z154,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z154,Z154⟩,⟨Z736,Z3297,Z736,Z736⟩,⟨Z1402,Z3806,Z1402,Z1402⟩,Z1977⟩,⟨⟨Z264,(R u118 Z2775 118),Z264,Z264⟩,⟨(R Z908 u17 17),Z3395,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1515,Z3916,Z1515,Z1515⟩,(R u41 Z2124 41)⟩,⟨⟨Z351,Z2965,Z351,Z351⟩,⟨Z1071,Z3533,Z1071,Z1071⟩,Z1605,Z2263⟩,⟨⟨Z568,Z3115,Z568,Z568⟩,⟨Z1238,Z3670,Z1238,Z1238⟩,Z1818,Z2370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z620,(R Z3181 u64 64),Z620,Z620⟩,⟨(R u25 Z1290 25),Z3716,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1879⟩,⟨⟨Z182,(R u113 Z2613 113),Z182,Z182⟩,⟨(R u80 Z757 80),Z3319,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1433,Z3854,Z1433,Z1433⟩,Z2020⟩,⟨⟨Z293,Z2803,Z293,Z293⟩,⟨(R Z962 u17 17),Z3439,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1542,(R u41 Z2183 41)⟩,⟨⟨Z470,Z3018,Z470,Z470⟩,⟨(R u118 Z1128 118),Z3578,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1712,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2418,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z653,Z3226,Z653,Z653⟩,⟨(R u89 Z1323 89),Z3743,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1913⟩,⟨⟨(R u1 Z206 1),(R u116 (R Z2676 u114 114) 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z815 80),Z3337,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u25 Z1454 25),Z3872,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2065⟩,⟨⟨Z314,Z2828,Z314,Z314⟩,⟨(R (R Z1012 u24 24) u52 52),Z3464,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1560,Z2228⟩,⟨⟨(R Z510 u73 73),Z3052,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R Z1169 u24 24),Z3611,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1756,Z2331⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z691,Z3258,Z691,Z691⟩,⟨(R u89 Z1369 89),Z3765,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1957⟩,⟨⟨Z249,(R u113 Z2719 113),Z249,Z249⟩,⟨Z894,Z3370,Z894,Z894⟩,⟨Z1497,Z3898,Z1497,Z1497⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z335,(R u118 (R u116 Z2878 116) 118),Z335,Z335⟩,⟨Z1044,Z3512,Z1044,Z1044⟩,Z1587,Z2244⟩,⟨⟨Z545,(R u116 Z3092 116),Z545,Z545⟩,⟨Z1199,Z3647,Z1199,Z1199⟩,(R Z1788 u33 33),Z2351⟩⟩,⟨⟨⟨Z158,(R u49 Z2531 49),Z158,Z158⟩,⟨Z740,Z3302,Z740,Z740⟩,⟨Z1406,Z3826,Z1406,Z1406⟩,Z1993⟩,⟨⟨Z269,(R u118 (R Z2782 u114 114) 118),Z269,Z269⟩,⟨(R (R Z932 u81 81) u114 114),Z3413,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1519,Z2143⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z2971 u57 57),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1082,Z3540,Z1082,Z1082⟩,(R (R Z1628 u24 24) u64 64),Z2267⟩,⟨⟨Z575,(R Z3130 u57 57),Z575,Z575⟩,⟨Z1243,Z3675,Z1243,Z1243⟩,(R Z1840 u40 40),Z2374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2381,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z586 u16 16),Z3140,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1253,Z3684,Z1253,Z1253⟩,Z1846⟩,⟨⟨Z165,(R u49 Z2587 49),Z165,Z165⟩,⟨(R Z745 u16 16),Z3307,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1411,Z3831,Z1411,Z1411⟩,(R Z1998 u40 40)⟩,⟨⟨Z281,Z2789,Z281,Z281⟩,⟨Z942,Z3422,Z942,Z942⟩,Z1528,(R u105 Z2149 105)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z2993 u114 114) u121 121),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1100,Z3557,Z1100,Z1100⟩,(R u80 Z1635 80),Z2273⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2402,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z632,Z3190,Z632,Z632⟩,⟨(R u25 Z1295 25),Z3724,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1887⟩,⟨⟨Z187,(R u116 Z2659 116),Z187,Z187⟩,⟨(R u80 Z804 80),Z3324,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1438,Z3860,Z1438,Z1438⟩,Z2026⟩,⟨⟨Z299,Z2813,Z299,Z299⟩,⟨Z971,Z3447,Z971,Z971⟩,Z1547,(R u105 Z2197 105)⟩,⟨⟨Z477,(R Z3025 u57 57),Z477,Z477⟩,⟨Z1142,Z3591,Z1142,Z1142⟩,Z1727,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2426,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z670 u73 73),Z3231,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1343 25),Z3753,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1931⟩,⟨⟨Z218,(R u49 Z2693 49),Z218,Z218⟩,⟨(R u80 Z820 80),Z3345,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u25 Z1465 25),Z3877,(R u25 Z1465 25),(R u25 Z1465 25)⟩,Z2071⟩,⟨⟨Z319,Z2833,Z319,Z319⟩,⟨Z1021,Z3493,Z1021,Z1021⟩,Z1568,Z2233⟩,⟨⟨Z520,(R (R Z3073 u52 52) u64 64),Z520,Z520⟩,⟨Z1182,Z3616,Z1182,Z1182⟩,Z1765,Z2339⟩⟩,⟨⟨⟨Z147,(R u80 Z2474 80),Z147,Z147⟩,⟨(R Z697 u16 16),Z3263,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u89 Z1382 89),Z3774,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R u118 Z1964 118)⟩,⟨⟨Z257,(R u118 Z2762 118),Z257,Z257⟩,⟨Z899,Z3384,Z899,Z899⟩,⟨Z1508,Z3907,Z1508,Z1508⟩,Z2117⟩,⟨⟨Z343,Z2958,Z343,Z343⟩,⟨Z1052,Z3522,Z1052,Z1052⟩,Z1595,Z2256⟩,⟨⟨(R Z559 u73 73),Z3101,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1231,Z3654,Z1231,Z1231⟩,Z1798,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z590 u16 16),(R Z3157 u121 121),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3699,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R u116 Z1854 116)⟩,⟨⟨Z175,(R u49 Z2591 49),Z175,Z175⟩,⟨(R Z749 u16 16),Z3311,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1418,Z3845,Z1418,Z1418⟩,(R Z2002 u40 40)⟩,⟨⟨Z286,Z2793,Z286,Z286⟩,⟨Z946,Z3428,Z946,Z946⟩,Z1535,(R u41 Z2171 41)⟩,⟨⟨(R u80 Z390 80),Z3004,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1116 u24 24),Z3566,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u80 Z1644 80),(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2411,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z639 u9 9),(R u118 Z3199 118),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1314,Z3732,Z1314,Z1314⟩,(R Z1896 u33 33)⟩,⟨⟨Z193,(R u116 Z2663 116),Z193,Z193⟩,⟨(R u80 Z808 80),Z3328,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1442,Z3864,Z1442,Z1442⟩,Z2057⟩,⟨⟨Z304,Z2818,Z304,Z304⟩,⟨(R Z988 u81 81),Z3454,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1552,(R u105 Z2208 105)⟩,⟨⟨(R Z483 u9 9),Z3035,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1162,Z3598,Z1162,Z1162⟩,(R Z1734 u33 33),(R u105 Z2314 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2431,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z678,(R Z3235 u64 64),Z678,Z678⟩,⟨(R u25 Z1353 25),Z3758,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R Z1946 u40 40)⟩,⟨⟨(R u65 Z232 65),(R u49 Z2700 49),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u80 Z824 80),Z3353,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u89 Z1480 89),Z3881,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2076⟩,⟨⟨Z328,(R (R (R (R Z2862 u24 24) u52 52) u54 54) u64 64),Z328,Z328⟩,⟨(R u116 Z1028 116),Z3500,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1572,Z2237⟩,⟨⟨Z530,(R (R Z3077 u52 52) u64 64),Z530,Z530⟩,⟨Z1190,Z3620,Z1190,Z1190⟩,Z1773,Z2343⟩⟩,⟨⟨⟨Z151,(R u49 Z2490 49),Z151,Z151⟩,⟨Z722,Z3294,Z722,Z722⟩,⟨Z1399,Z3784,Z1399,Z1399⟩,Z1968⟩,⟨⟨Z261,(R u118 Z2769 118),Z261,Z261⟩,⟨(R Z904 u17 17),Z3392,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1512,Z3911,Z1512,Z1512⟩,(R u41 Z2121 41)⟩,⟨⟨Z347,Z2962,Z347,Z347⟩,⟨(R Z1067 u17 17),Z3528,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1599,Z2260⟩,⟨⟨(R Z564 u73 73),Z3109,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1235,Z3665,Z1235,Z1235⟩,Z1810,Z2367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z609 80),Z3177,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3706,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1873⟩,⟨⟨Z179,(R u116 (R u113 Z2604 113) 116),Z179,Z179⟩,⟨(R u80 Z754 80),Z3316,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1429,Z3850,Z1429,Z1429⟩,Z2017⟩,⟨⟨Z290,Z2797,Z290,Z290⟩,⟨Z956,Z3434,Z956,Z956⟩,Z1539,Z2177⟩,⟨⟨(R u80 Z397 80),Z3009,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1120 u54 54),Z3574,(R Z1120 u54 54),(R Z1120 u54 54)⟩,(R u80 Z1651 80),(R u41 Z2287 41)⟩⟩,⟨⟨⟨Z88,Z2415,Z88,Z88⟩,⟨Z646,Z3211,Z646,Z646⟩,⟨(R u89 Z1319 89),Z3739,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1901⟩,⟨⟨(R u1 Z200 1),(R u116 Z2673 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z812 80),Z3332,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u25 Z1448 25),Z3869,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2062⟩,⟨⟨Z308,Z2822,Z308,Z308⟩,⟨Z1003,Z3460,Z1003,Z1003⟩,Z1557,(R u105 Z2212 105)⟩,⟨⟨(R Z506 u73 73),(R Z3047 u121 121),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1166,Z3608,Z1166,Z1166⟩,Z1749,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2457 u16 16) u40 40),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z688,Z3251,Z688,Z688⟩,⟨(R u25 Z1357 25),Z3762,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R (R Z1950 u40 40) u54 54)⟩,⟨⟨(R u65 Z239 65),(R u118 (R u113 Z2713 113) 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u80 Z828 80),Z3363,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u89 Z1490 89),Z3893,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u41 Z2085 41)⟩,⟨⟨Z332,(R (R (R (R (R Z2866 u24 24) u40 40) u52 52) u54 54) u64 64),Z332,Z332⟩,⟨(R u116 Z1035 116),Z3508,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1583,Z2241⟩,⟨⟨(R Z538 u9 9),Z3082,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1196,Z3639,Z1196,Z1196⟩,Z1783,Z2347⟩⟩,⟨⟨⟨Z155,(R u113 Z2511 113),Z155,Z155⟩,⟨Z737,Z3298,Z737,Z737⟩,⟨Z1403,Z3821,Z1403,Z1403⟩,Z1989⟩,⟨⟨Z265,(R u118 Z2776 118),Z265,Z265⟩,⟨Z920,Z3397,Z920,Z920⟩,Z1516,(R u41 Z2125 41)⟩,⟨⟨Z352,Z2966,Z352,Z352⟩,⟨Z1072,Z3534,Z1072,Z1072⟩,Z1606,Z2264⟩,⟨⟨Z569,Z3119,Z569,Z569⟩,⟨Z1239,Z3671,Z1239,Z1239⟩,Z1820,Z2371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2398,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z621,(R (R Z3182 u54 54) u64 64),Z621,Z621⟩,⟨(R u25 Z1291 25),Z3718,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1880⟩,⟨⟨Z183,(R u113 Z2614 113),Z183,Z183⟩,⟨(R u80 Z758 80),Z3320,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1434,Z3855,Z1434,Z1434⟩,Z2021⟩,⟨⟨Z294,Z2804,Z294,Z294⟩,⟨Z967,Z3441,Z967,Z967⟩,Z1543,(R u41 Z2184 41)⟩,⟨⟨Z471,Z3019,Z471,Z471⟩,⟨(R u118 Z1130 118),Z3579,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1723,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z654,Z3227,Z654,Z654⟩,⟨(R u89 Z1324 89),Z3745,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R Z1922 u97 97)⟩,⟨⟨(R u1 Z207 1),(R u116 (R Z2677 u114 114) 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z816 80),Z3339,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u25 Z1458 25),Z3873,(R u25 Z1458 25),(R u25 Z1458 25)⟩,Z2066⟩,⟨⟨Z315,Z2829,Z315,Z315⟩,⟨(R (R Z1014 u24 24) u52 52),Z3465,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1561,Z2229⟩,⟨⟨Z512,Z3055,Z512,Z512⟩,⟨(R Z1170 u24 24),Z3612,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z1759 u97 97) u114 114),Z2332⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2461 u16 16) u40 40) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z692 u16 16),Z3259,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u89 Z1378 89),Z3767,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u118 Z1958 118)⟩,⟨⟨Z250,(R u113 Z2720 113),Z250,Z250⟩,⟨Z895,Z3372,Z895,Z895⟩,⟨Z1500,Z3901,Z1500,Z1500⟩,(R u105 Z2101 105)⟩,⟨⟨Z336,(R u118 (R u116 Z2879 116) 118),Z336,Z336⟩,⟨Z1045,Z3514,Z1045,Z1045⟩,Z1588,Z2245⟩,⟨⟨Z547,(R u116 Z3093 116),Z547,Z547⟩,⟨Z1200,Z3649,Z1200,Z1200⟩,(R Z1789 u33 33),Z2354⟩⟩,⟨⟨⟨Z159,(R u49 Z2532 49),Z159,Z159⟩,⟨Z741,Z3303,Z741,Z741⟩,⟨Z1407,Z3827,Z1407,Z1407⟩,Z1994⟩,⟨⟨Z270,(R u118 (R Z2783 u114 114) 118),Z270,Z270⟩,⟨(R (R Z933 u81 81) u114 114),Z3415,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1520,(R u105 Z2144 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z2984,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1083,Z3542,Z1083,Z1083⟩,(R (R Z1629 u16 16) u64 64),Z2268⟩,⟨⟨Z579,(R Z3131 u57 57),Z579,Z579⟩,⟨Z1244,Z3677,Z1244,Z1244⟩,(R (R Z1841 u40 40) u52 52),Z2375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2382,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z587 u16 16),Z3145,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u25 Z1256 25),Z3686,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R u116 Z1847 116)⟩,⟨⟨Z172,(R u49 Z2588 49),Z172,Z172⟩,⟨(R Z746 u16 16),Z3308,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1412,Z3832,Z1412,Z1412⟩,(R Z1999 u40 40)⟩,⟨⟨Z282,Z2790,Z282,Z282⟩,⟨Z943,Z3424,Z943,Z943⟩,Z1529,(R u105 Z2150 105)⟩,⟨⟨(R u80 Z381 80),(R (R Z2994 u114 114) u121 121),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1101,Z3559,Z1101,Z1101⟩,(R u80 Z1638 80),Z2274⟩⟩,⟨⟨⟨Z61,Z2403,Z61,Z61⟩,⟨Z633,Z3191,Z633,Z633⟩,⟨(R u25 Z1296 25),Z3725,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1891⟩,⟨⟨Z188,(R u116 Z2660 116),Z188,Z188⟩,⟨(R u80 Z805 80),Z3325,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1439,Z3861,Z1439,Z1439⟩,Z2027⟩,⟨⟨Z300,Z2815,Z300,Z300⟩,⟨Z972,Z3449,Z972,Z972⟩,Z1549,(R u105 Z2198 105)⟩,⟨⟨Z478,Z3030,Z478,Z478⟩,⟨Z1148,Z3594,Z1148,Z1148⟩,Z1728,(R u105 Z2308 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2427,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z671,(R Z3232 u64 64),Z671,Z671⟩,⟨(R u25 Z1344 25),Z3755,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1933⟩,⟨⟨(R u65 Z221 65),(R u49 Z2694 49),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z821 80),Z3347,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u25 Z1466 25),Z3878,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2072⟩,⟨⟨Z320,Z2834,Z320,Z320⟩,⟨(R u116 Z1022 116),Z3495,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1569,Z2234⟩,⟨⟨Z521,(R (R Z3074 u52 52) u64 64),Z521,Z521⟩,⟨Z1183,Z3617,Z1183,Z1183⟩,Z1770,Z2340⟩⟩,⟨⟨⟨Z148,(R u80 Z2477 80),Z148,Z148⟩,⟨(R u80 Z699 80),Z3291,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u89 Z1383 89),Z3776,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1965⟩,⟨⟨Z258,(R u118 Z2763 118),Z258,Z258⟩,⟨Z901,Z3385,Z901,Z901⟩,⟨Z1509,Z3908,Z1509,Z1509⟩,(R u41 Z2118 41)⟩,⟨⟨Z344,Z2959,Z344,Z344⟩,⟨Z1056,Z3524,Z1056,Z1056⟩,Z1596,Z2257⟩,⟨⟨(R Z560 u73 73),Z3105,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1232,Z3656,Z1232,Z1232⟩,Z1800,Z2364⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2387,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z591 u16 16),Z3158,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u89 Z1272 89),Z3701,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u116 Z1863 116)⟩,⟨⟨Z176,(R Z2600 u52 52),Z176,Z176⟩,⟨(R u80 Z751 80),Z3312,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1425,Z3847,Z1425,Z1425⟩,Z2012⟩,⟨⟨Z287,Z2794,Z287,Z287⟩,⟨Z953,Z3430,Z953,Z953⟩,Z1536,(R u41 Z2172 41)⟩,⟨⟨(R u80 Z393 80),Z3005,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R (R Z1117 u24 24) u54 54),Z3568,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,(R u80 Z1646 80),(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2412,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z640 u9 9),(R u118 Z3201 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1315 89),Z3733,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1897 u33 33)⟩,⟨⟨Z194,(R u116 Z2664 116),Z194,Z194⟩,⟨(R u80 Z809 80),Z3329,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1445,Z3865,Z1445,Z1445⟩,Z2058⟩,⟨⟨Z305,Z2819,Z305,Z305⟩,⟨Z989,Z3455,Z989,Z989⟩,Z1553,(R u105 Z2209 105)⟩,⟨⟨(R Z484 u9 9),Z3042,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1163,Z3601,Z1163,Z1163⟩,(R Z1735 u33 33),(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2435,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z679,(R Z3236 u64 64),Z679,Z679⟩,⟨(R u25 Z1354 25),Z3759,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨(R u65 Z233 65),(R Z2705 u54 54),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u80 Z825 80),Z3355,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u89 Z1484 89),Z3882,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2077⟩,⟨⟨Z329,(R (R (R (R Z2863 u24 24) u40 40) u52 52) u54 54),Z329,Z329⟩,⟨(R u116 Z1030 116),Z3503,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1573,Z2238⟩,⟨⟨Z531,(R (R Z3078 u52 52) u64 64),Z531,Z531⟩,⟨Z1191,Z3632,Z1191,Z1191⟩,Z1774,Z2344⟩⟩,⟨⟨⟨Z152,(R u49 Z2491 49),Z152,Z152⟩,⟨Z724,Z3295,Z724,Z724⟩,⟨Z1400,Z3789,Z1400,Z1400⟩,(R u118 Z1969 118)⟩,⟨⟨Z262,(R u118 Z2770 118),Z262,Z262⟩,⟨(R Z906 u17 17),Z3393,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1513,Z3914,Z1513,Z1513⟩,(R u41 Z2122 41)⟩,⟨⟨Z348,Z2963,Z348,Z348⟩,⟨(R Z1068 u17 17),Z3530,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1600,Z2261⟩,⟨⟨Z565,Z3113,Z565,Z565⟩,⟨Z1236,Z3666,Z1236,Z1236⟩,(R Z1815 u97 97),Z2368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2391,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z615,(R (R Z3179 u54 54) u64 64),Z615,Z615⟩,⟨Z1288,Z3708,Z1288,Z1288⟩,Z1874⟩,⟨⟨Z180,(R u116 (R u113 Z2605 113) 116),Z180,Z180⟩,⟨(R u80 Z755 80),Z3317,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1430,Z3852,Z1430,Z1430⟩,Z2018⟩,⟨⟨Z291,Z2801,Z291,Z291⟩,⟨(R Z958 u17 17),Z3436,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1540,(R u41 Z2181 41)⟩,⟨⟨Z402,Z3016,Z402,Z402⟩,⟨(R (R Z1121 u24 24) u54 54),Z3575,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,(R u80 Z1652 80),(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2416,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z647,Z3222,Z647,Z647⟩,⟨(R u89 Z1320 89),Z3741,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1907⟩,⟨⟨(R u1 Z201 1),(R u116 Z2674 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z813 80),Z3333,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u25 Z1452 25),Z3870,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2063⟩,⟨⟨Z309,Z2823,Z309,Z309⟩,⟨(R Z1010 u24 24),Z3462,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1558,Z2221⟩,⟨⟨(R Z507 u73 73),(R Z3049 u121 121),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1167,Z3609,Z1167,Z1167⟩,Z1751,Z2326⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2458 u16 16) u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z689,Z3253,Z689,Z689⟩,⟨Z1366,Z3763,Z1366,Z1366⟩,(R u118 Z1953 118)⟩,⟨⟨Z244,(R u118 (R u113 Z2714 113) 118),Z244,Z244⟩,⟨(R u80 Z829 80),Z3366,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u89 Z1491 89),Z3896,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u41 Z2086 41)⟩,⟨⟨Z333,(R u118 (R u116 Z2867 116) 118),Z333,Z333⟩,⟨Z1036,Z3509,Z1036,Z1036⟩,Z1584,Z2242⟩,⟨⟨Z543,(R u116 Z3086 116),Z543,Z543⟩,⟨Z1197,Z3641,Z1197,Z1197⟩,Z1784,Z2348⟩⟩,⟨⟨⟨Z156,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z156,Z156⟩,⟨Z738,Z3299,Z738,Z738⟩,⟨Z1404,Z3823,Z1404,Z1404⟩,Z1991⟩,⟨⟨Z266,(R u118 Z2780 118),Z266,Z266⟩,⟨Z921,Z3399,Z921,Z921⟩,Z1517,(R u41 Z2126 41)⟩,⟨⟨Z353,(R Z2968 u57 57),Z353,Z353⟩,⟨Z1077,Z3536,Z1077,Z1077⟩,Z1607,Z2265⟩,⟨⟨Z573,Z3120,Z573,Z573⟩,⟨Z1241,Z3672,Z1241,Z1241⟩,Z1833,Z2372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z622,(R Z3183 u54 54),Z622,Z622⟩,⟨(R u25 Z1292 25),Z3719,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1881⟩,⟨⟨Z184,(R u113 Z2615 113),Z184,Z184⟩,⟨(R u80 Z759 80),Z3321,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1435,Z3856,Z1435,Z1435⟩,Z2022⟩,⟨⟨Z295,Z2805,Z295,Z295⟩,⟨Z968,Z3443,Z968,Z968⟩,Z1544,(R u41 Z2185 41)⟩,⟨⟨Z472,(R Z3020 u57 57),Z472,Z472⟩,⟨(R u118 Z1134 118),Z3581,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1724,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2423,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z658,Z3228,Z658,Z658⟩,⟨Z1340,Z3746,Z1340,Z1340⟩,(R Z1923 u97 97)⟩,⟨⟨(R u1 Z211 1),(R u116 (R Z2678 u114 114) 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z817 80),Z3340,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u25 Z1459 25),Z3874,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2067⟩,⟨⟨Z316,Z2830,Z316,Z316⟩,⟨(R (R Z1015 u24 24) u52 52),Z3467,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1562,Z2230⟩,⟨⟨Z517,Z3056,Z517,Z517⟩,⟨(R Z1171 u24 24),Z3613,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1761 u97 97) u114 114),Z2333⟩⟩,⟨⟨⟨Z139,(R u80 Z2465 80),Z139,Z139⟩,⟨(R Z693 u16 16),Z3260,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u89 Z1379 89),Z3769,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1959⟩,⟨⟨Z251,(R u113 Z2724 113),Z251,Z251⟩,⟨Z896,Z3373,Z896,Z896⟩,⟨Z1502,Z3902,Z1502,Z1502⟩,(R u105 Z2102 105)⟩,⟨⟨Z340,(R u118 Z2881 118),Z340,Z340⟩,⟨Z1046,Z3515,Z1046,Z1046⟩,Z1589,Z2247⟩,⟨⟨Z548,(R u116 Z3095 116),Z548,Z548⟩,⟨Z1228,Z3651,Z1228,Z1228⟩,(R Z1791 u33 33),Z2357⟩⟩,⟨⟨⟨Z160,(R (R Z2548 u52 52) u54 54),Z160,Z160⟩,⟨Z742,Z3304,Z742,Z742⟩,⟨Z1408,Z3828,Z1408,Z1408⟩,Z1995⟩,⟨⟨Z272,(R u118 (R Z2785 u114 114) 118),Z272,Z272⟩,⟨(R (R Z934 u81 81) u114 114),Z3417,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1521,(R u105 Z2146 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z2985,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1093 u81 81),Z3543,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2269⟩,⟨⟨Z580,Z3133,Z580,Z580⟩,⟨Z1246,Z3679,Z1246,Z1246⟩,(R Z1842 u52 52),Z2377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
