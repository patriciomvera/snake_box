import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s688615 : Store4 := (node (node (node (node (node (node (lf 34630798340) (lf 34291439291) (lf 34630798340) (lf 34630798340)) (node (lf 31050257063) (lf 201079) (lf 31050257063) (lf 31050257063)) (lf 17071673) (lf 66435797)) (node (node (lf 13766481744516) (lf 17345864257) (lf 13766481744516) (lf 13766481744516)) (lf 8468057615) (lf 14382045771) (lf 30722629)) (node (node (lf 27821153931) (lf 202021) (lf 27821153931) (lf 27821153931)) (lf 14970407) (lf 30253883085) (lf 16806894157)) (node (node (lf 49624725) (lf 206155) (lf 49624725) (lf 49624725)) (lf 8740173357) (lf 13042495049) (lf 16807938645))) (node (node (node (lf 51714693) (lf 17626208790748) (lf 51714693) (lf 51714693)) (node (lf 48583335) (lf 211325) (lf 48583335) (lf 48583335)) (lf 100933) (lf 17070595615)) (node (node (lf 53294731) (lf 34560402113) (lf 53294731) (lf 53294731)) (lf 23802501777) (lf 31595533963) (lf 126695)) (node (node (lf 18693983049736) (lf 211245) (lf 18693983049736) (lf 18693983049736)) (lf 64843415) (lf 32405562001) (lf 17074804303)) (node (node (lf 29972313743) (lf 205139) (lf 29972313743) (lf 29972313743)) (lf 50690741) (lf 33479307991) (lf 17077431895))) (node (node (node (lf 39657095) (lf 6886012574028586046) (lf 39657095) (lf 39657095)) (node (lf 10492234943714826) (lf 73744) (lf 10492234943714826) (lf 10492234943714826)) (lf 15696548432516) (lf 29987020447)) (node (node (lf 53811851) (lf 207763) (lf 53811851) (lf 53811851)) (lf 32397157009) (lf 14321218848908) (lf 60134057)) (node (node (lf 11422411269) (lf 220469) (lf 11422411269) (lf 11422411269)) (lf 31752761) (lf 30714437) (lf 32409231023)) (node (node (lf 84517) (lf 220075) (lf 84517) (lf 84517)) (lf 17062723119) (lf 6237280849678341146) (lf 13238136269760600))) (node (node (node (lf 19141125) (lf 17347443321) (lf 19141125) (lf 19141125)) (lf 10562739380963340) (lf 11964550665) (lf 34553051865)) (node (node (lf 4165213703) (lf 216337) (lf 4165213703) (lf 4165213703)) (lf 30702133) (lf 32136602319) (lf 6525512327493358634)) (node (node (lf 23360023) (lf 204101) (lf 23360023) (lf 23360023)) (lf 32275003) (lf 24948295) (lf 49421802604)) (node (node (lf 30781295237) (lf 216427) (lf 30781295237) (lf 30781295237)) (lf 34276212407) (lf 16802691669) (lf 17078482539)))) (node (node (node (node (lf 36244612) (lf 16809519709) (lf 36244612) (lf 36244612)) (node (lf 15829951401606) (lf 209271) (lf 15829951401606) (lf 15829951401606)) (lf 34544647869) (lf 13044069967)) (node (node (lf 19667467) (lf 34560932601) (lf 19667467) (lf 19667467)) (lf 10633247847107598) (lf 14381520395) (lf 125669)) (node (node (lf 23529857679) (lf 197927) (lf 23529857679) (lf 23529857679)) (lf 14437911) (lf 28105872017) (lf 16805841453)) (node (node (lf 58030733) (lf 215373) (lf 58030733) (lf 58030733)) (lf 16794286645) (lf 31765079) (lf 34022484709))) (node (node (node (lf 6907426824589445) (lf 17419646122172) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 48583305) (lf 217469) (lf 48583305) (lf 48583305)) (lf 13575162373) (lf 34284617435)) (node (node (lf 6044260875) (lf 34559345345) (lf 6044260875) (lf 6044260875)) (lf 25950510737) (lf 12502472261) (lf 64868007)) (node (node (lf 28089589385) (lf 219437) (lf 28089589385) (lf 28089589385)) (lf 17068599) (lf 46677) (lf 17074802223)) (node (node (lf 13078081645710) (lf 218455) (lf 13078081645710) (lf 13078081645710)) (lf 66421437) (lf 33477208777) (lf 13167217497123894))) (node (node (node (lf 52244103) (lf 6885977045520137278) (lf 52244103) (lf 52244103)) (node (lf 31586604683) (lf 89134) (lf 31586604683) (lf 31586604683)) (lf 10622373383) (lf 8952184269544606)) (node (node (lf 45425293) (lf 215971) (lf 45425293) (lf 45425293)) (lf 30261) (lf 106063) (lf 65376937)) (node (node (lf 55929493) (lf 203069) (lf 55929493) (lf 55929493)) (lf 33468804777) (lf 64336597) (lf 34288291535)) (node (node (lf 7124306437) (lf 202083) (lf 7124306437) (lf 7124306437)) (lf 17062196767) (lf 58046107) (lf 13238136269746232))) (node (node (node (lf 19157513) (lf 17347441265) (lf 19157513) (lf 19157513)) (lf 23264578189) (lf 22551818701832) (lf 17622443342032)) (node (node (lf 10615529999) (lf 205077) (lf 10615529999) (lf 10615529999)) (lf 49640117) (lf 32136601291) (lf 65918667)) (node (node (lf 45625) (lf 201031) (lf 45625) (lf 45625)) (lf 50166459) (lf 6165082517614136342) (lf 63299249)) (node (node (lf 7394316839) (lf 213361) (lf 7394316839) (lf 7394316839)) (lf 25684696735) (lf 34016180955) (lf 16809514555)))) (node (node (node (node (lf 18094597) (lf 17346902589) (lf 18094597) (lf 18094597)) (node (lf 10418427941898248) (lf 217465) (lf 10418427941898248) (lf 10418427941898248)) (lf 25953661617) (lf 17071128143)) (node (node (lf 37558923) (lf 34560930497) (lf 37558923) (lf 37558923)) (lf 32128196239) (lf 11618139153929738) (lf 64342693)) (node (node (lf 27824823947) (lf 208167) (lf 27824823947) (lf 27824823947)) (lf 48590503) (lf 30253882057) (lf 17075330667)) (node (node (lf 29577262220) (lf 210255) (lf 29577262220) (lf 29577262220)) (lf 11126791401141300) (lf 16263719497) (lf 34021427925))) (node (node (node (lf 18619911) (lf 17347436127) (lf 18619911) (lf 18619911)) (node (lf 6320051723) (lf 213375) (lf 6320051723) (lf 6320051723)) (lf 11406619797654020) (lf 30257557151)) (node (node (lf 10339228165) (lf 197891) (lf 10339228165) (lf 10339228165)) (lf 23801975441) (lf 11688645605233732) (lf 65392329)) (node (node (lf 28097979021) (lf 215343) (lf 28097979021) (lf 28097979021)) (lf 31748663) (lf 112341) (lf 34288819947)) (node (node (lf 15281266961550) (lf 203103) (lf 15281266961550) (lf 15281266961550)) (lf 66419373) (lf 112219) (lf 33485082295))) (node (node (node (lf 9802355207) (lf 34288287423) (lf 9802355207) (lf 9802355207)) (node (lf 8199099941) (lf 105550) (lf 8199099941) (lf 8199099941)) (lf 11477126250794502) (lf 25475673)) (node (node (lf 53811845) (lf 211867) (lf 53811845) (lf 53811845)) (lf 95925) (lf 12771429903) (lf 17073360179368)) (node (node (lf 9787172571328006) (lf 209815) (lf 9787172571328006) (lf 9787172571328006)) (lf 33470902953) (lf 64334533) (lf 8953355324476590)) (node (node (lf 13567805957) (lf 212325) (lf 13567805957) (lf 13567805957)) (lf 17062190623) (lf 65910475) (lf 65400537))) (node (node (node (lf 22720877189) (lf 17347437121) (lf 22720877189) (lf 22720877189)) (lf 12117892221068) (lf 29178039945) (lf 54885)) (node (node (lf 6316367367) (lf 200983) (lf 6316367367) (lf 6316367367)) (lf 49638053) (lf 32132402831) (lf 16806894187)) (node (node (lf 19390987253258) (lf 209223) (lf 19390987253258) (lf 19390987253258)) (lf 50165419) (lf 56995479) (lf 63283889)) (node (node (lf 13835193863) (lf 219505) (lf 13835193863) (lf 13835193863)) (lf 34275684015) (lf 30257031885) (lf 13308367840261178)))) (node (node (node (node (lf 39129733) (lf 6849983639568037948) (lf 39129733) (lf 39129733)) (node (lf 20348492073992) (lf 201607) (lf 20348492073992) (lf 20348492073992)) (lf 17618139969720) (lf 12774579743)) (node (node (lf 40705675) (lf 34560406257) (lf 40705675) (lf 40705675)) (lf 8386960926004366) (lf 29447526027) (lf 31247911)) (node (node (lf 7259957204161670) (lf 220457) (lf 7259957204161670) (lf 7259957204161670)) (lf 50163351) (lf 32401365649) (lf 15195754031)) (node (node (lf 12758824463) (lf 221519) (lf 12758824463) (lf 12758824463)) (lf 34007775931) (lf 25473609) (lf 17075373451444))) (node (node (node (lf 37556871) (lf 17077943871) (lf 37556871) (lf 37556871)) (node (lf 7931188747) (lf 221567) (lf 7931188747) (lf 7931188747)) (lf 30791801541) (lf 34284091087)) (node (node (lf 38083211) (lf 201987) (lf 38083211) (lf 38083211)) (lf 32392960657) (lf 27567950477) (lf 63294153)) (node (node (lf 14317311564940) (lf 202035) (lf 14317311564940) (lf 14317311564940)) (lf 16255314473) (lf 23374405) (lf 32409243343)) (node (node (lf 25461279) (lf 213345) (lf 25461279) (lf 25461279)) (lf 17062723131) (lf 24950347) (lf 17075642412214))) (node (node (node (lf 4461061) (lf 9024756338244798) (lf 4461061) (lf 4461061)) (node (lf 8199096845) (lf 129148) (lf 8199096845) (lf 8199096845)) (lf 31060762311) (lf 30257558225)) (node (node (lf 73231) (lf 204047) (lf 73231) (lf 73231)) (lf 16020021) (lf 11759150042745870) (lf 32299627)) (node (node (lf 28770381446) (lf 217409) (lf 28770381446) (lf 28770381446)) (lf 17068248623272) (lf 110167) (lf 8953285932850350)) (node (node (lf 23264053893) (lf 214375) (lf 23264053893) (lf 23264053893)) (lf 25954186911) (lf 13043545677) (lf 67498681))) (node (node (node (lf 11564235426948) (lf 17346916929) (lf 11564235426948) (lf 11564235426948)) (lf 89647) (lf 56988297) (lf 120551)) (node (node (lf 4866634042318787590) (lf 203035) (lf 4866634042318787590) (lf 4866634042318787590)) (lf 64318117) (lf 8388202044427406) (lf 14657821229)) (node (node (lf 57489035) (lf 216393) (lf 57489035) (lf 57489035)) (lf 65894059) (lf 56462999) (lf 16808995413)) (node (node (lf 10351222039006726) (lf 205173) (lf 10351222039006726) (lf 10351222039006726)) (lf 8950050334534830) (lf 59095757) (lf 34023003867))))) (node (node (node (node (node (lf 69253) (lf 17351058240698) (lf 69253) (lf 69253)) (node (lf 24607805063) (lf 202103) (lf 24607805063) (lf 24607805063)) (lf 17070649) (lf 66435789)) (node (node (lf 71179) (lf 17343758913) (lf 71179) (lf 71179)) (lf 10633247847109670) (lf 10623424011) (lf 30722597)) (node (node (lf 21378702983) (lf 204069) (lf 21378702983) (lf 21378702983)) (lf 31224375) (lf 32401366733) (lf 16806894125)) (node (node (lf 49624717) (lf 209227) (lf 49624717) (lf 49624717)) (lf 16794286651) (lf 25473623) (lf 16807938613))) (node (node (node (lf 43330181) (lf 17626208790716) (lf 43330181) (lf 43330181)) (node (lf 24874666633) (lf 212349) (lf 24874666633) (lf 24874666633)) (lf 11428729413) (lf 6308423718491692062)) (node (node (lf 53302923) (lf 34560393921) (lf 53302923) (lf 53302923)) (lf 25950510761) (lf 16109670602378) (lf 118439)) (node (node (lf 23794622093) (lf 212269) (lf 23794622093) (lf 23794622093)) (lf 8668436978551958) (lf 8459670569720008) (lf 17074804271)) (node (node (lf 29980704411) (lf 206163) (lf 29980704411) (lf 29980704411)) (lf 34007775925) (lf 33477209801) (lf 17077431863))) (node (node (node (lf 43851399) (lf 6886012574028577854) (lf 43851399) (lf 43851399)) (node (lf 25144679083) (lf 80926) (lf 25144679083) (lf 25144679083)) (lf 101959) (lf 34284088991)) (node (node (lf 38083205) (lf 208131) (lf 38083205) (lf 38083205)) (lf 8457467243092136) (lf 15146256012428) (lf 65397449)) (node (node (lf 18977863510532) (lf 214327) (lf 18977863510532) (lf 18977863510532)) (lf 31748649) (lf 22317589) (lf 34288293583)) (node (node (lf 7125357093) (lf 221537) (lf 7125357093) (lf 7125357093)) (lf 17062723103) (lf 58571483) (lf 13238136269760568))) (node (node (node (lf 10756617) (lf 17347443313) (lf 10756617) (lf 10756617)) (lf 10562741395018764) (lf 22551818701892) (lf 34553051857)) (node (node (lf 6312697351) (lf 218385) (lf 6312697351) (lf 6312697351)) (lf 13912597) (lf 32132931215) (lf 65920747)) (node (node (lf 23341577) (lf 206149) (lf 23341577) (lf 23341577)) (lf 16545323) (lf 24948247) (lf 25305976986732)) (node (node (lf 15692244011652) (lf 203119) (lf 15692244011652) (lf 15692244011652)) (lf 25954180767) (lf 16802691661) (lf 17078482523)))) (node (node (node (node (lf 68101) (lf 16809519677) (lf 68101) (lf 68101)) (node (lf 15829952974470) (lf 213369) (lf 15829952974470) (lf 15829952974470)) (lf 25954185905) (lf 17071128155)) (node (node (lf 11279883) (lf 34560932577) (lf 11279883) (lf 11279883)) (lf 32128197295) (lf 14385192523) (lf 117445)) (node (node (lf 27824824975) (lf 200999) (lf 27824824975) (lf 27824824975)) (lf 31223335) (lf 32405562063) (lf 14656248365)) (node (node (lf 25273378956) (lf 216397) (lf 25273378956) (lf 25273378956)) (lf 16794286637) (lf 13042494025) (lf 34022484693))) (node (node (node (lf 69127) (lf 17626207205564) (lf 69127) (lf 69127)) (node (lf 6486041818646664) (lf 219517) (lf 6486041818646664) (lf 6486041818646664)) (lf 11428727301) (lf 30257559199)) (node (node (lf 10339228171) (lf 34557248193) (lf 10339228171) (lf 10339228171)) (lf 32397157039) (lf 10354461197) (lf 65397479)) (node (node (lf 28097979023) (lf 220461) (lf 28097979023) (lf 28097979023)) (lf 16257413687) (lf 46679) (lf 14925209135)) (node (node (lf 15277104901262) (lf 212315) (lf 15277104901262) (lf 15277104901262)) (lf 49638061) (lf 33479307977) (lf 13167629813984310))) (node (node (node (lf 70153) (lf 34560925407) (lf 70153) (lf 70153)) (node (lf 16105367230090) (lf 98368) (lf 16105367230090) (lf 16105367230090)) (lf 13847269959) (lf 115297)) (node (node (lf 53813901) (lf 218023) (lf 53813901) (lf 53813901)) (lf 30263) (lf 12771432007) (lf 17074702895304)) (node (node (lf 28501420676) (lf 207165) (lf 28501420676) (lf 28501420676)) (lf 25952610985) (lf 56994453) (lf 32138698415)) (node (node (lf 13569905189) (lf 204131) (lf 13569905189) (lf 13569905189)) (lf 8470158879) (lf 58570443) (lf 13238136269221944))) (node (node (node (lf 22720877191) (lf 17347441249) (lf 22720877191) (lf 22720877191)) (lf 25412589197) (lf 22551818700808) (lf 17622443339984)) (node (node (lf 6316367371) (lf 206101) (lf 6316367371) (lf 6316367371)) (lf 48589477) (lf 29984921231) (lf 65918635)) (node (node (lf 9857679020795912) (lf 202055) (lf 9857679020795912) (lf 9857679020795912)) (lf 49641131) (lf 58569431) (lf 34557255377)) (node (node (lf 6319001095) (lf 215409) (lf 6319001095) (lf 6319001095)) (lf 34275686063) (lf 59095771) (lf 17077950043)))) (node (node (node (node (lf 18098693) (lf 16807934525) (lf 18098693) (lf 18098693)) (node (lf 20348492074020) (lf 221561) (lf 20348492074020) (lf 20348492074020)) (lf 34544646833) (lf 13044063775)) (node (node (lf 40704651) (lf 34560926433) (lf 40704651) (lf 40704651)) (lf 6697148857535630) (lf 29448051403) (lf 118375)) (node (node (lf 23529856647) (lf 213289) (lf 23529856647) (lf 23529856647)) (lf 48590487) (lf 28105347729) (lf 15195756111)) (node (node (lf 29577259148) (lf 213327) (lf 29577259148) (lf 29577259148)) (lf 11126790997698604) (lf 23374409) (lf 34021427893))) (node (node (node (lf 10235399) (lf 17347427903) (lf 10235399) (lf 10235399)) (node (lf 14373640747) (lf 215423) (lf 14373640747) (lf 14373640747)) (lf 11406619798702596) (lf 34284617423)) (node (node (lf 10346570253) (lf 199555) (lf 10346570253) (lf 10346570253)) (lf 32392960681) (lf 11688643591178252) (lf 65392297)) (node (node (lf 28097979017) (lf 220463) (lf 28097979017) (lf 28097979017)) (lf 17068597) (lf 112343) (lf 32409245391)) (node (node (lf 15889) (lf 206175) (lf 15889) (lf 15889)) (lf 8879681321920684) (lf 24951387) (lf 33485074103))) (node (node (node (lf 10752519) (lf 9024756340350174) (lf 10752519) (lf 10752519)) (node (lf 6051088909) (lf 114784) (lf 6051088909) (lf 6051088909)) (lf 28911178439) (lf 12393708112099416)) (node (node (lf 27560057477) (lf 203021) (lf 27560057477) (lf 27560057477)) (lf 95927) (lf 14923111951) (lf 17074702880936)) (node (node (lf 24603602567) (lf 211265) (lf 24603602567) (lf 24603602567)) (lf 13219017615528) (lf 55937685) (lf 8460704723606702)) (node (node (lf 10280715587439108) (lf 214373) (lf 10280715587439108) (lf 10280715587439108)) (lf 5733016363415923742) (lf 57513627) (lf 65399513))) (node (node (node (lf 27015844485) (lf 17347428929) (lf 27015844485) (lf 27015844485)) (lf 12942929384588) (lf 52792969) (lf 47540915300)) (node (node (lf 10615528967) (lf 205079) (lf 10615528967) (lf 10615528967)) (lf 49638037) (lf 32136601231) (lf 15195231821)) (node (node (lf 41760395) (lf 211273) (lf 41760395) (lf 41760395)) (lf 50165403) (lf 58568391) (lf 17624595013808)) (node (node (lf 13838868007) (lf 221553) (lf 13838868007) (lf 13838868007)) (lf 34275683999) (lf 34016180949) (lf 34291971819)))) (node (node (node (node (lf 43324037) (lf 6849877879488034876) (lf 43324037) (lf 43324037)) (node (lf 20348492072968) (lf 203131) (lf 20348492072968) (lf 20348492072968)) (lf 17618139969712) (lf 17070599759)) (node (node (lf 44899979) (lf 34560406241) (lf 44899979) (lf 44899979)) (lf 8386960926002318) (lf 31595009675) (lf 27037223)) (node (node (lf 7259959083209862) (lf 203051) (lf 7259959083209862) (lf 7259959083209862)) (lf 64847543) (lf 32405562057) (lf 17075330639)) (node (node (lf 5155429569463331854) (lf 197971) (lf 5155429569463331854) (lf 5155429569463331854)) (lf 49641133) (lf 31769177) (lf 17350251358388))) (node (node (node (lf 39654023) (lf 17076895295) (lf 39654023) (lf 39654023)) (node (lf 14376787499) (lf 199041) (lf 14376787499) (lf 14376787499)) (lf 28642216581) (lf 29988069023)) (node (node (lf 23257750155) (lf 204035) (lf 23257750155) (lf 23257750155)) (lf 25950507665) (lf 29715961485) (lf 63294121)) (node (node (lf 14317311564936) (lf 205107) (lf 14317311564936) (lf 14317311564936)) (lf 31748661) (lf 30716501) (lf 32409243311)) (node (node (lf 33297) (lf 215393) (lf 33297) (lf 33297)) (lf 8740695599) (lf 32292443) (lf 17487959272630))) (node (node (node (lf 5507387909) (lf 9024755801373886) (lf 5507387909) (lf 5507387909)) (node (lf 14645746213) (lf 130174) (lf 14645746213) (lf 14645746213)) (lf 15834254773894) (lf 34553052889)) (node (node (lf 4165213707) (lf 211217) (lf 4165213707) (lf 4165213707)) (lf 14969381) (lf 11759152057324558) (lf 32298571)) (node (node (lf 29207) (lf 220481) (lf 29207) (lf 29207)) (lf 95803) (lf 24949335) (lf 123505)) (node (node (lf 30781297317) (lf 219495) (lf 30781297317) (lf 30781297317)) (lf 34276212411) (lf 16802691675) (lf 65385145))) (node (node (node (lf 13763258682500) (lf 17346912865) (lf 13763258682500) (lf 13763258682500)) (lf 8468059687) (lf 7614145052117128) (lf 61459684)) (node (node (lf 4866635143709463558) (lf 220447) (lf 4866635143709463558) (lf 4866635143709463558)) (lf 64318101) (lf 8389164252632206) (lf 16806894181)) (node (node (lf 25140475531) (lf 221513) (lf 25140475531) (lf 25140475531)) (lf 65894043) (lf 64859799) (lf 16808995381)) (node (node (lf 10351222040579590) (lf 207221) (lf 10351222040579590) (lf 10351222040579590)) (lf 8949980942916766) (lf 66437853) (lf 34023003835))))) (node (node (node (node (node (lf 71301) (lf 17488497194170) (lf 71301) (lf 71301)) (node (lf 31052357287) (lf 203659) (lf 31052357287) (lf 31052357287)) (lf 11267803901884472) (lf 8881884648548556)) (node (node (lf 3938827) (lf 6922076486967017536) (lf 3938827) (lf 3938827)) (lf 10633245832530958) (lf 14385191499) (lf 26511909)) (node (node (lf 23526186631) (lf 207141) (lf 23526186631) (lf 23526186631)) (lf 16543271) (lf 28105874065) (lf 15195216429)) (node (node (lf 58013325) (lf 211277) (lf 58013325) (lf 58013325)) (lf 16793237037) (lf 16263720521) (lf 13096848483985460))) (node (node (node (lf 51718789) (lf 9024618900863164) (lf 51718789) (lf 51718789)) (node (lf 44386953) (lf 213919) (lf 44386953) (lf 44386953)) (lf 13576213061) (lf 6309479319045975070)) (node (node (lf 7118946179815563) (lf 34559353569) (lf 7118946179815563) (lf 7118946179815563)) (lf 23802499729) (lf 16109671126666) (lf 62770855)) (node (node (lf 28089589389) (lf 215341) (lf 28089589389) (lf 28089589389)) (lf 94777) (lf 8458639374389392) (lf 14926257711)) (node (node (lf 29972311695) (lf 209235) (lf 29972311695) (lf 29972311695)) (lf 50690733) (lf 30255983305) (lf 16271593047))) (node (node (node (lf 52240007) (lf 6886012574026480702) (lf 52240007) (lf 52240007)) (node (lf 23533541003) (lf 86056) (lf 23533541003) (lf 23533541003)) (lf 11697689159) (lf 34284084895)) (node (node (lf 23257750149) (lf 209815) (lf 23257750149) (lf 23257750149)) (lf 8456436047761552) (lf 15145852569740) (lf 65397417)) (node (node (lf 47524485) (lf 212283) (lf 47524485) (lf 47524485)) (lf 25952612009) (lf 58045141) (lf 34288293551)) (node (node (lf 6050564613) (lf 197987) (lf 6050564613) (lf 6050564613)) (lf 8471207455) (lf 58046155) (lf 6777925770117427256))) (node (node (node (lf 19145225) (lf 17347443297) (lf 19145225) (lf 19145225)) (lf 5408123594249619468) (lf 11546531175368712) (lf 15491736383696)) (node (node (lf 10607664647) (lf 220433) (lf 10607664647) (lf 10607664647)) (lf 30698021) (lf 32132404935) (lf 62772939)) (node (node (lf 29193) (lf 209221) (lf 29193) (lf 29193)) (lf 32273963) (lf 31239751) (lf 49425736302)) (node (node (lf 15692245060228) (lf 205711) (lf 15692245060228) (lf 15692245060228)) (lf 34276212399) (lf 16801638989) (lf 17078482491)))) (node (node (node (node (lf 9703941) (lf 16809507389) (lf 9703941) (lf 9703941)) (node (lf 86569) (lf 214393) (lf 86569) (lf 86569)) (lf 34544647865) (lf 13044067919)) (node (node (lf 19668491) (lf 34560932545) (lf 19668491) (lf 19668491)) (lf 32124526223) (lf 14385190411) (lf 117413)) (node (node (lf 27829019279) (lf 204071) (lf 27829019279) (lf 27829019279)) (lf 5588619561984085014) (lf 30253883025) (lf 16805829165)) (node (node (lf 29568346252) (lf 218445) (lf 29568346252) (lf 29568346252)) (lf 16793233965) (lf 16265818709) (lf 34022484661))) (node (node (node (lf 18616839) (lf 130687) (lf 18616839) (lf 18616839)) (node (lf 87595) (lf 210303) (lf 87595) (lf 87595)) (lf 13576210949) (lf 30257557199)) (node (node (lf 10346568203) (lf 9059872261923040) (lf 10346568203) (lf 10346568203)) (lf 32392961681) (lf 12502472205) (lf 63295177)) (node (node (lf 23794621065) (lf 210223) (lf 23794621065) (lf 23794621065)) (lf 14970409) (lf 45389229140) (lf 17074789935)) (node (node (lf 15281266963606) (lf 217435) (lf 15281266963606) (lf 15281266963606)) (lf 34006723245) (lf 17072551996628) (lf 34290921175))) (node (node (node (lf 4461063) (lf 34560925375) (lf 4461063) (lf 4461063)) (node (lf 16105367754378) (lf 102472) (lf 16105367754378) (lf 16105367754378)) (lf 13843598855) (lf 25476701)) (node (node (lf 27560059533) (lf 222127) (lf 27560059533) (lf 27560059533)) (lf 41085856820) (lf 12771431951) (lf 17074702895272)) (node (node (lf 77335) (lf 201023) (lf 77335) (lf 77335)) (lf 33470902965) (lf 64338645) (lf 34288279215)) (node (node (lf 13566757381) (lf 207203) (lf 13566757381) (lf 13566757381)) (lf 17062194735) (lf 65912539) (lf 65400565))) (node (node (node (lf 27015844487) (lf 17347441217) (lf 27015844487) (lf 27015844487)) (lf 6626779844921484) (lf 52793029) (lf 17622442815696)) (node (node (lf 10611334667) (lf 208149) (lf 10611334667) (lf 10611334667)) (lf 48589461) (lf 32132404879) (lf 61707947)) (node (node (lf 79387) (lf 204103) (lf 79387) (lf 79387)) (lf 49641115) (lf 56995527) (lf 32409232049)) (node (node (lf 13836767783) (lf 216433) (lf 13836767783) (lf 13836767783)) (lf 34275686047) (lf 58046157) (lf 16536876603)))) (node (node (node (node (lf 18106885) (lf 6849983639570143324) (lf 18106885) (lf 18106885)) (node (lf 20346478020616) (lf 199555) (lf 20346478020616) (lf 20346478020616)) (lf 13288409755824) (lf 17071128095)) (node (node (lf 44898955) (lf 34560926401) (lf 44898955) (lf 44898955)) (lf 8386960926004390) (lf 31595535051) (lf 31252071)) (node (node (lf 27824823943) (lf 214313) (lf 27824823943) (lf 27824823943)) (lf 64844471) (lf 32405562061) (lf 15195756079)) (node (node (lf 81439) (lf 216399) (lf 81439) (lf 81439)) (lf 25953662637) (lf 31765077) (lf 34021419701))) (node (node (node (lf 18632199) (lf 17077956207) (lf 18632199) (lf 18632199)) (node (lf 7930664459) (lf 217471) (lf 7930664459) (lf 7930664459)) (lf 28642218693) (lf 30257553055)) (node (node (lf 10346568197) (lf 199939) (lf 10346568197) (lf 10346568197)) (lf 25950509713) (lf 11688645605233676) (lf 60658345)) (node (node (lf 12114126772360) (lf 197939) (lf 12114126772360) (lf 12114126772360)) (lf 16257413685) (lf 57257172) (lf 32409245359)) (node (node (lf 33311) (lf 207763) (lf 33311) (lf 33311)) (lf 97855) (lf 24426059) (lf 34290388695))) (node (node (node (lf 19141127) (lf 9024756340350142) (lf 19141127) (lf 19141127)) (node (lf 14641550885) (lf 122992) (lf 14641550885) (lf 14641550885)) (lf 31058662087) (lf 30257560281)) (node (node (lf 53828237) (lf 200975) (lf 53828237) (lf 53828237)) (lf 48852148) (lf 11759152057324614) (lf 17074702356648)) (node (node (lf 28898569863) (lf 213313) (lf 28898569863) (lf 28898569863)) (lf 17068248624308) (lf 64334485) (lf 8953355324464302)) (node (node (lf 10280715588487684) (lf 221541) (lf 10280715588487684) (lf 10280715588487684)) (lf 5733016294024305694) (lf 65910427) (lf 65399481))) (node (node (node (lf 27022135941) (lf 17346916977) (lf 27022135941) (lf 27022135941)) (lf 12942525941900) (lf 52791945) (lf 118501)) (node (node (lf 10615537167) (lf 206103) (lf 10615537167) (lf 10615537167)) (lf 64322229) (lf 8389164252632262) (lf 16805844557)) (node (node (lf 49102491) (lf 213321) (lf 49102491) (lf 49102491)) (lf 65896123) (lf 64863959) (lf 125557)) (node (node (lf 13836766727) (lf 199029) (lf 13836766727) (lf 13836766727)) (lf 34275679903) (lf 59095765) (lf 34291971803)))) (node (node (node (node (lf 51712645) (lf 6849983638762731580) (lf 51712645) (lf 51712645)) (node (lf 22726658697) (lf 207227) (lf 22726658697) (lf 22726658697)) (lf 17618139967664) (lf 12773531167)) (node (node (lf 53288587) (lf 34560406209) (lf 53288587) (lf 53288587)) (lf 23802501801) (lf 31598681803) (lf 12604128897043494)) (node (node (lf 74257) (lf 207147) (lf 74257) (lf 74257)) (lf 48058007) (lf 30253879953) (lf 17075330607)) (node (node (lf 21381328527) (lf 200019) (lf 21381328527) (lf 21381328527)) (lf 66419387) (lf 31765065) (lf 126583))) (node (node (node (lf 43848327) (lf 17074798143) (lf 43848327) (lf 43848327)) (node (lf 14373639691) (lf 201089) (lf 14373639691) (lf 14373639691)) (lf 15695473642116) (lf 34284091039)) (node (node (lf 27552717451) (lf 205711) (lf 27552717451) (lf 27552717451)) (lf 32397157033) (lf 15146256012484) (lf 65391305)) (node (node (lf 14317311563912) (lf 207155) (lf 14317311563912) (lf 14317311563912)) (lf 17068585) (lf 24422981) (lf 34288819919)) (node (node (lf 49681) (lf 217441) (lf 49681) (lf 49681)) (lf 17062723127) (lf 32290379) (lf 127609))) (node (node (node (lf 9802355205) (lf 8989227831901374) (lf 9802355205) (lf 9802355205)) (lf 10559440846080012) (lf 102985) (lf 34553052881)) (node (node (lf 6312697355) (lf 213265) (lf 6312697355) (lf 6312697355)) (lf 30700085) (lf 11759152057322510) (lf 32298539)) (node (node (lf 14953993) (lf 222127) (lf 14953993) (lf 14953993)) (lf 16546363) (lf 23375431) (lf 25305976986732)) (node (node (lf 24338844293) (lf 210283) (lf 24338844293) (lf 24338844293)) (lf 25954184879) (lf 16801642061) (lf 9024343486083256))) (node (node (node (lf 13766479907972) (lf 17346912833) (lf 13766479907972) (lf 13766479907972)) (lf 6319525391) (lf 104011) (lf 117349)) (node (node (lf 21378702987) (lf 198949) (lf 21378702987) (lf 21378702987)) (lf 8597930794895508) (lf 8389164252630158) (lf 15195228749)) (node (node (lf 15005851924106) (lf 203083) (lf 15005851924106) (lf 15005851924106)) (lf 8809175004828826) (lf 8670640305179798) (lf 16271067733)) (node (node (lf 24607806119) (lf 209269) (lf 24607806119) (lf 24607806119)) (lf 98881) (lf 34015128269) (lf 34022995643))))) (node (node (node (node (node (lf 71303) (lf 129661) (lf 71303) (lf 71303)) (node (lf 31050256007) (lf 207223) (lf 31050256007) (lf 31050256007)) (lf 25954187953) (lf 114271)) (node (node (lf 11278859) (lf 6922076348991193152) (lf 11278859) (lf 11278859)) (lf 10633247847109646) (lf 12234036747) (lf 12533622444951588)) (node (node (lf 27821153927) (lf 208165) (lf 27821153927) (lf 27821153927)) (lf 31227447) (lf 30253883081) (lf 16805841485)) (node (node (lf 58030747) (lf 212301) (lf 58030747) (lf 58030747)) (lf 8740170285) (lf 23375433) (lf 13097123361892404))) (node (node (node (lf 51726981) (lf 17626208778428) (lf 51726981) (lf 51726981)) (node (lf 46486153) (lf 215421) (lf 46486153) (lf 46486153)) (lf 10353936901) (lf 30257559247)) (node (node (lf 72205) (lf 34559353537) (lf 72205) (lf 72205)) (lf 32392961705) (lf 105037) (lf 64868039)) (node (node (lf 23794622089) (lf 216365) (lf 23794622089) (lf 23794622089)) (lf 8739122729) (lf 44629) (lf 17074802255)) (node (node (lf 29980704407) (lf 210263) (lf 29980704407) (lf 29980704407)) (lf 34007775917) (lf 33479307989) (lf 17076899415))) (node (node (node (lf 43855495) (lf 6886012573489609790) (lf 43855495) (lf 43855495)) (node (lf 31587130027) (lf 88108) (lf 31587130027) (lf 31587130027)) (lf 13845172807) (lf 8952253661162702)) (node (node (lf 27552717445) (lf 213919) (lf 27552717445) (lf 27552717445)) (lf 28213) (lf 15146256009356) (lf 63279785)) (node (node (lf 55913093) (lf 198973) (lf 55913093) (lf 55913093)) (lf 33470902967) (lf 56994501) (lf 32139746991)) (node (node (lf 13567808037) (lf 200035) (lf 13567808037) (lf 13567808037)) (lf 17062196783) (lf 65911515) (lf 13237654830231608))) (node (node (node (lf 9808650761) (lf 17347443265) (lf 9808650761) (lf 9808650761)) (lf 10562741395015692) (lf 22549804648456) (lf 17622443342040)) (node (node (lf 10611335695) (lf 198933) (lf 10611335695) (lf 10611335695)) (lf 5552520258781464596) (lf 27836386959) (lf 62772907)) (node (node (lf 45577) (lf 197959) (lf 45577) (lf 45577)) (lf 5660817894048289818) (lf 22842903) (lf 49425736300)) (node (node (lf 85543) (lf 211313) (lf 85543) (lf 85543)) (lf 34276212383) (lf 30257034957) (lf 16809514587)))) (node (node (node (node (lf 9705989) (lf 17346914909) (lf 9705989) (lf 9705989)) (node (lf 7661178405) (lf 215971) (lf 7661178405) (lf 7661178405)) (lf 34544647857) (lf 17071128151)) (node (node (lf 19682827) (lf 34560930529) (lf 19682827) (lf 19682827)) (lf 32123999911) (lf 11618139153405450) (lf 64342725)) (node (node (lf 23529856651) (lf 207143) (lf 23529856651) (lf 23529856651)) (lf 50164407) (lf 32401366673) (lf 122479)) (node (node (lf 29577262228) (lf 221517) (lf 29577262228) (lf 29577262228)) (lf 11122667829094444) (lf 25473621) (lf 33484548789))) (node (node (node (lf 10231303) (lf 17347440239) (lf 10231303) (lf 10231303)) (node (lf 7931189803) (lf 211867) (lf 7931189803) (lf 7931189803)) (lf 13578308101) (lf 34284617431)) (node (node (lf 6044260869) (lf 9059872261923008) (lf 6044260869) (lf 6044260869)) (lf 25950509737) (lf 12502469133) (lf 63295145)) (node (node (lf 28089588361) (lf 213295) (lf 28089588361) (lf 28089588361)) (lf 16255315497) (lf 110293) (lf 6597710727469374510)) (node (node (lf 15281266963598) (lf 201055) (lf 15281266963598) (lf 15281266963598)) (lf 66419381) (lf 17071611685064) (lf 34290921143))) (node (node (node (lf 5507387911) (lf 34291441343) (lf 5507387911) (lf 5507387911)) (node (lf 88621) (lf 104524) (lf 88621) (lf 88621)) (lf 11477126249221638) (lf 25476697)) (node (node (lf 45423237) (lf 210183) (lf 45423237) (lf 45423237)) (lf 93877) (lf 14923112007) (lf 16523604365480)) (node (node (lf 22822423) (lf 203071) (lf 22822423) (lf 22822423)) (lf 33468803753) (lf 58043029) (lf 8953355324476622)) (node (node (lf 13569907237) (lf 209251) (lf 13569907237) (lf 13569907237)) (lf 17062194719) (lf 58570395) (lf 33485089465))) (node (node (node (lf 27022135943) (lf 17347437153) (lf 27022135943) (lf 27022135943)) (lf 12942929384612) (lf 56988359) (lf 52837)) (node (node (lf 10615528971) (lf 197911) (lf 10615528971) (lf 10615528971)) (lf 64320181) (lf 32136601287) (lf 17211874710698)) (node (node (lf 12229293579) (lf 206151) (lf 12229293579) (lf 12229293579)) (lf 65895099) (lf 64860887) (lf 67494577)) (node (node (lf 13838864935) (lf 218023) (lf 13838864935) (lf 13838864935)) (lf 25683648159) (lf 66435803) (lf 13308230401307706)))) (node (node (node (node (lf 37032581) (lf 6849983639570143292) (lf 37032581) (lf 37032581)) (node (lf 10418427941898248) (lf 200059) (lf 10418427941898248) (lf 10418427941898248)) (lf 9020487664496816) (lf 17070601807)) (node (node (lf 53287563) (lf 34560918209) (lf 53287563) (lf 53287563)) (lf 8385998717799566) (lf 27836913291) (lf 31247943)) (node (node (lf 27829026447) (lf 216361) (lf 27829026447) (lf 27829026447)) (lf 50163367) (lf 30253882001) (lf 15195754063)) (node (node (lf 24935967) (lf 218447) (lf 24935967) (lf 24935967)) (lf 50690747) (lf 16265818697) (lf 17350658476212))) (node (node (node (lf 4722237929827078151) (lf 17077956191) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 14373115403) (lf 219519) (lf 14373115403) (lf 14373115403)) (lf 27567426181) (lf 34284617375)) (node (node (lf 9432437527680004) (lf 201607) (lf 9432437527680004) (lf 9432437527680004)) (lf 32397157037) (lf 11688645605230604) (lf 65397477)) (node (node (lf 14313150027912) (lf 199987) (lf 14313150027912) (lf 14313150027912)) (lf 14969385) (lf 109141) (lf 34288819943)) (node (node (lf 49695) (lf 211297) (lf 49695) (lf 49695)) (lf 8740697647) (lf 32291419) (lf 34290380471))) (node (node (node (lf 9808646663) (lf 9024756340341950) (lf 9808646663) (lf 9808646663)) (node (lf 8199099917) (lf 127096) (lf 8199099917) (lf 8199099917)) (lf 27835862663) (lf 30257560273)) (node (node (lf 7189451020506244) (lf 203023) (lf 7189451020506244) (lf 7189451020506244)) (lf 92725) (lf 11758050531118094) (lf 120427)) (node (node (lf 28904865431) (lf 215361) (lf 28904865431) (lf 28904865431)) (lf 17067308312744) (lf 8600134121523348) (lf 8953355323415726)) (node (node (lf 24338846373) (lf 210279) (lf 24338846373) (lf 24338846373)) (lf 25954186927) (lf 113245) (lf 33484550841))) (node (node (node (lf 27022140041) (lf 17346916961) (lf 27022140041) (lf 27022140041)) (lf 12942929381516) (lf 56992457) (lf 120549)) (node (node (lf 4865508142411944966) (lf 220441) (lf 4865508142411944966) (lf 4865508142411944966)) (lf 47532693) (lf 7825252091006094) (lf 16805844525)) (node (node (lf 57491099) (lf 214345) (lf 57491099) (lf 57491099)) (lf 49108635) (lf 58568343) (lf 16808995429)) (node (node (lf 10347922430381574) (lf 200053) (lf 10347922430381574) (lf 10347922430381574)) (lf 6768549873409182) (lf 34016180941) (lf 34291971771)))) (node (node (node (node (lf 39131781) (lf 34023008957) (lf 39131781) (lf 39131781)) (node (lf 44388005) (lf 209275) (lf 44388005) (lf 44388005)) (lf 17618139443376) (lf 17070599711)) (node (node (lf 44906123) (lf 34560402145) (lf 44906123) (lf 44906123)) (lf 25950510765) (lf 29448050315) (lf 122599)) (node (node (lf 4464141) (lf 208171) (lf 4464141) (lf 4464141)) (lf 64843431) (lf 32401363601) (lf 15195741743)) (node (node (lf 25677346447) (lf 202067) (lf 25677346447) (lf 25677346447)) (lf 25953659565) (lf 30255984329) (lf 17077431911))) (node (node (node (lf 52236935) (lf 6886012574028586078) (lf 52236935) (lf 52236935)) (node (lf 10492234943190538) (lf 205185) (lf 10492234943190538) (lf 10492234943190538)) (lf 15696547383940) (lf 34284089039)) (node (node (lf 45423243) (lf 206083) (lf 45423243) (lf 45423243)) (lf 32392958609) (lf 7754883078391948) (lf 65391273)) (node (node (lf 76309) (lf 208179) (lf 76309) (lf 76309)) (lf 16257413673) (lf 30718549) (lf 34288819887)) (node (node (lf 49729) (lf 218465) (lf 49729) (lf 49729)) (lf 8740691487) (lf 32290331) (lf 16271600185))) (node (node (node (lf 10752517) (lf 131713) (lf 10752517) (lf 10752517)) (lf 10562741395018788) (lf 11964550725) (lf 30257033937)) (node (node (lf 10607664651) (lf 215313) (lf 10607664651) (lf 10607664651)) (lf 16017957) (lf 6020685853350202382) (lf 28087851)) (node (node (lf 23342601) (lf 198981) (lf 23342601) (lf 23342601)) (lf 16021035) (lf 31240791) (lf 25305976986732)) (node (node (lf 30783396517) (lf 212331) (lf 30783396517) (lf 30783396517)) (lf 25954184863) (lf 13043542605) (lf 128635))) (node (node (node (lf 13766481744518) (lf 17345864289) (lf 13766481744518) (lf 13766481744518)) (lf 8468059663) (lf 12234562123) (lf 30726757)) (node (node (lf 23526186635) (lf 199973) (lf 23526186635) (lf 23526186635)) (lf 93751) (lf 28105874121) (lf 15195228717)) (node (node (lf 40708749) (lf 204107) (lf 40708749) (lf 40708749)) (lf 96829) (lf 111193) (lf 16271067701)) (node (node (lf 23532490375) (lf 198007) (lf 23532490375) (lf 23532490375)) (lf 17071677) (lf 58043085) (lf 34291439323))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3158a6a52894b65b98cae28d949a0328f1e52c8d5652b8b3a5b48e76522970341787461cc85aa53996c9417c83e20d87b25394e7752d80ca52b8b3a5b494b21068f22523816639d4f231d3883e20d90561ef8f2a1ab4e771a194b60328b3a5b494b229b96fe46d91be5be91a246488fe4c8922a4bb941a10d8432234838e0e183ce2238e7626d8e424178ce63e393963c3917a4fc4e7706c81d252487c614d852620d8e6a39d86d64028cf63c890415bfc24207494921d487c620d56fb46d91be46891924c8922a4bb843623488d60e3888e224888a5518a5a24181be4d089b645e8e425bdd39633956d3155856e524948e0748e5a059824246d91be46891924c892ee26e89b65b488d5355cf16355869a1a385aa1cc90553c7c0ca29b94b652190c252b8f1e52296ea5bcd56e58396ef1ef868e20e56eb155856e524948e0748e5a0598e1a09091b646e91a24639322491930e26e89b6224888a23f89065518a5a25b9342408917a13391760e280014e4d3923394f1f15e86a220e8d561ef87b23c785a95b9d4863158c6229a8bea33656e331a94a15b7cee220e56db22289b95b5c7b20ba83595b4c89222296cf23f89065514d573ee8d563b88f765b2c7be20e56c71cc87b220c51d709c827a07e95cd460d18247556c322880024b4943245a560327f96015afcf1a1d6905539cc88a2344a072818e7149fd27e296918a4d256bb49d85995adc5aa55496b33c69055531c98e261803a531555b42d94b553bd4ee16646fb52a955a52642f70bd86f9592c1fa59251f746691f5461c00246291855abc8922344e933a494b55aad16e4b456a71f785a95a8c59a33992765a7d3ca4e5569b21988d5465d1964bc54ef00094ee49d453314c94915a5c6420ac56930b983195a3ce3e3b2567f152967d42ad0aa52d539b282968545fd17e4da93995a2d1924bb88d521ecd1621e532b4f793295a1c21609b5683475936a4fd567f084826959ed41e4bb555b3638d86522867e52b477f1da877e1e0955a52143fb14e853614c83fa12185a9597c00259792bd59dcf5a52d5673308908d556d4b6321955959bc59a462927d59ac562573844a12484e1599d36e598d45e4c8565f50a9161565d5963b1565b38d8ec9123c48e524565750a9389594c9ee528564f0f38511592c20600455cf03595cd591c5123b19643496945e4f3563f154858252494aa58ece3a3af4f6754f868e3d956375858f6e588563356f948d561cd56561552f52a8ee6524952e522562f031843558aca3652656272bf8b3a3358a3a526558317486d2560562331790ae1b795b13cdcf3617a8fb9587d1a246d561b52283fa52455e323595e145cd17200056171ed87c216a561352283ae13b4e733a08ee5399ce6639c8cf5583c72e1d085a91c9d28e1c947d739f87d614a560b35d8d5e33d56074c8945e4b95603249898557fcb322cd95f757d9499575ce6e57555fb523948a0ec84ed57dcd8652b4a3f28f9499364cd9252255f349a859957bd4ee0004e7b31f8e7a27a4d5b35c8d594cdca5a473942a4cd552f39d8e6a54b55eb39d8e6a33d55e750c935d578cd865264c8f4168c8d577caf62ba8359470d3de47052b746692b548bd3de48b55db459933629655d73988cf5574d45e49655cf0388011572d40a49c4c0b2978a6630255c74f793d9570d4a239e94a956fc7561cd85a956ec35a0d782060ac537f4e0937d56dd3da4f792b12fcd4a62fc949d56ccc5e42b90b6371900556bd3e610c923346692313d9cf663cd55ab40c908a569d442516d45e51655a34f494475129445039c0e6526559f3b3959b32995974f693de4de55933ef958f42b94b5562cc0e308835e08594a13cdcfba2a68d123cd558735b8cf5560c61e16a557f1da878652182120d8557b3ee8d3e3448cf555dc62a18790ad1a9c5a216986a555ccbea29a556f20d883e1ec87be1a685a955ad56a3358cd22f4953d55acc56318953e5588cd9559cc663a6821a28689f91f8c4da52347d71f587e1558cbe62f48a69557cc5e556cf5a42b555750a91f9554c75e1ce85a9553d53e32c8fea42b553f2d0953d429d0a642d8fee1f8c7e216a554b0bc8319551c84e21194f300094f229655433348cda2b58c5254fcb4e29a553b08281fe0045537363948954ccd3e261898e3728d1633d552b54a948954bcd7633d4d6335e8d6233d552b36294ad549c3a6548ceee3e5524f4f7924d547d03a3e5944651294151f2c7ca524551b512930d545cee652a551352a8e7e3b94d5b3568cf5543c45a131550b4e68ce5541c45e143550350a93e9364cd9252654ff2f38a6933fccfe34184cd53ed20a53dc002460917d53cd34253bd3ca45d54eb42994b5539c68a1a585a9538ce6a52454df1a7869216a54db4408f95535cb3e2d28a69534c17612284e1533caaa17d8f31100d48a1009491532c9fe21b89ea531c92e00454c304e894952fc9ea27e813a25154bb3828ecd181cf963e086063d5405b23588c601688a1) (ReplayFast.packedGroup 6 0x6c8072004803a00b80322ab8afe54f94ae1cd831a0c9833e0ce83421bf95be1d587621d294b252590f21a08d8e29080e2084821633486b252494a244994b61e08e5a20292a64ab91a2464925a50685123e483ce3ce8645363c376520473703d80720048032298802e0c683261cd82f903dca62297800a05f8d8e03d8a42362831a59282022a58cda33291263244f2f3bb9039363c17e04c8d8a03dc00e00280f636380f103dc00e00280f5362ca4215c8271135d17a5bd41032a484d64528cda28d8a4236280ff040800603f44d71358aaa0c98d123cb517f0a88a5a478917750c933945bcce645f8001361cc0e33244d72a4802e0648d861358e6d443cb3a2354d8700b81922a4910e0408d123618f2e39b516717c83c5443c44a1598d1236284de3cbc5ea1d88f2d442d18a48850b716682a249b943247850b3422908e3f08fc642bcf423cf8d55419c88a39a50631218525408c8d23d9d1965084f5b26d8e77090961e4c84e6f52083760d99496521915615b905e3368a360404c6b31a8cc939ac8fe2408d572968ce65a7934132acc6e42c499738f8ec113dcfaa3448da113bc4ee52344bb34d88d112ad4865278c9652a948252584aa2658d565248e6a54f8b562d08c565268cd228594a25bc949652a8eda12e94b61f390b242d8baa3d78ca912ec0ca07494aa525856e523816609091be46492ee46e918e4c3924646d91a2496857a5228f7a2bf8e5a3c88f7212e864a19b859a49a9276459917a51d917644384f610788d6144884641996e913dce1a13384c21bf9022118883225b876a21385120f5800112ec1d252594aa15e948a15b948e059824246d91a24968e5a3dc8f2246f919248a91ba46392463de8f661668386108901e52c910e39b947e39d917a1bf8f5a13d84b9407ce1a1c684cd3dcc3d21e685113d9ce5a07494aa525856e523816609091be464922a46e918e4c391b6468925a15e948a49a9276459917a51d910e3868f5a41996ea2118bca25b4f5b4e59176143851211884660f583da0008ce60e884353c8c45e1e3850d39dc8323eb905539bc7be1ec880e5ac85a939ad4aa521949635594922bf94ae39b94d652680ca39a857a522868639d8c6a31b94a23c894b539dd4aa5258e7615b948e059857a5228c963348a163b694a2074824246f919248a92ee5068436235838634288463c894b61f38f593c8c57a522856e5238166074824246f91924bb88d222296d230b8f213d6d4b644290b651e8f3a45b8f8e4fb8f0d39dc56e523816615e948a4308e1a52d8c6e1f38cd22858eda52890b60748f3a09091ba46f918e464930e48a92ee506843223588d23e383d6222901e5c24e6b52b948652594aa39a8cd239d8a165288f5a40390c252d87ce20e883617486ae169862a55d90b639890053d6d4ae5228686032949652194b23d9948e05996fe46f91924bb88d22228f5a52d87ce1d488353d9c74e20d883e41587be17786ad3d6ce5a07480ca05996fe46d91a24c88f2230b88fe26d4f2346f91924bb88d6211922a10c83d646d91a24968e5a07496fa55190663b8c4621434e6b03294ae3038c6231a8c6e29a94a252d8a6e07490c239694b25c0948a3c8868652381665bf91b65be91a223f932226d4d571f1855620d8d5652b8e6e3b88c6231b8cb229a94b62a490c252c87323b9904239a90093b8d4ae15587c620d883a1748e761ab862a1d494b243094b639f90b539bca622998c562d78a363344d5720d883a174953e5bb8b4231585aa1b68ca9265c99612a4cab0d6835e02082b1267c72a1cf85a9265ca8a32a948652594aa26594ae2fd94b243094b61f3899e29a8b8e2e490b242b835a39b86423dc499f1f38caa2998ae22b796d656c49972f5953d12ad486525949e32594aa3558cd63338a362858bae52694a20328ee23d9855615e856e3b69492522948e074816609091b646e91be468918e464925a4c3922a4bb84aa52b899652d90664188c2e30d850e144846211983d60f6954625b8e1a385910e339965651d49971f38f5912acb3a1a188d210d88d622389962678d0a25a8e1a37c84aa339850e4e2906645994764424f675218d5633396f25b994ad3c7c2a23c395024774ee352a94865258d563358cce5c394ae3c787be3b8960e55b4f1f52a94963558cce5c194863558cd6333949e5c394ae5b794b628d949a0328a165288bae4038f1e3d9960e55b855615e856e524948a52381d25ba81663868846090896e54691b93d9ca661678f653c7d4863358cce5c394ae5b78a365268a165288f1e2f58a695b7cf5a3b6956e5bb883a1a685aa1b786da42b955e5c44f5b42d90b23d78f5a5b7869a16a86f65c4c35a0d780825a5570f3b896e55c2d6ce25a56e739d96e620d87ce52d90c25c1cbf652c56e73de96e61ef87b21f385aa52d874643094b15b9c83a17486ae189830e0d64e773de905e5c094b243094b61f3883a539868a1b686de42c90ae39b95de3dc4d5752794863038c6231a8c6e)) (q (ReplayFast.packedGroup 6 0x55994a1532d49e52894ca526487321c949d21ad49e21a949921dc876527486f527886e52648db2369499456d00e3de8c964168eb64564fbb3ee94ad20ac82a525483b20e9495137c4de52344eb13a948d415d05652c504f41394b1139c4e6523483f20f949520cc832525482f20b949503ec8ba10680f9292c9923ad88ba253823a2924a4732589922538eb622e8a45369c8ba3de8eb61068da536ac41a3de88ba3ad8da9138c4e252340df52680de52240ef526948203b9489097c25e52042530949481111c44652240e7039948103ad49a03a9489096c25a52040e352280e252040d752080d65224267099948103cc41a08e80f103fc41a08e88ba03f458b13c8eb608e841a1278589161c41a1fe84f21278eb616143c710683c5368cf7a22e841a3684d9b1068f7a3ad8d9925cc972527494325094a124dc93652749472538945252c992252493324c949d24fc93e528492f527892e52841af127894e08e81ad08cc4f2264823a08c426b09a94810d7c35e52143630d8948509bc26e520427709d948127dc9f65284883253888121fc8ba21f4b475268b4652b4b435298b4252b42ab0aa94850abc2ae521474b525874a52347571d5948d1d8d48e1d894b11d3d4b2525874e523419f067948d066d49e520819a5234563523948a158948114ed492523853a522456f523949615b94a915ad496520856a523453f523949614f9491069d48e069949d062d482062948d150d48e52085425244c93264905a0ca8c9108dc4f2264832a08d427309c948109ec27a520556f52b948655b9495068c1a25274a0b527948228294a1280d49e5298a02528417b527817a520418f527818e5204a275269482289949d28bd49e5298a2e5204a2b52794aa28a94a528cd4aa5208a32527553f52b953e529497725d949d2f9d4a62f994b1300cc0252c4bf752c8bf6529556352c95625294cbf32f94a52f3d49e2f394a52ffcbfe5274bfb5278bfa52c4be35278be25294cc733194a52fbd49e5298bee52c4bdf2f794b12f6cbda5274c7f52d8c7e5284c5b5288c5a5294c5f52d8c5e5294c8752d8c865214c5352d8c525294caf32b94a532cccb25294c8f32589923234c775218c765284c835218c825284c8b52894b6322948531ed4b631e948531bd4a652d8c6e521556b52996e25214c635218c625294c575218c565294cdb33694a5332ccca5294cd733594a5534d49252094d252347671fe900e1278765457d00e3de87fa4168eb6457515352194ae52c956a5294557524949615594a9151c546525455352594821549491448d4ae52d91225254e9752594ae45494a515ed49652a857a522458352a948216094953a3ce8e3a58cf5064d482064948d5bdd3765bcd41e50656eb3818e0a301d4b2301949d151d48a15194915b9ccd63368c5a55856df2d580ca52656d30748f215accb9a4024e7739d89b914dc52614d8dce5ac56cb1a6868e16a56b334f8e9d136c76a1ef87c616a949217b850e11684d945dcf423cf889e29691764b4565b4349659499cef23bb90ad466c3da0f5916d360d19a4994d6b3608d6927bc92a27b56a722989ed5a7d3e2471d382471566b40c903a595cfca3f1961f3bc8ef649f54ff2f894fd581ccee33c8d99579ca223348cd62f394d50d4caee023835156fc27a063964a09d527f49f859955dc00e0d994860878aef0d4835e2bb82b1418c4861eb8529412c1360044d6b35a8cf528dc4c6133845e11983860e396a11aac35252145fb0eb85f90d6c6aa28d86260d6483741894911cad04a539872a1ed8835488c83e488883947bd19a47b55571a3899d4ffd42a4ff53434d08a59540c5d60f143570d5948553ec35a521547f4558cd542cd0c242c40f72fa80f551ec1fa09c4f2f3838f2d51dc8422355397573817659a96094c8d3164f794514bbcfc23f18d5549ad25a49a44ab43c84a949dc782422526b267905d496c68a5b252231ef899d478ca5a31295e64ce51df22388d1472ce0e468c84a25b518b26e9606234517b223888a4198e6a4c9951a25a516354692e9419c9b641989b9263c19a263434f55593fd0d2c34a0d38535412c83e20e873e5854e6f41294b121ec98e52746b314d9491112cfc655142ff4588001040c00a00380f903dc0f60ce94821128102462887a39b82fe2ab86b245e8366521517b15983060ce9482417917939bc0f60ce948239b874a45e4e6f112802e03d833a0c78a9639b518f5248a371f496a521eca3621e4d8f20d949528dd18a29894d628d8cd921ec44a06a802e21e4d5f46691c91f7c7de524444b462844a28d80f60ce80fe1598d8e525874a20d8d5e0c886e65394ee71d89055363c0f60ce8d8d357c74a20f444b463918a3b9844a1598d763578cf637384e13b9c5663b9519303a80de004518b03d833a462948114bc52e5244dcb27b89fa3728945463c0f60ce94821ac8cda462d15645ec3765254d8b53e83a91cdc8fa26d46b329894d603f433b0648d8903dc0f60408a62) (ReplayFast.packedGroup 6 0x3ffcffe52d4ff33fc94b13fdcff652c503f42794b53f9d4b23f994b53dacf6a52d4f633d894ad0bac2ea52142ef0bb94853e6cf9a52b4f9f3e794ad3c9cf2652c4f1352b8f1252c4f6f40f94b1149c5265244f5f3db94b53cad4ae3d794b50a9c2a6521475f1d794b13c6d4ae3c694b11d0cf2a52c432b1d094950bec32a0be49e327894a1277c9de52848ab52688aa52848b322c94a157dd67652b4feb52d8fea52c4e9b52894923a694b5428d0a252d4fef52d8fee52c47e752d87e65214faf3eb94ad1a4d4ae1a494891a7d4ae1a794891a6d4ae1a694951a3d4ae1a3949554cd5325274fa33e894ad3e9cfa652b4d7b52b8d7a52644531149489359d4ae35994893edcfb652b4fab3ea94ad35bd4aa35b94ad35cd4aa35c94991d6d4b21d6948d1cfd48e1cf94951d1d4b21d19495554d55252c475352c8752525482320894951cec73a52c472f1cb949523ac8ea52648e72399499570d5f652a43c30f0948d0edd48e0ed94890efc3be523443f10f94890eec3ba52348f723d949935fd48a35f94ad364cd9252b445711594890ebd48a0eb948d0ecd48e0ec94891a5d48a1a594951a2d4961a29489539d48a5399495537d4ae53794891a8d4ae52286a25254d7752a8d76522552b54a94a954dd49a54d94a9260c982527498b262949d036d49a03694810b9c2e6521451b1469491273c9ce52843430d09485279c9e652841ff52481fe520420b524820a520420f528820e5204203528820252049c727194a107ed48207e9485087d4920879485089d4920899485081d482081948508ad4a208a9485088d48608894a1084d48652482125204beb2fa94a53c5d4ae3c594b1319d4a652d8c6652848a752888a6526493b24e94a124ad4a224a949d272c9ca52849d327494a1275c9d652849db27694a122bd49a22b94a1086d4a2524821a520554357094b53a0d4a252a8e82524422f528949208b9485085d4a252082165214e7f52d949239f94a9095c25652045171459491113c44e522424f0939481152d492522854a5204573523948215c94a9157d48e525855e5224ed33b494a9153d49252a854e522457f52a948a15f9481156d49252a855a5204577525948215d9489159d48e52a8566522482720994952f5cbd6529492752789265284c7352d8c725284c4f5288c4e5294987261949d25ec97a527497f25f949d54ed4b652b95425294ccf33394a5334ccd252948ef23b94992cfd4a62cf9499535d49a53594a523cc8f252648e323894992d4d4ae2d494992d3d4a62d394ad237c8de5264b4b5298b4a5264b5752694a62d594ad2d6cc963de8b5906ad49e06a948d065d49e0659481092c24a52044d3134948d05fc17e5234177523817652042630989481061c1865204247091948105cc1725204183060949d2f4d4b22f494a53b6ceda52a4a13526948228494a1283d4a65288a0e52649c327094a127fd49e52689fe5284a2352794a6288949928ed4a65268a3a52054cf529962a52a4a1752a94a628594a1290d4aa5298a425204a1b52994a2286948128fd4aa28f9481287d4aa5208a1e5284cb732d94a5204c8125254cbb32e94a53b5ced652a4cc333094a53eccfb252b509742594b5447d4ae529911e52d513752b94b244d94a5445d4b6529911652c514f52b94aa4539495452d4aa52b914a529513352a94ae44c94b1444d4b652b911252c513b52b94b244e9495446d49652d911a52c514352a94b2450949544ad4aa52d912a525512752a94b644994a544fd4aa529913e52c514752594b245194a5455d496529915652a512f52594a644b94b53b7cede52a4d973de94cd2d7cf7a22e8b5d127c8ba3de8eb636543cb12783c93ddd49254e94813a7c9923ad905a3a74ea74168f75367c8ba3ad841a36748b722e88b513cc4f23ad89923a94eaf13c89924168eb63ab4ea313c8eb64168ea13cccf7a3cc49f327c94a114ac52a5244d6352b8d6252654bf25394be52850074039005530c9925304eb313c89924168eb13aac4f2264905a3ad8ea9402d05a40250bb42e94b5557d4ae52d955e52950a752c94b64299491553d4ae52c94b655394a5125c49e125448f123948d124c492523448b523848a524449b13c8499414d05252c504741194b1410d04252c44431109489147c51e524443b10e94890ffd4920ff9489104c41a104440f1039491105c4f2105440b1029491101c40652447f713c832a41687f51abcf7a10686ad121d492121948d1ccd4b21cc94953fecffa52c47c352587c252d43470d19485205c816525480f20394951edd4961ed94b5148c52252447af52487ae52547bb52587ba524509b42694b50cfc33e521481f2079495206c81a52547f313c87fa41687f11fbc4f21fe832a1fb47eb52d94861fa94911f7c7de52147db52d87da52147d352187d252447cf52594861f394b51f2d4961f294b51f1d49652187c652447bf52587be52147b352587b252149eb27a94a127ec9fa528556752994b65209492))) (q (q (ReplayFast.packedGroup 6 0x4f292c160bc31a0c9897e1cb892e0be565f597886160ac72e0be57b331597b1609cfbe40c581b09d981a09e582303680e6588801205d8271607d1d65ff981b0629621605c18a004581305d820209c53474d18a59603cc6627e580b18786ae16887f5601c9b625588d5600c176062820e004516f25a8906240916d5ffc27609c817657357fb2b58b9629a57f71d28d8d5fcd56a08a89f95fbc2ea5395063539840241857eb25a896e2408906212884e45b47fb48887fa55b57e734284355f8c74a20f57df5f68f7a1fe87ae36357db20f883a1ee899d5f5c7ba58352574ae92555f4d79a1eb87ba3de960e20f57cf0e392455f2c97e0c697c7012887d5f0c3da10c57bf01c8235491d24613356df5b7850d5eed7b654f8bd63158cd15edccda3358bea2f597b33188a695ebd7a654f97ab2f58c4e33457a73368cd62fa8bd63168a695e8d79a1f09616583979f1a6883d5e6c83a363868e58340272a180260a157971c2845e131501f0e1901d49ed27a166579320f95d6583578f0bb94f95e2d6163ca960e20c4b872e18b9e0c7530f2998ad61bad4ea55686ea40152f30c8831e00f829545ed17a26e4b534dc937a51293de4c392f2234888e2228b51491c436491944a4895787196843157cd42a57c42ff50a82fd5e0c7ce55656df14484665b7577f3138a695ddc7b25dd55cb1c8929316695ca4a4577b1d4883d58dc83e57596361d185a95ddc7be16a57730bb97655dbc38e10d576b3eb953e2f48ffa39b57670c8831e00f8da948ad41e48a576333c8da15d7c6d612643c734683c55d6cb9627c57531eb97515d5c9fa27c8b9625157531ee85a95d3c7ca1ac574b14b86b21b884955d1cdaa415574337586f2126573f2ea82f95ccd732004419f05f819e00444d312184d253984555ccc17e5cc55fb06795f95cecaa221f573753987ba20b573312284e55cbc1a657e441b34884195cacaa621e572701d86455c8ca025c7ce023b1571b35284115c5cfe635857133ba8f955c3ce3a3b2570b55089f95c1cfc640c570332289f55bfc0d210d8eca48a941e4f556fb2cd8b3236456ef4de93db4f793da3b256e751292455b8c68236456df118919944cd13254556d72bf8cd95b2c84225b56c706880115afc84225e56b736094715acc326049831d5a9cf3a3ba8f8d35dd51635d894d5a4cbee54c951552cc3ae52c56873008bde29a560b1da87821e182121ac55572998ad652f550305c818600454b312384dd49dce5a49d54af0b9835d52ac18a3dd54a712281761f854a313b94d206295ce00483fe1154ea73a98fb935ccd7257a549b43694973cf908d524c88a26a4b5325b88462d4548f37093d251293bd4c5d3de4c5541b506941e519548b0538269521d0464158b8e402526f50c926e1664b5325b896a2128e692d1cb462d48a6936ac5f62aa8295369cdaa33a8da5459cd8e20f87ae5394e8f5288e8e524505b52894b25b994a53add4ae5b794a5264d05a5ac45372648eb6524905a14d4f7b52b96ca52544db521948e1369495356d4aa356949935ad49a35a9489106c41a45948bb10695011fed496523955652b44f710688ba13d40f752a948e03d94a50d6d4921fe8f7a0d6948557ad4aa57a9491575d4ae52196ee525547f52a949651f94a5464d49a464948952dd49652294b25c09485361cd86529548352596d6521433b529948e520833a52a4e6752896a6526494f5288e6652a44ab52a960a522423b08e894e12a94a5372d4a22538dc9527d4b657594a92bbcaee52143530d49485463d18e52145fb52285fa52342f70bd9485418d4925259062523483720d948d267d496267948d4e5d48252294aa4e5948d3b9d4b23b9948d1cad49652d948a1ca948d49ad48e525948649a9489263d49e520898e5234cab52194a632a94b50d2d4860d2949151ed48651e9481488d48e5259222521525b52594864969489417d496521905e522557755d949158dd49652c96c652155bf521949e56f948131ad4a65218c6a52849ef52789ee52854ff52794fe52956073ad8f7a1069605040c41a22e8101579d49e52995e65265613584948d403d4b6403949658d94a50fed48e52483fa522567f52b94b25af948d561d4aa56194ad531d4a2531949d573d4825739489580d49a528960252756775a49485475d48252291d6521564b52b96b652c477f1df94ad281d4aa52494a2281949d58fd4825219686528562b5229492520967e521539b52794a2520939a5215627525963e5205623520964a521557355c94a539ed4aa52d8e7a52855e352a95e252b5617525961652d560f583949556cd4b640395b252955ff40394a658894b5577d5de52155bb5209626529551352d9512524558b57f94a93cdd00e3cd94ad55fd48256e948555ed57a52b46a710687fa1a954e3524957e5204c97520958a52147d752a94921f594b5302cc96253900e3024e933a494a13a1d4a23a194b53a2d4923a294b5427d4e252a4e6352d8e6252a500340094b5) (ReplayFast.packedGroup 6 0x531549f28c949e261887a09c813a4ee827963ac8a24b7940d24dca3224d8d59633c03a00d898263384e124dc0da03988ea004893626058cf37698cd639d66e5048f55636c3d2636575f138975e13b57030859701527cbf20df949d638c71630158df11984bd636c3da3d541ff09e827207f95cd635d5163988d59634c38a10d549f28c912a545949e54cc19654c549f28c912a545949e3458e6255081962608b8a5308271633cb8a25258cb38198c743a8ec5630d12e6154c932978a622a38c9233258bf1d3905562ed1864c1891d5f6d7da459868a267588f3348cda3178a8e2d7586f032910d60accda3348b9654f572701e97254eec0724ee573714985323528e9d5a6c0960368b3223554cb2298e662b588f5517ce3238a9509512cfee4135433063817a0044e933b08a3649593e53a1ce923a18cf5498c51210c922a49849d737f838e275542f083820200453c753d91865428fd6296499341090561b78991397ce5e4e293c550aca822194bfb2fe9391507ce2a3b1540b1d284ed501c32660a83194fbce9654f93a94f7cc4e24996514eaccda4ea8cd54f2d5da22592854f0c27209e89da4efc20e08089824eec03a00453b709c827a08382024cec0e60044d9b09c827a08095cd35fcc5a2748c4e29a8a8e25e4d4323d8d3e3458d992abd0ea37d8eee275cebe4ce93d5273ce9654f8cd5010c9d62ab89ce27a88a653f898625e81220108011273caae24989ce53594ca23d4aaf02280822ab49d731689d631394fe29a886a25e4aaf27a892624a94d623d8d1621a8cf63508a6925cd0be3b348ab35f88ae22a88a653f93b604b892624a897200494d629a8cf600f8d122ab53b753f89f625e8c4e6234d7f27e89f2313897261b4d6735f8d6633d53b32c493af3d08f914eacc5a53f53a753f8a6a21d88794e7d39e27e89f622b88a624b801253f93a321b88794e7cc5a31394fe29a939321a8879346ca8e21e43cb34683c9350cd422be538f24a8d694dac8663d593fe4af473f1cf9611103c53212183fa539873e20a440b24b898627d89f22b998a10eec40e10280120ee85a9403d12e40346eb33c86e908ed0ea08e52a31519735476d2a2476520f4a8920d48fd2a248f53474da93454d9d36a4d953034da93014b7d36a4b752c74da92c547ad36a47a52ff4f292fd4b6d3ca4b652074f2920546cd3ca46c521b4f292194e2d40a4e4519f502919d166d40a166517350291714e0d40a50152d750292d5480d40a480528b50c928945ad43245a400350c80014d6d43250b52cf50c93ed47fd43247f528750a92854aed42a4b3521350a9211173d2ba1734ad34e08ad14c6d3824c6532f4e0932d4d5d3de4d5534f507934d4ced41e4ce461b5078619370d44a3704d0f5128d0d2e0d44a2e046cf51286cd4d4d45e4d4534b517934949cd45e49c406f517806d370d3be37053574f08dc14d4d3ba3704d3b4ed8d394d3d3b234e534b4eb8d39343d3a2343533f4ea8d0d4ced3a63434ce74e78ce54a2d38e33952874e28ce52e0d3562e052834d68b812b4d3522b452734d38ad1296d34a296519f4cf8a5945ad33a29646cf4a286cd186d28618645cf4a085cd166d272166406f467806d000d16a0004e573959699136c7b2136500f167900d1baca661ba58b7444904d56cca6656c55ff29995fd5b4ce5a5b457235c88a15553d112553423b42f8239608d822606506314e90614c3cade4c3563744e96355dad1365da548b0599489325cc2a32554b314e94b15b5cb2e5b557371699735538c78253858b33088d8556ecb3656e58af19f94d95eaca0e5ea585b44698595f5c5465f551671519165607c56260757ff15897fd5f7c53e5f757db14f97d95f4c5525f458ab3a597d15e8d1225e8472b1578729454d136454526b157926954ec1964e6552f4479539153c54e54b54a715094a559dc17259d555f447955d534c54253456972bd9695629c7c614c57833038c225e056c70898011060c1825b158a32ff8bda29a589f5878f95626c7c608b86b1625c222004589324b89f13dac3d210c46eb3178f6a1ba588f21a8a69622cfee39b57ab5e997aa53558872a58a69620c38610d585b61687461cc96165398839615d856616587f18783220c986e617685a95f5d7d6459868a583587b1d1873216a587742b8f9161ccafe2cb8cd561bd4d623d582f60b831d61accda334986731494d5618cafe2cd8cd9617c0be0e29245616c83e3638696585516325b91622355857583868a1f08839614ca960a556cf25a96ce25b584f21188d560bccd22e782f959ad0c259a57cb2fc97c95a6ce4a339938a50a92be5a657cb01c97ca08d801200c803a0c6897e2e9982d5f2c13a04c897e5f28aa60c6584b3348cda2b58b5e611ca6232458431988f9160fc7ca14a90aa1ac81361bc84951b5c6d6125583b1bf83215adc4663f08e4642296b614356ab339889e5aa938d60dc89e0fc92de4da921d60cc3da0f496a15f5c83e5f5883914ac7ca14a52c3)) (q (ReplayFast.packedGroup 6 0x5885a3f1c092790bdc2f616a5a3722189b9642d042642905568cc2e60d55a1b0de817a0df85814cec0da4ce440b08084094e6c0964e659bb31d822a0aa83611b3c78e117870a1b3527f3f28fc649f56bf1e39919395c43610c83d6666497b0658376395412f68b8bee68a8cda6238a622a4897a410812e3748949395d9ba6868a2a67b8e5668b55e73c590554eac88a2c388d13b4d5f65564e57579817a15e8582155856e66e8ed26868a2a67b814e4ea8e562fb86ea53f4e5703381d209091be59e922a68a96be29b8b3a1a188d610d838e00a8e551bac6ea3178da23358cee4c353ab31993aa68c8cd1579d9ba6868a2a67b8b9b2e695e631794fd66ec1960dd99ba68d817a6868a2a67b814e15e85560338e5a0748bf25af5a3b3cf8f460fd5a376868a2a67b99dd68cd4fe25d8c5a2b689e968bd52e53f8c5e2d08cd568accd23368c5e2d758673bb902d2e6d5e66198cd917acbee3348cda5358b9a2e5904217a8d1e25e5a2766684355afc2423348cda46f8c0e2bf967a3d688d623e96bd66eda1a67b8a2a66e5a230e1867210d5a1f07181ba57b5a1b0de8195685d0565bc9711684cfea4135a0b3c687525dd9a0a20c8ff63de5a0f3219559682d7725d982ea4024f6b1978f69681cf1a4155a033218a6967fcc7a0bb99e35e380820d74e133bb8e1267859fb31e978d67dd21a0fd59f32c293ad2c8cef22c88f9567bcede05e546f2228f4226e908e4cb946d351cd4649e59eb42c99e73949509678c38e3434def1198dee13159cf39199cd675d41a42159670e384cd351c46253d48ab47f921511cc00211c926d21ccd46104417b05e83666598a2a21c99e24498c6e2fc8cd121cc17a0d9817a6598a2a675837667788aa66f8bf262a97d63348ad62d7996628a95165d895ea298887225e887a04b8949678c17a0dd99e1658d96236359e36598a2a675951622a817a67799e23ac8366496d25a583905d678d9d66598a2a05e83665ee59df0d98bf2676d56a33459d7659817a0dd9155674d2b620259cf1198dee3f08dc1672c76a5b759c73f09031670ceb254559bf4558a2a51f8cda31894fd5a4d7b2332539f5a483f122ad9be0dd8179010c04222a939d5dfcc5a5df59bf6598a2a05e915666ec366315d5e63188c5653f94d633659b705794ed03cc00a00380f166ccfc641f59af42b8f851b3cfca1b359ab1e8908d669d66e6534ddf5748ddd668c43610c838e466599f3f19089377d45a143908a1168fbe377599b0e2838653b59973bb8e1240e4e673208e65664d18e0fe598f2238892542838e10d842a18083f5662d55241559870e086fe13b47e71f687e616a49373e4893623459835a483f565fd20e4b2597b44283f565dd2c6487597358686b165bcef665b58fb222889263e596f19c8f9565ac46613559670de81795d8ccee5d84c7731d8c8229a59630d1831d657c82a656c73e5dd59573bd96a33f28fc25a859533a09899653cbc22ed8a59652d14252d59473409429650c86664fd2c24d0593b0ff82261ac59373078c1649f547759e9475633c0020bf92d24af88a23378f3e50a8f815a4c002485549f5488f9654292c650a547b2228d5528cc92e27d49372b28f5505eca3224d817a4e04db34228db2423538356f80da0399432588827105ec93628c938205e914a35fcd7e53f8b423188cd535fccda3348c5654f417b4e098ce28c893656f96924558d7e08487c609c883a363817a50c85d2573807a1ab86b214985a6427849535fca3224d938256f947a05e95ce5a49156527951635f8eb334f8da233b8eb151ed38228c893656f947a09c99334ee992f2fc88795a4ca3224d98ce5a482120658271479c2a20fd921a47958cf28c893656f819a51e827258882164ee98ce21e5693527878228c86824368b3a4e081965a4992e1c5880964bd2ae5bc92a6574949e1e08a3224d868243682725a491d606c962208595220058e5a5b753834e089360df992b4539927575960e55b538324d8a320df95be4e082121f1827205e819a50c807a01d86b214986aa42797071bb84954e0ca3224d949e43581964e056671ec94854e0d5be2cc91d609c810206c82164ee8c22396898221e88fa2eb89b65998ca547ccbb65c142e30b8938247c59233939499647c5e60a5591b3f2908936cd0ae36e8db14f0c27a09c8a070398f7517ad042413897a2a885ea3cc49370658a0628c893609e4a0728c836e4f08a06645d14a6414a074f0836e5278a320da91562818bf261257cb313953d4f0c19628c836a0db91565458d3e5278d7e3ac8cee09e97ca09c4d7f4ea93c2063943250b827601f991631694fe35f59173348976594569344f9691644cf964998f91641d906545590f3c388664b193f5642c6de4024db336c84c5641d09e561547751d8879640cd1621f4237001800a08d58ff012887944cd14e253c94e5454d6f44c894f35b894d63ed5ee2f08bb64d058f70e284cd476d1da50458f331b8cd1527c19652758ef27e807e) (ReplayFast.packedGroup 6 0x13784ee411812a5d0434b411904e17c8d220d253af4eb8a596a1cef63e558433d1984137acfc237a9a856a2ce0e3398fc26a1c9023909355412c27a09c807200d90496a0c27609c80da5405a7f4ed9502036820e09d5a7b39190b169dc6fe583874a17f8e1a655cf2e40c995640e5a6f3878e5a69b5a732f1875169bca1e54558d728f98d569ac84a2354e0f3838dea3395a6702a96ad2c0cb022345133160913168cc1ea5b75a2b1e4927944cca1e44c46cb38686ca1c296ba57b890605689691b2ce1a1b25a1b39696be5ae95ee077890626d529f3869a191e9c7a6166929d686cd4612f84c21c2815a53b5a0f16e85b240e564314496423b25a032f294f149ccb0a2228f4249c531b4c693e1663c7861e08211642ca424528cd91b2c4ce12f903205686ca53b4c7b31e87e60d7581705d98155d1c2160d74d471178d45512d1125929552512570706487620c8562f40c924e5144e7b53a8dd239e559f2eb96ea56754b32d98a7a29650b728b91162e6906368a952d402ce0a3b14ffb3dd8ffa156909e1b585253fecf7615686b1352ce3a38d822d00fc75200f42f7084961a1ac8526373849604f812a0d782f609c4ceb1f1855220e4aab4ea9346147d21e663408f2aa905500fccea1f1914620c851e02385462fd803e18985fb1ab85de415403f33a8bf61f1808e1518552147914620c8ffa0c9814e35282e6031864a00f900a0048056089836231b97b255a90d25968a6e4f993d635792325bc824217e843206f83860e29061402ccea2fd87c60238546154851e45188323fe83260538d4a0bb80c6192803e00581a24028c6e5ec956a434965a29b93e64f58d5e48c96f209085fa10c805e06f8386418c38e53d921e4fd9a3a3c38f85402c3623338cd208b8a4a5354ffb35282ee0ba8bf617686ae18a86265d1828e5ec8a6a0d8851a683904e4028cee3659055352cbf65d9905533ac08e0de85512bdc1b20904aeb3ba90552a6c22e0d849c355a835d22ed56a333451f44e808e154851e22e8f7a3ea8ff63fb8ffa0de8bf66424613184806642d48bb1f1887344e8831147c7c6023913a154837a20c8bf63ea8e6d134caea2bd8361110cc7a68044073c490450f0d17246b434b2a68f310c2c09a02c94f5023c7c668687c6084882a363911a02394e60c2834a1aa430b1a294e608487c60c2834b1bb8442149430b084835e2bb83520d280760bd8275023c7c6363913a20a821200f830a02386b2373813e1aa86260f084960038aed0f0c62616886ad0bdc536270408f0c287c600f882a0848622023887104fc13e5c1408f188800e023807a1aa826a1bb849616a8dd60bd430b1f18d8e446882a084852662986223528412023807a1aa836209a8276270973637182ea16a82f717782f500fc7c61d3853e68c803e0c285266298d4a664837a20a8d8e188911a1048006023807a0d88276270973633b88ba137430b14f874e1f19a1a0c28cea1d387c614f803e68c882a0f088ba100c19213b43c3062826a0efc03613b430b1f1874e14f848e68c8cf60c286b2100848a12183be0f085aa10180110c2c48e33d848a121803e68c853e1d387c638784d216a830a13b83820f080120a9851e5fd90be3b293e648c882a17ec64a58b451f09c8d8e0d8911a3a789c1134ccf61d383be100c4ee0c2c74e36391460de81910bdc30a414403f68c853e1d387c600f8486539882900fc03e14f874e1f18526629961a10083fe00484d233d8dc652c82f5134c3b6137403f14f874e0ec84de1f183b2699802e134961a418803e1d38486123851e16a8cf63c985f9134c53e1348525699c53e1d384ed418c40214f845634f906168cc21214f874e1f19a1b0de99934518d8d20bcf7a44e882d17ed99253985f9647c0ce235584b3058c1e4d156c708796c560ac22268c522f48b94215bdcca65bd95212d6cb5a49e57cb3da8e552d6d2c62184a2b2a28b5925ec466339465f5838829186c65e0f48f46186417b6868a2a05e914a6998979324c67a10d497b25e982a2614b9733497ca33645f717d8fb905eda1a28a897a2e5991e699817a623887905ec17a6478b966868a2a699897a21e8a8f3348cda6128a8e5ec417b05e8c926868a2a6479a661608cd267bc36a55a591f05e8c921569a1a44f912616085721c590be15f867e1e0880a28a897a699887a21092ae59e8b96034910d2e5da1a28a897a67b9a663348cda5358b4a2e58b9e25f83220c6886e6474c930dd8c91677d7b63348b4a5ec59bf0bb94d534bcd2e3e451eb47a83a9625d6525fec22a62551eb47a9209324da1a28a91566998c920d998f1346cc663344c936999a1a4558a2a25e99de346898621e8cda3348c925fe4d1b6999a1a4558a2a25e99be3348d1a5ec5a676868bf1677da1a4558a2a6775a0f1fa9a0d698c7ce6835a5f10c84360f6838e5425a5b1bf9055695c7760f48511530cfea5305a531f99559693c2ea3de5a4b4d0809a02c95ed691c1e60f58511690c26e21e886e)))) (q (q (q (ReplayFast.packedGroup 6 0x33485523a8912d24bc36e38784d2532837e01f807601c8096282892e27481964ef898524bc17a27b83621f38ea21f144d336e837e50c8a0a5318dba260892e24a95ce27489da50c804205e89ca28282721548ea20db87ce6288c065d184d20ba90065638da64484dbb50c8a0a2fc94c5260cdba28294322618096387898253293bf0108b3205e8bae28293bd532c17a43f90f643791066608f123a153bf3b293d64f8967a4df88d2329888635ecc0e5944983282804250c89862f8943235e99022604dbb28294324ef4d7b00e8981345c07201f965128ac17a43e91023c49ba9272c1962498a6628298a226149771a195ae3af48db36e8fe1093d032569907d063c3d646691863f38a59010c8da282818e093804225d836e0854977282824e23ac19609b424f09388e9063ca0a25d818e50c942e036827525dca0a4ed48eb2368a0a4ce88e662448df22988f5236ca0a236942e276818e21b8981236ca0a2378d1635e88da23a8976260892e4ce826d25dca0a50c897603694ca23d8a2a53f48eb2829531237c19634f8cf624a8a0a260886e23a9ab5236ca0a23988ae23688de50c89c93d3d19e3d39389506d41a42349cb26089ca23d5bd70f683d23d45bd340690892c5d94e2968b1632941e307883d6590488323d8d7a2205bcf05381b209b5bcb3c696166f1c75220c4dbf36f84622475ab72829ab56f0c8fa2499bbf07a89b5639c3d20f698e56eecf0e4d193f56edce0a2655bb32ec88fe25a5baf2408e4a26d42f30bc81720c85bab660837e66091120dd9a2f28b9a2d6e9c67a35959831d499816e8ce3e2228c1a26e5b9f1e292796e6cfbe41059834448c06415410f12f84ce0438d466605b973f99041694cc6e694439f16d839d6e4c57a20e5b8f280897d6e2cd3e3a85b8727183616e0db520c743fb0db8d710edc3ae0ed97520fe452b42a87ca14a86b204d8dd61254e8f13084c616f83a50fece8e0fe5b7f3399b7b3d1966d48fc48248f8ce56ddc1b21495b730db9155543c5461ee961a20a85261bf950d6dbc4ce0e08455073c1ce5a796596dac2fa0c55b6743a8ecd2aec00253d92d2542889e3bb8f422ae8f81350c16202d8241316ca0e31688a6350960652f5b6323d8d162204d734558d716d7c74a14f88296d6d0be4559b5738d8ec56ccc14e0599b316d4cbd655c5a93259896a29e88614cfcfc24204e17212838e385933e25b84ce3ba8bae4099a5935cd4ce35c9a916d3ca822185a931559515391c84e21196de4d18e4535bca1635b439719b839610d59e753d918654292e26a459af1bf87523868a35391ce46679439f0e785ca66b5b4b2c988d5613cb266135b4701184550d2c56e1d395163738dc60d25b432eb8bf238089696cfcf4230f908d6cecf461808f916cdd1465ea5b331d283210f9db0e54283e634c927a3bd8f8562fcbee45198bd6cbcd323e45b2b2808cd16c9c4ba234928a4b488a16c8c14e05987620c95b1f1d4904d6bfc1aa013584729798455a7d69e090546b3b1931a25b4d87332977e29b8b4a36190b13ccdafe51a4d973488d9517cc5f23cc5b1b2e982f94f6d08a4f694696c5c89222399816c4d11e68b4d9f33b8cf236755b756d8ec56c3c66219d92796c2d4526bfd5c63ae593f2249189631d66a51495c663157df3bc993e50a573b30e888a46252a33a597dd3c9d2160fc47371cd8ddd347c3b2115441b3ca958e5568dc655e404f2fb91461d3841a0134b9b2888b99262cde23888ebd21fd22a5bc843268e8f8520bc8ce2348a72219473f6bf955d051d28646691fa6c1404f20b814601346f3157873d051cbee45198be41386f216a85f21d08f2613b853e5d0800a0518986262887e288441b62f904e01397420028146261898a2888d1e5ce404f4518bee41398be13984ea157841a002804e262887a2e88dd26c2482f14f84e6123848a167975214f85a62fb914620b84ee62f92a2348841a3cc804e298898a21e9b0b2528a011d6c3ae1d684ed671cde26715b0710c842a16d83a96c0d3da4ac5aff3718d615b0cd3601a96c1181d3424d192c257b940e219889a34086056bece3631089b9659cdfe6595af731b8ccd51ec88e51e5af30638a264e85aef02588d24ce562f3f2870a58b97955d5c00e22b97556bacbc6386896d6b9d50209c422308894ad2b1cc4e2f58cc9278cf422b1908d159c56657e49df27789e26b95a3f1c39a3d6b9c35618c835d58fc006039950258f5ae34d092c22185adf15f91d56b6dada3328bd629a5adb2fa8cc96b5cbd60bb83195d6d75a27e5ad35bc92ad6b3cb920be5acb4b394016b1c1921395ac347789355abc0ae5ab5abf26a89b6018889d6aecf0e68e92124fa5ab750b826d6acc14e09b5aaf49e999a53d816a1335aab1c492796a9c15653d46e3363883e18786e15a9d6f25a95aa344a857a6155a9f3ca95f65a194496a6c38e38584c168ac79e68a46e31b887f56a5c84e235434b0d284dd6a4c8a221288cd6a3c48e14c412b17585de) (ReplayFast.packedGroup 6 0x4d14eaf15c8a3e6084eab57d9a51391ccce0d782ee54f4cf33ab8cf23aa48bf2128e45181c8be18142f70bd85a9385d31e3854abb4308ab953fc68a54354cb66b8749531da761d454bb43099554edd0ee5bd4a8f2a393b551bcc3651b412f04b8b9952ad13a6824c7f4318c7d524d0c264443c700283c50d2d1420d2541f6d08bf54f7db5a44b53cb34097dd4eed10252e45eb28885e94edd88e54b497325c9155103c55e10353a72b695554e6c1666ac538343199c5262d0c6262530338e9a6d49ccc3649c461b1e6861942dcbee42d51f343291f1309cc265e0500f299900d468d11e68b51132849a7d429ca1258f4d7f28b8d7d3ffd12e63c4ff729799b93e8c5566544c572888c553d8ca024f749cb28089c907fc54a07f4f3328493b53c4ca264e04d23560987d08ed0ee08e45f334885f1178c6f65cf44933ce96710f1c5e212483c5178c5e2124c4925614ed346385e317884e52c5cc2220a876a5dd87c642285ae5af842a3f18fc20f4927a59b93022c5891e524442b360923210a85060e08ea711687e13a1cece3b28e0238f8041178c5e21384dfb4478c6e3354de758886a9377c7826c08809367d4aa09d4d4f379941d253c572287894d33dc572290827931fce365c74c731fc835d313c7e616a86da0d74afb5bb8ca50f1c3c61384aa33e88ffe5634a0b37793cd260cdfa46848b32e5905a2f4953d21dd13a21d898261e88b20db966522cc87644e904621d88b2260c36e1ef48b33fd8f7a3748ff244e836e33c821655b85763678a123998b463a948773c6836e5dd47ef38e8f3266a440b5a18409101cfee563420308091121018f1a3c48f163a19a9e55696161f98fa63a1955a53a90a63f98fea3fb87ee33d8a6a18c88b1101c87610148b72eb9055101c20222d898210191123fb8a0a0df8a3320c836e1f34a0b0df8f79101d11253a84063a1498344495f63ca8a6a5a195523fa8e6d22dd112300905621dc37e1d4473b1ce9889102d55239b42030db8c8901cd7e62184043065804205e820201c8a0a102800621d82164e68b320df827209b856a00e88b62768ece4f5967a234888627e8c0e567887922dc17a43d88b522cc8b22be492b3c69ba922dc17a42f90de43f88b66ea8b2e3c68a6a5858c7e3b448b731c8a662498fea27a94ea35388b521dc36e080444f21e8aa2415440b01c8a0a1029ab621d8a0a50b82720808072004807e27c975a23e892a260836e3208c766288a6e31383260c683460df844d274c84221e444f1bf817a08090de0108b32025844e15a855258387522088e3a3b2972638193d24f589d25b99446673967a3d891f26bb969a33d8cfa4f28a31313ca0a5ca4a334af88660e2802213349833228c7e62894fe29a487750b80722828a32260420301c8a0a06582023198a3221d93b9260cc4e00448772828bf20808c66334912e21d80320da953921dc2022828bf23198a32065887626094ca26149832828bf20808c66332819601c82166b589fa2b68a6921dc1962828a5e29893a5080c20226099ee06580722828a3221d93bb50b80126ad8c4f01f89f921dc87628c89822fc81961138a0a05e8c4e08693ba09e85861d8887a01283254eecbf24ee80325329b8d313ca322fc819601c8a0a09b89f600c94c921dca0a2fc819601c821663b9539080cbf20658072282817a080821655a953a313827228c89fa3348cca01f953e004915e00c88260c942032fc819628289862828bf221d942e080819663f94c921dcbf20658072282826e21d8a3227d89fa532807e00c801121dca0a065826e01c8bf25df94c621d94ff5ca94cb0c9831a1b69b1921dc9f26e3807e21d8011531ca0a0658072102444f1138a0a0658a2918bc62e18f955950ac49e5d753ef5d087e1127ccee33c849d4efc21a1528275366d1162fb8cd1113c196282844e09b836a085444f282844e3664dbb2ce9911313c92631389f5346db9a4224a3301c8a0a0808a312f8cb662f3cb7640c4b2f3c59ba901ccd3e01c4a2b15d8d99276c17a5ba8879274c17a3b293d65bc86864ec93e648c8b3a59e88d65f98f9610d802a50a92be2a095da6888f6a23493d225d83d66c998ce351891a3f58dc1260cbf20658a0a451875226097a60c98a965df49cb4fb8e963138bce33449832fb9146334492f0cb88a22b08aca423432f01a8062144407301c953a065832d0dcc51214383da65a432f27480422608b2e05e8372272892e01c8e1e282827a6ad826e15a855215d801606c89da3b289864f993e22eb8d824df8ca630a832e3a18cfa5b749d30dc89ca282836e4fb43730dc898301c8a0a0658bf209b89da261492f05e94ca24b90e22608e8524bd0be282817a4fb90ea4348bee346407301c892d260c17a4388a2924bc92e55a8db9134c3f64428ce501cca0a24b8072274977e2f8819626140731348a0a01c892e01f89ee2604dbb28284d201f807227b892e01d817a0d881962fc82721458cd23a89099260c17a0da81962fc8272)) (q (ReplayFast.packedGroup 6 0x381949217f985e50594265b98d825328cde5b74b872e7883e2e185da4bc4c5f489925e68884363c887ef0e398310c4d5020158196053868607a8b3a03487ee6dc85825458e1e34f8eb23688cfa3448312489925e4ba932668897c23da8436235838a1e5c8465b7950e6e7431307a80d205387ee6dc9516387973a5b9951a0c492620f683d25328d8e40f90a24118cd23818bae5b34313034814e07a876a1e58d8e0c494ca334888e30391892b9c6864f493e65b9923236097c23da8436532838a6728d8d1fbc0d207a8e3e38289ce5ce89964f493ce4f5951a598967a5b388d62eb89523348c0e26d444f0218882022868607a827a1608e3e1fb8b3a034973a2738aba11393e64f59232360967a5bc9a223da98d210d84325ab88d6351838e143878a639966e3e48f8e4fe90ea2a08f0d113ce3e26598ca38296ea1d4844e42d4abb1919659273d0be44b86465a347ef0218882022827a1608e3e07a89ce42f914644b8e060a08c421e896265ad93e64f393d61fb81e248c8d8259896f23cf8f2214389ba19c84622ae80be68849cf22f8cd233694d62d28b9e0c8831a0ca829522fdb522fa8bf22cf8cd62b99b61220c18608d826d022ce96021808a16082e22d58cda3359b522fa8bf22b988810b8c5e23a586460b8968e26588223de90c65ba976a33645e354b9b522f58c5e27342e30b886465a3899643196ea413905636a85e1191c7a20348e3e07a93e64f59232360967a3c88f72691851214381c21188e5619b9832351885212ac2d223542e31e88c4238f81ea1bf8752203960e38190c617f89961fb96424f993ce3ce8d320f391f636096625168e921918f2230e89b642281120a69bd62de82e20cd408b09d827a540808a015819605397a21e88e5a3a5808607a83ca1928fb63368bae2fd9b522fa8e062ac8882128c0d25b392624c783da0f4925648c8d8228d8436128850d0f2c19605397a21e88e5a3108e9607a883e5de86fe583831238185fe3368afe2d5953e0348b625ce918a2238e92532924249295d259e88be578408715d827609e8236064950202184aa1a88e960f244ab15d827a5408056065819263087a23968c4207a84aa54d90d23828ec61fb93e64f38f423cf8f46360966214498366be44ab15d827a5408056065819209d82366308e5a07a8e126dc84a9384cb3a1e88e5a31081ea4348e0a3b187ee59093e64f393d63cf8f460fc8d82598945a5bc92163c881c226d908a4d6928a49b88fe5ca867654844ab2ce857609d827a54080860158196064814e6308c4212a8dae0f2864a1a294e61a5960e36386e63848cd261192f1384cbae2fd9b523818ab25b3930a4c496625bc89b623f94910f2c57620f84560ca83c936fd96e034966e23588462964c3b30e96d936dce3234d964126fc1ea1e88e3631090ea07896423a183da0f493e64f38d82598945a14389ba26d96be6cf908a36d811e11f92364b5859a45c938a22783922148aad217c84a384467343a8e0238e8ebe4f98d824f4850e1448f7207083d660c8d462168e110a0ce3643a8e063af93d24f993ce4f5966251696f23608c421e881ea69199aa5af9b3e42296b61438f723cf8fc659584620a089be45d96aa2ae885e3844283118999a36f98ba4be859a467871a19c828217349d707a8c4238e90d21e881e23b296424f993ce0f68d82598945a14381c23c889b66cf908a1188b7a2754b1b2c68bbe32949d73f7943645c938a4678efa21789d563fc1d6666842613e84c1374cd3e13c49eb37489e9070c46638a850d06dc1c206d94f521cc75221c58f31169b75558cc5e55858ef3358cce2928bed633ce026d951ab1e3927938bc55e1da9776204850e0eb8ea507dc00246194f646a8ce65178e2e07d58931228525623c0ba00a88d5622d4f6351920a3d183a63418f815e0c02a5e0587f29e97df3bc90392f3cbb62f38ca55e0c15e1334f5f3d79a615d6c1c602882415cfda7a67a542b0ec94293b8c11a3b8572b36d8fdd5c9d2d224b56f720396ef68197755accf3e228569b0748241565d596329548733b9485599ce9620e41a70e084ed011c1a601187e1593c8fa25f563f546944625b902a3bb8861577d83210c55af08b8e826294e1b23f890653c4e073868e0605e55a7162803d2f9d1566e44743002823117bc76a20797761f185ee38e964e115408f5ec8be645187521d082ea023831d1d0c7525ec8be6451905656987425dd55a745197b22f98c6e1d490562a48cda56b8a6e55a8c0e6f18d8e1928f7a539826203195a646e91b646f91c635796e6598922a4f8965a05e855615b94ce0748e5a5f08e1641955af0238325569d5a6155857a07480c609055a75ec8a6e31b8c0e451803e38d81d2090809a03280b20318c5649a8e0a26593e64f38d82598945a3c889ba6eb89b623f8906461943e2968fde2b2909241f876a43486a26f145e30c796b21785557117876e143553b37c890225a5533577958d01bc89202b806d543d06630e8c32) (ReplayFast.packedGroup 6 0x43cf3e3d18bbe2ec8bc632695da4d193ea0438f0e42b838617098dd043c686338838e3bf9a5e109927a02980be04383131e382e31b090890b6c57644442b718f8d52105418b15a81890abceea3ee42831ee85261888839062cf322849812062933a50b8275099c8ae0ac4237583912220c8f7a1a682ea0c883162bb8a9e001829504ed63643d8bc63298c225e840733828e3e04e93424d192c201c8902697407325a896205a807104ec8fe6ec89b6258810a05a81e65f9965d04dd3e24df93ce51696620658f1228981362eb98a23298afe2cd813a588826e4ce80da0b981c21da87ce203881620796720c58f3a36a8fb9070d6222bb82ae379413b28980e621b826e23d81b268d413728981964f396624f991ee04c826e06c962226d886e59341333c48196025933a03996760b9827e36a8322208880e0ca960e2098de60a5829a1908a963ee86862cd82d5022d32e4f840870658a2609e403b0db81ea021809600e817a6dc85822909516387808a03598c203895ce03b952a11493965408c4220f977a09c832a38190c204c81362eb8cd20c698460a541372ce918a223889253194524c5932a46598065fa408b00e8a426dc85825458e1e05e808602581ea02295c24ce80e66a098d635688f21a1817204c81361e88dae336844e2eb8bf62fa90c249883da3179446531883e0c585da0a5408b00e8a426dc85825458e1e05e808607a81025ef833a09c814e54083120f28056178979a561864a3ed8faa1e895823718cda4118bae6d48e062ac84a100ec08604e808a15a826609681c204089ce08d8bf22e786462ae89960b8803a27641c3021808a15a813a0708e3e02581ea17a93e648c8d822e1408b04e81c238f8086025808a4ce8a3a0399a82041817204c813611382820c883162fa8296168859e176865e20f87f644b42831d48e060a0868643a89763af83d64f9918648c98d10a0d60e1d48a3a3a5979a2d58c3a1a386363cd413b0708e3e021809607a857603598c203895ce03b950231087a233c813a04185761d286e6220872242f91462ce97fe4628a2e2248e024618eba213968a4f541c338f808607a885a07080d663080e257380ee5408c421e882821d286e622090be4518b3a1c897fe28b8cc638083223ae82da4f993ce4f591f659896f20cd89be6eb82b6524472304c81360c883161f88bea0bec3ae0a5428302181c203b885a6308cf21e88c4203595025738e3e07a813b1cd827204e828238282fa1a88e965de90c63b18a0a35942832fc8985070c85a021808a4ce8a3a6a0817204c813611381c22fc8b9a30e83220a08751070c85a021808a4ce817228e9a8204d844e0418e3e02581ea6ed93d24f996e648c8d821e281c21c897a1113c74a139408b02181022758a2e09787961d2844e02297e23638d221878bd61ab85a21769b69113c74a1134797382879626586465e849d702181025ef82720648236065485b38f808615d856a099825a21693324f985ea04089ce08d89962fc8e062e78cda26189d63109bc254f45eb021826615a85766ed8bf22e68c3a0a0914617a485b021825a099856a15d8e3e02581ea4959232360878a30c933a0418c5207085e21c8c6865f241c338281ea38f878a1e88f7269181c2144850e66683da339839626595f23519aae4f4928e05a885a1c8951a343902625b4c531e28bf22e68f72395868630ece962d58cd92e6d12e2e64c3338f809607a810227382362fc8cd23368c0e2bf918a2238b9e1e88646070899637f8ce52e7ccda33490623148a96501423738287962658646178408707a80862908a2e28e8e3e08d857615a80d238289964f993ce4f59232360966259e8c3a26f8b866138a592e1c78a2b98b86196966d1e2c78a5414b8710d84320e3838a0f496de1e2966d2b9c66e62049bf23f8c3226d479738289964f5967a4f396624f98d8248c80d238f81ea1a18b3a6888f6a5f098d269a879623542370218a4238f8a3a28b81ea08d8e0a1cd80d227389964f993d61919232360967a5e886862ce98d269a8ae65b7815a1e297c91cdca4238f8a3a28b81ea6308c421e88cf20be86a23a5977a431971e4f38d6659887350becc4238f81ea2ce8e1202a993d08dc0862908e3e28e8a2e07a874a064826a08d82fa6308c421e8888243486e64518cc638083223ae82da4f993ce4f591f659896f20cd9bae26d82b623f8db91b9c74a5f88d8e539869634886e62fa88bf0a58315220c6a23a5883d0bec1921d282fa113ce965e886e213942fb064874a02297e23638d221878bd61ab85a2176831604c82f9022ca4245189be44b4087021856a0648279021c882021808a113814e065831222f85822e148bf07a8e0a26593d25b988be451912e5e5901e1e8867122fce0a26593d65bc93ce598868607a88be3348cda6188c0e5359bae2d88c5252489d52e1c086220808a1138312065814e1a181ea6dc951663588be3878d5a1e88cd2336986236b98465358b622e186fe1d4960e))) (q (q (ReplayFast.packedGroup 6 0x448883119bcb563a58bf22888cd9071c37a0718ec907dce9631541c738f8e3a319912e3b38e022fc9b2906dd45e38a81b606e81c607d46671dd864e20245bb61e8f2a1f0958d16dc57620e45b33109bbd04ec66616d85ba16c85ae192867619b89be5dd89ce54a885a2f18e0243d903a515937e3298c0e0de85765e8813a20a8c9608582220c195ce09a49cf5dd8e9620e926a2f9854615d8e0605984ce49496e649391c64f4945227390c658e49cf05997763a58c6e2738bae3338e463ad8af5273ce0640d8fbe5e2958d26fc66e19d85ae192836e3a589be5d4854620e49bf19b867654a864a19d836e3a5866e0d9857620e85ae58589be38090c638e9b0a68349bf2eb8bc60d98e965f5803a2868b95247c84a343491b2228ab6234490b16088f355b95d661e48770309a950b7ca523c393ea4a182fe57c8fd624682de2e0485b0df8071207ca62323835d1fdc1925c1826a1fbc2e64ce47ab38d90091e5ca3e1569a811e2c1626a94737199865259b45931648ce23898de23f48f0a3b195a240b472738f850d1c8d26e4a687a91b9c7061c4966d1b3d51a25a89621b3951a511896234090291b3c16221846c31c19aa919cc53a57e9731191d5f21c9463f3808e2a3538fce242948d17dcc0e30a9895178c16a63d44930468b7253c428f00381fa2bb407312480722cd8fb101cc37a2cd84921a6836e5dd979a3de82ea1a3960e2cc8afe01c92f20c783220a38aa6540825a0988de602488f501cc5f65628b365f48b320438e3e124869a0db97765e6856a3de82ea1a386a21928b1e2c18bae5ba85e243d8ec64f493e64f3951a48c966218d98a255f82ce303807118dd5f6321958e4008d61178cfee5a185e2321958d17dd58a2cd97d22cc810e38f84921a6836e5dd979a15a8f7a0ba868e58386a21928b1e2c190de32585f64bc8bae5ba8ec64f493e64f38136546923259882ce01c45f72978a62323957d178cf9e57d8409124cb361789122124874a28c45eb1f38831124cb361789122562849243d96fa2cc8b1e2c18e063b393d24f993ce5469232598836e0b3837a0b48ca2327810e5f4807238f8135178cb3217a837a178836e5628e3612490f63b293e648c85525be87c608485360f382ce0b48431178cc225628e3612490f62cc96fa2c78b060db8e864f493e64f3813654692325988bc60b382d201c843615a81920e09409124cb322cd8d625628afe44e85e243785f638d837a5f4803a21c876a5dd8eca3c693ce3ee945a12445f72cc85eb0de810d178d13a3f985e26f28fb9178cf2a57d8f9a10245cf44887ce0bc45971f19b5d128c7ce4488839114d05652a904d113dbb26b8896d0fbcae610d87ee10c439306f96ce2ee95450ccc56e5fd40bb5ed99de2cf9b51028ce4e2da90ae2239346467943a4be891e256895202888ce4bd92e64658d5e48c945a4d2942202e969a0cc833707282410ccd34648790da38683ee19f8d4210d8f8626683926ee965641f40bb4368b6a165877a19590823e190125ca40a302880ba38642030028295043c10e0b1836e080431b05a815a53d42f320c841a58342030bc9112160810e0b182160c6875208088766f18f7a0ba835e31d8c02579431b42982160bc9112160810e0b180420628e0a0b68a1243d8bc60cc80da22b826e0538ece4f483365468afe0c643374f493e2546937e25a8ca623e8d790ccc0422f1858243d82163828552540801209b82e6025841638e83323b193e24df833632944171f383cb32282210ccc2e60419502010858243d8216382855238e8ec64f993ce48c945a0cc83373038c9660a87be20382b230283210cccafe5af82d20cc876a20388165dd908e0c58f3a17d43332bb85fe39542f3444858204382c6010818a382855242f9122207882644e8e3a2f18ec64f493e2546937e0db821642982f23298afe0c6950200482e608883220c58a9e31d431b284804203688ae09b88f605396c90bcd0a60858a120108c0e0bc8c950b1ce965ea410f010818a444858238285520b6868604397aa6cd90be44b8e3a58993d24f993ce4f596e648c8d8251696f20c687a20cc833606c8f22144850e3dc86720f584626669a2265b8ef61c682c617343371e88e3a5ea90be0108e0a284826e0cd814e5408ac640797960158afe19c8f923d198fd0ccc7a238e80964ce843610c8f6a63481060e383d666696de5af83321b343375358a12010826e31695026d488ae36188f60e388422ab431b44497aa2078a12010821655a90a60bc89c1043ca12010836e08590a604387ce32297460bcc2220bb801222b8dc9043c18a0b691121548582010836e08590fe2cd86863828ece4f596f23e48f964f8937e4f3945a4f98d8248c93d2511951a5b98a1238e93b23cf810e32994c60c68a6e3bc8a8225b896205388fa09b8e664ce96860bc8a690c6d06e41d8c163d1951a010984a4d092fe0c68ce23bf8d0249e896e2588f2204289210c6d1b242b83721198dc21418ee20f581f1) (ReplayFast.packedGroup 6 0x245c36a013482f01387a620b837e16e482f01389161e9819601080d219e817a20b8e3e5a393e64f393d648c92b6516967a2a984324ea837e28b91a22fc878220286fe1b9832250482ee6f5953e62c908d20bc04e24587a60658042034867a05e82120df8a2e468827238d85423b296fe1c5838a0e1838e4f993d648c92b659e843220287721de96ba48692c220b888e22483f5245c17a42f90fa43891065ee8c0624a8c6e6a787e65538ccd1e9c37601345bb44d8d7d11dd5e65ec410b04489b6045810a1314113044811e13142a34479af504bca0231a404f0a8804e11d85ba01087a62fb914628b8cda2a38cd22b58b5e611812e21e47a70db847516ec36611dc04e0a8817a16e847643f90d22fb8a2e3ff44770a8817a00f85ba0108e3e01386862ce80d25bf968e4f993d648c967a5bc88d63e597e600a847516ec2a205e803e0de914616e87ce6bf858a1ccc75236345bb05e804e1a18b3a0a880d24348e3a5bf8eca4f993d648c967a5bc986e6238f965f9847717284072a0990d013c4761cc804200e82a244e804e1f38b2e6ea844210188323db85b9101d13a3de8f9e101404f1cc82a244e8d7e01c804e11d817a0108e3e03490de3b293e64f591ee48c967a30187522b993aa5bb87a5013c7320a8913a1d3819a15a804e219c36e55b473305e84760a8913a1cc858a0d988f11ccc2a244e874e0de8bee62f967e3c583665dd97b23338fae20c44770a8913a11d97d11b5c83a1cc8f7911dc2a205e82af0d9803d0a8c0d205e82ae26790ea2ce86860a880423a18e3e4f493e64f596fe48c967a5bc8aa65f088d64ea996e3e5802a4f299465278fce24592be3788dc211d95f10a8c36626786862ce817a43a82ae03481c60a893e64f58d5e48c967a5bc97c263489ce61b88d25488f922c888662b292be4ae82fe05488a10a8c6d626786862ce817a43a82ae0348bf206a874a07183264f993d609f91ee48c967a5bc82d62a989ce10d88d265b95222b382a262391e9267c2ae1b58e96267804200e8d7d267c6d605e82ae267858a0d98e96649499f0d9899d226c89a234499f1b5851f3a58bf206a874a0c882ee0ba953e3de8cce0d188310abc6d6034817a14790ea2ce86860ab804226f8e066d993e64f5923259e96f2634843223584ba5ab95223e48b22267886526fc55228b819a09e82720409931147c6d63a597d20abc3660ab86862ce817a43a80d21478e066d993e64f5923259e96f210c98d223588d25488f922c884ba219806a267c616164d2be48483f5147c2ae1b5853e05e86862ce87c60348bf206a874a6d797f60c985da44b827e1ab85fe189851e59693e64f591ee48c967a0b584325ab93aa47791e5147d56a2a642af1b5817a0ab90c631b8e961f18bf262a8cce391953e146822667e969655642af0ab817a1b592a23818e9635f89ca1f180d23b393d24f993d65b9944635791ee48c967a2b988d623496ae4ea8bf21e986fe583978217f815253d93f6147927a1648fd229e9031054c15206f82411e9c8321928f7a10c86b60ba86120c7827e0b542af05e86d63a58afe0ab90c631b8bf233342af2c98b0e2bf817a1b592a23818e9627287c60348ece4f493e64f3944648c945a2b98bf262a8cce3038c6e38d87a61bf960e20885fe49f907e40b8f3a0ab47a71b589ca05e8afe3a58d7e2fc8cce31b8e3630380d23818ece4f992320b484360e284324f3945a3578b262c388323de86b60ba83220538182090805606f91866668a5a18286163f190911b5c36e05e90f601c80d20de80421b58e8638f93d64f8967a5bc937e23593aa1e986865bf8f9600a93ca2ed8c1232947a705e80d21b5837a43d8e864f992322a9804201c93d659e88d222393aa5ab88d63608e3e065899e1f391225e8856a2b98aaa583823626f8a3206c96225f98f7a00586b61e996dd2aac37a5e8856a38191224f8937e4f494465b9817a43d80721a38f2a28c86fe2f38a360088d4612f838e2aa8bc26504aab4f8937e4f4944632990323039591267c17a03486d60de90f63a193e648c8aa601093d659e93aa4f8937e4f3945a38f8072308899e5af8ca62b999a52a9c3d25e1499f05e90f61b5837a3a193e24df80720108c223298bae4f3945a59893e63608e3e06580d215a874a0c883260ba8f7a20a8b1607784d91b5c37a065804205e90f601c80d2154821209a81022a986860a0915a1b58e063b393e64f5923259e96f210c98d223591de4ea95222c88f9218593691b5c7c66d786d61ab85d626746d71f186261888362425974d0a0c2121f185525fd8d8e33a960e18882821ac8dce1b54aa71f190f601c80d25e88c222a18e065678ece4f993d64f8923259e937e2348ca62ed8bc22aa8dae5cd813e1b583212a1c7c66d78f7a1a388370ba835220d494b06a83220bb894a2614a132a997c5282c55209c827a00d8f7527fd522219499f14f899e13b49db27f8985104c07a10449d70098a864cd49cf0f580a610c49bf1928686)) (q (ReplayFast.packedGroup 6 0x2ae8e3a07480462ce90d23b293e64f58d5e360967a5bc815209096d2234815e22494f64159b0e5c440470dd837a2fc80124518aba1d48af605e40130de8bf20dd80ca184804e05e80121f3912e31b8aae5f5926a2ae8cce0ca960e38181d238f8afe403804643a98ca2d793d24f993ce4f58a6e5118d5e598967a5bc891a054824261b93aa23489b605786062de8b6a40c40472fc8c6e33382a654f99fe06040130de8376032861205e90c60118e3a004874a5838e0617f8ec64f493e64f596e63578d8259e96f21278b3a61b88d25e081a205496d222494f66c39a8649e41a30ca97762fc89d206883065fe89c1127c17a431804638e8376004874a3818ec64f3945a59893e6357960e17f832a5dd837a2fc80ca3a589ca0748152090814e05782a630397b226e8a6e223889253d95ee503888a4d08f5266c42a73338e4654f8b4e6b5978e0a580821d0401305e804638e90c60de837603286121478b3a1278eca38193d24f993d65b994463578d8259e96f261b88d25e0987e00481525b4889253d82fe6c392be27f401305e80460dd837a147849e38190c638e8eca4f496e618493d659e986e5e080ca2ce88d25bc93ce51693e63608d5e2fc804e55a8ab61e9822200485aa28081a206097fa0a98361280c17a0de8bf243180461478e3a3b293d659e986e274ca02274401316b8012053975a09084ce13181ba62240130c883260bb8011147c17a0118e3a431837a2fc8376032804e1a88e9614789ca20c8e060748ec64f98d5e090814e0c882ee0d189ef54f8ccd011c17a431837a0dd80ca184804e1f185465f598aa0118b3a1d2872e5838e0658689724f493e64f596e65118d5e59e986e234978261f888627b81524ea889257b82fe4d092be3f1994640b49ef08b956a280822227b84961494b073ca954d2bdd136415904e3c597662ea97b254f98ed2b3c51220283ce1928455004c2920a28a6a3fd8011111d776588882a11182692a3c5761a8995d184ca8e184804e15d80421bf817a06582fa4758a2e2b38c060cfc3220b982ea57394e609a833e20a4acf1bf8a9a38f807215d905e42f870a3818ec64f393d64f8945a5bc937e2b3915a1f3882a19294e61a28f963e482ea409828e32995ce3048c1a09a961e06c860e18596412b3c0721bf86a25e8882a308876a6f48ca52a6c7c624a962a539868a57382ea0a346132a380421bf804e05e837e28b981e1c5870e1c098e216e8a7a06583220c991021a08e3659681fe0b9827e2ce93e64f5878257391ee36096f223a99f23e481b25888f465908726005861235180aa0b542fb06585622a6826a03895ce0b983220c58bfe0be84ed2a6c5625cb96212a3c3761bf804e05e8a8e0de8aae4348a992abcbf21f3912e31b8ace20c4a9b1bf83762a3804605e837a1278bf22ce80ca0138e3a3b293e64f58d5e360967a2348aae4518aba0748a9a05491de22482421e6815e12b939e1424abb28099d92abc17a2a383762ce80ca1bf804638e8eca4f5967a23493e60de849e2ae8aad2b3c7a65394abb1c6870a35781d22a6815222482421e699b52abc6fe0dd8a8e011817a0de8b3a0328e3a3b293d659e88d2221986e210956a2808aae06881825fe97f227b9b892abc37a2ab4ab7280956a221884205e8e3a032876a0cb8aae05381a206082425fe97f206e965227b8ea223e8d26673892e4b4800221492892abca0264b47a71ec82ea52083220d78082060449f2fc804e05e855e06a83220b982ea539882a5dd83ae127849a1f840472ce817a032804e00f9166151892a19294e61a582ea2aa8046381837a4f78bf24f983220c791ee060827e1e9829a0b5404706a84860c883160118bfe0a54aab1f1803e08b89c20d7915a3224a8f0dd80ca1bf804e05e86a224a8a8e0de8e961478bf220c876a1ef87b22a693e62658e065924a9b0748d5e360824212b87252a3c37a272494b44885e924ac7c61518829245c2ee0c8482f38d86e649f8a5a30b93d91e9d18e08986a9164ce2a38c8ce5101d1021e1894a596404f2458592013882e19f817a44087a62a38406284892a28b8a79101c17a1e98042013882e4408a8e5a393d65bc967a38f859219f80d22ce96fe3e588d616f8d0600a84052a3c7a60108592013882e19f817a44080d20df8b3a28b8a7a5968e364f993d65bf923259e96f210c91de5ab88d63e59b3a0fd802a65d994529ecc6e3664a332348f963e4888a17298e5284ce3a37749bf4459af5182c60a183843248b8f91252d9d24f94593245894a1e98042013882e19f817a44085923a193e64f592324ad967a5bc880a1db87820348b3a4ea84323e4996e639499f40e90322de961d164c7a6084892a28b894a010804e20b867e05e910206588ea09c80961508e066d993e64f592324ad967a5bc8432634880a1828b3a5ab88d64778f961649945252c04e0da87a6013871606686fe010892a28b8bf20c983220b9894a33b8a1221e492b0df804d246c91a2f891e120bc82e) (ReplayFast.packedGroup 5 0x7d45bb0d9812d0bec5ba00482fa19b47bb2889b111e9d66226b42fb0da82f91d9d236120408715480122899a822818085181c546459883a1ee987916ec36e0be45a71c6870a49e42fb00482fa2d581f60dd85ba0048f1215082122888bf206588ea5a4933a0b996760c882921d9918e169828d07dc01207d42fb0df837a154804d068d12217a87a63de404f3c480130be8012068804200e82fa01381a215d860628b81fe50c80d6184c20a09d46070db8011128c64a1da9b5d127ca662988b5e2b1440f0658a2e07f42fb0da8011068c366004419b337939d008d1c64f8968d004c49e013801215d80220658c061d4833d008c49e013801215d840e01c8042184817a43d84a2207819a3a189fe4f493d64f896e6511967a5bc937e0be8e062f381a209a809657388d64ea88d2477810661f86064d188520088dee54241a343d8e864f494464f8937e3818bce4f5967a69996f24f396624f98d825b98e3e06c96226e8801624a920e46181a2118858e198952612f492b65397de29641a34429186118811214289b222383f1066c17a0138012010849e15d840e128881e43d807218487c608481a24f493d64f896e6511967a5bc937e0658a9a066962a5838e0602595ce53f8bce23593aa234810661f8022181481f4569259128c012127804e15d86a21288012010817a013849e24a8e3e27f857610390f601c86123088a023818ec64f493ce4f896e6598937e496810a3298bae29e826a03880d657382e659d832217988120a581c22074a7b06c962226e801663e4a03013801212782fb1d282f924ac17a0bdc6a233a912224a82121f185762a1872e0ca82f527fc012065449f0048612013817a127837e28b85ba1038a7a440854a1e08e3a3b293e64ad89d31a08809127c0120108612013817a43e849e0df8a2e103981e1528e063a193d24f993d65b992b659e96f21dd8b3a1a09a66246880a54887821db96ba59b920650489d20309ac1274c3a635184bd272ce065559bce5e5419b066854a08482fa09a9632573961a1f79891246cef619a94d91ddc6561dd8809127c17a43e80120108612013849e38f837e28b9b1260787823818ec64f992b620282d20b281962fc817a38f8e063b194764f5451f3d48fca420449f0138012152837e103ca2e56f91d603594310a9ceca3b38e3a44b8e0649a41a33b28ece3878e06103415f15187c61a89665011cdf66194013013817a0dd80ca0de8bf2004803e1d491462ab926a))))) (q (ReplayFast.packedGroup 3 0xbe803a1f380123c481962899122068813258388225888f2a106886e5638b462e8897d19bc44206841f70dd837e05091a1022d68e02289b1050c2fa207866e010803a19b804220781422eb82fa05e8e3a07d90de01c8c222be481f050837e2fc466f050837a2fc4143004866e289814230e836a00481422d5866e28982fa05e81f63c48cca5ec886a364858626341430db837e19b8042308817a43782fa38e8012013857615a819604d8ec6381814244e96f5050c0126bc96222898042261826e4ce80da05089320d781c2323413301385760048a2604c88e919bc3760d9837a) (ReplayFast.packedGroup 2 0x50c0124e3413300481421ee814204c8b2e0de804207d82fa00e8752301866d04cc17a43d82fa0de804238f814207d9122004803a3c487ce15d856a3818ec64f9813647b8c0e04c98a22f695f6698958e3718636401413307d81420de8042)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,52750191620),(4,38985),(8,18777626680879),(9,37062207509),(14,5437440933392),(15,8536398519326),(16,20486160),(17,3507191623460585785916),(19,23642258448),(22,3031142316867287814724),(27,3810678359985038564359),(28,25473600),(33,10217348112),(34,1182631123468701687310),(35,7854649092619276),(40,21140828491310070397572968685743907338),(46,17620128534558),(53,18423238672),(54,18423255056),(55,18423255080),(56,18422714384),(57,18422730768),(58,18422730792),(59,18406723600),(60,18692198929),(61,14655665782828),(62,9432588128809),(63,18406986257),(64,18692215337),(66,1580039402279736412494347),(67,10487889936),(68,10562743412218379),(74,2364576469925321793068),(75,7755418171906078),(76,61516),(77,234040258489755140096018130156560),(78,16797430325),(79,31451854381),(80,27266684968),(81,716185598646088958604742660),(84,9575584091084296),(87,4228730322440222),(92,37033488),(93,18961160208),(94,57420),(95,37033516),(96,37030988),(97,37030416),(98,5369799661584),(99,302813229870450939914884100),(100,36984848),(101,37001232),(102,1821356959566662660),(103,37030956),(105,12942920669221),(106,37001260),(107,4970497489263121),(109,2039539375133695492),(112,3879791311054715920),(113,6633810856234737169),(115,1173551972167253760008),(120,1182631122296839093767),(126,19229588496),(127,14312453722128),(128,28501420683),(129,19228539920),(130,19228548112),(131,19228564496),(132,19205209104),(133,19213597712),(134,19213605904),(135,19229596702),(136,15281261681694),(137,19228548126),(138,19228564510),(139,19213605918),(140,5040866502401553),(141,1755724313349639405598),(142,4547390194596881),(145,23794096656),(146,28089063952),(147,310085905488090068239824956),(148,28089061904),(149,28097977872),(150,23793570320),(151,28088537616),(152,28097976848),(153,7543155270130760),(154,12113723592720),(155,14312746848272),(156,14317310777360),(157,14317310775312),(158,14317310251024),(160,9016691144539152),(163,6697558347627536),(168,7755422209458206),(169,1739013713099000253272094),(170,28896464414),(171,8536398519313),(173,33195625519),(177,8259242594368),(182,5369799659536),(183,135404886476614556227601487753120772),(184,3525638437074768525883),(185,40703518),(186,49100318),(187,57488926),(188,2365190050809728528448),(189,2165708059414903824),(191,52213320708),(194,54362641417),(196,3525638437074768262703),(198,27841734646278),(202,49637952),(203,10633249059003911),(204,17617716805676),(205,9575580331675655),(206,9773223270416),(207,2032534757106648103952),(208,29971258910),(209,29980702238),(210,4240710536607596588),(211,192293),(212,6697560096447518),(213,15276432759838),(214,2050927599692047211550),(215,15281265646622),(216,15281264598046),(220,1896456403092398052495886),(228,210585003677627343542306196953094),(229,20354535019016),(231,909717852811735093652773413),(235,24336685096),(236,22180812840),(237,2977377303622342696),(238,4167881847233600556),(239,6626775407069740),(240,36375628804),(241,3175469517904042025),(242,13075389914142),(249,978588854893864497583775271),(251,2732029693699210629640),(254,7706261871647),(255,22449773608),(256,12942926960656),(257,1173551972171828457503),(258,9024411929242748),(259,6607282393104),(260,15829951124009),(261,9568939180062),(262,2365190050809743473784),(266,536483425548501598321080814600),(270,22457684520),(271,43862568),(272,29986192414),(273,455407760432806237996858384),(274,600895683631225670734854),(275,210563939406212475908921267066884),(276,2365153032512909377566),(277,6486041415454760),(284,7081562150051515396),(285,2365208205800232763422),(289,25143565356),(290,22987693100),(291,31586016300),(292,1714399496906738692),(293,16105366950957),(294,16105366950959),(295,7719687404166217),(296,4406517193772),(298,22549804118536),(302,11547563981557256),(308,1913121927165660678),(309,53849148516),(310,374320590958178968101763169294),(311,12942928594988),(312,12117487982636),(313,12942928582700),(314,12942121703468),(315,12942927009836),(316,8425176186527279),(317,16867190411817),(325,32128197166),(326,32124509742),(327,242584564304189999687926111827510),(328,32128179758),(329,6697148185386030),(330,317508567239328239902712159277),(331,8385998045649966),(332,8386960924679214),(333,1755617071521083989550),(334,23768619048),(335,23773338668),(336,23768619024),(337,23773338664),(338,23768616976),(339,17620132715560),(340,23773338640),(341,23785930798),(342,23785921552),(343,23773337640),(344,23768092688),(345,12937141966888),(346,23773337616),(347,23785930796),(348,23785920528),(349,23773335568),(350,23785930792),(351,23785918480),(352,23785930768),(353,6235407897090601),(354,6235405480645137),(356,28052742260783),(357,12652985735198),(358,53299670068),(361,27779461835821),(364,6021285087187328543),(365,9020280668180496),(366,7755418171906065),(371,4006808954802831390),(376,5408124764494778885),(378,9020143245492254),(379,191733853904514244860888523750414),(380,32939002489),(381,1922107267758424374862),(382,2365153036506424734249),(385,9019860298259496),(386,1182774463498660106760),(388,7330462311406608),(390,7588538510198198806),(395,9023584334597758),(399,1182847403730360622634),(401,4367061825906732),(407,13081444442176),(409,5769115597495098921),(412,12937258883112),(418,24878284840),(419,24878313536),(420,24878313512),(421,24877760552),(422,24877789248),(423,24877789224),(424,24861769768),(425,25147245097),(426,13077409504286),(427,12737578070569),(428,8386960923630638),(432,27779462887990),(434,63246260265947127541817227288064822276),(435,264706552796747125311184640184337),(437,4618384060760256576),(440,2364576152572185828895),(441,28123060271670),(442,620095929642037763842806313),(444,12457032570920),(446,15051293241),(456,2272034820627389470),(457,5444329621082100750),(458,17609114277928),(459,49641024),(460,17617733613632),(461,54912119865),(462,9023996384050300),(463,4313018957408813128),(464,5040591490276881),(465,25414662208),(466,49578028),(467,25399689260),(468,49608768),(469,49637932),(470,6380484798994472),(471,49638012),(472,49608748),(473,13940303408420362),(477,5769119446458199599),(479,4620496902260293167),(482,27841727306246),(485,9773216979984),(489,14537615926135822),(490,6633810993677638189),(491,25684639790),(492,25684639774),(493,25684671552),(495,25683591198),(496,25683622976),(497,25652386846),(498,25668649006),(499,25668648990),(500,25684630558),(501,3248795885818667054),(502,25684671518),(503,25683581982),(504,6626779440683052),(505,25682836510),(506,25668639774),(507,10669925612560),(508,6733021352591919),(509,2032317386957446462480),(510,9019310005573662),(515,25685221952),(516,34544122432),(517,25684173376),(518,34544120384),(520,25415737920),(521,34543592000),(522,13081981837376),(523,81287159565472967200949585341492),(524,17617736790080),(525,1755815795193099606046),(526,17617735737408),(527,17617467301952),(534,49753),(535,3848402203442170583593),(537,9020142170194496),(538,28640057416),(539,26475796552),(540,13081429209152),(541,22551819751941),(542,15146253621324),(543,521884210557540381143687499782),(544,6626772711931944),(550,11547563981541383),(553,28909018184),(554,151333),(555,26744757320),(556,9021509580406862),(557,17624984516701),(558,9022346555857950),(559,7472030344091780),(566,13308367836050475),(567,3898689038040734792),(568,29177483848),(569,52236872),(570,14312745768976),(571,56992328),(572,9019310557134878),(573,7614144648908872),(578,4616057141952789520),(581,15147727919134),(582,6777820216322720309),(583,7516093000895992356),(585,29446937676),(587,473682741978965156495147957295),(588,29446968908),(589,238782096078564764921972098362376),(590,31598679630),(591,29446968910),(592,31594452558),(593,16109670306893),(594,6627323279343646),(595,9015460644804624),(604,25323289755712),(605,1182775346344753384456),(606,14362246632987179),(607,7754882674137164),(608,5984763092229460492),(610,25305845916267),(612,4620287115562909308),(613,25303962394159),(615,470727291352053022616684885046),(623,7755422210506782),(624,6695632580418590),(625,32132898382),(626,374584230864816328992125377040),(627,20348493648391),(628,11267811418864700),(629,6196313745429),(630,7754462004811848),(631,8422764707355678),(632,3525638437832836807703),(633,32136568398),(634,4530004085365115982),(635,9022484563685472),(636,8388201372261454),(637,8389164251290702),(638,8389164250242126),(642,7329706915421200),(643,28076710984),(644,2310319198509756463),(645,28080914510),(646,28076710928),(647,28080905232),(648,28076709960),(649,28071464976),(650,7327980607000592),(652,32041082456782257098784838028384270043656),(653,1417707908624301344182796),(654,28076707856),(655,28080902160),(656,28080914448),(657,7361312107305545),(658,7361309690860049),(662,54784470100),(673,3175538573444667422),(675,1736520185248638581776),(678,3391637136106077200),(680,2365424451093895117944),(681,20348359430664),(682,2373185095926947011614),(689,15078611009614),(691,104037570685949022687928758380023822),(692,7732335187939068950),(697,20348090470920),(698,17621763291253),(699,6697558348467230),(704,11547151530494984),(705,2005243438909273206880),(710,6345580203065518669),(712,6777926045389853240),(719,29181657160),(720,29181669472),(721,29316411464),(722,29181132872),(724,1667993153059291884951560),(725,29156753480),(726,923852951184507168772),(727,14940904682057),(742,8671558930496),(755,1797748200695928533594172),(756,29719591008),(757,58046048),(759,58046076),(762,58042976),(764,57983052),(765,57997408),(766,7508583729109064),(768,58043004),(769,57997388),(770,15215893987917),(777,4620357742240767552),(782,7754871642034240),(787,4005858846571035678),(790,270394201083642558378704932905),(792,29986963486),(793,29963632718),(795,29963632670),(796,1050084190444613481553438),(798,7717767700085790),(799,12956593109114445),(800,29986954270),(802,29963623454),(803,7861124577673807),(804,20349700032520),(805,6695630567423504),(810,4620498492219506718),(811,29988594272),(812,29987545696),(813,34552525408),(814,34552521312),(815,29719110240),(816,34552001120),(817,34551997024),(818,15285308465248),(819,17622040162400),(820,17622040158304),(821,17622039109728),(822,17621770674272),(825,54788672612),(826,9019852240469008),(829,4935172998846480),(831,10563365377169932),(837,7825251402845774),(838,924830506475648326974356542),(839,3320853200953956392),(840,29578064524),(843,6777925768096812600),(846,15067034943261734),(848,9575446115261445),(849,974610342727126020),(850,9843960503838),(853,3736566273453140),(854,61399112),(855,221969),(856,61403208),(857,61403176),(858,61378600),(859,6200986838286414),(860,7709485203502),(861,9021516557622312),(864,221999),(866,1803272466922474500),(867,17617736785984),(868,31494184),(869,32926673529),(871,3753197047171799056),(872,15836113048105),(873,16270004777),(874,64301700),(876,63568073651977140977810310076635830796),(877,2309825930911571470),(878,1776792681414690534363704),(879,122227029633134600360853373874367529),(880,7516304245514867754),(882,2051523063031773305933),(884,16455391551023),(890,7660596386101762602),(891,5408724960405117452),(894,7614134965288990),(897,32823853),(899,28054352350285),(901,2042833947455684382839308),(902,1552199198264003588),(907,374480183000720914548827110414),(913,2365190191541578154014),(917,1398356445217061049996296),(919,2273726975477586990),(920,32139705456),(921,3880427929346805790),(922,1840993006346082891),(923,9024411930818684),(924,11546533056778760),(925,1016267061891960412168),(926,317508567655029874993927872590),(927,32111124526),(928,32107437102),(929,12956661828574736),(930,32139705390),(931,1419405118572229415671812),(933,34525462592),(934,32111107118),(935,8425176190214735),(937,6626778629036075),(938,2365478245306527170590),(939,7706256620560),(948,3446954265912301598),(949,34556715632),(950,32132915824),(951,67461744),(952,5444223793087928843),(953,17624992905260),(964,12104847342608),(965,32939243640),(966,32930855032),(967,300367044032324946204569094),(968,5444824332192471566),(969,13799290503712262),(970,33199815800),(971,3507191623389176437308),(972,12113438871568),(979,7156192815390700628),(982,1016267062166838319112),(983,4620074698266935326),(984,7719003027971148),(985,193353),(986,10422896589296136),(988,5444824331655598606),(989,19227761680),(990,25013055552),(1000,5848312833924126),(1001,64336504),(1006,9024137051861112),(1017,33750318204),(1018,33746123900),(1020,33750365820),(1021,14800224295966),(1022,898995844314880080894480),(1023,7754872447336478),(1024,33750349438),(1025,17280052851837),(1031,5408722897880764940),(1032,25919073061896),(1040,17625804552316),(1042,7330467016939536),(1043,17625798244476),(1044,17212676077692),(1045,17624992938108),(1046,9022070611558478),(1047,9020142155485214),(1049,808082850404388673848381966),(1061,34556722814),(1062,34556706430),(1063,32139698222),(1066,9024412203973758),(1068,1805117620769580325054526),(1070,8813030015597694),(1090,209703),(1091,22556247885832),(1092,23642804240),(1093,34527049824),(1094,34527049792),(1095,34527047776),(1096,34527047744),(1097,34527043680),(1098,34527043648),(1099,34527035456),(1100,8261390073872),(1101,34526523488),(1102,34526523456),(1103,34526519392),(1104,34526519360),(1105,34526511168),(1106,34525470816),(1107,34525470784),(1108,14310325665822),(1109,34523365440),(1110,9051127809368673),(1111,9051127809368641),(1112,997784606169147381768),(1113,17617435778088),(1114,52771204180),(1115,803237702392893705232059396),(1116,53287062532),(1117,1173552184036528524806),(1118,211834085243518044184108266167308),(1119,1624327501544697350),(1120,207637),(1121,54897675268),(1123,25682795550),(1124,18557997096),(1125,217929),(1126,1913047914542535684),(1127,53308075092),(1130,14223222167332911),(1136,217873),(1138,5985185304694526476),(1141,7330462823365648),(1142,192277),(1143,11547563983147528),(1144,2273198452367730718),(1147,221977),(1148,6849948453314016828),(1151,201509),(1152,203557),(1153,205605),(1155,209701),(1158,205607),(1160,9019867277580318),(1162,215849),(1163,193321),(1164,221993),(1167,1913121927702533642),(1169,997207017313610504200),(1173,221997),(1174,17615825162270),(1176,1015689790321778498568),(1177,2292234988274635866),(1178,17600787533854),(1179,52762799156),(1180,7444423326425715222),(1181,3525638437899406705199),(1182,54239194164),(1183,2292235121275726900),(1184,7642403933417935898),(1186,52775406692),(1188,42562251828),(1191,725946498753393391018445828),(1192,8259238911020),(1197,222017),(1200,205637),(1201,207685),(1203,201589),(1206,205639),(1207,207687),(1211,2292235123427421268),(1212,15146788415642),(1216,9019310957420048),(1219,4620076008523758717),(1221,217933),(1222,189261),(1224,195405),(1226,217935),(1230,18557997072),(1231,3525638438108794508862),(1232,53710728276),(1233,54381816916),(1234,14539269361929254),(1235,14820744338639910),(1236,7444246651476939818),(1237,7660419433590723626),(1241,207711),(1247,220001),(1248,6849948453987727420),(1252,7755227062114376),(1254,7328125833992717),(1255,1839371358076144644),(1256,7754874336090184),(1257,4295674929363328077),(1258,22551686058504),(1259,1930195823216424271259704),(1260,13238137075838520),(1261,1155104807126505140280),(1262,12956179172196909),(1263,7327705724375056),(1264,7330462831762448),(1265,600876859077984407522308),(1275,2318459291908639841836),(1279,199543),(1282,12116676345900),(1286,6795940580942199870),(1287,11696413729657868),(1290,426204295037472391680514088),(1291,19227778064),(1297,213885),(1298,15142745602168),(1302,211839),(1303,27777864353839),(1306,1182631125463984277516),(1307,605636461674484937817102),(1310,1913050875261915719),(1311,7825801957392448),(1312,15280861904926),(1313,4620286767258992252),(1314,6202225927150093),(1315,6651613117059732522),(1316,3470280120843918422072),(1317,3525638437832841018430),(1318,3525620211571242861118),(1320,1737314795980109926416),(1321,6625950615230480),(1323,15281262499358),(1324,28050321615941),(1325,9019310542442526),(1326,919384518555496378153596982),(1327,2199385739962074307661),(1328,4529861138228770895),(1329,1796244791125183973857856),(1331,28080914504),(1332,11288662530064),(1333,29316399176),(1334,6777679135236981304),(1335,25013055528),(1336,7821255587954192),(1337,25013026856),(1338,9024412203990142),(1339,2044411414842372),(1340,3172514639907844),(1341,54360804356),(1342,15281265650718),(1343,1418400383792542752460812),(1344,37030928),(1346,54251801700),(1347,502173798760983047820405915150),(1348,9021516561309742),(1349,17624184479856),(1350,213837),(1351,605618015142962318571576),(1352,6777926045394055224),(1354,31514664),(1355,15146235261024),(1356,2365694666793026124830),(1357,29397032),(1358,5984551365776792076),(1359,29316411488),(1360,32111124558),(1361,1624327023068713990),(1362,15147717433483),(1364,49638524),(1366,9024136248130686),(1367,8810893244166240),(1368,15354138523744),(1369,6975177233030160),(1370,29955759134),(1372,29719374944),(1373,6697558347635729),(1374,4620357829379846264),(1375,4006739005900602384),(1376,50166457),(1379,9024412199779454),(1381,1182631125464659834968),(1382,12991842437609560),(1384,195441),(1385,1634774616176614194193),(1386,310085905487808453944572988),(1387,3176523187991108638),(1388,2365622361189852445280),(1389,22076161580140),(1390,17622014145040),(1392,31514696),(1393,217969),(1394,4367268388039732),(1395,18557980688),(1396,211759),(1398,52234333268),(1399,1398799959849721401201160),(1402,32137863214),(1403,53823933444),(1404,52225928244),(1405,33208204408),(1406,12942918834216),(1407,2365622361190255098464),(1408,7755630235916360),(1409,31572943401),(1410,4293630719240207888),(1411,49638464),(1412,6627123837032488),(1414,24605645864),(1415,2256065174988944438),(1416,19227753488),(1418,4935164125789200),(1419,605636533662051137772044),(1420,49638444),(1421,6486035766738974),(1422,12956662097041455),(1423,135529755031934648351675347453876228),(1425,1182631125459949865998),(1426,9022342551894136),(1428,7825251418840142),(1430,25305844867663),(1432,211791),(1434,1795672887803702519822390),(1435,54910282804),(1436,3525638437626681007678),(1437,15138185559056),(1438,215881),(1440,191253),(1441,58043516),(1444,7755433775251486),(1445,64827014),(1447,25359772293128),(1448,2292235123427404852),(1449,14829627275259960),(1451,11546531981447687),(1452,3009111378123564813830),(1454,53702323252),(1455,3525638438107716548143),(1456,3031225658512388),(1457,19227761694),(1459,1568823456848660591286278),(1460,5444822201888692753),(1461,9022345488675401),(1463,1427171052375204763540484),(1464,9680745000),(1465,213805),(1468,215929),(1469,2365153141501999480862),(1471,2309826412214768164),(1472,4294759092917386256),(1473,15138986940432),(1474,4006528444047876174),(1475,25305980658223),(1477,17265532661832),(1478,16448426413097),(1479,12956661828607053),(1480,6636660998155059278),(1481,486197542063615797711706291247),(1482,13308230397105722),(1485,1106789374203755552349742),(1487,978617179869389265484938287),(1488,33733547055),(1490,2199384117898671316013),(1492,25682804782),(1493,2199385242148355480136),(1494,9575172042659847),(1495,4221572989527285292),(1496,31572922921),(1497,32941111450),(1498,3915752013915287648),(1499,10421522333454856),(1500,16865857206302),(1501,25682804766),(1502,17616928307264),(1503,29986177102),(1507,15285167402014),(1508,9019867292270622),(1509,5408725028990376460),(1511,9020142855974976),(1512,23655411776),(1513,17621231648846),(1514,34384944200),(1515,17620134838350),(1516,29986177054),(1517,17621231648798),(1518,17620134838302),(1519,5040866905054751),(1520,10421659772932616),(1522,1398937553754548664013832),(1523,997945749146440046600),(1524,17608308972560),(1525,34376539176),(1526,17600788060200),(1528,17616928276524),(1529,10421524081168904),(1530,1568823637203751918639110),(1531,12733923741726),(1533,17617733582892),(1534,19227778078),(1535,14312721633296),(1536,9845830342672),(1538,3447267967773725215),(1539,4294758820199579726),(1540,7330462699116560),(1541,18959849488),(1542,7330462287543312),(1543,14299567242256),(1544,7330453697608720),(1545,6854311523896047676),(1546,15275892972574),(1547,1210958715085090873458719),(1548,1913048671935287847),(1550,29568342077),(1551,620133921181593966676565037),(1552,13238137075839031),(1553,15353065020959),(1554,27848459206228),(1556,29172509316),(1557,17615841427496),(1558,12111571877928),(1559,1947669955690633221),(1562,9022345489989704),(1563,22556247885841),(1564,9022482927628873),(1565,909717852811735781662042168),(1566,25414924352),(1569,29316459669),(1574,4293630712663268382),(1575,909717834364427932820598838),(1577,4293630996131109918),(1578,12110759231534),(1579,6777679135236981289),(1580,7755433217146447),(1581,8811236573116536),(1584,12111564537896),(1585,307658572059995722030282806),(1587,25305576432205),(1588,10418428479541253),(1590,6741826462602252839),(1594,13201160483147270),(1596,6697147617007119),(1601,9021516559736878),(1602,7755421402054672),(1605,7330460157919278),(1606,3525638438107716549691),(1607,11546531174830609),(1608,3525620211088994632254),(1610,12110763425822),(1613,2291248034436639796),(1614,4294123988712968222),(1618,6200985751932958),(1622,3446952194126925854),(1623,1737314794333258403870),(1624,2365208205807219408926),(1625,5408302335622664716),(1627,6777926045390629417),(1628,4294124475277401128),(1630,14397424830795270),(1631,166693),(1633,12113434400805),(1634,17624992935036),(1635,9843947896336),(1636,6697973613379648),(1637,3507191623389176428589),(1638,1046738167531836422),(1639,3525638438107716564542),(1640,1398799166828401490661380),(1642,3525638437626680204831),(1644,3525638438108794502235),(1647,14932955402270),(1648,619953897476699137025269289),(1651,7516481198024580653),(1652,15243637947922488),(1653,6795940581481167934),(1654,9022345482116126),(1655,9022345482113054),(1656,7826005710933534),(1657,406301107635362116723529485316),(1660,6777926182829331000),(1661,14115949854084614),(1662,15075106159646),(1663,15075102227486),(1664,1154600016181929184260),(1668,9022346982653052),(1669,1990481442320702264094776),(1670,124177943911740474885187113502641156),(1671,27562822868484),(1672,10422896320336392),(1673,1398356445216923066044422),(1674,27779730794527),(1676,730711579122877517158170116),(1678,5300709908083658246),(1679,27771408772141),(1680,2032893778166183640080),(1681,5444224067965833735),(1682,3172514641744905),(1683,12733938434078),(1684,4620357753388974110),(1685,5444223104953635342),(1686,17624992905277),(1687,3731578298246188257800),(1689,22551820276231),(1690,11547426543669768),(1692,13001024641600),(1696,14317310742544),(1697,6777926045390630965),(1698,2010771183244316008815146),(1699,4295708253057735724),(1700,1570815993931440741947396),(1702,5407878471876104716),(1704,16940826664),(1707,371643503939319084194547897350),(1710,157518771098544631402550808070),(1711,1580279209741589348652104),(1713,12942928533520),(1714,192373),(1715,15212009559071),(1716,193345),(1717,15069466378270),(1718,15284771070048),(1719,7327985164106768),(1720,1804612365604391428),(1721,14317310774288),(1722,5985185027800979980),(1723,11549975743859728),(1729,2735381848740161130500),(1731,54255711289),(1733,729963943810173768708),(1735,17625798211648),(1736,7750749005292045),(1737,793556832439882901238845446),(1739,6777925768096804903),(1740,7751155010511373),(1741,8534120501312),(1742,6777926182829583911),(1743,3525638437832836807711),(1745,3320853202699618856),(1746,22551416047624),(1747,11407790176242180),(1748,58043488),(1749,12956662097041487),(1751,13081413442604),(1755,726226033510286662930026508),(1756,34523349023),(1758,14399151829447732),(1759,1173552185138463405108),(1760,14731241400416),(1761,4313266562281282590),(1762,16455395238447),(1765,9023998405966972),(1769,31438438969),(1771,6020580300234710542),(1774,2237908870760015924),(1777,17617735710784)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s688615,get4 s688615 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s688615 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4aa92b25b9951a47084ce0908152072839246189660e8890202847ef00496ce0a9931e1de99d1010c0122f28bba3908e4e386843e4d1896654293124c58eee5bc945201046bb2228c3639d444b3938e4249c843d0a9c01259a93225b340a30288e6906ac37a0a9837606a90be11290ea4348bf61d483225fb85e9112c0120a981aa42f83761a897ba29282f243186b90a9c37615e41ab0de837606a857a0a986a23a5925a49a844a1aec752089444b0048e965ee8a4a0bc8e3a55a8e0a05980ca11297221bf93d24f993ce20c951a357945a1da975a09081b206e86622eb9b52507896e2ac884e211849266795450bcd56a3a597ba1f385ea0bc960e0ca953e3ca9a520bb89c631e444b0048e965ee8a4a55a8e0a05980ca38e97224f493e65b9951a5118d5e131975a090846206c86622eb9b5225b90322ac8449198ce963338e4654f880e24542a700481aa0dd857a0328b3a0a981663828ece4f493e64f596e6357967a5bc975a09088d6234887606e884a0bf94f646191fa3a3845e1199b0e34b8ce50a9c0120dd8b3a15e81aa032855e49a874a630914638e82a64f493e64f393d65118d5e360945a59e96f223588d221d87ee19886ba192995d1aecf923e58f3e3d18ef620786ba1af832e141850e06e939d207d2921c746630048e0238e926a157903a40c93823bd8fca3f19492192866220a96ba6878e2d1fbc01206a837615e98c238e80ca2eb8bba25783225d682420ba81d206e94e6000954620a92d2225876a24b457b15e91564964743074872518dc5ca1334613074801246d966246e951a33989026eb896625a89b22b094b117bc75e55487e62c145bb2fd8cd114ec01238196e654684c65b384622ee9a01138c50e14484723c9443f004884a2118d55103c80a6b494910dcc01259a8bca49f90823df902d06ac1aa0dd837a057c0120dc803e38280ca1f18546059815e2ce90ea3b397d663093d24f993d65b9951a357967a5bc824261b88d206c806253f865e19294e667c82ea0e48aa90dcc37a45597d50d6d56a08b835d089c01244d821e2fd97ba0bb8a4a54f88b9087cbf60c841f70448481073ccc60c941ab0dd819706584865398595065c53a13883b210f96c63b48525060cbae0c9417b405908104dc0122408fc24d441330048b3a21295223d9910d04bc9ce4ec94f1037d33a18440873cf9b7d013ce222628fc252340433e1906a40b40130048042288813205e804e021814e06581aa060805604b80de1a180c62e690d238d965a07393e64f393d602e8d5e48c945a5bc9146090815263484324ec81d246194f6487887e68e8ef22968c2e66c412f0048042021818222b819607d8f625358bf216e40df021837606540870108bf20048a22037813604b8226021803a08742270d9804200480de2fc8a22087d3925ec41370da80de0108012288813205e837202e412f03780422fc801228893925df40df037813604b81420d98085052d1ee0b541370da812f0108bf20048a2233294d62d282ee6b5832217993a20a540df0108bf20048a2233280120108135013c04e037836606540df04b804201380de050836610341430d9803904bc36a01340eb68494d5037c1420108bf2207400b0028296552404f0108bf20048a2205e80ba42f812e03a814a0138b9a4518e363818ec64f396620878c0e32d97b221a835a06080de23d822622182f9089c7c615183fe08985350d6c0120108a2221e421f05e80ea052804e004804228880ba42f812e2e68e364518e063b193e63608bf233294d60bb821e074835a06080de678831f204881a17b831d0d6c2ee6b583220ca881261483470d780061d0421f00480422fc8a2233294d60bb8b3e05287c6151978e0d7822608796c606082b24649ad6586868a6d1414b01080122888bf20dd80ee0659a4103ac0422fc801228881aa03a855e1d283220bb82ea53594e6332834620a40eb0108012288981e06a812e02e8bf204c817a18d8cca53582ee6b580ea0c887561d898524578006002823231e40eb00480422fc8a2202e81aa18d8cca53582ee0d680ea46496c6122893205246370048042288813205e837331b97b24578bf90d6c53a06a80422fc8012288813233294d60bb9ad60c8875658c835a614961a347412f0108bf20048a2204b956a53589260dc818222b822a594437300480422fc812e04dd602535404304c801205e90fe18d892a0de836e3c48042289885a1a1837e154819638f8eca04d93e64f58c0e3088c1a304923236096f21f389ce3e58f923ba8f3a1fb81b2588801621b8372301911a6e5897e530958d0dccf923e5996e5488ef24d0934650383721838d463d583da14247ef0df836e0de804224a817a04c90fe0048f121548e3e3b2813630887ce3038a2623a87ee0d7492b0db837a0df804f15d804d214d11a6c7481f00489d91eec77259b46370db837a0df863519bc5c2191463715a804d022ce3e07480890bece3e07489b907dc36608a41a31d59611) (ReplayFast.packedGroup 6 0x748ba211e824230d9a4902cc76603a800a38d8bbe4f4837602280b24b1819a04881661e2874a015820219c412338d8bbe4f596f24f98d5e4f4951a5b988ba2ff88f623f890608c824206c81d207285461f183e653d94fe215865e4d1864a4ec40b31d980ea0028e362ef93d2511951a4f38376022929602c847e05381660658376059874a0588156053808a0808056048447f03a87660dd800a38d8bbe4f393d254694464a580b248e93d65bc93e635796e602288ba2ff88f623f890608c824206c81d207285461f183e653f865e19294e652486b626b848200a84c10f9c7c61518596539868a20d42330b282ce5244203059855e053837a314882a539868a1a582ea2e58aee0c58bea0808231066d44603a876622e8fc224086ce40a41230dd874a022855e1d9923a03a800a38d8bbe4f596f24f98d820748c5220a94e61ad847e1d0850a1e6819a0f940b338d88ba3f089024e0813640a88f61af8ef6059871d002c37602280ea1f380b22eb896a44b8c6e5f58cce5358b4a2cf99fe0bb99fa0d782b208c8122167800902cc37602280ea1d988ba3b393d24f993d65b9951a35796f20de912e5f5872a074816623d8bc6090979623f890602c809a0b282ce0c291863e5943a4b28ef23f88be11b3cef21b3491723f893105ec7fe05e487f389890226c40f323f8c2e3f1887e4a0408b03a876622e8ece4f993d647b92325bc8686031843610c80f265b95223e58ef20cd83660224337055816205983aa47e920a0bf918201980b70a182d5022c0ea1d980f20de88ba3b393d65bc86863e58ef254880c602293e648c8d5e4f4951a090837606c97aa44b93b209988fa23d892a25f80b66b8426755a8a0e3999ada66f826503cc366022885a2838afe1d9956a5ed9ada2b188a62e180f2278822e0dd960644b9b8a245408b1d980ea22e8ece4f992320dd868603184360e083360538166022853e50249db2f683e2276408b0cd816605881561d980ea22e8ece4f992321a180c610d93d65bc89ce5f0878a461920a4b8808a65b95220ea408b1d98b2a2c48bda22780890cdc37603a87660de88ba3b393e635780c60d986864f596f248c93d2546809e09081b207481be1f183362eb897e26189de4ec8c6e44b835e66f8ccd277c7c61a184320f384362969186634802a0e6853e24a97f61ac8526276912e1238d263a74337031876603a88ba3b393e6357824206f809e48c868610c93d65bc93d2546892623d80b65f9890226b91866cb8ce5027c09e0cd40b702d802a10d49af29c89064618bda4b28abe2188eee3e1426727d835659489de09947670dd837a4558c55044ce065b981121338aae1788d0a2d6459b26b907a26c411338196e65468aae131892a16681122408765020c0825a54c5f2fd913e53399dd316c67e1c09a252edc6c613148ef2c6896e4d143fb1c38d4503ac37603a42fb283956a0d699be33240eb1d483fa23b837a0d99b362fd914631682fa31b80ea33342fb07480c61a190d25c393e64f393d6357923259896f22ed82425f089ce4ec81562e580020bb92d2535889e3338c0e0be4c5b4508c57533836602e48ef0de83662fd914602e926a059808e23b4c53157995930cd1861188e8d0fec37a0d9803e0fe4c2b1d4836e45085561f18d8d0d2c34a35643fb44f83fa302c5561f1873123bc8ee3334c074518a0e55a99da18fccd62f494d5004c63e0044bff51a801104ec13a004478b1e280110c6c31a0044bfb6ba8011247c91e00446cf1b380112fccdbe0044b1b2c68011217c85e00447ab1ea8011113c44e004487721d8011178c5e200443930e480112fbda6a004498326080112f9cc7e0044be358f80112f6ce1a0044bcb54380112f1d53a0044bc363380112efd71e0044bbb6a680112edcd420044bb367980112e8dbae0044b9f6a480112e6ce160044b976cc80112e1cc5a0044b835d580112dfd3a60044b7b37a80112dadaae0044b536a280112d3d39a0044b376c880112ccd1ca0044b2f53180112c7d4ba0044b1768680112c1ce0e00446cb1b280112bed29e0044af769c80112aed3ba0044ab72d480112abd01e0044a7b5b38011292d16e0044a4745e801128bd7ea0044a274588011251c9460044a235228011281ca4a0044a03291801127fcc0a00441af06b801108ec23a00449e33728011276ce6a004498f4198011262cf2e00449572558011059c16600449532548011256c95a004495f2578011261cbca0044847211801123fc8fe004497f2ee801125bcbb2004415b0568011243c90e00449072418011055c156004484b2128011244c9120044903240801105ac16a00441630588011213c84e0044857215801125acbc6004496737c8011258ce0a0044933258801124ac966004492725b8011245d4be00448f725a801123ad54600448bb380801121fcc2e2df908921ed45a278927121bc01223f8c2e3d647ef0a986561fb486b0048bba2f2901a2969b7a42040a30048bba2f28a5a3818716)) (q (ReplayFast.packedGroup 6 0x8cc00a0ab40b70dd80b5071c67e316999a1dc880906dc7fe16f82e2191415f1958f463e199f23e4908e4208a762dd919e4d88c45046c8061af866e53640b70de80b600287520d9803e00191462fd808e16e8cce281811a1f3841636395a621490565d08a922d785f23fd819e13a411b02d8686002836600f80062ce80ca434970e4f993d6357923259e96f2090843221d88d267c81ba5b040b70de800a1d483664518bf649a80b604685ea5d9873a53940b7258800a0d9803e0018b3a03290d238e8ece4f493e64f393d65b9951a357945a59e82425d6986e21d88d206e884a21194f646181ae4828e8e11984fe5259509022d146417400b0dd836622e90ea00180ca2ce800a05381aa1a18ece04c93e64f591ee48c96f210c843665b8b220cd400b0018b3a032836600287ce22e90ea3b3837a4f493e64f5912e31b951a35791ee59e96f2090986e21d88d206c88460d783620a6808a68791d2046868665b80b5046c2ea00181aa539830617a408b018912e0018b3a5f586863e48f3a2b2955a0e48e99002c8ba43a8006022811a457915a0328b3a002836606a814e0578e3a25c93d24f993ce4f5951a357945a59e96f25d6824261b887623481ba212884668794f646181ae5af90b26c3879a3e58ef65ae41af2b0849252c88f5057c0060578595066c97e2488929046c37600280060d981aa0538b3a03288ba43a97d649a8e3a3b193d24f993d65b98d5e59e96f25e582425d6887623481d206e94f64619b0e4b899f25ac8f91002c686002408b22e90ea001864a0d9811a457915a20680ca2ce800a53981aa0ba814e25c93d24f993d65468d5e59e96f2090986e23499f206c8062022419721283a9046c376192800a0de8119002c00603290ea04c8b3a22e8ece4f493e64f393d65468d5e47b923259e96f210c843661b887623499f22c8996e6ce806a12e833649f824200281b638884d1046c36600180ca19288ba43a925a5f594e606a881638e82ea0538ec64f493e64f5951a357967a5bc975a090986e67c81b2022c392270400b00180ca234887622e843210d806a0cd82420e49b265b081160469351001c00a00195c1020c35e02094f9008c7522f79772415400700180220dd8751008c00a00880060de8089048cbf6413408b5c58bf662d4007008800642f800a43e90f62d5808a5e88d92162874a0d987ce0a8894a6d4869a1cf8ea9022c00a00190f62d590fa00890be1f2808a62a402300190be00290c643790e22d5836636488f2569874e04840070de800605980221d8800a2d581232fd91360d9804b11d8ccd008c37a0dd800a008911e012800604883661f3819a02e404b0de804a0088006059800a2d5911e4a883661fa8c6e3339b5257d955e56c955a40086a655e4023002802257040c74528195008c3760de800a001814e05980220d98e3a03188ba3b193ce51696624f98d820588b563a597aa5ed81d23dc819a1da97761c9851269185ae11c83da1e28b16500927a30d851d066ce96059874a05388321a68f7a0ba8b960c58bea32b83460a540c71d286a2157995d008c006059800a14f837a62a400700295c20dd837a0d9800600f800a30181d236480c60088241003c00e06b40070028006570419753397b903ad14a5ee40070dd800502ccb164b894f630d889e24189b1026c7161334007002804a031837a0b1800607181d25a74007002837a3a58b5662a80061f2808b0d98c6e0a885ce6d4869a3de8eaa0ba851a0d7400701280c60de800a4a882c63a588ba38d87aa4f493e64f396e65468d5e516809e09081520d981b202e80061789966131918645c92ca48d8b9e240899a12086c664640071f192a23a586fe20c868e3de82ea55d835e2bb8cae00181ae60e404b364800b03a800a0d98239002c3660268166053800a022876603a8376157874a49a80b24568c52283956a088882a46494e60ba8b960d783163309b525fe804a23740b30de80b1060cb92535409b03a809a25a800a55a8bae2838cca5358b3e2d297aa022876622e818245781963b193d24f996e63578d8206681b2099820324e8d69066c2ee55a8242025831e270978e08a82b2167868a18e92f21bf874a2099b6d060c0ea026896a0028bae28383763ff409b002808a03a876622e81820dd81963b193d24f993d60de951a3578d825bc88f623e826606c822e5fe8242005809a0b282ce066830a244890e08c419b3e48f963d18f3e3bd91aa13841973878d4a38e85461f197d662698a62aa961a1bb94e6197418300283760de812344b97a902cd12e1ca400b0d98376022876603a800a38d8bbe4f98d8202c8bae048814e059823e2e5855e1d282ea06094e61368829048c37603a80b2261897e2eb87660028e362ef93d65bc93e635793d254696e64f3808a22e812208c824206c81d20f985461f194fe583865e53982ea2bb95760c8800606b4123338966238d88ba36b890204d892a116812215187c65cd81b25b189b60058c366b84123) (ReplayFast.packedGroup 6 0x27b400f51287c21a38871001c37a001800a00391225e883661f38c6e5ee8eda55695f60209b520bb953e0a840070de800a003912200197a20d997ba281813e20882f1003c37a002800e45380a2381816600180ca03380fe0d997ba28581d239682421ae886e46e91b646f8d5e5b995d259e8b9a2ab97963dc927a59b934618488462c9888e23240ff15598a9033c36615e400f0288e060598006032800a431837a3a5800e3b393e60d98d5e5ee824228181b203397761f1869a1629791033d56a3a589c2033830e391400f028816600180ca431837a0028e9638197d60d98e3a06a97ba4968ec628193e655a8d5e09081b203f8bae3918cce5dd87be203953e2d082ee6e083560a2800e0ac40ff06e816600190c63818e3a3b193e6357975a4f3945a4f4951a5b98bfe2cc88f621391720bf92fa47e8e8e11984fe2488fc62dc9089028c37a00180ca0028e9602883664a887fa15b874a5ee8a0604f8e3a05188ba03f90c63b0864a04e865a4f993ce4f58832360945a59e876a05481620b4823e234850e36d832e11c9725054c00638e88ba3b093d659e93ce51693e635793d254690c603282425d682d206e88d621d88d22119a1e46181ae5af96b9051c366001800a3a587fa15b97ba281956a1d282262fd819e5bd822a391413f55a8e965ee87ce17a80ce1a68f7a08a89c6520969669440ff0028e960d987fa15b88ba00197ba281874a02892a20328e3a4318ec25bf93d24f993ce4f5944648c8d82516967a2a997c2273843203f8156058878a000920a4b4813e1da977624b85ae06588cd04fc15605895ee001800a3a597ba281956a0328832033868e3de822a1ad82ea52082b25ae8b962ac85be2eb93822ec40ff00180a20028e960d987fa15b92a222e8e3a3b093d659e93e648c8d5e4f4951a5ee8a0655a874a032824206c81ba13e80ce5dd85ae03f8bae3338afe23588762fb8952013814503fc00626089262138d89033ce9620c9a4e27040a3157800a3a586a25f8400b0de8009014cc160b7400b0dd80a20028052449836631b830a05f816600180ce1f38b3a1a180fe2fd85ba1d48a1636381d23b6824255690565a991bd03fc30a1a180062ce80a2014817e05980ce0d9800a381823a0d181d209091ba46f96e648a967a5bc97960e440a300280520dd91260b340530dd8051027ce061c592465f3880a0e192aa4ab96e648a8dee5e595dd014c0520c2817e0598006033836600291561a180a20278bf60238cd228581d2396824246e91b646f96e6574922a3dc96d25f083ee2598a35027c0a20c28686014817e05980060338e06617809e0748e5a09086ba46e91be14e922a273409f0d9823a05f8e060029156014816655a8a160278cd22eb962d028c30a1a183660029156014817e059800603380a202385ba28581d2396824246d91be574922a3dc96d210d8ae65db97c259b84b618440a30018b3a014830a05f81660338366381823a1c2809e0748e5a09086ba21b91b646f95d259e96f23dc8bf1027c30a1a18366002915605f816600180ce55a8a16676947e1278bae6d48ada2b8982a27881b209091ba46f951a48a88f6019cf6a39589120fb40530dd800a014913e0d98c09014c30a05f816600180ce0d98e0608e813e014867e1c5924601992ae46f880a02781521de877266640670c2817e00180ce014867e0598e061c592460e1838a5f3813e0d9823a48a967a5bc831e10c83362c889da02882420ca80fe46d88920198c2e59888ce11289b1028c30a04f967a0cd805205f8716059831e48a8006033867e38192460d9823a07281be1fb80a207140ff00182420ca91b622487a5014c36605f8e060c2816600180ce002915615587c62ce868603f883a36386fe583924618886260e083e659e822e647836253e88425b183020c180510f9c16649291be13198f2090422f0d997b229b8c0e002915615587c6363960e17f830a1a1800605f816638186fe61780ce08e81322ce813e48a967a10c88d24ea9a666c589da0a981be0108f5904fc36605f800a0dd8e82285956a08b89f615587c656b89c2376813d0e4c43628c84310d1d12631b8a1655097b63349b522b78ada39e930d0cdc0060338b0a39c432b001824246d91c259892b2202877216696ba22399f50c7c006436867e5bc8b2267c80ce48a84323d1877a0f78f862028eee4a992b24bb945a470908642089a6090417f0dd830a0d9800a001915615b92220c7874a5fd97761ec85d613b84de05f9762126431f002836645587c60cc430b0dd836600285790b8c43e23542cf15587ca39f883a363960e0ca874a18a86221f590aa375983d0abce82285951508cdb725f540b75ae966e1358b0624088f5002c3760de80b600281661d88232446836617a87ce0ab814e0018bf60878c6e2cd8ffe26f82ee1768a062a586ae29a86266e18f5d08cc2ae1a182320018b3a02d800a0598762434970e0de93d64518bf668542c72ba8f950abc0b605380060d981a9))) (q (q (ReplayFast.packedGroup 6 0x10bc00644c41ff00181fd10ac0065c044170019811104c0065f4440300198190f9c0065ff43bb001981d036c006036420f001820d082c00608242170018215081c00608143b700196210e4c00632541870018185064c006064437b00185610ddc00615043730018575035c00603540ef00180ed096c006096436700195010d5c00655f433f0018a190cec00628e43370018a410cac00628f431f0018a1d094c006094425f001825d0c3c006559430b00191d50c0c00658242f300195cd0aec006152428b001857d09bc00609b4273001827109ec00615a42770018f7509ac00615642630018339095c00615c424b0018581091c00652942430018551086c0060864213001821108fc006538423b001967508bc00656e416f001816d07cc00607c41fb00181f908ac0060954227001824907dc00609841ef001824505cc00605c41d300181ed039c00603940e300180e1072c00609a41c7001827506fc00609e41af00195ce1228542149843a53441ab1a7918d030c0c202a94f505ed4123398f524cf415f057837e00e415f001819600e819206b87820578a4215c8eae0ce8cf660781b25888216025867e2ce801600d8e5a04c926251b83d20f5817a1bf880a4a992ae598945a48a96f210d996e2c883aa2c591fa30b95d905ec006100415f00e81ae1e088ba38e8ebe4f992b6274800600e819606b88ba45781ba38e8ebe4f596f259e93ce51687821c4870605e8a1a05781aa60741bb0018a3a02e41af0018192065803a1508212054813e0ce8e3622e8eba4f493ce4f5944651696f206f887a05e81ba38d88ba06b417b38d88ba3ae93ce21e93d65bc945a1c488062c8882e3d1817a3e141bf22e803a1ff877a1dc880267c8b3a59a891a59b80c906ec65619a837103dc0060848542290981a09c80f660597b201d94e106bd5b620241970da803904fc006064854205940df0018542037403b001856a04f803a25a80721d2819206b8196069914e22e81ba38e81ca0748eca03493d24f993d64f8944659e937e4e091f240c88d22358ca62b0907210f83da10a41bb001856a0848a8506bc006064874a00e807225a856a06581a645681f63ab9ac65028686034845a0e0904a04c8a1e3088ca64e1937a4db937648c932a4658b7a51696f210b887669991de65b98422c584d1069c74a07141970db8039058c13a6a1414b49c93aa0ae93b100ec00615a874a064803a052815606b81c606591561a18e3a069403b001874a15a803a4559ac61b8816100ec006064874a15a88ba00e92a203781662ce8c4238d8eba4f393d651696f206e898625f81be21e908a42c93463f29b0e54841bf001874a00e856a064816631081ba25f8e364a880de22e8eba4f596f22ce876a1e4879e6d7864a4ec989d06ec00615a81920598e364a880de22e8eba4f596f24f3945a4f4944604f898a40e938240c8ef23f190b21288db905dcba60d540df0018a3a0548176037981504fc00615a86fe04f81ba25a807206481be0db9ac65028eae071845a0e0904a4538a1e3088e5a32993864de936e4dd92322de945a5bc96be07d8686034842e65b93b660c41f7001856a064940a15986f211141bf001819206e807225a813e1bf8e3a22e81be071915a07281d23b280d24f993d64f8923259e937e21d88d22358bee3298ac22118c22305984a4d0920a4b69b060f683d622841d300181922a341cb0018e3a01c856a3cc8c2256541c7001819215a9222363977617584ed06fc36e06ec0061bf856a06481ba2909ac6412940906ec0061bf813e065819215a8e3a00e815606b8686069c1a65bf403b0018e3a064856a00e87a22868eca09e82724f981b250b8d8214380363a94197001819215a819600e926a6078cc60cf41ab57c91fa06a41af001856a3a587f906ac0d22ce868604c88760ea96fd065c00628697fe6008a2904fc0061bf856a064813e08487c61658a9a09c8a8609a97f6052915a1e58ed604084e650286b212183ba1888411052c00615a8192084826a0258272165864a1f197f62a18156059833a32e8cc62ce8be60d883264f9829a09f814904fc36e04f417f4de95c622e9b5504fc13e4a84163001819215a883e36397521eb8d2217685d60c594a66b3413f001819215a813e2908a0a502413f001856a0648166310813e05480d22ce868604c8e362f993ce4f5945a5bc81622c890b1059c0060868a1a09c41530018a3a4f0413f00181921bf856a5f681fe6dc813e3648882280815104fc0065f69b7222e856a45680fe04f8c4238d8b3a3ae93ce4f5945a5bc8162422908e3f08fc63f28f4636e867620741631da87921e79b5e207864a6a141570018a3a608415300186a215a821a0ed94a1051db72363413f00180ee28e8d9e09e40ff001821a28697fd026ce0602640cf5e58dee0fb40cb261897e29640070dd8005028c8466d2408f13188f62f181f5008c4663a340070de8005002c75244e8451001c00a00180a2059836644e8bf60238022) (ReplayFast.packedGroup 6 0x2898fa2211962e01988f64c7951a4958aae07540671a188fa17d8ca64e1923201941d748993723da993632940cf004837e057803a004896a38180720438ece03493d24f993d64f8944648c967a4df8ae62358ca62118c1e61280ce2a9927e1699031033c01225a8072057803a381810e3b393e24df8ca603493d659e88d6211984a4fd8c0e2fb93e648c8ae64f4944603387c609082220e482820ba915a3de8f0a20a86fe40e40cf0db8013057803a0338012075829e01387161e0867e20292aa4a992ae511945a5bc81e22c899f221782f625f916a4d1935e311973d078c33e07880b908fc8a62389ad9013c29e55a82160cf810e092849e083849a040807e278401300e80121c5815e19e8a12057801219e803a1c580ce55a82160cf8e060138ece03493e64f592b659e880a1da823e088835a0bb89e22218af22348afe6b6404f55a82160cf80ba121915e2d58ac66b688a627e89e21458221004c15e00e80ce0cf8e06043804e3b380d238e93d24f993d648c967a5bc8ae62a983c61a189762ce885e67c98d22739b262358d46673801224488e90f1ce965ee42f75bc99f22c8922a00e8e0640c903a59a8fc23f192ee49983d23da987639488c24d3429f0cf914a5eb421b2f5953d078cede12141d70cf826a0868e82083816605c836601e807e14b974a37689f1033c36a033411f13188f6047923d033c33e057803a381810e03481e2092915610b95160ab84761a187a204c81d65b9944605186fe0a78bae2618cd230389e642c827251c814e48c80cd0a7d60e17f86fe2ce803a381903240e966a2cb8fc23f1926630f829e22583da2b48d39051d1560928146602883d075c7a22ce8686034922649792ea505843221d88d24ec96de07596c1078c15e04380d200e8e063b393d24f993ce5b9951a5119232360945a2b9804e1e88e3a2a981e20bd85e23518afa13185060e3815a46699ce25693810bdce3a1e8803a381870a169966e070901a0328c3e42241c30c688f62ff8ee221394f5013c15e00e8e063b393d65bc967a4f992324f480d20cf824205998aa08381720d986866348b3a21793b211f805610c9b265b0846e244804d066c3a64809235057c15e0df81c1057c1c2057803a381833e0bd956a09187820c0825a0a2963a38e93d24f996e65468d824ad819a202425b09680d60bc80e20b9822260a86321fc82b216886d229788bd066c13a0858e0609b850a05383660268dee131805611886521cd8d464c1802a0668bfd0c0c21608380d6126420f06f81c608383650bdc36a07042470cf82ba05984de0358365070c15e00e8e060b6837202c833e0c7896a01c80f2085925a45682f638e8ec64f493e64f8951a5118d824df8bce40c8ca63038c1e41c817a09780d60bc82e6088982a1ef88120ac89fe0c841970dc9972197415f00e871602c833e01c896a0c7837204386fe381815e085925a45686a20bd882a38e876a1ef8ec64f493e64f8951a360937e3298c0e3078c1605e825e03582f20b9982a60e89fe0ac417b0728a220d9892623d80563b888e9057c03a1c580f302c836e0cf40b30dc84b605c83660bc820e071403b00e837e02c40e7064827102cc15e09180b20cd825645284da064826203a84d25ef83c654a40b300e82461e0815e38e83022ef93e64f393d648c92b6516967a03c867a202871202c80d22a993aa5f086e620b817a2c98bed02cc03a0918e3a0c08bbe4f992b61e080f219e880a1bf8196064833a02c826e03680e612082e607040b31c4878238e8bbe4f98d8269193ce516966222e81b20ed964669580160f686e602c86c103cc03a091878238e83022ef95c64f3945a03c93e64ad81964f5967a36081920de83ae0e5809603582f203881060b981c21bf880a0b493aa2359a6623a40f325f80f1070c3160c88a9e0a59b52168859e1fc81c10ebc37a07281b20ed87260ec845a2b386fe1f843970ce80ee06f4303064824638e803a1e0815e0cf830219e8196085826e02583962848eca04093e64f393d648c8d82516967a5f08aa61b992e224b847e2338b0e21281790e5c21609984822508d610c0c37a10582f206f42470578376091833664542470dd803a22e819608480de064813e0728e36025824619e8be65bf93d24f993ce4f5944648c92b659e84324ea83ce144880a1da877a1dc8302149845a12381363a78d261468fc60eb8bee0e5850d146d03240b80ca172966d144c03a19e8e3666196fd0f7c4ba0f7850f2c9927d0ebc43e6d292ed091c2120bc81ae46383ae1d58245001c00658a450b00189c913fc0062a642f700182f5062c00606244fb00189090b6c0060b641c300181c10a3c0060a342830018281043c00604344e700187f5138c00616d44df00193bd136c00625344d70018e85134c00633d44b70018a29128c0066b7449b0019ae5124c0066a044870019111120c0064ce447f0019aed11dc0064c044730019705114c00633a444b0019909111c0063fe443b001998d)) (q (ReplayFast.packedGroup 6 0x38d803a0198bbe4f496e6018817e084812e0118bae04481aa09780d60bc80e20b9823a0c88daa179918e06641ab08482ba1c58e060018a220d9809a13183fe0e0845a11581aa149412f004806205f821238d803a0198bbe4f5967a4f992b64f494461c58e0640c903a3f28eea011811204b814e00180d60bc82e6066876a463880a16b86520b4927a6998319066caee1aa835e1a4864232e8cb23ee417f0da806504bce061c58bbe4f4944640e951a5b989822ff809a023884e1728199044c2ba07f81720d982f208281c5018c0660df806209a8151018c17e2d5812e00e80661c58e060048e362ef93d25b985e24f396624f992b60ce867a202836a1de87720758bae26198b2044810a25689aa26d8062074c3c207441d7019803a1c5801238d812e2ef93e64ad867a20287721de843a4f3966248c93d251196e60ce8e0640c907204281d6053826e0258c9210c8ae60e3999a0f896a1075ce062ef93d2511903a2ff8a82044417f004806600e812e0ce871619f915e10180b904bc0660ae96e204b9535052c2ba08481e104bc01238d803a0198bbe4f992b61c5880a10e81e1019c06605f836e092812e052992904bc06605f824a04b414b0048066308896a01c8ca64dd96f24de91964dc9446546936e076803a381814a610996e69981d659a417f004817e019412f0db806f0ca81bd019c1da00480660cd824a455806e04b99c205080e904bc0660cd915602e82c201bc06645583360048d72045806e2eb8cd23368ad62d798462a5823a0a04117092990501bc1da00e806635c80d2004806e092833638186862ce81325478ef204b9032514944251391965bc9a66045814a61082a6084814e09c411700e81da0198d722ce8012381806e034868604c951e3bc812e40c94524658876699932a3bd915609283363109516387824e56a8f463cf879268a966e5ae8b522f2811657b412f3f08fc6524947a408406f01991560928336076801200e8e061bf8d8e20f98aa054876a1f197521eb864a2ce80d231085da04c9516387852209c814e05c8366015806e2eb982d01bca2621190b25189466546967a4778a2d019c1da004803a3818e362ef93d24f993d65b9944648c8d8259e822201b85e20af806603493aa2a98ae604b9032032918659b878e691412f03493aa3818fca49f8b6a2c996ad019c03a38181da0048e362ef93d25b9822201b82be17893d65bc93e648c833a0198bae261897e30e868604b40670bd833a01b822201983c50afc15a11884c5019c01238d81da00e8bbe4f596f21a193b24f992324f4944638190324e0966a3f18fca01983ee0af86190bdc2220b0c142004406f088801238d81da00e8bbe4f5967a4f992324f4951a4f3871a0bd80d24ea8aa607583d65ab81e627382c201b42f7004822200e81421c6870a38d81da2ef93d65bc93ce51693e648c93d2511951a5b9833a0f186864ec82f621a80ca1e6966d0bdc1da1a189ce00e871a1c280120bd84b205a84260f486c90bdc1da1a189ce004803a38188f62498bc623f94920fb80be26b41bf12481fa0ed848206181bd088c242088823262a81da034801238d803a2ef93d659e93aa5bc8e062ce984263191de25d9a6665e80c908cc2420544223090801238d803a2ef93d65bc967a4f4951a4f3871a05498aa2ce9a66052984207541db00481da25a8c2201c8ca64dc937a4db951a511932a516822254d82320f3952a00e8e0625a90323f0903a47c80123968c226658ef60e48ef205a947a42c82f626e43cf08c80120dc81da308896a01c8ca64de932a088836e54d936e5169372546803a38186fe1c6905e453839212c83ce3bb891d0f3c012396803a3818c2225a8ca64db9372546937a4ca945a1c6839212b81365af93765bc808641f90163e043930048e5a308896a00e8e062fe8b32213884642c8a460bdc79a0798b1508cc0120dc81da308896a01c8ca64de82220db95364659372511951a4dd936e00e82125f5914e08c814e28884fe02591de2cb42335bc801200e8e06699814a29e422300481da05fcc2225a807205f8ca5076c1da15e81da0dc822201186a23a59791088c3720e581e206183b507cc3a665f8861011cb3a004803a3818e363ae93d24f393d65b9951a511967a5bc9a6605288766108162075966a26180ca49f920e461966e011815a11a83a613241d7381870a07541e30ce80ee07141db0dc801200e8e0631081e2050823262a815238d8b3a3ae93d24f393d6511966259e96f2699814a21d984259a89860328bda46181da26d41e30dc801200e8e061bf870a1c68882050823238d81522ce8eba4f493ce4f5951a59e96f2699814a61081d7169966e0c680ca29e41530ce8152124818609d415f45c91ae07c40673f09491004c0120df8065033c716381880a4aa96e617892ae48a809e05699a102bc09602b8b4e131892611888e9019c0ce0c7801225a815e00e8e060db8072043824a10b82160348272083849a053818601e807e) (ReplayFast.packedGroup 6 0xa80430cd913e153402b1da80120ae803a1e18066010877210e802a1ea93d24f393d65b9951a598967a02b808e2eb91360198e36258814a3918c0e5ec8c620428f16026845a131816a25689aa26d8892074409b0ae85321499736371961a102408f44d915259882ba0198e36258814a2fd8e4630397b20428a6e3c5808e28880d60bc82e6066408f38d8962026808e2f18982295888a2c3923648e811e3d380c212e934902bc0120ae876a00e880200482ba1da803a1e1814a00a80661ea93d65bc967a4f396624f4951a5b98e3625880421dc843a67c80ae131809a1168bae14c85265cd8dc658683fe55483660c99052001803236a40c70758a5902bc2ba056816a28880962ce88d63e49a66255907607489b5026c08e24988f648d884623f919d019c2ba059833e0d684de04982f1010c0120ae876a1ff803b451883a664868a61e402b1da82ba00a874e664402b1da82ba10e878603d80fe06b800606783fe14d4013019837e026802a25f898600e806601087820048e5a1c58e0603180ae4aa92a64ac96e6574966257185e20af9a4658e95ee0cd934230d888a21e89ba07a80e9031c09a00a897e2618bae00e806601087820048e5a1c58e0607696e617882be02b92a64ac95d251695c6691963a57b934230d908e3d08b5611240af026803a01980421e08716078409b00a897e261803a01980421e08012396871638180ae03192aa4a992ae4ac96e6511966251696f2571963a0cd952a21e811204d8ef640b8fc20e7809a053895a16c84a104dc0ca516897e261806601087820048e5a00e8716381927e59b902e420845e04d9265044cbae01980421e0801239686563d19082423901262c8afe3e240c700480ae00a803a01980421e08e5a1c58e0620281fe031952a3b193d24f5967a044895e0b284a9044d6e604e8e065e5966e03282ca4ea40c7019803a1c580421e089d102bc33a00a897e261803a01980421e08012396871638181da5b980ae4a992b2598945a571963a0a2952a0e581be053836631085b26cf84ce0158db20e88bd902bc0ae07696e603b833a00a803a01980421e080123968716381880a54d813a3b193e64f38d82516850a59b80ca30d908e3d08d9102bc33a0048042396803a38180ae4a992b251695c658e828a54a81be3d18c4266a40af00e806601087161dd8d9100ac03a01980421e08012396871638180c600a80ae5b9944617882be40c903a3f08fca04492a64ab95d248a9a462da999a04e8f064668425044c03a019871601080c61e081e102bc0c600e806601087821c592aa078402b031801200a803a01980421e08e5a1c58e06163864e19983d228492aa4a992ae0cd96e65469446574922a17882be40c903a6918f723f08fc657b94f606c93f2697842602b838e293887a3c240c70048066010878200e8716381817e511820a07c92a64ac945a57180c604441f300e802a05f96e65468e060198716511903a40c8fc607c816a0828fca01082be0048782396880a04e96ba57b81e6088952a0b48ec64f5967a699422300480660108782396803a1c58e0651b966907cc03a019871638184ce17281f1082c03a38180661c5817e51190323f1903a54696e6004802a0108782396858e07c814e07f92a64ac945a571963a0cd952a12899963bc8c4242c41ff00e806601087821c5865220241f300e8e06019871601082be004878239684ce2cc892621388460e991fa48195da0bf93f2079946e3c2417f00e806601087821c58e064aa93d2202963a1a09529031d66a2c78c36648402b00e806601087821c58e0600a81da511903240e8fca05f80c6078c67a20240c700e8e06019871601081da5b982be17887820048e5a4a992b257495c6691963a2da8ef63c19a32031417f00e8e06019871600a81da511903a01096e60af85e2546833a1e08012396864e19983d24a992ae574922a6918f7214182fe06c92be05f814e129826e025842105fc92633f9b4d00ac33a00e806601087820048e5a1c58e0603b817e07696e6546944640c903a3f08fca00a814e05a826e0e581b20a296463b193e64f38d824ad96621c9880a129813a2be966e0cb83ea33989ba3c08c3649f402b18d8029076c03a01980421e0871638192aa4f4880a58e86f905fc0ee0ce803a01980421e080123968716381858e05f96e6546944640e802a053839609b828a06c8ec659193e618099d100ac4ce2498d062a0802a07c417f00e8066010871638192aa4f48776044d63a54a40632768431010c0660df8041011c21214c85261aa863a5c64043044833601980420da80e9010c04601880d2019867a044826a0cd803a00487163818b3a05f821209c849a0538056491985e0e1812e1fb897e032804246181d6202840e4a9846e04d41d71de87b904bd3aa3d993b1044c046018803a38180663b393d659e93e64ad92324f494460048e361c5867a03496fe20284324ea8ae60e3877a1dc851a0f796a1011c0460cd8111011c012)))) (q (q (q (ReplayFast.packedGroup 6 0xbe82663328516535805224f8481044c1921d882563b9832636584ed01ac46e2438dc100ed922423908a3d18039019c36a01240530ce826e0148365016c376084956a0cf84160598402067807e01d8d1605d89e1014d6062e0404b00880121a180660448072014824a450836e30a87525de806e36380d21da977616b85de012805a4158bae2f7968601a8c223968ca602393724e1937a4dd8f3e48c91965bc89ce5db88762358f9621182de6ee406b01b82160c7820e126810201f8c82278405b008805209281120db806e034801230a80723da922e610404b014824a00491425de81120db87523639776177861e1da802201c86862ac8c1e3d0840a3ef8049014c11201c8066008868600489623b393d24f993d648c967a5bc93b23e598423e48f3e01680d223488762fb8ae610c88d601a8051016c066044807200886862588ece4f596f23e493b24f8937e4f396624f99232004810e38d836e308803e2c6805a32989ce25b917626a89022f680be69741130088012451811209287522fd977a664861e17e41272648cd1044c01245180660088686258811200f8e3a3af93d65bc87522fd81ba2ce82c5044c066258802200491461a187522fd81122ce8ece68593d5044db36035c14208c4067004827a1d3806645080d60db922236387c604a9775035c01201991421d3827a0088336664883e0d295161878d3e1ab8da213d85a252140670088686004806601c80d600f8e3a3b293d24f993d648c967a5bc89ce4ec8f966108f923cf811203488762fb96fe23585ca014c8466ee896e01441130088686004806601c80d600f8e3a3b293d65bc8f924f9923227393e24df93ce598827a0628c222c68ca62eb896e139917606c89b9035c0120db8067064874e09e91466648bf63489779012d9d63e440430cd9151008c012008828a010994a0df8049016c8ee329404b008828a010802b0cd830a0d980d608181c5008c0420048066016837e004806601081360048042019805a00a802201287aa4f992b61e081261bf880a2fd93ce516913638e81123038cce54f90423fc9ba504dcbf644d8f165ec8fa633341270048bf6010806644d80f7415808b2fd91363c597665ec82ee27b404b004806644d804206487622fd821e0bb953e0124067022837e0048bf600a808a1e0804238e806600889623b193ce51696624f992b61a0880a1bf80860ce80e203d8c0e62c94d62d282ee08792f207b85a21678c7103dc7021c38782004949a49d908e3d18f4200eda3e59b92de50f803a6af408738e89623b193e64ad87821a0880a1c0870e4f596f259e93ce516966236093d25468b3a21e94da6109a660219a3e59b81c230b8a7e4eb40e30ce81bd022c02a38e806600889623b193e24df93ce51693e6360804200483721d4808a308885a2c68ca62eb896e038876a5dd967216b8f463cf8f424d1921e49e845e3c8850607983f1038c37220a94e61a5868a0ba92f229780af2988c8e0d54067008802a38e804200480661e0837e0648762087965a0b993e60bc8d824ad83ad019c37a0088042004874e0ee808a28080ee06481ca57e83b5008c0120108022015837e016c3721a89635015c33e4544023008837e03880221a0802a1e08962010821638e801255a833e0c08bf60968cca09b8afe0d98172015805a1278aba27893d24f993d622192b659e96f2234880a21d93b23e498421c3870268f83fa02b80660308912370405b085826608094d5008c02a0388962010821638e80120dc82da52d8b3a4518ec64f493e64f393d64f896e65468d82516967a5bc937e21d80f60088c9a3078c1605e80960bc88d623481060cb88e9008c02a4238ca62c68f3e3d0896e4d1934248292da016884a10f895e00840f7004875261080420dc94b6451802a1da878e20a864a539868a4ec8f963e482ea41d8aee3298b1a015896e4d095ee02685c20af40e30108216038837e0cf83e5038c37a0108216004874e06481ca0bc80e20b984720c58c021d6829503cc28a0c78d7502bc80a3e4870e02b40673d1966e59e80ae3f58065010c36a00a814203c402b00480420ae802a0df80f5047d18e084961a16a82ea0d440f70db9949010c012010803e0df8029026d66e4eb40430db802900ec8fe5ca402b0048042026801200a824638d87aa4f3945a03d913600e82122fd80fe0448c0e39187d21f79649044c0122fd913634640ff2fd821244d8f1a3c5918e5ec8e4500ec0120da803903dc09a004803a09187aa4f992b600a89d2026801200e82461ea93d65bc967a4f3945a59893d25468e36258802a0ae815221e808630b86822ce94da6108f926999a3e3cf831a28b8a7e4d140871c0870e004908e4228f4668f80862408fd626a934622488460c68929021cf4659b943e0218fde2128b6e245409b004876202640af3cf927a02192de2128059026c2ba06495fa19c827603581c9023d41a3e4406759e96f223188464eb403b0ae914600e8606560916500ac012) (ReplayFast.packedGroup 6 0x908d8d008c0220508039017c00a0dc985900ec00a000912e1f282421cc4003002802244b803a31b87ce08b804a0cd833a43a88ba3ae93d24f993d648c967a5bc88766998162013805e1a180d22c88f9254893aa4778aa65bf8f3a3d5958e50091fe3ef916a4a2800201a83a9017c00a1f38c6e44b837213894e61a2905e1b686de54c8355013c00a1f38242114821236383621748626313404b00287ce31b912e3ff8cd62a2804a29a8ae22b7948256c404b0028b922e38043020958d00ec00a008912e00e824a0cd95160508e7d00ec00a008912e43a88ba00e833a2ce8eba4f5967a5bc9a6605097d61f282421a180d236391de58385fe25d89360fd910a504403b0088142002803a2ce802222e90ea3ae93d659e88765bc93ce59893d25b9912e1f28242363883a1bf864a3e48f3a57f9b525f5874a5838cd203485fe30388d20429b1625d403b0358023002912e319833e3348bf6002833e44b8c663348cd602c8a8a08b810e2d78ab22b6830e008824a5509515008c00a034868643a88ba3b289764f583d60f683d259e96f224d98ea234400b008800a42f90e643590ca437836e13e4023002803a00890e2433836a0104023013803a012802200290be1d48bf605080f5013c03a012802200290be431833605097b9012c00a42f80664318336045403b008800a42f90d243690c2092833600e81421d48bf616e8d8e65897b20a4977500ec00a43490da430833642f824a545909e57a8d122fd8125008c00a008803a01290e20a7403b00e802200290be43490da430805e0138752051405f09282ad00ec022002803a01290e2433828a35b404b008800a10b90c6014403b00290be43480f1008c00a439800a43590de10b40132228b01002c00a0df807a012805e30d8c2e008800a004807200e804238d91520ce8eca4f5967a4f3945a4f992b648c867a03480a2022843245a8fbe50090821858d323d4407b01e804a0178c3630b8022002801201c803a0108e36454833a3b293d659e867a5bf80d20288386031405f008800a004807200e80420128e363b293ce51693e64ad805e4228fbe022d13619e880a1bf8bf60228e6d017c022002801201c803a010804a38d91520ce87821de877201e8eca4f5967a4f396624f9923219e96fe03480a210c838a0e383864ea89da5ae89b626a921a017888e0fd407b0028782004807200e91362fd80fe3b940730da800b012803a004913a01e84fa002807230880861ea93e21d4937e3298bae0268872023869a3de8a5e0ba92f1026c00a01c804a308801200e913a01e84fa02187aa4f8937e3298bae4f3945a38d87521da97764228f1a3ef8e6d023c00a01c804a308801200e913a01e84fa02187aa4f8937e3298bae1d488721a3869a3de82ea02b92f1021c27a1fe400b004803a01e8bf6002407b0db804a00e8012050806744e824201597521d1979d015d13a1b59991012c0560df8049015c04a00e80120da8055012c03a008801210b913a04380d201289623b393d24f993ce4f593e25b991ee48c8d82516967a4df8ae6014807221d8bee23588d21d484122118e3a0db8aa6019864a20c876a5b7832e0578d4605684c21078505019c02200e801244e80721048aa60db8e3a2b989625f089ce0198c1e30589d645f82d5019c03a004913a10480720088ca62578a360c495c9014d13a0cf88b1012c03a004804a004874e00e913a09e8865012c74e09e913a0cf883e416976a3de403b00e837e012403b008804a19f80122fd806600e833644f8c5e16e97b65b581120348c0e5ec956a04b8a6e2a58a920148782396808e3cf90561bf880a4a992ae574945a48a967a69192765db88764f181de5b74053084826a09c81c6126818601e80521f79989014c23a111905500ec0660048022012867e00e809a38e8eca4f993d648c967a5bc99f2014802238e8eca4f596f259e93ce51693e6360804a19f8a121e080120348b3a02198425bf88d204681b62688725014cbf6085956a0cf8cca2bf8051026c03a0268022012965a4f596f259e93e648c8e3619f80120348b3a5bf88d62fb84325ab98ae3e485ca2119ab9026c066084803a008804a0048bf619f813e55a833e2ae8cca4f993d62bf923259e96f267c80530cf80d21278876234843222196c204189e100ec0660048bf601280220ce80e200e858606484720bb82e65358482332834209b403b008804a0048bf6019805259693d65bc93ce51696624f992b64f4951a38d80de258833a19f93b204a880a1bf870e1c0803a30b98b22bf94d661098ae02682ee29f8a82087814e249403b01287021c3801200e412b008804a0048bf6019805259693d65bc867e4ec93ce59893e648c93d25b98e360378962084833a677876a04d813a5a498b229b812a0e18ae61338096053826d04ac04a07592e204a413b5358cb60bb835d04dc7fe012412b29688fe04a8cde6af412b4fe8022012867e0048a5a3c388fe3e18f3e6af405308480e20ce956a)) (q (ReplayFast.packedGroup 6 0x5bc802231b8bf616e89be0cf8afe1a0887669994da3e48eea3ce9a5a0af8776202918657b876a1db96ba563955a1728efe3f984f212f8d2625e4053002802a001800243c802231b805619f80524498336095826a0d197b6334987238187162eb9b5254780d22ac8ae22b78eee3bc80c61da880a02780ce4a992b2056816a24084664d595d20638505014c05600090f200a8072002800243c80060158bbe4f992b64f496e622e867e0088c6e00a87ea08483760d887160a68051015c00243c802a001828a0ae837a22e87163af93d24f993d65b992b659e96f20af800a43c87761a08b3a21d880a246876e59b96ba49e941257b80c2226893500ac00a00a91160028066558805500ac00a000807a19f90f20ce800600880ba44988ba2ef93d24f993ce546923236092b659880261618192022880a00a81b2140826e025897500ac00a0ce802202e9126001800201e8026161819243c8bbe4f992b619f93d2546923236093ce598808a202876a023876e1dd93d65bc944622e8c6e0168afe535802a3e58f922d8887e2b2961d023c00a08583ca120826d022c00a00989ce0ce80ba44988ba00086fe1c18712022808e09b809612097c22a9843604182e61b0832253d8bae007839a02d408f002800206c83b669580161b092c64b7936653d890626c89b62b0889e3128b663378a522188931022c00a1bf833a02e8c6e085826609b84820f282e660a893e426832255c8af260340270028c6e1fa8212009835e0b9848101ec0060a288ba00090f256d800a0088c6e0008682001837a1c5828a22e80ee0ae90f20ce8776202876a1db802606c82162ef93d24f393d651196625bc8d6a36b802a016dada3328ab22eb899e40c903a26d8b76587402b2bf94d60588f923e58b6259b8eee5878f4a3394027002833a02e8c6e09b836204e83660aa9ad9001c00a000802642f9116449802a001805a01cc67e22e8eba4f992b648c93d25b980ae03487160af8aa6395876e202405b00280264498002001867e00a90be44588ba3ae93e64ad93d25b9802231b87ea08483620a6805a1c58053178880a00288ba3ae93d65bc867e2c8967a4f991ee2ce80d224689760b584ba18282864768935001c00a00a8022009912644590be000800601e88ba3ae93d65bc967a4f992b64f496e61a080521c582be1dd808e20240531a088ba3ae93d65bc967a4f992b60ee81920148776202876e02281060bc809a0724007002802644991160088c6e1fa821201c835e06482e60bc800500ac0220384027002802a0088c6e00980cb0cd85b9009c00a00a802231b80020098bf616e89be0cf8afe4408eca4f596f21a094da3e4800a3ba80ca1f9875e41540cb0028f3a556958e3f98dd1026c1fa0ed822650a40670ce863e01540270028002440802231b802a1fa82120d78362019829a1a08b3a0268bf60b982ea26f8ae229a8a6e02c80d25bf8eca4f993d647b967a5bc82d62358bee62b85c600996823c340b300282121fa82f2001836606483fe64e85263a28495026c00a2998a622f48b5e26f4057002833a61a402b002800243c802231b802a19f809a0cd8cd6334805606e9b520348ae22b7813202c8716031876a202809e4a9814e05a95d209c81b25b740c70028c6e53e82ea56c40b30028c6e0cd8cd26d48056098819210086ea07e83b639880365d7409b000867e43c88ba2ef93d24f996e648c92b602681ba02c87160af880a1dd876e0348e5502cc00206e809a02bc00a43c8bbe4f596f259e93e648c867e2ce80d25bf88762fb891a5f08f6a0ea834e24d409b0028c6e1fa82120d78da6019405b00090f22ef93d65bc967a22e867e0168b3a03496fe21d96ae2fb8f92246897647783aa18588aa0fd40670028c6e0ce8cd60608cd100ac02200a802200090f222e80661c5807206e8aba4f493e64f596e64ad967a5bc82be1dd89d201e808f1db808b2ce8876699891a53b407b0cf830101cc00a000871622e8c6e43c87ea084814a0d78bbe4f493e64f596e64ad96f20b986822ce82f2202891a3e48a221838bb61c8406700288ba0088c6e00090f20ee81560cf8eba4f493e64f393d651192b6598967a5bc80661a08b3a014880a2469a663e488761dd876a1db8f3a5ae966e56395ee3ef81de241903226d89b22b080c9014c8ba43c8eba4f596f2064967a4f992b636093d25468b3a5369a663e4887640980521ff83ae0bc810645c91a605b40670028c6e43c87ea084835e1a08b3a3e48f3a556958e3a286f62ea9005015c00a0cd9511014ca2e3d28a79008c36a000c00a0008022014806601581424548c6e08a81f62fd8661015c00a44b80561f087b661e8f7a20f4023002800244b802231b87ce01297a208a81f6198823632f868e106402301c833e00881420904073002800244b952e0088242050821a5e9402300297a2000c00a44b80020088c6e1f3806a1d48bf636389be08a81f60d783620c982ee2b8988501ac00a31b912e16e403b00287ca) (ReplayFast.packedGroup 6 0x3c3870a007401b000800a00190fe005868600e802621681a6446896a22e802a280802238f899601293e64f58c1230692325bc8f923e5996e5488ef22969346483940e636801900ac03a1d2827a064802603984020ef83b5001c00a000802600e87ce21691220218006570896200397a21048e3e00d802a011804a1bf8c0e20c80421a3835e0d581ee27f983900dc002002803a4488006570841238f8026003885a00d8c0e110804a3008851012c00243d959a2ef4037002803a448804200d404700095c23ef802a43d8bbe5689031010c00a00e80260bb82ea2d18f7a173402b0029715001c03a00a824a0014037002802600e87ce010402b002800200580d200e802644880862168962003841238f89964f493e64f5951a48c967a2a98ae623488d621d9a662fb8012028888e3518bda292815a0c688ea49e950a3f68dc1008c00a00987ea064802600582120dd81ca12080da12282e60114017002802600e8016322821601540170028002009803a017896a0dc87ce216802a0019aa243b88ba00893d24f896e6511937e3298c0e306804a01582060ed8366005805a1bf8035016c00200290ee25a903a26290322f38ef63bc934650e920a0e984be11788d9015c00a0dc87ce0d782e60ba82f253981ca0c18829012c00a000885a009803a017837200190ee25a80224f8937e3298c0e1f381921d2803720a94e61a282ea00d4023002800200e805e6a888ba00a8e3e0dc8022001402b002803a0dc80261f3821200a985642586b20658696047403b0df800100dc32227f835500ac00a0ae82121fa835e0b982ea02c400f000800a2eb896a00340270db8001008d0ee3ae400700297a1000c00a001833600e912631b85ba0028036009802a001833600e912631b8cd6334802200080560d181ba6d48e4a2b88ade012876a031405700280060cd803a44997b900ec36a00e405302f98d1012d0f21a080d2033403b00280060cd91260008e1e092951500dc00a00183364498002387828a545402b00280060cd91260008e1e09a9515009c00a001833644980023878256545401b10c842600683a9007c31a53d846a131400700280020078c6e001912e0138e3e0cf80230128069001c00a0078002387800638f833e085980e2218022009802a12188ae161836603b826d00ac9622ce8aba4f493d65b9967a23188d221d884a03480aa164945e0c6920e30c40270028002387801e0018e3e085833e6038c6e064826e08f800a0008e1e007800638f82160cf980e064826e01f809600883ba221842a2ce849e04080fa234894600d967a37693d613a8bc21d840230028002387833e10a8dfa54b8b8a54f4007002801e31b800238787ea084835e00891021a080260bb82ea2ce802a2588aba4f493d6511967a5bc8f923ce8d2a55690ba4458fbe4018716548903236b8dd625f8e5e14c800603482b900ac00a31b82121fa835e0ba82e600983620008e1e064837603981ca1ac80b201d80fa18e969600c96320739559008c00a31b87ea084835e0008e1e4478caa5568baa57d953e29a8bea0a8401f0028002387836a44b801e38f8c660cf97a63349b522b78ada2df89ea53a401f00287ca090803a20e874a583872e188862a14a40074ea82e1000c00600880020cd80e9000c006019800a008800644797ba015800a0088c6e001911e00087ea0848e460d783626d482ea0aa969656c40030028006447802206e805203488ba00090fa3b193d659e80a24ea93e64ad92324f49446546867a5bf89ce5f08aa600a82a22eb9b52016801e2f6893221280721b986c22968ce653d847a3f38dc101cc80a40c8fbe1df402b002805203493d659e80a24ea93ce59880220018afe54f802a2fb8b6207791e22634067002833e44797ad016cec24c68a79014c00654a800a008800644780520cf97b9014c00a008800644797ba01480572fd89be54f8fea17b8121014c00a001911e00881ba5ee8052258800231b90fa1c58ec64f493e64f596e651192b659e80560af8d6636b805a1da880a0b482ca235887669988d221291862238ce5016c00a31b805a0a88bae6d490323ef955d016c00a4478aa254f405700287ea01581a9014c00a0088c6e001911e0de8052064805a1a494de58c87da0ba835e0a380820ed958e0ec93ed016c00a06480520de83ba31b911e35981a21f9805607282060ed83b213b845658c82b618b8dc656340570bc825252b4053002837a1fa8212359800a3a29a8d00ad3aa2bf953e69988d62d888e9001c00a01491160088c6e032800a0088c6e00a8056000867e014911600191023b293e64f591ee48c967a5bc805a1618bf616e876206489be0cf83262bf9a6609f80d25bf98ae2fb82d60288aa64ea85ca3c7405b002800600a805600091023b293d65bc967a4f9923219f80520dd8b3a034896262b8bee3e489760289a2212e8f0e1859aca24d40570028052445802a00180020a282ba0de91022588ec24f493e64f596e64ad967a))) (q (q (ReplayFast.packedGroup 4 0x322803a1f382160d88016062827a06481a61d281ca446882a01d80fa18980320ac89fe0c9400f000800a0098006322803a1f382160d7912210b808601389620ba800e3de9bc620c90f613586fe58393d23ca9446609958d001c002002802600e87ce2168006004912a092883a3638af61d4960e1cb90ee189862a67e801a3298c0e309958e3989005006c00a000800600e80261f3801244a824a363875243b83323818af61bf801601b80d20b3868621693724e18ab65119232056816a40c97ca3f499a1004c00a0008016001868600e885a43f801a2588ece4f596f23e58eea004911a1d488b60028002005801a001868643f89623b393e648c803a009801200f89ce446885a4f596f23e48f3a3e580524f8937e4f4951a5b987ce3298c0e3048c1a309958e3f984f2349801e46184620568bba292401f2968a823be89322408ce5004c002004800643f885a005868600689623b393d65bc8f964f9923201493e24df93d2546896a5488ef23298c123068a5a4d0844e4b0815a218918624c80a60184013000800a00190fe21680161a1801a2588ece4f596f23e58f924f99232014967a4f496e603480124779a66028976e10c8ae61858f56500940e4b3926e) (ReplayFast.packedGroup 2 0x9801600e87ce0018c8a0858362000824a0c7970a09c81c602488e600b80f9000c002002801600386860098006322803a1f382160d8829a21690fe00489623b3810e4f993d603491ee48c967a5bc82d60148ae610c80a22348f920a1861634d8aca47393fe3d5401300280020098006)) (ReplayFast.packedGroup 0 0xa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z574:=zu 11 0 [10,3,43] (by decide)
  have Z575:=zu 11 0 [10,27,43] (by decide)
  have Z580:=zu 11 0 [9,3,43] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z638:=zu 12 0 [4,28,44] (by decide)
  have Z643:=zl 12 0 [13,8,4,28,44] (by decide)
  have Z646:=zu 12 1 [13,14,4] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z658:=zu 12 1 [14,4,28] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z706:=zu 13 1 [12,5,45] (by decide)
  have Z707:=zu 13 1 [12,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z734:=zu 14 0 [15,30,46] (by decide)
  have Z739:=zu 14 0 [12,6,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z765:=zu 14 1 [12,6,46] (by decide)
  have Z766:=zu 14 1 [12,30,46] (by decide)
  have Z768:=zu 14 1 [10,6,46] (by decide)
  have Z769:=zu 14 1 [10,30,46] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z902:=zu 17 0 [21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z946:=zu 18 0 [19,2,50] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z955:=zu 18 0 [22,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1052:=zu 20 0 [21,4,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  intro h12 h14 h16 h24 h40 h116 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u76 := (R u12 (m.sepC 11 (by decide)) 12)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u25 := (m.pinC 24 0 (by decide))
  have u89 := (m.pinC 24 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u9 := (m.forcedC 8 0 (by decide))
  have u73 := (m.forcedC 8 1 (by decide))
  have u78 := (R (m.filledC 13 (by decide)) u14 14)
  have u17 := (m.forcedC 16 0 (by decide))
  have u81 := (m.forcedC 16 1 (by decide))
  have u33 := (m.forcedC 32 0 (by decide))
  have u97 := (m.forcedC 32 1 (by decide))
  have u57 := (m.forcedC 56 0 (by decide))
  have u121 := (m.forcedC 56 1 (by decide))
  have b1 := C4Bank4242223x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have b25 := C4Bank4242223x25 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u25 (@R f) m.upC
  have b41 := C4Bank4242223x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have b49 := C4Bank4242223x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have b65 := C4Bank4242223x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have b89 := C4Bank4242223x89 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u89 (@R f) m.upC
  have b105 := C4Bank4242223x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have b113 := C4Bank4242223x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s688615 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(zu 60 1 [62,52,28] (by decide)),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z969,(zb 58 1 (by decide)),Z969,Z969⟩,(R u16 (zu 31 0 [30,27,15] (by decide)) 16),(R u78 (zu 45 1 [41,61,13] (by decide)) 78)⟩,⟨⟨(R Z193 u76 76),(zu 63 0 [59,55,31] (by decide)),(R Z193 u76 76),(R Z193 u76 76)⟩,(zu 22 0 [18,30,6] (by decide)),(zu 36 0 [37,38,52] (by decide)),b49.1.2.1.1⟩,⟨⟨Z330,(zb 17 2 (by decide)),Z330,Z330⟩,b25.1.2.2.2.1,(zu 39 1 [38,37,47] (by decide)),(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨(R u78 Z703 78),(zb 36 4 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,(zu 29 0 [28,31,21] (by decide)),(zu 43 0 [42,47,35] (by decide)),(zu 57 0 [61,49,41] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.2,(R (zl 61 1 [60,63,57,53,45] (by decide)) u118 118),b65.1.2.1.1.2,b65.1.2.1.1.2⟩,⟨(R u116 Z1024 116),(zb 61 0 (by decide)),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(m.sepC 33 (by decide)),(zu 46 0 [38,62,14] (by decide))⟩,⟨⟨b65.2.2.2.2.2.1,(zu 63 1 [61,55,31] (by decide)),b65.2.2.2.2.2.1,b65.2.2.2.2.2.1⟩,(zu 23 1 [22,21,7] (by decide)),(zu 36 1 [38,52,4] (by decide)),(R u116 b113.1.2.2.2.1 116)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(zb 21 0 (by decide)),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,b89.2.1.2.2.1,(zu 39 1 [47,55,7] (by decide)),(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z765,(zb 40 3 (by decide)),Z765,Z765⟩,(R u78 (zu 29 1 [31,25,13] (by decide)) 78),(zu 43 1 [42,47,59] (by decide)),(zu 58 0 [59,62,42] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.1.2,(zl 62 0 [63,60,58,54,30] (by decide)),b65.2.1.1.1.2,b65.2.1.1.1.2⟩,⟨(R Z1068 u17 17),(m.filledC 7 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),(zu 46 1 [42,38,14] (by decide))⟩,⟨⟨(R u78 Z282 78),(m.conC 4 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,(zu 23 1 [31,7,55] (by decide)),(R (zl 37 1 [36,39,33,53,5] (by decide)) u118 118),(R u116 (zu 51 1 [49,35,19] (by decide)) 116)⟩,⟨⟨Z479,(zb 25 5 (by decide)),Z479,Z479⟩,(R u12 (zu 27 0 [31,11,59] (by decide)) 12),b41.1.2.1.2.1,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z883,(m.conC 10 (by decide)),Z883,Z883⟩,(zu 30 0 [31,22,62] (by decide)),(zl 44 0 [45,46,36,60,12] (by decide)),(R (zl 59 0 [58,57,63,51,43] (by decide)) u52 52)⟩⟩,⟨⟨⟨(R u12 Z156 12),(zu 63 0 [62,61,59] (by decide)),(R u12 Z156 12),(R u12 Z156 12)⟩,(R (zl 21 0 [20,23,17,5,53] (by decide)) u24 24),(zu 35 0 [34,43,3] (by decide)),(zu 47 1 [45,43,63] (by decide))⟩,⟨⟨Z305,(zb 7 3 (by decide)),Z305,Z305⟩,b25.1.2.1.1.2,(zu 38 1 [39,46,54] (by decide)),(zl 52 0 [53,54,60,36,20] (by decide))⟩,⟨⟨(R u12 Z575 12),(zb 33 3 (by decide)),(R u12 Z575 12),(R u12 Z575 12)⟩,b25.2.2.1.2.1,b41.2.1.1.1.2,(R (R (R (zl 55 0 [54,53,51,39,23] (by decide)) u24 24) u40 40) u52 52)⟩,⟨⟨Z928,(zb 52 3 (by decide)),Z928,Z928⟩,(zu 30 1 [31,26,62] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zu 60 0 [61,62,52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(zu 61 0 [60,57,45] (by decide)),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z986 u81 81),(zb 58 5 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,(zu 31 1 [30,29,63] (by decide)),(zu 46 0 [47,44,38] (by decide))⟩,⟨⟨b1.2.2.1.2.1,(zu 63 1 [62,61,59] (by decide)),b1.2.2.1.2.1,b1.2.2.1.2.1⟩,(R (zl 22 0 [23,18,30,6,54] (by decide)) u24 24),(zu 36 0 [37,52,4] (by decide)),(R u116 b113.1.1.2.1 116)⟩,⟨⟨Z334,(zb 18 0 (by decide)),Z334,Z334⟩,b25.2.1.2.1.1,(zu 39 1 [38,35,7] (by decide)),(zu 53 0 [49,61,21] (by decide))⟩,⟨⟨(R u78 Z717 78),(zb 37 2 (by decide)),(R u78 Z717 78),(R u78 Z717 78)⟩,(zu 29 0 [31,25,61] (by decide)),(R u12 (zu 43 0 [42,59,11] (by decide)) 12),(zu 57 1 [59,61,49] (by decide))⟩⟩,⟨⟨⟨Z87,(R (zl 61 1 [60,57,53,45,29] (by decide)) u118 118),Z87,Z87⟩,⟨(R u116 Z1035 116),(zb 61 3 (by decide)),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(zu 33 0 [35,49,1] (by decide)),(zu 46 1 [47,44,62] (by decide))⟩,⟨⟨Z250,(zu 63 1 [59,47,31] (by decide)),Z250,Z250⟩,(zu 23 1 [22,31,7] (by decide)),(zu 37 0 [36,33,45] (by decide)),b113.2.1.2.2.2⟩,⟨⟨Z386,(zb 21 4 (by decide)),Z386,Z386⟩,(R u12 (zu 27 0 [26,31,11] (by decide)) 12),b41.1.1.1.1.2,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨(R Z771 u80 80),(zb 42 4 (by decide)),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u78 (zu 29 1 [31,13,61] (by decide)) 78),(zu 43 1 [41,35,59] (by decide)),(R (zl 58 0 [59,56,50,42,26] (by decide)) u57 57)⟩⟩,⟨⟨⟨b65.2.1.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),b65.2.1.2.1.2,b65.2.1.2.1.2⟩,⟨Z1078,(m.filledC 22 (by decide)),Z1078,Z1078⟩,(zu 34 0 [35,38,2] (by decide)),(zl 46 1 [44,42,38,62,14] (by decide))⟩,⟨⟨(R u78 Z287 78),(m.conC 8 (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,b25.1.1.1.1.2,(m.sepC 38 (by decide)),(R u116 (zu 51 1 [59,35,19] (by decide)) 116)⟩,⟨⟨(R u78 Z504 78),(zb 29 2 (by decide)),(R u78 Z504 78),(R u78 Z504 78)⟩,(zu 27 1 [26,19,59] (by decide)),b105.1.1.2.1.2,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z897,(zb 48 2 (by decide)),Z897,Z897⟩,(zu 30 0 [28,14,62] (by decide)),b105.2.2.1.2.1,(R (zl 59 0 [58,63,51,43,27] (by decide)) u52 52)⟩⟩,⟨⟨⟨(R u12 Z161 12),(zu 63 0 [62,59,55] (by decide)),(R u12 Z161 12),(R u12 Z161 12)⟩,(zu 21 1 [20,17,5] (by decide)),(R (R (zl 35 0 [34,39,43,51,3] (by decide)) u40 40) u52 52),(R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z310,(zb 9 3 (by decide)),Z310,Z310⟩,b89.1.1.1.2.2,(zu 38 1 [36,46,54] (by decide)),b113.2.2.2.1.2⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(zb 34 1 (by decide)),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,b89.2.1.2.2.2,(zl 42 0 [43,46,34,58,10] (by decide)),(R u116 (zu 55 1 [54,51,23] (by decide)) 116)⟩,⟨⟨Z941,(zb 55 1 (by decide)),Z941,Z941⟩,(zu 30 1 [28,22,14] (by decide)),(zu 45 1 [44,47,61] (by decide)),(zu 60 0 [61,52,28] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.1.2,(zu 61 0 [63,45,29] (by decide)),b1.1.2.1.1.2,b1.1.2.1.1.2⟩,⟨(R Z1010 u24 24),(zb 59 3 (by decide)),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(zu 31 1 [29,27,23] (by decide)),(zu 46 0 [47,38,62] (by decide))⟩,⟨⟨b65.2.1.2.2.2,(zu 63 1 [62,59,31] (by decide)),b65.2.1.2.2.2,b65.2.1.2.2.2⟩,(zu 22 1 [30,6,54] (by decide)),(R (zl 36 0 [38,32,44,52,4] (by decide)) u33 33),b113.1.2.1.2.1⟩,⟨⟨Z341,(zb 18 5 (by decide)),Z341,Z341⟩,b89.1.2.2.2.1,(zu 39 1 [37,35,47] (by decide)),(zu 54 0 [55,52,62] (by decide))⟩,⟨⟨(R (R u78 Z721 78) u80 80),(zb 38 0 (by decide)),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(R (zl 29 0 [28,31,25,13,61] (by decide)) u14 14),(zu 43 0 [41,35,59] (by decide)),(zu 57 1 [61,49,41] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.2.2,(zu 62 0 [63,54,46] (by decide)),b1.2.1.1.2.2,b1.2.1.1.2.2⟩,⟨Z1045,(zb 62 1 (by decide)),Z1045,Z1045⟩,(R (zl 33 0 [32,35,41,49,1] (by decide)) u33 33),(zu 46 1 [47,42,14] (by decide))⟩,⟨⟨Z260,(zb 0 0 (by decide)),Z260,Z260⟩,(zu 23 1 [21,19,7] (by decide)),(R (zl 37 0 [36,39,33,45,53] (by decide)) u40 40),(R u116 (zu 51 1 [50,59,35] (by decide)) 116)⟩,⟨⟨Z395,(zb 22 2 (by decide)),Z395,Z395⟩,(R u12 (zu 27 0 [26,11,59] (by decide)) 12),b105.1.1.1.1.2,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨(R Z775 u80 80),(zb 46 2 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u78 (zu 29 1 [21,13,61] (by decide)) 78),(m.sepC 44 (by decide)),(zu 58 1 [59,50,26] (by decide))⟩⟩,⟨⟨⟨Z148,(zu 62 1 [54,46,30] (by decide)),Z148,Z148⟩,⟨Z1100,(m.filledC 38 (by decide)),Z1100,Z1100⟩,(R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33),(R u16 (zu 47 0 [45,43,15] (by decide)) 16)⟩,⟨⟨(R u78 Z291 78),(m.conC 6 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,b89.1.1.1.1.2,(zu 38 0 [34,46,6] (by decide)),(R u116 (zl 51 1 [50,49,59,35,19] (by decide)) 116)⟩,⟨⟨(R Z538 u9 9),(m.conC 5 (by decide)),(R Z538 u9 9),(R Z538 u9 9)⟩,(zu 27 1 [31,19,59] (by decide)),b105.1.2.1.2.1,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z902,(zb 49 1 (by decide)),Z902,Z902⟩,(zu 30 0 [22,14,62] (by decide)),b105.2.2.2.2.1,(R u116 (zu 59 1 [58,51,43] (by decide)) 116)⟩⟩,⟨⟨⟨Z179,(zu 63 0 [62,55,31] (by decide)),Z179,Z179⟩,(R (zl 21 1 [20,23,17,5,53] (by decide)) u118 118),(zu 35 1 [34,43,3] (by decide)),b49.1.1.1.2.1⟩,⟨⟨Z317,(zb 10 1 (by decide)),Z317,Z317⟩,b89.1.1.2.2.2,(zu 38 1 [34,54,6] (by decide)),(zu 53 0 [52,55,61] (by decide))⟩,⟨⟨(R (R Z643 u9 9) u14 14),(zb 34 5 (by decide)),(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,b89.2.2.1.2.2,b105.2.1.1.1.1,(R u116 (zu 55 1 [51,39,23] (by decide)) 116)⟩,⟨⟨Z946,(zb 55 4 (by decide)),Z946,Z946⟩,(zu 30 1 [26,22,62] (by decide)),(zu 45 1 [47,41,37] (by decide)),(R (zl 60 0 [62,56,52,44,28] (by decide)) u57 57)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.1.1,(zl 61 0 [60,63,53,45,29] (by decide)),b65.1.1.2.1.1,b65.1.1.2.1.1⟩,⟨(R (R Z1014 u24 24) u52 52),(m.conC 1 (by decide)),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R (zl 31 1 [30,29,27,15,63] (by decide)) u80 80),(zu 46 0 [44,38,14] (by decide))⟩,⟨⟨b65.2.2.1.2.2,(zu 63 1 [61,59,55] (by decide)),b65.2.2.1.2.2,b65.2.2.1.2.2⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(zu 36 1 [37,44,4] (by decide)),b49.2.1.1.2.1⟩,⟨⟨Z349,(zb 19 5 (by decide)),Z349,Z349⟩,b89.2.1.1.2.1,(zu 39 1 [37,55,7] (by decide)),(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨Z739,(zb 38 5 (by decide)),Z739,Z739⟩,(zu 29 1 [28,31,61] (by decide)),(R u12 (zu 43 0 [47,35,11] (by decide)) 12),(R (zl 57 1 [56,59,49,41,25] (by decide)) u121 121)⟩⟩,⟨⟨⟨b65.1.2.2.1.2,(zu 62 0 [60,46,30] (by decide)),b65.1.2.2.1.2,b65.1.2.2.1.2⟩,⟨Z1056,(zb 62 5 (by decide)),Z1056,Z1056⟩,(zu 33 1 [37,41,49] (by decide)),(zu 46 1 [44,38,62] (by decide))⟩,⟨⟨(R u78 Z275 78),(zb 0 2 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,(zu 23 1 [21,7,55] (by decide)),(zu 37 1 [36,33,5] (by decide)),(R u116 (zu 51 1 [49,55,35] (by decide)) 116)⟩,⟨⟨(R Z403 u80 80),(zb 24 2 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,(zu 27 0 [25,19,59] (by decide)),b41.1.1.2.1.1,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u16 Z787 16),(zb 47 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,(zu 30 0 [31,28,62] (by decide)),b41.2.2.1.2.2,(R (zl 58 1 [59,56,50,42,26] (by decide)) u121 121)⟩⟩,⟨⟨⟨(R u12 Z152 12),(zl 62 1 [63,60,54,46,30] (by decide)),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1112,(m.filledC 61 (by decide)),Z1112,Z1112⟩,(zu 34 1 [38,42,50] (by decide)),(zu 47 1 [46,43,39] (by decide))⟩,⟨⟨Z300,(zb 6 3 (by decide)),Z300,Z300⟩,b25.1.1.1.2.2,(R (zl 38 0 [39,36,34,54,6] (by decide)) u40 40),b49.2.1.2.2.1⟩,⟨⟨(R (R Z562 u73 73) u76 76),(zb 31 3 (by decide)),(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,(R (zl 27 1 [25,31,19,11,59] (by decide)) u76 76),(m.sepC 42 (by decide)),(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z921,(zb 50 2 (by decide)),Z921,Z921⟩,(zu 30 1 [31,28,14] (by decide)),(zu 45 0 [44,47,37] (by decide)),(R u116 (zu 59 1 [63,51,27] (by decide)) 116)⟩⟩,⟨⟨⟨(R Z188 u76 76),(zu 63 0 [61,59,31] (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,(m.sepC 22 (by decide)),(R u116 (zu 35 1 [43,51,3] (by decide)) 116),b113.1.1.1.2.2⟩,⟨⟨Z322,(zb 12 2 (by decide)),Z322,Z322⟩,b89.1.2.1.2.2,(zl 38 1 [39,36,34,54,6] (by decide)),(zu 53 0 [52,37,21] (by decide))⟩,⟨⟨(R u78 Z653 78),(zb 35 3 (by decide)),(R u78 Z653 78),(R u78 Z653 78)⟩,b89.2.2.2.2.2.1,b105.2.1.2.1.2,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z960 u17 17),(zb 57 3 (by decide)),(R Z960 u17 17),(R Z960 u17 17)⟩,(zl 30 1 [31,28,26,22,62] (by decide)),(R u78 (zu 45 1 [47,37,13] (by decide)) 78),(zu 60 1 [61,52,44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b65.1.1.1.1.1,(R (zl 60 1 [61,56,52,44,28] (by decide)) u121 121),b65.1.1.1.1.1,b65.1.1.1.1.1⟩,⟨Z979,(zb 58 2 (by decide)),Z979,Z979⟩,(R u16 (zu 31 0 [29,27,15] (by decide)) 16),(R u78 (zu 45 1 [37,61,13] (by decide)) 78)⟩,⟨⟨Z194,(zu 63 0 [55,47,31] (by decide)),Z194,Z194⟩,(R (zl 22 0 [23,20,18,30,54] (by decide)) u24 24),(zu 36 0 [37,38,4] (by decide)),b49.1.2.1.2.1⟩,⟨⟨Z331,(zb 17 3 (by decide)),Z331,Z331⟩,b25.2.1.1.1.1,(zu 39 1 [38,37,55] (by decide)),(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨(R u78 Z705 78),(zb 36 5 (by decide)),(R u78 Z705 78),(R u78 Z705 78)⟩,(zu 29 0 [28,31,61] (by decide)),(R u12 (zu 43 0 [42,47,11] (by decide)) 12),(zu 57 0 [61,49,25] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.1,(R (zl 61 1 [60,63,57,53,29] (by decide)) u118 118),b65.1.2.1.2.1,b65.1.2.1.2.1⟩,⟨Z1029,(zb 61 1 (by decide)),Z1029,Z1029⟩,(zu 33 0 [35,37,41] (by decide)),(zl 46 0 [47,44,42,38,14] (by decide))⟩,⟨⟨b65.2.2.2.2.2.2,(zu 63 1 [61,47,31] (by decide)),b65.2.2.2.2.2.2,b65.2.2.2.2.2.2⟩,(zu 23 1 [22,19,31] (by decide)),(R (zl 36 1 [37,32,44,52,4] (by decide)) u97 97),(R u116 b113.2.1.1.1 116)⟩,⟨⟨Z382,(zb 21 1 (by decide)),Z382,Z382⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zl 39 1 [38,37,35,47,55] (by decide)),(zu 54 0 [52,62,22] (by decide))⟩,⟨⟨Z766,(zb 40 4 (by decide)),Z766,Z766⟩,(zu 29 1 [31,25,61] (by decide)),(zu 43 1 [42,35,59] (by decide)),(zu 58 0 [59,62,26] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.2.1,(zl 62 0 [63,60,58,46,30] (by decide)),b65.2.1.1.2.1,b65.2.1.1.2.1⟩,⟨Z1070,(m.filledC 14 (by decide)),Z1070,Z1070⟩,(m.sepC 34 (by decide)),(zu 46 1 [42,62,14] (by decide))⟩,⟨⟨(R u78 Z284 78),(zb 0 5 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,(zl 23 1 [22,21,19,31,55] (by decide)),(R (zl 37 1 [36,39,45,53,5] (by decide)) u118 118),(R u116 (zu 51 1 [55,59,35] (by decide)) 116)⟩,⟨⟨(R (R Z484 u9 9) u14 14),(zb 26 2 (by decide)),(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,(R u12 (zu 27 0 [19,11,59] (by decide)) 12),b41.1.2.1.2.2,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z894,(zb 47 5 (by decide)),Z894,Z894⟩,(zu 30 0 [31,14,62] (by decide)),b105.2.1.2.2.2,(R (zl 59 0 [58,57,63,51,27] (by decide)) u52 52)⟩⟩,⟨⟨⟨(R u12 Z158 12),(zu 63 0 [62,61,55] (by decide)),(R u12 Z158 12),(R u12 Z158 12)⟩,(R (zl 21 0 [20,23,29,5,53] (by decide)) u24 24),(R (R (zl 35 0 [34,33,39,43,51] (by decide)) u40 40) u52 52),(zu 47 1 [45,39,63] (by decide))⟩,⟨⟨Z306,(zb 7 4 (by decide)),Z306,Z306⟩,b25.1.2.1.2.1,(zu 38 1 [39,54,6] (by decide)),b113.2.2.1.2.1⟩,⟨⟨(R u12 Z580 12),(zb 33 4 (by decide)),(R u12 Z580 12),(R u12 Z580 12)⟩,b25.2.2.1.2.2,b41.2.1.1.2.2,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u40 40)⟩,⟨⟨(R Z933 u81 81),(zb 54 2 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,(zu 30 1 [31,22,14] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zu 60 0 [61,62,44] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zu 61 0 [60,57,29] (by decide)),Z35,Z35⟩,⟨(R Z988 u81 81),(zb 59 1 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,(zu 31 1 [30,27,23] (by decide)),(zu 46 0 [47,44,62] (by decide))⟩,⟨⟨b1.2.2.2.1.1,(zu 63 1 [62,61,47] (by decide)),b1.2.2.2.1.1,b1.2.2.2.1.1⟩,(zu 22 1 [23,30,54] (by decide)),(zu 36 0 [38,44,52] (by decide)),(R u116 b113.1.1.2.2.1 116)⟩,⟨⟨Z335,(zb 18 1 (by decide)),Z335,Z335⟩,b25.2.1.2.1.2,(zu 39 1 [38,47,55] (by decide)),(zu 53 0 [49,37,21] (by decide))⟩,⟨⟨(R (R u78 Z718 78) u80 80),(zb 37 3 (by decide)),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,(zu 29 0 [31,21,61] (by decide)),(zu 43 0 [41,47,35] (by decide)),(zu 57 1 [59,61,41] (by decide))⟩⟩,⟨⟨⟨Z88,(R (zl 61 1 [63,57,53,45,29] (by decide)) u118 118),Z88,Z88⟩,⟨Z1036,(zb 61 4 (by decide)),Z1036,Z1036⟩,(zu 33 0 [37,41,1] (by decide)),(zu 46 1 [47,44,14] (by decide))⟩,⟨⟨Z251,(zu 63 1 [55,47,31] (by decide)),Z251,Z251⟩,(zu 23 1 [22,31,55] (by decide)),(zu 37 0 [36,33,5] (by decide)),(R u116 (zu 51 1 [50,55,59] (by decide)) 116)⟩,⟨⟨Z389,(zb 21 5 (by decide)),Z389,Z389⟩,(zu 27 0 [26,31,59] (by decide)),b41.1.1.1.2.1,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨(R Z772 u80 80),(zb 44 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u78 (zu 29 1 [25,21,13] (by decide)) 78),(zu 43 1 [47,35,59] (by decide)),(R (zl 58 0 [56,62,50,42,26] (by decide)) u57 57)⟩⟩,⟨⟨⟨Z141,(zu 62 1 [63,54,46] (by decide)),Z141,Z141⟩,⟨(R Z1093 u81 81),(m.filledC 31 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(zu 34 0 [35,42,50] (by decide)),(m.sepC 47 (by decide))⟩,⟨⟨(R u78 Z288 78),(m.conC 9 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,b25.1.1.1.2.1,(zu 38 0 [36,34,46] (by decide)),(R u116 (zl 51 1 [50,49,55,59,35] (by decide)) 116)⟩,⟨⟨(R (R Z509 u73 73) u76 76),(zb 29 4 (by decide)),(R (R Z509 u73 73) u76 76),(R (R Z509 u73 73) u76 76)⟩,(zu 27 1 [25,31,19] (by decide)),b105.1.1.2.2.1,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z898,(zb 48 3 (by decide)),Z898,Z898⟩,(zu 30 0 [26,22,14] (by decide)),b105.2.2.1.2.2,(R (zl 59 0 [57,63,51,43,27] (by decide)) u52 52)⟩⟩,⟨⟨⟨Z173,(zu 63 0 [62,59,47] (by decide)),Z173,Z173⟩,(zu 21 1 [20,29,5] (by decide)),(R (R (zl 35 0 [33,39,43,51,3] (by decide)) u40 40) u52 52),(R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z314,(zb 9 4 (by decide)),Z314,Z314⟩,b89.1.1.2.1.1,(zu 38 1 [36,46,6] (by decide)),b113.2.2.2.2.1⟩,⟨⟨(R u12 Z589 12),(zb 34 2 (by decide)),(R u12 Z589 12),(R u12 Z589 12)⟩,b89.2.2.1.1.1,b105.1.2.2.1.2,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨Z942,(zb 55 2 (by decide)),Z942,Z942⟩,(zu 30 1 [28,22,62] (by decide)),(R u78 (zu 45 1 [44,47,13] (by decide)) 78),(zu 60 0 [62,52,44] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.2,(zu 61 0 [57,45,29] (by decide)),b1.1.2.1.2.2,b1.1.2.1.2.2⟩,⟨(R (R Z1011 u24 24) u52 52),(zb 59 5 (by decide)),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(zu 31 1 [29,23,63] (by decide)),(zu 46 0 [47,38,14] (by decide))⟩,⟨⟨b65.2.2.1.1.1,(zu 63 1 [62,55,47] (by decide)),b65.2.2.1.1.1,b65.2.2.1.1.1⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(zu 36 1 [37,38,44] (by decide)),(m.sepC 50 (by decide))⟩,⟨⟨Z343,(zb 19 1 (by decide)),Z343,Z343⟩,b89.1.2.2.2.2,(zu 39 1 [37,35,7] (by decide)),(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨(R (R u78 Z723 78) u80 80),(zb 38 1 (by decide)),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,(R (zl 29 0 [28,25,21,13,61] (by decide)) u14 14),(R u12 (zu 43 0 [41,35,11] (by decide)) 12),(zu 57 1 [61,49,25] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.1.1,(zu 62 0 [63,46,30] (by decide)),b1.2.1.2.1.1,b1.2.1.2.1.1⟩,⟨Z1046,(zb 62 2 (by decide)),Z1046,Z1046⟩,(R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33),(zu 46 1 [47,38,62] (by decide))⟩,⟨⟨Z263,(m.conC 0 (by decide)),Z263,Z263⟩,(zu 23 1 [21,19,55] (by decide)),(R (zl 37 0 [36,39,33,53,5] (by decide)) u40 40),(R u116 (zu 51 1 [50,59,19] (by decide)) 116)⟩,⟨⟨Z398,(zb 22 5 (by decide)),Z398,Z398⟩,(R u12 (zu 27 0 [25,31,11] (by decide)) 12),b105.1.1.1.2.1,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(zb 46 4 (by decide)),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,(zl 29 1 [28,31,25,21,61] (by decide)),b41.2.1.2.2.2,(zu 58 1 [59,42,26] (by decide))⟩⟩,⟨⟨⟨(R u12 Z149 12),(zl 62 1 [63,60,58,54,46] (by decide)),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1101,(m.filledC 47 (by decide)),Z1101,Z1101⟩,(zu 34 1 [35,38,42] (by decide)),(R (zl 47 0 [46,45,43,39,63] (by decide)) u40 40)⟩,⟨⟨Z292,(zb 5 2 (by decide)),Z292,Z292⟩,b89.1.1.1.2.1,(zu 38 0 [46,54,6] (by decide)),(R u116 (zl 51 1 [50,55,59,35,19] (by decide)) 116)⟩,⟨⟨Z555,(zb 31 0 (by decide)),Z555,Z555⟩,(R (zl 27 1 [26,25,31,19,11] (by decide)) u76 76),b105.1.2.1.2.2,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R Z907 u17 17),(zb 49 2 (by decide)),(R Z907 u17 17),(R Z907 u17 17)⟩,(zl 30 0 [31,28,26,14,62] (by decide)),b105.2.2.2.2.2.1,(R u116 (zu 59 1 [57,51,43] (by decide)) 116)⟩⟩,⟨⟨⟨Z180,(zu 63 0 [62,47,31] (by decide)),Z180,Z180⟩,(R (zl 21 1 [20,23,29,5,53] (by decide)) u118 118),(R u116 (zu 35 1 [34,51,3] (by decide)) 116),(R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z319,(zb 10 3 (by decide)),Z319,Z319⟩,b89.1.2.1.1.1,(zu 38 1 [46,54,6] (by decide)),(zu 53 0 [52,55,37] (by decide))⟩,⟨⟨(R u78 Z646 78),(zb 35 0 (by decide)),(R u78 Z646 78),(R u78 Z646 78)⟩,b89.2.2.2.1.1,b105.2.1.1.1.2,(R (zl 55 1 [54,53,63,39,23] (by decide)) u118 118)⟩,⟨⟨Z954,(zb 55 5 (by decide)),Z954,Z954⟩,(zu 30 1 [26,14,62] (by decide)),(zu 45 1 [47,41,61] (by decide)),(zu 60 1 [61,62,52] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.1.2,(zl 61 0 [60,57,53,45,29] (by decide)),b65.1.1.2.1.2,b65.1.1.2.1.2⟩,⟨(R (R Z1015 u24 24) u52 52),(zb 60 2 (by decide)),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R (zl 31 1 [30,29,23,15,63] (by decide)) u80 80),(zu 46 0 [42,38,62] (by decide))⟩,⟨⟨b65.2.2.2.1.1,(zu 63 1 [61,59,47] (by decide)),b65.2.2.2.1.1,b65.2.2.2.1.1⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(zu 36 1 [37,52,4] (by decide)),b49.2.1.1.2.2⟩,⟨⟨Z352,(zb 20 2 (by decide)),Z352,Z352⟩,b89.2.1.1.2.2,(zu 39 1 [35,47,55] (by decide)),(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z750,(zb 40 0 (by decide)),Z750,Z750⟩,(R u78 (zu 29 1 [28,21,13] (by decide)) 78),(R u12 (zu 43 0 [47,59,11] (by decide)) 12),(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121)⟩⟩,⟨⟨⟨b65.1.2.2.2.1,(zu 62 0 [58,46,30] (by decide)),b65.1.2.2.2.1,b65.1.2.2.2.1⟩,⟨Z1057,(zb 63 0 (by decide)),Z1057,Z1057⟩,(zu 33 1 [37,41,1] (by decide)),(zu 46 1 [44,38,14] (by decide))⟩,⟨⟨Z276,(zb 0 3 (by decide)),Z276,Z276⟩,(zu 23 1 [19,31,7] (by decide)),(zu 37 1 [36,45,5] (by decide)),(R u116 (zu 51 1 [49,55,19] (by decide)) 116)⟩,⟨⟨(R Z404 u80 80),(zb 24 3 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u12 (zu 27 0 [25,11,59] (by decide)) 12),b41.1.1.2.1.2,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(zb 47 2 (by decide)),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,(zu 30 0 [31,26,22] (by decide)),b41.2.2.2.1.1,(R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121)⟩⟩,⟨⟨⟨Z153,(zl 62 1 [63,58,54,46,30] (by decide)),Z153,Z153⟩,⟨Z1113,(m.filledC 62 (by decide)),Z1113,Z1113⟩,(R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97),(zu 47 1 [46,43,63] (by decide))⟩,⟨⟨Z302,(zb 7 0 (by decide)),Z302,Z302⟩,b25.1.1.2.1.1,(R (zl 38 0 [39,36,46,54,6] (by decide)) u40 40),b49.2.2.2.1.2⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(zb 31 5 (by decide)),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,(m.sepC 28 (by decide)),b41.1.2.2.1.2,(m.sepC 55 (by decide))⟩,⟨⟨Z922,(zb 50 4 (by decide)),Z922,Z922⟩,(zu 30 1 [31,28,62] (by decide)),(zu 45 0 [44,47,61] (by decide)),(R u116 (zu 59 1 [51,43,27] (by decide)) 116)⟩⟩,⟨⟨⟨(R Z189 u76 76),(zu 63 0 [61,55,47] (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,(zu 22 0 [20,18,30] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z326,(zb 14 5 (by decide)),Z326,Z326⟩,b89.1.2.2.1.1,(zl 38 1 [39,36,46,54,6] (by decide)),(zu 53 0 [55,49,61] (by decide))⟩,⟨⟨Z658,(zb 35 5 (by decide)),Z658,Z658⟩,b89.2.2.2.2.2.2,b105.2.1.2.2.1,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z962 u17 17),(zb 57 4 (by decide)),(R Z962 u17 17),(R Z962 u17 17)⟩,(zl 30 1 [28,26,22,14,62] (by decide)),(R u78 (zu 45 1 [47,61,13] (by decide)) 78),(zu 60 1 [61,52,28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b65.1.1.1.1.2,(R (zl 60 1 [62,56,52,44,28] (by decide)) u121 121),b65.1.1.1.1.2,b65.1.1.1.1.2⟩,⟨Z980,(m.conC 2 (by decide)),Z980,Z980⟩,(R (zl 31 0 [30,29,27,23,63] (by decide)) u24 24),(zl 45 1 [44,47,41,37,61] (by decide))⟩,⟨⟨b1.2.1.2.2.2,(zl 63 0 [62,61,55,47,31] (by decide)),b1.2.1.2.2.2,b1.2.1.2.2.2⟩,(R (zl 22 0 [23,20,18,6,54] (by decide)) u24 24),(zu 36 0 [37,44,52] (by decide)),b49.1.2.1.2.2⟩,⟨⟨Z332,(zb 17 4 (by decide)),Z332,Z332⟩,b25.2.1.1.1.2,(zu 39 1 [38,37,7] (by decide)),(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨(R u78 Z706 78),(zb 37 0 (by decide)),(R u78 Z706 78),(R u78 Z706 78)⟩,(zu 29 0 [28,21,61] (by decide)),(zu 43 0 [42,35,59] (by decide)),(R (zl 57 0 [56,59,49,41,25] (by decide)) u57 57)⟩⟩,⟨⟨⟨b65.1.2.1.2.2,(zl 61 1 [60,63,57,45,29] (by decide)),b65.1.2.1.2.2,b65.1.2.1.2.2⟩,⟨(R u116 Z1031 116),(m.conC 7 (by decide)),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(zu 33 0 [35,37,49] (by decide)),(zl 46 0 [47,44,42,62,14] (by decide))⟩,⟨⟨Z244,(zu 63 1 [59,55,47] (by decide)),Z244,Z244⟩,(zu 23 1 [22,19,7] (by decide)),(R (zl 36 1 [38,32,44,52,4] (by decide)) u97 97),b113.2.1.2.1⟩,⟨⟨Z383,(zb 21 2 (by decide)),Z383,Z383⟩,(m.sepC 27 (by decide)),(zl 39 1 [38,37,35,55,7] (by decide)),(zu 54 0 [52,38,22] (by decide))⟩,⟨⟨Z768,(zb 40 5 (by decide)),Z768,Z768⟩,(R u78 (zu 29 1 [31,21,13] (by decide)) 78),(zu 43 1 [41,47,35] (by decide)),(zu 58 0 [59,50,42] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.2.2,(zl 62 0 [63,60,54,46,30] (by decide)),b65.2.1.1.2.2,b65.2.1.1.2.2⟩,⟨Z1071,(m.filledC 19 (by decide)),Z1071,Z1071⟩,(zu 34 0 [35,38,42] (by decide)),(zu 46 1 [38,62,14] (by decide))⟩,⟨⟨Z285,(m.conC 5 (by decide)),Z285,Z285⟩,(zl 23 1 [22,21,19,7,55] (by decide)),(R (zl 37 1 [36,33,45,53,5] (by decide)) u118 118),(R u116 (zu 51 1 [55,59,19] (by decide)) 116)⟩,⟨⟨(R u78 Z502 78),(zb 28 1 (by decide)),(R u78 Z502 78),(R u78 Z502 78)⟩,(zu 27 1 [26,31,19] (by decide)),b105.1.1.1.2.2,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z895,(zb 48 0 (by decide)),Z895,Z895⟩,(zu 30 0 [28,22,14] (by decide)),b105.2.2.1.1.1,(zl 59 0 [58,57,63,43,27] (by decide))⟩⟩,⟨⟨⟨(R u12 Z159 12),(zu 63 0 [62,61,47] (by decide)),(R u12 Z159 12),(R u12 Z159 12)⟩,(zl 21 0 [20,17,29,5,53] (by decide)),(R (zl 35 0 [34,33,39,43,3] (by decide)) u40 40),(R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80)⟩,⟨⟨Z307,(zb 7 5 (by decide)),Z307,Z307⟩,b25.1.2.1.2.2,(zu 38 1 [36,34,54] (by decide)),b113.2.2.1.2.2⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(zb 33 5 (by decide)),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,b25.2.2.2.2.2.1,b41.2.1.2.1.1,(R (R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u40 40) u52 52)⟩,⟨⟨(R Z934 u81 81),(m.conC 3 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,(zu 30 1 [31,22,62] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zu 60 0 [61,62,28] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.2.1.2,(zu 61 0 [60,45,29] (by decide)),b1.1.1.2.1.2,b1.1.1.2.1.2⟩,⟨Z989,(zb 59 2 (by decide)),Z989,Z989⟩,(zu 31 1 [30,27,63] (by decide)),(zu 46 0 [47,42,38] (by decide))⟩,⟨⟨b1.2.2.2.1.2,(zu 63 1 [62,61,31] (by decide)),b1.2.2.2.1.2,b1.2.2.2.1.2⟩,(zu 22 1 [23,6,54] (by decide)),(zu 36 0 [44,52,4] (by decide)),(R u116 b113.1.1.2.2.2 116)⟩,⟨⟨Z336,(zb 18 3 (by decide)),Z336,Z336⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨(R (R u78 Z719 78) u80 80),(zb 37 4 (by decide)),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,(zu 29 0 [25,21,61] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zu 57 1 [59,61,25] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.1.1,(m.sepC 62 (by decide)),b1.2.1.1.1.1,b1.2.1.1.1.1⟩,⟨Z1042,(zb 62 0 (by decide)),Z1042,Z1042⟩,(zu 33 0 [37,49,1] (by decide)),(zu 46 1 [47,42,38] (by decide))⟩,⟨⟨Z257,(zl 63 1 [62,61,59,55,47] (by decide)),Z257,Z257⟩,(zu 23 1 [22,7,55] (by decide)),(zu 37 0 [36,45,5] (by decide)),(R u116 (zu 51 1 [50,55,35] (by decide)) 116)⟩,⟨⟨Z391,(zb 22 0 (by decide)),Z391,Z391⟩,(R u12 (zu 27 0 [26,19,11] (by decide)) 12),(R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u57 57),(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R Z773 u80 80),(zb 44 3 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,(zu 29 1 [25,21,61] (by decide)),(R (zl 43 1 [42,41,47,59,11] (by decide)) u76 76),(zu 58 1 [59,62,42] (by decide))⟩⟩,⟨⟨⟨(R u12 Z146 12),(zu 62 1 [63,54,30] (by decide)),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1094 u81 81),(m.filledC 35 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(zu 34 0 [35,50,2] (by decide)),(R u16 (zu 47 0 [46,45,15] (by decide)) 16)⟩,⟨⟨Z289,(m.conC 11 (by decide)),Z289,Z289⟩,(R (R u25 (R (R (zl 24 0 [25,26,28,16,8,56] (by decide)) u9 9) u17 17) 25) u57 57),(zu 38 0 [36,46,6] (by decide)),(R u116 (zl 51 1 [50,49,55,59,19] (by decide)) 116)⟩,⟨⟨Z512,(zb 30 1 (by decide)),Z512,Z512⟩,(zu 27 1 [25,31,59] (by decide)),b105.1.2.1.1.1,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z899,(zb 48 4 (by decide)),Z899,Z899⟩,(zu 30 0 [26,22,62] (by decide)),b105.2.2.2.1.1,(R u116 (zu 59 1 [58,57,51] (by decide)) 116)⟩⟩,⟨⟨⟨Z174,(zu 63 0 [62,59,31] (by decide)),Z174,Z174⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(R u116 (zu 35 1 [34,33,51] (by decide)) 116),(R (zl 47 1 [45,43,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z315,(zb 9 5 (by decide)),Z315,Z315⟩,b89.1.1.2.1.2,(zu 38 1 [36,54,6] (by decide)),b113.2.2.2.2.2⟩,⟨⟨Z618,(zb 34 3 (by decide)),Z618,Z618⟩,b89.2.2.1.1.2,b105.1.2.2.2.1,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨Z943,(zb 55 3 (by decide)),Z943,Z943⟩,(zu 30 1 [28,14,62] (by decide)),(R u78 (zu 45 1 [44,37,13] (by decide)) 78),(zu 60 0 [52,44,28] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.2.1.1,(zl 61 0 [60,63,57,53,45] (by decide)),b1.1.2.2.1.1,b1.1.2.2.1.1⟩,⟨(R (R Z1012 u24 24) u52 52),(m.conC 0 (by decide)),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R (zl 31 1 [30,29,27,23,15] (by decide)) u80 80),(zu 46 0 [47,62,14] (by decide))⟩,⟨⟨b65.2.2.1.1.2,(zu 63 1 [62,55,31] (by decide)),b65.2.2.1.1.2,b65.2.2.1.1.2⟩,(zl 22 1 [23,20,18,30,54] (by decide)),(zu 36 1 [37,38,52] (by decide)),b49.1.2.2.1⟩,⟨⟨Z344,(zb 19 2 (by decide)),Z344,Z344⟩,b89.2.1.1.1.1,(zu 39 1 [37,47,55] (by decide)),(zu 54 0 [55,52,22] (by decide))⟩,⟨⟨Z724,(zb 38 3 (by decide)),Z724,Z724⟩,(zu 29 1 [28,31,21] (by decide)),(R u12 (zu 43 0 [41,59,11] (by decide)) 12),(zu 57 1 [61,41,25] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.2.1,(zu 62 0 [60,58,54] (by decide)),b1.2.1.2.2.1,b1.2.1.2.2.1⟩,⟨Z1050,(zb 62 3 (by decide)),Z1050,Z1050⟩,(zu 33 1 [35,37,41] (by decide)),(zu 46 1 [47,38,14] (by decide))⟩,⟨⟨Z266,(zb 0 1 (by decide)),Z266,Z266⟩,(zu 23 1 [21,31,7] (by decide)),(R (zl 37 0 [36,39,45,53,5] (by decide)) u40 40),(R u116 (zu 51 1 [50,35,19] (by decide)) 116)⟩,⟨⟨(R Z400 u80 80),(zb 24 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,(zu 27 0 [25,31,59] (by decide)),(R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u121 121),(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(m.conC 4 (by decide)),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,(m.sepC 30 (by decide)),b41.2.2.1.1.1,(zu 58 1 [62,50,42] (by decide))⟩⟩,⟨⟨⟨(R u12 Z150 12),(zl 62 1 [63,60,58,54,30] (by decide)),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1102,(m.filledC 55 (by decide)),Z1102,Z1102⟩,(zu 34 1 [35,38,50] (by decide)),(zu 47 1 [46,45,43] (by decide))⟩,⟨⟨(R u78 Z293 78),(zb 6 1 (by decide)),(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R u89 (R (R (zl 24 1 [25,26,28,16,8,56] (by decide)) u73 73) u81 81) 89) u121 121),(R (zl 38 0 [39,36,34,46,54] (by decide)) u40 40),(R u116 (zl 51 1 [49,55,59,35,19] (by decide)) 116)⟩,⟨⟨Z556,(zb 31 1 (by decide)),Z556,Z556⟩,(R (zl 27 1 [26,25,31,11,59] (by decide)) u76 76),b105.1.2.2.1.1,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨(R Z908 u17 17),(zb 49 5 (by decide)),(R Z908 u17 17),(R Z908 u17 17)⟩,(zl 30 0 [28,26,22,14,62] (by decide)),b105.2.2.2.2.2.2,(R u116 (zu 59 1 [57,51,27] (by decide)) 116)⟩⟩,⟨⟨⟨Z183,(zu 63 0 [61,59,55] (by decide)),Z183,Z183⟩,(R (zl 21 1 [20,17,29,5,53] (by decide)) u118 118),(R u116 (zu 35 1 [33,51,3] (by decide)) 116),b113.1.1.1.1⟩,⟨⟨Z320,(zb 10 4 (by decide)),Z320,Z320⟩,b89.1.2.1.1.2,(zl 38 1 [39,36,34,46,54] (by decide)),(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨(R u78 Z647 78),(zb 35 1 (by decide)),(R u78 Z647 78),(R u78 Z647 78)⟩,b89.2.2.2.1.2,b105.2.1.1.2.1,(m.sepC 57 (by decide))⟩,⟨⟨Z955,(zb 57 0 (by decide)),Z955,Z955⟩,(zu 30 1 [22,14,62] (by decide)),(R u78 (zu 45 1 [47,41,13] (by decide)) 78),(zu 60 1 [61,62,44] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.2.1,(zl 61 0 [63,57,53,45,29] (by decide)),b65.1.1.2.2.1,b65.1.1.2.2.1⟩,⟨Z1018,(zb 60 4 (by decide)),Z1018,Z1018⟩,(R (zl 31 1 [30,27,23,15,63] (by decide)) u80 80),(zu 46 0 [42,38,14] (by decide))⟩,⟨⟨b65.2.2.2.1.2,(zu 63 1 [61,59,31] (by decide)),b65.2.2.2.1.2,b65.2.2.2.1.2⟩,(zu 23 1 [22,21,19] (by decide)),(zu 36 1 [38,44,52] (by decide)),(R (zl 50 0 [51,54,58,34,18] (by decide)) u52 52)⟩,⟨⟨Z353,(zb 20 4 (by decide)),Z353,Z353⟩,b89.2.1.2.1.1,(zu 39 1 [35,47,7] (by decide)),(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z761,(zb 40 1 (by decide)),Z761,Z761⟩,(R u78 (zu 29 1 [28,13,61] (by decide)) 78),(R u12 (zu 43 0 [35,59,11] (by decide)) 12),(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.2.2,(zu 62 0 [54,46,30] (by decide)),b65.1.2.2.2.2,b65.1.2.2.2.2⟩,⟨Z1058,(zb 63 1 (by decide)),Z1058,Z1058⟩,(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(zu 46 1 [44,62,14] (by decide))⟩,⟨⟨Z277,(m.conC 3 (by decide)),Z277,Z277⟩,(zu 23 1 [19,31,55] (by decide)),(R (zl 37 1 [36,39,33,45,53] (by decide)) u118 118),(R u116 (zu 51 1 [49,59,35] (by decide)) 116)⟩,⟨⟨(R Z405 u80 80),(zb 24 4 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u12 (zu 27 0 [31,19,11] (by decide)) 12),b41.1.1.2.2.2,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(zb 47 3 (by decide)),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,(zu 30 0 [31,26,62] (by decide)),b41.2.2.2.2.1,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨Z154,(zl 62 1 [60,58,54,46,30] (by decide)),Z154,Z154⟩,(R (zl 21 0 [20,23,17,29,5] (by decide)) u24 24),(m.sepC 35 (by decide)),(zu 47 1 [46,39,63] (by decide))⟩,⟨⟨Z303,(zb 7 1 (by decide)),Z303,Z303⟩,b25.1.1.2.2.1,(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),b49.2.2.2.2.1⟩,⟨⟨(R u12 Z573 12),(m.conC 11 (by decide)),(R u12 Z573 12),(R u12 Z573 12)⟩,b25.2.1.2.2.2,b41.1.2.2.2.1,(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40) u52 52)⟩,⟨⟨Z926,(zb 52 0 (by decide)),Z926,Z926⟩,(zu 30 1 [31,26,22] (by decide)),(zu 45 0 [44,37,61] (by decide)),(zl 59 1 [58,57,63,43,27] (by decide))⟩⟩,⟨⟨⟨(R Z191 u76 76),(zu 63 0 [61,55,31] (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,(zu 22 0 [20,18,6] (by decide)),(m.sepC 36 (by decide)),(m.sepC 49 (by decide))⟩,⟨⟨Z328,(zb 17 0 (by decide)),Z328,Z328⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨(R Z670 u73 73),(zb 36 2 (by decide)),(R Z670 u73 73),(R Z670 u73 73)⟩,(zl 28 1 [29,30,20,12,60] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z967,(zb 57 5 (by decide)),Z967,Z967⟩,(m.sepC 31 (by decide)),(zu 45 1 [41,37,61] (by decide)),(zu 60 1 [61,44,28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b65.1.1.1.2.1,(m.sepC 61 (by decide)),b65.1.1.1.2.1,b65.1.1.1.2.1⟩,⟨Z981,(zb 58 4 (by decide)),Z981,Z981⟩,(zu 31 1 [30,29,23] (by decide)),(m.sepC 46 (by decide))⟩,⟨⟨b1.2.2.1.1.2,(zl 63 0 [61,59,55,47,31] (by decide)),b1.2.2.1.1.2,b1.2.2.1.1.2⟩,(R (zl 22 0 [23,20,30,6,54] (by decide)) u24 24),(zu 36 0 [37,44,4] (by decide)),(R (zl 49 0 [51,53,57,33,17] (by decide)) u52 52)⟩,⟨⟨Z333,(zb 17 5 (by decide)),Z333,Z333⟩,b25.2.1.1.2.2,(zu 39 1 [38,35,47] (by decide)),(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨(R u78 Z707 78),(zb 37 1 (by decide)),(R u78 Z707 78),(R u78 Z707 78)⟩,(zu 29 0 [31,25,21] (by decide)),(R u12 (zu 43 0 [42,35,11] (by decide)) 12),(R (zl 57 0 [56,61,49,41,25] (by decide)) u57 57)⟩⟩,⟨⟨⟨b65.1.2.2.1.1,(R (zl 61 1 [60,63,53,45,29] (by decide)) u118 118),b65.1.2.2.1.1,b65.1.2.2.1.1⟩,⟨(R u116 Z1034 116),(zb 61 2 (by decide)),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(zu 33 0 [35,37,1] (by decide)),(zu 46 1 [47,44,38] (by decide))⟩,⟨⟨Z247,(zu 63 1 [59,55,31] (by decide)),Z247,Z247⟩,(zu 23 1 [22,19,55] (by decide)),(m.sepC 37 (by decide)),b113.2.1.2.2.1⟩,⟨⟨Z385,(zb 21 3 (by decide)),Z385,Z385⟩,(zu 27 0 [26,31,19] (by decide)),b41.1.1.1.1.1,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z769,(zb 42 0 (by decide)),Z769,Z769⟩,(zu 29 1 [31,21,61] (by decide)),(zu 43 1 [41,47,59] (by decide)),(zu 58 0 [62,50,42] (by decide))⟩⟩,⟨⟨⟨b65.2.1.2.1.1,(zl 62 0 [63,58,54,46,30] (by decide)),b65.2.1.2.1.1,b65.2.1.2.1.1⟩,⟨Z1072,(m.filledC 21 (by decide)),Z1072,Z1072⟩,(zu 34 0 [35,38,50] (by decide)),(zl 46 1 [47,44,42,38,62] (by decide))⟩,⟨⟨Z286,(m.conC 7 (by decide)),Z286,Z286⟩,b25.1.1.1.1.1,(R (zl 37 1 [39,33,45,53,5] (by decide)) u118 118),(R u116 (zu 51 1 [55,35,19] (by decide)) 116)⟩,⟨⟨(R u78 Z503 78),(zb 29 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,(zu 27 1 [26,31,59] (by decide)),b105.1.1.2.1.1,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨Z896,(zb 48 1 (by decide)),Z896,Z896⟩,(zu 30 0 [28,22,62] (by decide)),b105.2.2.1.1.2,(R (zl 59 0 [58,57,51,43,27] (by decide)) u52 52)⟩⟩,⟨⟨⟨Z160,(zu 63 0 [62,61,31] (by decide)),Z160,Z160⟩,(R (zl 21 0 [23,17,29,5,53] (by decide)) u24 24),(R (R (zl 35 0 [34,33,39,51,3] (by decide)) u40 40) u52 52),(R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80)⟩,⟨⟨Z309,(zb 9 0 (by decide)),Z309,Z309⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 38 1 [36,34,6] (by decide)),b113.2.2.2.1.1⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(zb 34 0 (by decide)),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,(zl 28 0 [29,30,20,12,60] (by decide)),b41.2.1.2.1.2,(R (R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u40 40) u52 52)⟩,⟨⟨Z936,(zb 55 0 (by decide)),Z936,Z936⟩,(zu 30 1 [31,14,62] (by decide)),(zu 45 1 [44,47,37] (by decide)),(zu 60 0 [61,52,44] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.1.1,(zu 61 0 [63,57,45] (by decide)),b1.1.2.1.1.1,b1.1.2.1.1.1⟩,⟨Z991,(m.conC 8 (by decide)),Z991,Z991⟩,(zu 31 1 [30,23,63] (by decide)),(zu 46 0 [47,42,62] (by decide))⟩,⟨⟨b1.2.2.2.2.2.2,(zu 63 1 [62,59,47] (by decide)),b1.2.2.2.2.2.2,b1.2.2.2.2.2.2⟩,(zu 22 1 [20,18,54] (by decide)),(R (zl 36 0 [37,32,44,52,4] (by decide)) u33 33),b113.1.2.1.1⟩,⟨⟨Z340,(zb 18 4 (by decide)),Z340,Z340⟩,b89.1.2.2.1.2,(zu 39 1 [38,55,7] (by decide)),(m.sepC 54 (by decide))⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zb 37 5 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R (zl 29 0 [28,31,25,21,13] (by decide)) u14 14),(R u12 (zu 43 0 [41,47,11] (by decide)) 12),(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.2.1,(zu 62 0 [63,58,54] (by decide)),b1.2.1.1.2.1,b1.2.1.1.2.1⟩,⟨Z1044,(m.conC 6 (by decide)),Z1044,Z1044⟩,(zu 33 0 [41,49,1] (by decide)),(zu 46 1 [47,42,62] (by decide))⟩,⟨⟨Z259,(zl 63 1 [62,61,59,55,31] (by decide)),Z259,Z259⟩,(zu 23 1 [21,19,31] (by decide)),(zu 37 0 [33,45,5] (by decide)),(R u116 (zu 51 1 [50,55,19] (by decide)) 116)⟩,⟨⟨Z392,(zb 22 1 (by decide)),Z392,Z392⟩,(zu 27 0 [26,19,59] (by decide)),b105.1.1.1.1.1,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z774 u80 80),(zb 46 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u78 (zu 29 1 [25,13,61] (by decide)) 78),(R (zl 43 1 [42,41,35,59,11] (by decide)) u76 76),(zu 58 1 [59,62,26] (by decide))⟩⟩,⟨⟨⟨Z147,(zu 62 1 [60,54,30] (by decide)),Z147,Z147⟩,⟨Z1095,(m.filledC 37 (by decide)),Z1095,Z1095⟩,(R (zl 34 0 [35,32,42,50,2] (by decide)) u33 33),(R u16 (zu 47 0 [46,43,15] (by decide)) 16)⟩,⟨⟨(R u78 Z290 78),(zb 2 0 (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,b89.1.1.1.1.1,(zu 38 0 [34,46,54] (by decide)),(R u116 (zl 51 1 [50,49,55,35,19] (by decide)) 116)⟩,⟨⟨(R u12 Z519 12),(zb 30 2 (by decide)),(R u12 Z519 12),(R u12 Z519 12)⟩,(zu 27 1 [25,19,59] (by decide)),b105.1.2.1.1.2,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z901,(zb 48 5 (by decide)),Z901,Z901⟩,(zu 30 0 [26,14,62] (by decide)),b105.2.2.2.1.2,(zu 59 1 [58,57,27] (by decide))⟩⟩,⟨⟨⟨Z177,(zu 63 0 [62,55,47] (by decide)),Z177,Z177⟩,(R (zl 21 1 [20,23,17,29,53] (by decide)) u118 118),(R u116 (zu 35 1 [34,43,51] (by decide)) 116),b49.1.1.1.1⟩,⟨⟨Z316,(zb 10 0 (by decide)),Z316,Z316⟩,b89.1.1.2.2.1,(zu 38 1 [34,46,54] (by decide)),(R (zl 52 1 [53,54,60,36,20] (by decide)) u118 118)⟩,⟨⟨Z638,(zb 34 4 (by decide)),Z638,Z638⟩,b89.2.2.1.2.1,b105.1.2.2.2.2,(R u116 (zu 55 1 [51,63,23] (by decide)) 116)⟩,⟨⟨Z945,(m.conC 9 (by decide)),Z945,Z945⟩,(zu 30 1 [26,22,14] (by decide)),(R u78 (zu 45 1 [44,61,13] (by decide)) 78),(R (zl 60 0 [61,56,52,44,28] (by decide)) u57 57)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.2,(zl 61 0 [60,63,57,53,29] (by decide)),b65.1.1.1.2.2,b65.1.1.1.2.2⟩,⟨(R Z1013 u52 52),(zb 60 1 (by decide)),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(zl 31 1 [30,29,27,23,63] (by decide)),(zu 46 0 [44,38,62] (by decide))⟩,⟨⟨b65.2.2.1.2.1,(zu 63 1 [62,47,31] (by decide)),b65.2.2.1.2.1,b65.2.2.1.2.1⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(zu 36 1 [37,38,4] (by decide)),b49.2.1.1.1⟩,⟨⟨Z346,(zb 19 3 (by decide)),Z346,Z346⟩,b89.2.1.1.1.2,(zu 39 1 [37,47,7] (by decide)),(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨(R u16 Z734 16),(zb 38 4 (by decide)),(R u16 Z734 16),(R u16 Z734 16)⟩,(R u78 (zu 29 1 [28,31,13] (by decide)) 78),(zu 43 0 [47,35,59] (by decide)),(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121)⟩⟩,⟨⟨⟨Z113,(zu 62 0 [60,58,46] (by decide)),Z113,Z113⟩,⟨Z1052,(zb 62 4 (by decide)),Z1052,Z1052⟩,(zu 33 1 [35,37,1] (by decide)),(zu 46 1 [47,62,14] (by decide))⟩,⟨⟨(R Z268 u14 14),(m.conC 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,(zu 23 1 [21,31,55] (by decide)),(R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40),(R u116 (zu 51 1 [49,55,59] (by decide)) 116)⟩,⟨⟨(R Z401 u80 80),(zb 24 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u12 (zu 27 0 [25,19,11] (by decide)) 12),(m.sepC 41 (by decide)),(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(zb 47 0 (by decide)),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,(zu 30 0 [31,28,22] (by decide)),b41.2.2.1.1.2,(zu 58 1 [62,42,26] (by decide))⟩⟩,⟨⟨⟨Z151,(zl 62 1 [63,60,58,46,30] (by decide)),Z151,Z151⟩,⟨Z1103,(m.filledC 59 (by decide)),Z1103,Z1103⟩,(zu 34 1 [35,38,2] (by decide)),(zu 47 1 [46,45,39] (by decide))⟩,⟨⟨Z296,(zb 6 2 (by decide)),Z296,Z296⟩,(m.sepC 25 (by decide)),(R (zl 38 0 [39,36,34,46,6] (by decide)) u40 40),(m.sepC 52 (by decide))⟩,⟨⟨Z557,(zb 31 2 (by decide)),Z557,Z557⟩,(R (zl 27 1 [26,25,19,11,59] (by decide)) u76 76),(zl 41 1 [43,45,33,57,9] (by decide)),(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z920,(zb 50 0 (by decide)),Z920,Z920⟩,(zu 30 1 [31,28,22] (by decide)),(m.sepC 45 (by decide)),(zu 59 1 [57,43,27] (by decide))⟩⟩,⟨⟨⟨Z186,(zu 63 0 [61,59,47] (by decide)),Z186,Z186⟩,(R (zl 21 1 [23,17,29,5,53] (by decide)) u118 118),(R u116 (zu 35 1 [39,43,51] (by decide)) 116),b113.1.1.1.2.1⟩,⟨⟨Z321,(zb 11 5 (by decide)),Z321,Z321⟩,b89.1.2.1.2.1,(zl 38 1 [39,36,34,46,6] (by decide)),(zu 53 0 [52,61,21] (by decide))⟩,⟨⟨(R u78 Z648 78),(zb 35 2 (by decide)),(R u78 Z648 78),(R u78 Z648 78)⟩,b89.2.2.2.2.1,b105.2.1.1.2.2,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨(R Z957 u17 17),(zb 57 1 (by decide)),(R Z957 u17 17),(R Z957 u17 17)⟩,(zl 30 1 [31,28,26,22,14] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zu 60 1 [61,62,28] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.2.2,(zu 61 1 [60,57,29] (by decide)),b65.1.1.2.2.2,b65.1.1.2.2.2⟩,⟨(R u116 Z1019 116),(zb 60 5 (by decide)),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R (zl 31 1 [29,27,23,15,63] (by decide)) u80 80),(zu 46 0 [42,62,14] (by decide))⟩,⟨⟨b65.2.2.2.2.1,(zu 63 1 [61,55,47] (by decide)),b65.2.2.2.2.1,b65.2.2.2.2.1⟩,(zu 23 1 [22,21,31] (by decide)),(zu 36 1 [38,44,4] (by decide)),(R u116 b113.1.2.2.1 116)⟩,⟨⟨(R u16 Z355 16),(zb 20 5 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,b89.2.1.2.1.2,(zu 39 1 [35,55,7] (by decide)),(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z764,(zb 40 2 (by decide)),Z764,Z764⟩,(zu 29 1 [31,25,21] (by decide)),(zu 43 1 [42,47,35] (by decide)),(zu 58 0 [59,62,50] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.1.1,(zl 62 0 [63,60,58,54,46] (by decide)),b65.2.1.1.1.1,b65.2.1.1.1.1⟩,⟨(R Z1067 u17 17),(zb 63 3 (by decide)),(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (zl 33 1 [32,35,41,49,1] (by decide)) u97 97),(zu 46 1 [42,38,62] (by decide))⟩,⟨⟨(R u78 Z281 78),(zb 0 4 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,(zu 23 1 [19,7,55] (by decide)),(zl 37 1 [36,39,33,45,5] (by decide)),(R u116 (zu 51 1 [49,59,19] (by decide)) 116)⟩,⟨⟨Z459,(zb 24 5 (by decide)),Z459,Z459⟩,(zu 27 0 [31,19,59] (by decide)),b41.1.2.1.1.1,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(zb 47 4 (by decide)),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,(zu 30 0 [31,22,14] (by decide)),b41.2.2.2.2.2.2,(zu 59 0 [58,57,27] (by decide))⟩⟩,⟨⟨⟨(R u12 Z155 12),(m.sepC 63 (by decide)),(R u12 Z155 12),(R u12 Z155 12)⟩,(R (zl 21 0 [20,23,17,29,53] (by decide)) u24 24),(zu 35 0 [34,33,43] (by decide)),(zu 47 1 [45,43,39] (by decide))⟩,⟨⟨Z304,(zb 7 2 (by decide)),Z304,Z304⟩,b25.1.1.2.2.2,(zl 38 0 [36,34,46,54,6] (by decide)),b49.2.2.2.2.2⟩,⟨⟨(R u12 Z574 12),(zb 33 0 (by decide)),(R u12 Z574 12),(R u12 Z574 12)⟩,b25.2.2.1.1.1,b41.1.2.2.2.2,(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) u52 52)⟩,⟨⟨Z927,(zb 52 1 (by decide)),Z927,Z927⟩,(zu 30 1 [31,26,14] (by decide)),(zu 45 0 [47,41,37] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨(R Z192 u76 76),(zu 63 0 [59,55,47] (by decide)),(R Z192 u76 76),(R Z192 u76 76)⟩,(zu 22 0 [20,30,6] (by decide)),(zu 36 0 [37,38,44] (by decide)),b49.1.1.2.1⟩,⟨⟨Z329,(zb 17 1 (by decide)),Z329,Z329⟩,(m.sepC 26 (by decide)),(zu 39 1 [38,37,35] (by decide)),(zu 53 0 [55,49,21] (by decide))⟩,⟨⟨(R u78 Z702 78),(zb 36 3 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,(m.sepC 29 (by decide)),(m.sepC 43 (by decide)),(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨Z968,(zb 58 0 (by decide)),Z968,Z968⟩,(R u16 (zu 31 0 [30,29,15] (by decide)) 16),(R u78 (zu 45 1 [41,37,13] (by decide)) 78),(zu 60 1 [62,52,44] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
