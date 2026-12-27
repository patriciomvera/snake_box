import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s691977 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 141304224686273) (lf 90119) (lf 90119)) (lf 52228882915343) (lf 106115691372719) (lf 53332690001951)) (node (node (lf 92918464454789) (lf 3440927) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 1646665) (lf 6912794663)) (node (node (lf 112711552835717) (lf 3227987) (lf 112711552835717) (lf 112711552835717)) (lf 7583686697) (lf 131406606491847) (lf 132507192058031)) (node (node (lf 954862087250813060) (lf 3539325) (lf 954862087250813060) (lf 954862087250813060)) (lf 11511025036863824265240) (lf 14967038151) (lf 68727732002875))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 12953313425) (lf 1581121) (lf 140202699514015)) (node (node (lf 1812062219) (lf 3178801) (lf 1812062219) (lf 1812062219)) (lf 10994736881380318609451) (lf 936859236700815496) (lf 13282160193960349040680)) (node (node (lf 43433863536651) (lf 3473761) (lf 43433863536651) (lf 43433863536651)) (lf 11216124825265393434640) (lf 132506252353743) (lf 7584194665)) (node (node (lf 13745439023113) (lf 1572928) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 15101272279) (lf 114852675792889672658288700))) (node (node (node (lf 9597689991) (lf 3244301) (lf 9597689991) (lf 9597689991)) (lf 1008911880251703440) (lf 11953940565911115702276) (lf 17248821471)) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 59928551710789) (lf 62129722712141)) (node (node (lf 113811198713999) (lf 3285391) (lf 113811198713999) (lf 113811198713999)) (lf 12416622741) (lf 8855446076609772716176) (lf 16443547829)) (node (lf 17044376608779) (lf 68723570860077) (lf 104576584825608357357895706) (lf 115457138711701987074490430))) (node (node (node (lf 13745036271621) (lf 3293463) (lf 13745036271621) (lf 13745036271621)) (lf 1026915284316102788) (lf 56630687899719) (lf 7852597349)) (node (node (lf 81000834017446539126980612) (lf 3408201) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 131403384971431) (lf 936861435992506508) (lf 62129856897103)) (node (node (lf 9731956877) (lf 3211639) (lf 9731956877) (lf 9731956877)) (lf 12416639143) (lf 14832804037) (lf 1144050110474928310)) (node (lf 33537051025421) (lf 69823350956091) (lf 123709890928845) (lf 70926889525345)))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 1138823) (lf 1138823)) (lf 10551960965571011592206) (lf 140200686117039) (lf 52232909873183)) (node (node (lf 110512261111941) (lf 3227941) (lf 110512261111941) (lf 110512261111941)) (lf 7046766601) (lf 57730333745223) (lf 16040911015)) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4362444841) (lf 8191291231262545068174) (lf 140203773485263)) (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (lf 12416639145) (lf 16577650839) (lf 13946297033705294348346))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 12953297049) (lf 4362575929) (lf 1843297)) (node (node (lf 5033517067) (lf 3195187) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 1663051) (lf 7315742763)) (node (node (lf 43433863667727) (lf 3162467) (lf 43433863667727) (lf 43433863667727)) (lf 168229171806260) (lf 132505178579145) (lf 16175186128)) (node (node (lf 48932092846103) (lf 1835104) (lf 48932092846103) (lf 48932092846103)) (lf 3959775259) (lf 15101272277) (lf 139105067245789))) (node (node (node (lf 10134610055) (lf 3293455) (lf 10134610055) (lf 10134610055)) (lf 55528894275589) (lf 125908377215173) (lf 15101272273)) (node (node (lf 42333143932939) (lf 3473729) (lf 42333143932939) (lf 42333143932939)) (lf 95119165653132) (lf 59928551710733) (lf 68727060930661)) (node (node (lf 96217938911367) (lf 3441009) (lf 96217938911367) (lf 96217938911367)) (lf 16443154581) (lf 185823505596500) (lf 2023543)) (node (lf 50031738740763) (lf 35738221912093) (lf 53332555816989) (lf 9445881521099734106334))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (lf 10847144907794660253702) (lf 12027736550504854511622) (lf 7852564549)) (node (node (lf 112709673787531) (lf 3293515) (lf 112709673787531) (lf 112709673787531)) (lf 131403384938639) (lf 1695823) (lf 69826438324303)) (node (node (lf 14026940557) (lf 3342711) (lf 14026940557) (lf 14026940557)) (lf 12282290327) (lf 16443416725) (lf 16443449529)) (node (lf 10478020865789331144716) (lf 35738356146207) (lf 121510330736797) (lf 14167680482238421401664)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 14966841503) (lf 140200551866527) (lf 69825364353055)) (node (node (lf 110512261243017) (lf 3522857) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 12101460469257547055112) (lf 1108016365720617126)) (node (node (lf 17043571204107) (lf 3424599) (lf 17043571204107) (lf 17043571204107)) (lf 7583834157) (lf 8781650092016033906830) (lf 140203773452463)) (node (node (lf 30238650327047) (lf 3211649) (lf 30238650327047) (lf 30238650327047)) (lf 101716973658265) (lf 53332287348761) (lf 139654890217706))) (node (node (node (lf 1543577607) (lf 3522821) (lf 1543577607) (lf 1543577607)) (lf 15101075613) (lf 17248559295) (lf 12987084341976450695256)) (node (node (lf 11476770955) (lf 3326259) (lf 11476770955) (lf 11476770955)) (lf 129205167038635) (lf 50033081278475) (lf 7181262891)) (node (node (lf 87420906365067) (lf 3309923) (lf 87420906365067) (lf 87420906365067)) (lf 12483739828) (lf 132505178579089) (lf 2007157)) (node (lf 10330573011789929414664) (lf 16845889723) (lf 15101272217) (lf 140754468896988))) (node (node (node (lf 13356032135) (lf 3457297) (lf 13356032135) (lf 13356032135)) (lf 95119098552453) (lf 125907840311429) (lf 876647)) (node (node (lf 24740957921293) (lf 3178821) (lf 24740957921293) (lf 24740957921293)) (lf 11611177100) (lf 12249124504285601153036) (lf 68726792429645)) (node (node (lf 7600842271574581174410) (lf 3539313) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3825655831) (lf 5973385237) (lf 1684411688424226870)) (node (lf 102815008776331) (lf 68723570810925) (lf 53332555767885) (lf 9445881518900173848766))) (node (node (node (lf 79791760605869319544422404) (lf 3293467) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 96218610196615) (lf 127008023060679) (lf 134155788124324)) (node (node (lf 86321394720901) (lf 3457357) (lf 86321394720901) (lf 86321394720901)) (lf 1071961176664260750) (lf 12322920480632667160590) (lf 69826438291503)) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (lf 35737953558569) (lf 5973401623) (lf 1153056760913395896)) (node (lf 10478164998020038557708) (lf 69823216705583) (lf 1008927826794610844) (lf 17249067249)))) (node (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 15100797085) (lf 140200551768223) (lf 140202833862863)) (node (node (lf 1138699) (lf 3326251) (lf 1138699) (lf 1138699)) (lf 101166412513416) (lf 114912455598217) (lf 62129454227529)) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (lf 7583637521) (lf 114912858316945) (lf 9372026984762366017710)) (node (node (lf 100615985488007) (lf 1294366) (lf 100615985488007) (lf 100615985488007)) (lf 12953526441) (lf 48933972287513) (lf 68727732019261))) (node (node (node (lf 2617434119) (lf 3178761) (lf 2617434119) (lf 2617434119)) (lf 15101075601) (lf 55530505183301) (lf 15101321437)) (node (node (lf 13624270987) (lf 3506491) (lf 13624270987) (lf 13624270987)) (lf 1053937981860438154) (lf 113813212455051) (lf 16040943787)) (node (node (lf 96216999387271) (lf 3211625) (lf 96216999387271) (lf 96216999387271)) (lf 7852204085) (lf 132506252353681) (lf 16980549861)) (node (lf 10268876937) (lf 1126004372998013082) (lf 6376087579) (lf 115457138711704186634747998))) (node (node (node (lf 40133315338247) (lf 3227925) (lf 40133315338247) (lf 40133315338247)) (lf 125905424130181) (lf 1630279) (lf 1925351)) (node (node (lf 42333143932933) (lf 3342661) (lf 42333143932933) (lf 42333143932933)) (lf 61027123585067) (lf 121509793849485) (lf 1957999)) (node (node (lf 1140973581) (lf 3277173) (lf 1140973581) (lf 1140973581)) (lf 3691307031) (lf 102762974726248130400518164) (lf 16577781975)) (node (lf 1286173) (lf 95509714830349899919687724) (lf 68725987057693) (lf 70927023841345))) (node (node (node (lf 92919001325703) (lf 3490077) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 118211393151111) (lf 7047274535)) (node (node (lf 112710479126669) (lf 3457359) (lf 112710479126669) (lf 112710479126669)) (lf 3154485265) (lf 131405532717255) (lf 132507192090831)) (node (node (lf 29139004465157) (lf 3342715) (lf 29139004465157) (lf 29139004465157)) (lf 35737953542169) (lf 103367511432038939215052822) (lf 2056315)) (node (lf 17044242358287) (lf 69823216607263) (lf 69825498701915) (lf 17249050865))))) (node (node (node (node (node (lf 141837671120900) (lf 141304224555201) (lf 141837671120900) (lf 141837671120900)) (lf 52231030431771) (lf 106115691372703) (lf 69825498701903)) (node (node (lf 110510650499205) (lf 3473695) (lf 110510650499205) (lf 110510650499205)) (lf 57728185999397) (lf 48933166964805) (lf 108203214782563847118569510)) (node (node (lf 112711552966797) (lf 3277139) (lf 112711552966797) (lf 112711552966797)) (lf 4362461201) (lf 122609439662223) (lf 140203907735759)) (node (node (lf 954862087519248516) (lf 3359103) (lf 954862087519248516) (lf 954862087519248516)) (lf 106115288719529) (lf 16577716439) (lf 69827243630683))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (lf 15100797073) (lf 4362592317) (lf 1008928926440472734)) (node (node (lf 5033287691) (lf 3211569) (lf 5033287691) (lf 5033287691)) (lf 10994736874783114616842) (lf 972888033719779464) (lf 13282128667113555558440)) (node (node (lf 25840603750407) (lf 3490145) (lf 25840603750407) (lf 25840603750407)) (lf 450613) (lf 123709085573265) (lf 13577380161132323242088)) (node (node (lf 31337759301653) (lf 1638472) (lf 31337759301653) (lf 31337759301653)) (lf 4094124059) (lf 14564384969) (lf 114852675792889672121417788))) (node (node (node (lf 10134560903) (lf 3260685) (lf 10134560903) (lf 10134560903)) (lf 1008911880117485712) (lf 117111747322053) (lf 15101305049)) (node (node (lf 15944059559947) (lf 3375425) (lf 15944059559947) (lf 15944059559947)) (lf 7315234829) (lf 42336231399437) (lf 68726792478797)) (node (node (lf 96217938911371) (lf 3342703) (lf 96217938911371) (lf 96217938911371)) (lf 16443187381) (lf 712789) (lf 16443416757)) (node (lf 32437673631771) (lf 68723570860061) (lf 1810525) (lf 115457101795695841518534718))) (node (node (node (lf 40133315338245) (lf 3408153) (lf 40133315338245) (lf 40133315338245)) (lf 1026919682362613892) (lf 56630687948871) (lf 7047258181)) (node (node (lf 81000834017453136196747268) (lf 3424585) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 131404458746027) (lf 990906280989769868) (lf 69826572574799)) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (lf 16577405111) (lf 16443482325) (lf 16577896633)) (node (lf 51131384569883) (lf 35738356211759) (lf 139103322218709) (lf 70926889525313)))) (node (node (node (node (lf 9262121092) (lf 141303419248833) (lf 9262121092) (lf 9262121092)) (lf 10551960982613777399830) (lf 140200686117023) (lf 69825364451359)) (node (node (lf 92919001391241) (lf 3260709) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826474012186542088) (lf 57729259986953) (lf 16577781959)) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 3020234769) (lf 8781587041621250719886) (lf 140203773485231)) (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (lf 12416639129) (lf 9076798002144061472918) (lf 13946306040904549089338))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 15100780697) (lf 8657575993) (lf 70925010329689)) (node (node (lf 80396297311661228071944203) (lf 3227955) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96218878664843) (lf 50033081294923) (lf 8255299691)) (node (node (lf 81604190059559036492267526) (lf 3195235) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1499317) (lf 114912724066449) (lf 140753663541456)) (node (node (lf 31337759285257) (lf 1966192) (lf 31337759285257) (lf 31337759285257)) (lf 8254873627) (lf 14564368585) (lf 140754468946164))) (node (node (node (lf 11208351879) (lf 3375377) (lf 11208351879) (lf 11208351879)) (lf 10773348927599102173188) (lf 117111478853765) (lf 9445746397716005191888)) (node (node (lf 42334217674763) (lf 3506497) (lf 42334217674763) (lf 42334217674763)) (lf 11611226276) (lf 12249124504285601153092) (lf 62129722662989)) (node (node (lf 113811198697607) (lf 3457393) (lf 113811198697607) (lf 113811198697607)) (lf 1098979476296204436) (lf 1761493) (lf 69826975162455)) (node (lf 10404369013426366930954) (lf 68723839311917) (lf 68725718605901) (lf 9445881521099734106302))) (node (node (node (lf 40133852274697) (lf 3162395) (lf 40133852274697) (lf 40133852274697)) (lf 10847144912192706764806) (lf 118211393167559) (lf 16443547845)) (node (node (lf 95118293049483) (lf 3342667) (lf 95118293049483) (lf 95118293049483)) (lf 855780147877691534) (lf 43435743043599) (lf 69826438324271)) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (lf 16577388711) (lf 9003002018649834291348) (lf 17248755897)) (node (lf 10478164980977407000588) (lf 69823350956079) (lf 139103053717661) (lf 17249067261)))) (node (node (node (node (lf 1409392645) (lf 3195139) (lf 1409392645) (lf 1409392645)) (lf 8191210140077751713934) (lf 105015642808479) (lf 123710025162959)) (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101166412513444) (lf 12101532526851584983048) (lf 62129454243913)) (node (node (lf 43431850270731) (lf 3211609) (lf 43431850270731) (lf 43431850270731)) (lf 7583670289) (lf 114912858317001) (lf 131407143362735)) (node (node (lf 47830836371463) (lf 1179664) (lf 47830836371463) (lf 47830836371463)) (lf 12416622761) (lf 48934106505241) (lf 138555311341754))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (lf 12953264273) (lf 140750441922744) (lf 1585337444088922204)) (node (node (lf 13624254603) (lf 3522871) (lf 13624254603) (lf 13624254603)) (lf 129204227498123) (lf 12175328519691929477130) (lf 109412288176133265261412394)) (node (node (lf 96216999387275) (lf 3342691) (lf 96216999387275) (lf 96216999387275)) (lf 1482805) (lf 132506252353737) (lf 68727329300533)) (node (lf 10330573028832560988180) (lf 12550758555) (lf 14564270233) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3490065) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692598437) (lf 954875284611965060) (lf 194620672491620)) (node (node (lf 42333143965709) (lf 3227973) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 12249124504285601103884) (lf 59930162339885)) (node (node (lf 7600842271574514024582) (lf 3178869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7986421815) (lf 6241820693) (lf 17114783975)) (node (lf 86871888846986) (lf 68723570810909) (lf 53332555767837) (lf 2105473))) (node (node (node (lf 84122371432583) (lf 3391773) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 118210990497927) (lf 1892455)) (node (node (lf 95117487743109) (lf 3539277) (lf 95117487743109) (lf 95117487743109)) (lf 1071961176664227982) (lf 12322920488879339945998) (lf 69826438094895)) (node (node (lf 29139004497941) (lf 3244411) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 7986667591) (lf 135256306548920)) (node (lf 14832345229) (lf 69823216705567) (lf 1135030266232471708) (lf 17249067233)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3260675) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10671562897) (lf 9371810785588751548574) (lf 140202699579599)) (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (lf 101166412497032) (lf 119310502109321) (lf 62129454227497)) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (lf 7583834129) (lf 123709085573321) (lf 9372022478413690945710)) (node (node (lf 963870386419859607) (lf 1376296) (lf 963870386419859607) (lf 963870386419859607)) (lf 12953526425) (lf 53332287234073) (lf 68727731888189))) (node (node (node (lf 4764917767) (lf 3358987) (lf 4764917767) (lf 4764917767)) (lf 1008893188419813520) (lf 42336097181701) (lf 123710025179345)) (node (node (lf 11476885643) (lf 3178813) (lf 11476885643) (lf 11476885643)) (lf 1053944578930204810) (lf 129206509461643) (lf 16846250155)) (node (node (lf 113809185431687) (lf 3391851) (lf 113809185431687) (lf 113809185431687)) (lf 4094074901) (lf 8855446076609906966728) (lf 16980549845)) (node (lf 14563877001) (lf 35738222026781) (lf 8255135819) (lf 115457138711704186634747966))) (node (node (node (lf 22541666164743) (lf 3277077) (lf 22541666164743) (lf 22541666164743)) (lf 125906229502117) (lf 47834058006599) (lf 15705358564)) (node (node (lf 42334217674757) (lf 3211591) (lf 42334217674757) (lf 42334217674757)) (lf 91277957943849737030778894) (lf 121510062301325) (lf 69826572574827)) (node (node (lf 1140973577) (lf 3309941) (lf 1140973577) (lf 1140973577)) (lf 7986405399) (lf 14832836821) (lf 16577781943)) (node (lf 15944730714125) (lf 95509714816837451367415836) (lf 51132995575837) (lf 70927023743073))) (node (node (node (lf 110511187370119) (lf 3522845) (lf 110511187370119) (lf 110511187370119)) (lf 127005875364007) (lf 127007486173319) (lf 7986864231)) (node (node (lf 112711552868493) (lf 3539279) (lf 112711552868493) (lf 112711552868493)) (lf 7583686701) (lf 113813078204559) (lf 132507192090799)) (node (node (lf 10182981059645284720644) (lf 3391869) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 31339638497305) (lf 14967054551) (lf 69827377979499)) (node (lf 34636696870935) (lf 106115691405487) (lf 53332690034719) (lf 17249050849))))) (node (node (node (node (node (lf 1106053) (lf 17248952545) (lf 1106053) (lf 1106053)) (lf 34636696838159) (lf 140200686117047) (lf 53332689936415)) (node (node (lf 92919001325701) (lf 3522847) (lf 92919001325701) (lf 92919001325701)) (lf 3825541129) (lf 57729259987013) (lf 16577847527)) (node (node (lf 6346382602072256233604) (lf 3293523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 7583834159) (lf 131405532684431) (lf 140203907735727)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 12953526455) (lf 16577650887) (lf 69827243630651))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (lf 15101075615) (lf 4362592313) (lf 1144037465621446814)) (node (node (lf 2885902347) (lf 3326257) (lf 2885902347) (lf 2885902347)) (lf 10994736881380184383498) (lf 972891882211819656) (lf 8255283307)) (node (node (lf 43432789794823) (lf 3514795) (lf 43432789794823) (lf 43432789794823)) (lf 483381) (lf 132505178595473) (lf 141303419363537)) (node (node (lf 48929945346069) (lf 1671244) (lf 48929945346069) (lf 48929945346069)) (lf 8254890043) (lf 14564384921) (lf 114852565098911132447113276))) (node (node (node (lf 11208302727) (lf 3293453) (lf 11208302727) (lf 11208302727)) (lf 1351717) (lf 125907840344261) (lf 15101305041)) (node (node (lf 42332338626571) (lf 3408193) (lf 42332338626571) (lf 42332338626571)) (lf 90673421238057828838834188) (lf 59929625469003) (lf 68726792478765)) (node (node (lf 113810124955787) (lf 3375473) (lf 113810124955787) (lf 113810124955787)) (lf 12148056213) (lf 745557) (lf 139104664461493)) (node (lf 50029859676187) (lf 35738221977629) (lf 53332555817037) (lf 140204578889967))) (node (node (node (lf 22541666164741) (lf 3424537) (lf 22541666164741) (lf 22541666164741)) (lf 1026919682631049348) (lf 56630151012359) (lf 7047258149)) (node (node (lf 86321394720907) (lf 3457353) (lf 86321394720907) (lf 86321394720907)) (lf 131403384971407) (lf 990904631520952460) (lf 69826572574767)) (node (node (lf 9731956873) (lf 3277175) (lf 9731956873) (lf 9731956873)) (lf 12819292327) (lf 16443416773) (lf 17248985305)) (node (lf 33537050976269) (lf 35738356211743) (lf 139103322218701) (lf 70926889394241)))) (node (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 1089541) (lf 1089541)) (lf 10551960982613777399822) (lf 105015911243935) (lf 52232641437727)) (node (node (lf 110511187435657) (lf 3211559) (lf 110511187435657) (lf 110511187435657)) (lf 101716168335525) (lf 57730333745221) (lf 16577781927)) (node (node (lf 7527046286980976582788) (lf 3473749) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 7583670313) (lf 8781650092566125297806) (lf 131407411798191)) (node (node (lf 47830433718279) (lf 3506559) (lf 47830433718279) (lf 47830433718279)) (lf 106115288703145) (lf 1777753) (lf 140204713140459))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953297041) (lf 11806492703664705601592) (lf 12987084341976450695256)) (node (node (lf 9597722763) (lf 3277107) (lf 9597722763) (lf 9597722763)) (lf 129204361732267) (lf 58829174317131) (lf 7449960523)) (node (node (lf 81605370723237347941498886) (lf 3228003) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1532085) (lf 132506252353741) (lf 140753663541456)) (node (node (lf 48932092846101) (lf 2064508) (lf 48932092846101) (lf 48932092846101)) (lf 94905178124558541550600218) (lf 14564368537) (lf 1153060609606975708))) (node (node (node (lf 13355835527) (lf 3408145) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370608644) (lf 125908377247941) (lf 843877)) (node (node (lf 15944059559941) (lf 3522881) (lf 15944059559941) (lf 15944059559941)) (lf 95119165653132) (lf 12249052438445024641036) (lf 68727060930637)) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 1753300) (lf 69826975162423)) (node (lf 10404369013426501148682) (lf 68723839311901) (lf 51133398229021) (lf 9445881521099733975230))) (node (node (node (lf 40134926016521) (lf 3244315) (lf 40134926016521) (lf 40134926016521)) (lf 10847144912193109417990) (lf 127007486189767) (lf 16443547813)) (node (node (lf 112710479093899) (lf 3375437) (lf 112710479093899) (lf 112710479093899)) (lf 1071961176664260774) (lf 61028197556239) (lf 61030076637231)) (node (node (lf 936828446616682632) (lf 3162491) (lf 936828446616682632) (lf 936828446616682632)) (lf 9076653869361651826838) (lf 1761367) (lf 140753999134936)) (node (lf 10478164998020038606868) (lf 69823350956063) (lf 139103053652125) (lf 141304359002353)))) (node (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 10671595665) (lf 140200551833775) (lf 140202833862871)) (node (node (lf 7379382255801213173892) (lf 3260715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919873962120) (lf 12101532535098123534344) (lf 62129454243881)) (node (node (lf 17043571204103) (lf 3359067) (lf 17043571204103) (lf 17043571204103)) (lf 4362412049) (lf 123709085573325) (lf 140203773255855)) (node (node (lf 10256777044239291965446) (lf 1245208) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12416622745) (lf 53332287332425) (lf 139654822969530))) (node (node (node (lf 2617368583) (lf 3358983) (lf 2617368583) (lf 2617368583)) (lf 15100747921) (lf 1613893) (lf 1585337444088922200)) (node (node (lf 10403045515) (lf 3178809) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 12175328519692063694858) (lf 16846282987)) (node (node (lf 113809185431691) (lf 3457383) (lf 113809185431691) (lf 113809185431691)) (lf 4094107701) (lf 123709085524113) (lf 64328208916533)) (node (lf 10330573028832560988168) (lf 16845856939) (lf 8265118743802991411352) (lf 69827243663423))) (node (node (node (lf 1122313) (lf 3522833) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 1026937276696404100) (lf 1892581)) (node (node (lf 42334217707533) (lf 3260741) (lf 42334217707533) (lf 42334217707533)) (lf 4228243471) (lf 121509793849541) (lf 68726792233005)) (node (node (lf 1187857) (lf 3195253) (lf 1187857) (lf 1187857)) (lf 4228309015) (lf 5704818709) (lf 17114783959)) (node (lf 102265185861787) (lf 68723570745373) (lf 68725987057741) (lf 70927023841393))) (node (node (node (lf 92918464454791) (lf 3440925) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 127007083520135) (lf 7986815079)) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959233624260750) (lf 12322920488879339913230) (lf 110621361578709332567834670)) (node (node (lf 46731190542357) (lf 3277179) (lf 46731190542357) (lf 46731190542357)) (lf 31339772715033) (lf 5839052823) (lf 140753998905528)) (node (lf 990878240020267148) (lf 34638307647519) (lf 1826911) (lf 17249067201)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 12953313433) (lf 9371810785588483047582) (lf 122609976598687)) (node (node (lf 1812045835) (lf 3359023) (lf 1812045835) (lf 1812045835)) (lf 1400875) (lf 119311039013001) (lf 57731139051561)) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (lf 11215908652483279650832) (lf 132505178595529) (lf 1974385)) (node (node (lf 963870386419851398) (lf 1409068) (lf 963870386419851398) (lf 963870386419851398)) (lf 12416524441) (lf 12691760790363645214744) (lf 68727329366077))) (node (node (node (lf 4765048839) (lf 3178765) (lf 4765048839) (lf 4765048839)) (lf 1008911880251736216) (lf 46734143692805) (lf 15101321433)) (node (node (lf 13624500363) (lf 3244349) (lf 13624500363) (lf 13624500363)) (lf 1053944579064422538) (lf 128656686538890) (lf 1126030764498567338)) (node (node (lf 96217938927759) (lf 3457387) (lf 96217938927759) (lf 96217938927759)) (lf 7852171285) (lf 8265082710607389065360) (lf 16980549813)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 6107521051) (lf 115457138711704186634616894))) (node (node (node (lf 40133852209159) (lf 3293461) (lf 40133852209159) (lf 40133852209159)) (lf 125905692565637) (lf 56630151028807) (lf 1876069)) (node (node (lf 42334217805837) (lf 3293511) (lf 42334217805837) (lf 42334217805837)) (lf 105015105904807) (lf 990906280989769924) (lf 62129856929871)) (node (node (lf 1140957193) (lf 3342709) (lf 1140957193) (lf 1140957193)) (lf 93696104730989123407757334) (lf 14564368581) (lf 16577650871)) (node (lf 33537051025429) (lf 1564735) (lf 68725718556701) (lf 70927023743041))) (node (node (node (lf 110512261111943) (lf 3359007) (lf 110512261111943) (lf 110512261111943)) (lf 1035927981128999046) (lf 1035945575462789254) (lf 7986798663)) (node (node (lf 95118293049477) (lf 3162451) (lf 95118293049477) (lf 95118293049477)) (lf 4362461225) (lf 131406606491851) (lf 140203907735783)) (node (node (lf 10182981059645553156100) (lf 3416479) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 35737953443865) (lf 14564384967) (lf 69827377979483)) (node (lf 52228882915351) (lf 106115691405471) (lf 53332690001999) (lf 17249050817))))) (node (node (node (node (node (lf 1138821) (lf 17248952513) (lf 1138821) (lf 1138821)) (lf 52228882882575) (lf 106115691307167) (lf 69825498701855)) (node (node (lf 110511187370117) (lf 3178789) (lf 110511187370117) (lf 110511187370117)) (lf 7046897705) (lf 40136939708425) (lf 16040911047)) (node (node (lf 7526974222789667537028) (lf 3342675) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 7583686673) (lf 8781650092566125297862) (lf 132507191861423)) (node (node (lf 17044108140551) (lf 3408255) (lf 17044108140551) (lf 17044108140551)) (lf 101717107875993) (lf 14430036119) (lf 69827243499579))) (node (node (node (lf 13221601413) (lf 3391749) (lf 13221601413) (lf 13221601413)) (lf 10537345169) (lf 8657575999) (lf 1144036915261587614)) (node (node (lf 5033385995) (lf 3162419) (lf 5033385995) (lf 5033385995)) (lf 10994736881380318601226) (lf 972891882211803272) (lf 7315742795)) (node (node (lf 43433863536647) (lf 3539297) (lf 43433863536647) (lf 43433863536647)) (lf 483383) (lf 123709085556937) (lf 17181843694)) (node (node (lf 31337759301641) (lf 1687630) (lf 31337759301641) (lf 31337759301641)) (lf 4228341787) (lf 123709622493385) (lf 114852675792886373586534460))) (node (node (node (lf 13355786375) (lf 3211535) (lf 13355786375) (lf 13355786375)) (lf 24741763391493) (lf 112713432342661) (lf 17248821469)) (node (node (lf 24740957888523) (lf 3440961) (lf 24740957888523) (lf 24740957888523)) (lf 95119232770189) (lf 51132458688525) (lf 59930564993069)) (node (node (lf 113811198697611) (lf 3408241) (lf 113811198697611) (lf 113811198697611)) (lf 16443154597) (lf 745559) (lf 1135041811574325428)) (node (lf 50029859659787) (lf 68723839311925) (lf 68725987057755) (lf 140204310388927))) (node (node (node (lf 40133852209157) (lf 3473689) (lf 40133852209157) (lf 40133852209157)) (lf 1368103) (lf 12027736550504451858438) (lf 7852630117)) (node (node (lf 95117487743115) (lf 3244363) (lf 95117487743115) (lf 95117487743115)) (lf 131404458746023) (lf 990906280989720716) (lf 62129856700463)) (node (node (lf 9731940489) (lf 3309943) (lf 9731940489) (lf 9731940489)) (lf 16577454263) (lf 14295802005) (lf 17248985273)) (node (lf 51131384569877) (lf 69823350956087) (lf 139103053717709) (lf 70926084087873)))) (node (node (node (node (lf 1409359877) (lf 3162371) (lf 1409359877) (lf 1409359877)) (lf 10551960982613777367054) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 110512261177481) (lf 3326247) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 12101532535098123534404) (lf 15503777959)) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (lf 4362444817) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (lf 12953526453) (lf 53332287348809) (lf 140204713140411))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 15100780689) (lf 12953575609) (lf 1585320401457348696)) (node (node (lf 10403029131) (lf 3309875) (lf 10403029131) (lf 10403029131)) (lf 102815948431499) (lf 43435877294091) (lf 8255266891)) (node (node (lf 81605370723245044522893318) (lf 3260771) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1532087) (lf 123709085556881) (lf 17181843664)) (node (node (lf 10330428896601853558792) (lf 2080894) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819325099) (lf 15101272265) (lf 140754468946140))) (node (node (node (lf 11208417415) (lf 3440913) (lf 11208417415) (lf 11208417415)) (lf 99517413531813) (lf 117111747289221) (lf 876645)) (node (node (lf 42332338626565) (lf 3547567) (lf 42332338626565) (lf 42332338626565)) (lf 11611226252) (lf 12249124496039062568972) (lf 68727060930605)) (node (node (lf 7600770206283894702214) (lf 3506545) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4228325431) (lf 1744981) (lf 69826975031351)) (node (lf 87421711769739) (lf 33538661785629) (lf 68725718605853) (lf 9445881521099197104318))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 113812943986823) (lf 15369543845)) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (lf 1071952929991475342) (lf 12322920488879339946054) (lf 69826438291535)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 7986683991) (lf 140753999134904)) (node (lf 10478164998020038606860) (lf 34638576082975) (lf 1135030266232471756) (lf 141304359002305)))) (node (node (node (node (lf 2483200005) (lf 3227907) (lf 2483200005) (lf 2483200005)) (lf 12953313437) (lf 140200551833759) (lf 123710025162911)) (node (node (lf 7379454317793297612932) (lf 3309867) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 828755251310133384) (lf 12101532535098123517960) (lf 57731273269289)) (node (node (lf 43431850270727) (lf 3391835) (lf 43431850270727) (lf 43431850270727)) (lf 7583834153) (lf 132505178595533) (lf 9372026984762366017742)) (node (node (lf 118207768879239) (lf 1277980) (lf 118207768879239) (lf 118207768879239)) (lf 106115288604825) (lf 53332287332377) (lf 2072701))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 15101075609) (lf 46734412161093) (lf 1585337444088905816)) (node (node (lf 11476787339) (lf 3391803) (lf 11476787339) (lf 11476787339)) (lf 129205167055019) (lf 129206509478091) (lf 16040943819)) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (lf 3825639445) (lf 132505178546321) (lf 1675403389523623988)) (node (lf 10330573028832560971784) (lf 16845856923) (lf 6241869851) (lf 69827243532351))) (node (node (node (lf 13745036271623) (lf 3178773) (lf 13745036271623) (lf 13745036271623)) (lf 125906229469349) (lf 1026937276964839556) (lf 1925349)) (node (node (lf 24740957888517) (lf 3293509) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 112713566560397) (lf 110016824868412175078228012)) (node (node (lf 9346855575561) (lf 3228021) (lf 9346855575561) (lf 9346855575561)) (lf 7986470967) (lf 7852433429) (lf 17114783927)) (node (lf 102265185853578) (lf 95507501207548606221221916) (lf 53332555702301) (lf 70927023841377))) (node (node (node (lf 110510650499207) (lf 3473693) (lf 110510650499207) (lf 110510650499207)) (lf 127005875314855) (lf 127008023109831) (lf 7047274567)) (node (node (lf 95118293082253) (lf 3408207) (lf 95118293082253) (lf 95118293082253)) (lf 4362461229) (lf 122609439695047) (lf 140203907735787)) (node (node (lf 46732801155093) (lf 3309947) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542185) (lf 7986667543) (lf 140753864687800)) (node (lf 1302559) (lf 69823216672799) (lf 53332690034767) (lf 141304358904001)))) (node (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (lf 15100797081) (lf 9371806279240076607646) (lf 140202699579551)) (node (node (lf 5033271307) (lf 3522863) (lf 5033271307) (lf 5033271307)) (lf 10994520702001000833034) (lf 972891882211819716) (lf 62129453998121)) (node (node (lf 43432789794827) (lf 3440993) (lf 43432789794827) (lf 43432789794827)) (lf 11216124835161132335144) (lf 114912858284177) (lf 7584211049)) (node (node (lf 1253401) (lf 1425454) (lf 1253401) (lf 1253401)) (lf 7084382990303170461848) (lf 123709622509769) (lf 114852675792889672658419804))) (node (node (node (lf 79187223900077411688054791) (lf 3195149) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1008911880251736208) (lf 11953940565910847266820) (lf 15101321425)) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 1679437) (lf 68727060930667)) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (lf 12416622757) (lf 8855446076609906966672) (lf 16443547861)) (node (lf 1269787) (lf 33539064438813) (lf 8255135771) (lf 115457138711704186097745982))) (node (node (node (lf 40134925950983) (lf 3211543) (lf 40134925950983) (lf 40134925950983)) (lf 810742502202318980) (lf 43435608825863) (lf 7315726437)) (node (node (lf 80999653353768227677749252) (lf 3375433) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 96218744414351) (lf 8117504253868195217548) (lf 69826572574823)) (node (node (lf 1224988445433233416) (lf 3162487) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12819308727) (lf 16443449557) (lf 135805189939383)) (node (lf 51129237069845) (lf 35738356244511) (lf 68725718491165) (lf 70927023611969))) (node (node (node (lf 84122371432581) (lf 3408159) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531652230) (lf 1035945575865442438) (lf 7986798631)) (node (node (lf 112710479093893) (lf 3195219) (lf 112710479093893) (lf 112710479093893)) (lf 3154452497) (lf 131405532717199) (lf 132507192058063)) (node (node (lf 810733705035423876) (lf 3506557) (lf 810733705035423876) (lf 810733705035423876)) (lf 11511056563710617616424) (lf 16577667287) (lf 69827377979451)) (node (lf 34636696870927) (lf 140200686117051) (lf 69825498701911) (lf 141304224686305))))))
set_option maxRecDepth 524288 in
private def p691977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc432d800b082609bc380814905e50e1e06081ad132a0c3c1818315133a267c4cd82cf05a20aac154824f04a20cc4005838704de01e414c490192c624024f8c5c303e9248e43588a70396293c19445b7875629943d041ad83b6265c0df816f018206b40fa455391ea261446f44278b6e154c4078427102d23f647e8901084f204440c885710da072c192817c835b076c4cb8993042a266411689a1044e26544d4809d002606b43e987e71356248c213472d8e5a269a213c7d30fce26ac3ef89af0b86264c213872f0a4a269c50d89eb0c0a037c48d883d106e204443e880f13e2061c0014a1b85ee27a24f8c20f025227a6515899e93cb1604348495f8dfa2912491ca1b132906b60ed8997132608544cc822d1342089c4ca81ad135122fe4ce899b04a20b4242cc9ab135e27944cf484394aa072c420c901107f258c436475d8c3627c2396c7030e590f6e2cb817d10ae2174408882111fa256c52a85bf0ccd06b62e181db013a004c0d6875d07460cec16080df07b6210c4a088be905f28d431b45378a6e268a3aec013013a076c2e18997035a26b42f5854d0ada264c0608a6f133a037c41e883f1082204440a8819101e21ac453895f11462164001818714e60cbc1a6875d14da18dc48d8923106e20bc43e89831196290419483ab074e10b41b7837d13d21fac4d78607144527a64cd802f133a264c4f489ab060a267c137829901020b3c155800a93d3264c38e83210e5e048c29289e9041d290631b891f105621940c38337148206d41f6805b00ba26bc4cd89a30fd6169c2d1877494db170c2c6859702fa29041f683e9135e267c3f58a6d0eea26ac2d38317133529ce0b78a7302fa15142cb81cb0c6e0e841d38923066220bc39e88cb085a0dbc1be834b049e266a539c1bf0666290419883dd07da0fa44d7899f14e31e3c15483b894df170c18882f71356267c3fc8a1b0c6e248c41788cb14da10b41b7857f0e7229643934a6d8ff20fb4535c9af14571c143934a1d914e0ca250dc59b0c9f268c29b872e84070ca445388ab1022206442b886d0c9d06b60ed809d0026286c10181ad01bd286e0ed809d00260f1c1e583bd01be20f4420896d9022206443588590c9d080e41e88411022206443588a710b2080c19183270c9f28ac0be41ad83b6027400982c3035a0c9419b8a1a835b29a40be885710ba204441088fd12da256c0d68637123a20a44bd87a70f46287439b83ab0b7e193c3c541ad835a29540e48a1a94d3165c2ab8a678c6e275c3d34a65867a155c0be88571022229c47e832903921522531c85b14c3276c0014a5f8a92297642b896f11f9296e4b788a694b31c0437d865a812302444cd4a578756199a52ac5910b2e1522529c92714a329242164a4f8b7e0cf43d0457f8ede15fc3bb4a4d82fa0eac2ab87a094972484428c94d10a1292641988cc948f28cc31949ed924627b43d14a458dee196a521c0810015080e3f28a43074e080c0e583290c6616fc19e892313da1e82521c7e514820ca40be83ab0b2e155c3d089d70c6d29061928337039610b42fd8a21919a18cc419892694371f9450d83e504062884414897b0f461e9c2df833d03960ca451fc86d147b258c4554a218fca247431949e58fe2279250dc42d14422314414897b0f46286c3d345ef8a9617ba51dc94d129528e64d38703135528de19e87a694430cdc19e842d14421e9a50dc5bf143528d64658a33924a248a3e6c96b10c91e4e30a87cd0fa21ad43c9489190662242518c75d0ee928be4c28982945b25f44bd4a2b8a8a072a041c083134528a64a5894d1241289e3e689ae93af275c4bd4a258ab615ec2a6407f80fe002a511c7bd0f7e19ec3a84a2192f625f446242838506125a045c08b1335199e3d087a30cce1cda50fc7bf0f7a1b7c3a84a1d8f461e9c3bf877d067a286e2ab81cb02fa21ac4b788569433111c2534a0b865a0cbc1cf49bd937a194c34c872285930b244ce44158e761cf439c854d06621c4430a8755082a1f424d8c40f14150bd64d884bd017a0bd22f1c5e30a99285e30a87550f99283639c8a0d0e221d543e54a158a6a16bc2524a138c321c543e74a118e721db2507c40f0f1e1f32506c73b0a9916a639c876e8b4316842d447c98f921f443c78a0b882a0cc2504c7390f61281e0b8817513b9281621d843713bb000c4ee854894071a2c3b645a98b521532500c1390266002a4ffc10f0282083430889a693fb1d8c14d47118e161c4432d49fb894e129422284470cb611d4005459f8a4e167c25384a50c96110c2c0854c93f310244cf49f7923a27d64be88ee93e705040b649f18e2a1f424f7c87913db24944bf49eb8a4a18bc4f4c605134d279e39589aa93cb1c1439549e39262194a4f0c0031042207a4efc6350c6e18142eb89a70a3226924eec90313b7250440d49d98f9226ba1c1c383071a0cc24ebc97d1239275637d899e93a724744e8c97d10e5273e43e89851235273638289ae93971ddc3ba873d0eb60cc22d3c39307120cc22cfc59f0b4e1532111c223132527262ec8636938f14a428e89a5095e269a4e2c3e10fbe10b24e1c0e705560b324e0c4b709c526fe18b830504e7266c139899e937b1b2c3608652937712e40054297852e266a4dcc46b089215324dbc317062226d64cd899d04a60b424d9c52b088a139a4d8c0b90979) (q (ReplayFast.packedGroup 6 0x1c9c36c86b9069e080c19b81b503f6061c0018813102e205440c896110da072c2de85bf09e61f0c4d387510e0e19fc16d899e869f26bc1d083ab074e1e543e1820f0f56061c39c80030cb6204c3398815040325843a8415780d2055c0d0899b041e0e641ee843283fb1cf43d541c983b606b40ff8387132e038c060816f037e07d42f689a501aa267416785eb0a9a1f4c0aa87550eba1c9c38186b90dfa14f432d85a3142106963e9859b0c5606940e48843134616f43ae87270a3a1b644d3811b09e623e44168883041e0f74219838f07320e144cd833105fe0aa44cf40e383b6265c1c38217133208a44ca81ff0fa606b44d4809d002603044d687e10fae26ac4d781fd01c608040ac834f066e05dc51a83a30bf61804213c1cb108215221fac99b04de267a1d1c62f1236247c41b882b11ea21940da81870006205c40c886d039616f4378434f835a056410081db132e07fc3e98387045226544d489ad0fc226ac3eb89af03fa03040b781bf01c6085c4cc809d0026080c0fa85c30b6e0b0e317891b123e20dc415887d10ca0d3a100c1ad03fe1f4c1c389a9135a1f844d587d7135e1634100842f12ee1dd43bb87550e861532100c7270e0a267c17f89bd133507f602a806900d6266c4d183990e5e14a414d89a501aa267412789770865038e4d682010026076c4d48997070e08a44ca8217133207241d583a3064e07fc3eb89af0fc226ac3e9809d07ea061c0fe818b000629944078427102218bc41e891b123a20dc41488f512f61e9416180e309921bc639386eb8db21c0c27989a687eb004c0ed89a903fe0e1c4cb8229132a085c4cc89ad074e072410087d7135e1f844d587d3037e03041fa85b78c0a269c381872687eb265c0b7820f10fa20dc48d89f10c5d080600981db1352265c1c38229132a085c4cc81c9064a07fc3f089ab0fa606b404e81150236055c1008003134e203c409842710222054317885711b6247c0be882b0a86155447183db13461474397438783fe1f4c0d689a913421f9c3ef89ab070e26ba1ebc81700050e1e18189e883ff06b44d481db132e02740df801302de03041c389a10452085c4ca899907ae07d42e185ed134a03540ff8637123620dc43e83f50b6e1bac02b80690342000c4cd8817103221b40e585fb041e0f743fe89bc8dd7265c0b781bf134207d42e189a90c6e247c4158865133a1bac30381fd135e06d43f7896d07fe0dbc21946eb82de06fc4cb89a9134207d42e18637124220b44a5891f1056238c432891b106e260c47a887d0bd615342b685ed069e080c1998337036a07ec0c380031026205c40f88151032208446d896110da24c40e585bd0b7e1bac4d58319060e287c4cd899f135e1fbc204c40913791bae4ce89a110020b3c37588bb134e1c9c36c84f28dd726744d289a102aa268c43584390dd6267c154833108020e1421946eb85fe266c50d89af0f7e1bc43758652943725dc4dec399086525de1ff840506610fd60ed899702de03040df838713420f5c0fa85c3135206b40ff8637123e20ac43285ed134a03544ce8217133208a44ca83a107ea181c0fe89af02ba25b63f781b506de10cc2048405133e0cc417f89239336093c16843f58026076c4cb83d702de03040df8387134207d42f5854d0ada085c4cc8327074e0eac1d085c3135206b40ff8637123620dc4c1887d0bda269406a899d0452265404e85b7041e061c0018813102a258449189ab06320c1c4cd899f07060fd2491c80105a225b44cd82ff133e1c9c36c8705124525b61c1824f08661c9c19886d9080a248e3df89ae917714743ae486b934a268c24b849107b619dc274853d0eba26ac38f84f3095a26f23aec8010e5d16de0ac81ac87eb287c4d787ef081210ca1edc497092219dc23441ff835a0f5c0ed899702de03040df8387134207d42f689a501aa26742f5854d0b8626a410b89990452265404e8013034a07241ed8323066607fc2fd884283ff1ff4319891b106e21f44c181ff041e0f74219838507320cc44cd82ff133e0aa416741ff8ffa15b408a8119023607fc001899f134e204c40b88151032258443681cb0b7e0fd44d58a1f135e1d54204875c87eb1c1c39343db8026076c4d48997070e26841148995042e26640e483d70ffa06942cb81ad02de03040df81f50bda269406a899d0b8602740be815910ae204443588a703960ca42fd834d0c66246c41b887d041e0f741fa83f70866267c4d7838f14e20cc20e4c597064a07240be8a5d14a90f5e0ed8997070e268410b8999045226540d689a9013a004c06089ad02b2057451a83db07460cec16083d7117625b445e43db87b618dc48d891d123e20dc414882b10fa25ec43289230c0e07f42fd8601036a0cdc2db81cb10d621c4408882110ae25dc0be855714d21e84352878a8b6f0c9c2db4923869e248c4088857143628ac19b833d036a1e840c385bf11fb000c0e5883f907e205a1edc59707b617ec47e8a5487b70694319891b123a20dc414887d12f6083c1ed83a7067a1e842df88428df31be437f865a946b265c0df816f13e10d3e0c4820f069e06d2515c32902fa22ac2a2881910da072a50dc3251499248e407892300060e9c0c38115041d0e1e0d68155018210841c3819f04820c6c1878303062a26ac4ce899f13360b3c16882ab05520ab4127825304a2) (ReplayFast.packedGroup 6 0x168e2d189a281fb267407e899681ef03dc4cb40fb934a264c07d899c8203267408089a481e7264c079899c8c4f13a43d981f70c4d054e16984e903ee054a0b6c16d132503fe4d280ff132d14664d289930a32269a28ac9a5135214544d340ef934a03bc4ce40e9934a03a44c940f5934a03d44c9452b9346264c29589a48a5f26944d4852f132514a64d589a30a522692296c9a5135614b44d445319356264c29889a48b4316844d445ed8bda265a26cc4d9134917ae4d685eb132d178e4d685e3135117a64d285e9132d17864d285e11351136e26d89a483e707cc4cb45e5934a26a42f289ac8be3076425f86290be117ce31487970be5191e32389a88c3726bc30d89a68c27269c30989a88c2b26bc30a89a88c3f26bc30f89988c7718ec4d446398c7226a231ec63d1351188e31481f709d2188a312c6290f6607dc312461d933218744d34621934e26bc3108998842308444cc46418c8226a230bc9990c2e26a2325c64b135120364cf899313862672394c72913551c9e39389aa90131e5c31484210e3a1ecc40642259342266411289a88feb26bc3fa89a08c7f20244d04239932626a411c89a08a23142c31f85108e1b1c34389865a954f0c5418480f7932603dc4ce4aa58efe0ca22f6c9ad0bda2692551c6070c69227e1c783850661142625c8508906720cc44f4aa187da2a7e08d8611041d253e235850890a7253c4928852953b07bc0f680cd018605cc4984a77815a29da458c5e10a9921f60f781eb07a605d4432c8b1065120de2ea87d70c65202640489a890570aa41fd82ec81c7246c48f8837105621f4432820901c606c2137c26f065626f41768a9b808202dc0054a9985320a4c00f8264951b00740834a7994f2267a434c83310d1240e0e181c1126120fe0c58a8c8df7240c2a44235846a264a0bcc2ef039a05e441f409181222652156c6fb05592a5e2e781c503dd0d9e1b38690951f001c5474a3f8ef61df451442ef865228fc0e642ad855a0bba54ac3eb0f7d203e1cc880e95271b44548c43909a52a3e0048094951b15244818941030e206c0014a8b88ba116c53d8a7511ee27d42684a89838a07045024a7b89e629ec27a47ad8f5a26b2543c041029d139e27389a4901f1cfc3bb42f385e6267a397c80f0005104e290872e872b267c206841287170e2c1ca833090ab20cc42a496d85de1bec380896d05952a16044807d00150d7e195832f06be26f415e4a8385de267a537c8050eed23f6107820d030e23f241fc83f0005207640e8a6e950306542a4885f12e223fa40fc653103e000a2e5c5cb0efa1e8253fc11b0c2223d2447c34704c52096412888e94fb0ca40ca88a912e2217a47ac15f109620dc47a84f509e6117453dc45b14e929e615482ea84db09b4194888d12e222a253bc01d0015021603c8085001529d625584ad145315243298a29120529ce402876c8f9f1f3c4d74a7181820354168c2d113391a064ce86bb059519e63408679092929be4978652925b24b43294a6d88b613d242ec4ab095e28122f3c5e70a99021e30383ed041901ee03d808700152086410885c94d3000c46d8971102529961988a5d94ba26b2521c5131485298e4d6873b0f6127a608e89e8916322c42a48825120d1cae383872a94bf22b41944a5d8e7a1ec2097c003025e204c4b888468a2f269c28b89ba859b0aac37d87010599296e34f84969377139c2718021137529564d68a55135d1cae28b872a8fa31f444d7493192620ca252ac7750eee1d5c39e8330949f093c1a54a4d813e026c2794a458a3204fc0b64a4389c6276e4ed84b9096e168c4fd45b783a20ee2098c1310b6d2906386899e910b20cc4424823800620944114a358922125433184408e1f1c3c4d74a318d12196a209c413066128ae1948653115a28a64a0892e943f270c37d870112d9276e25c84b713f616ac2a6482d905a2392498c00313b622b2178c2f1133d0b3632d825305991f2e3e589ae903f207c48c8930881310244d24a118afe15324f8c5ad0e761dda4a5c3ed07d2252a4e6c88311f3253447c49c1923e238e4b588e2937b0bcc178826f05520cc240ac003102a23424b6c2530cb517ce0ec85f2929727344cf48bb8a2e269a3aac755135d227630187c090831c0437d865b04a62104149438187020ca452d88b490e3298c0bd486b86522094458484185c20b3241eca5f02f520a648d8819930a23d240bc0e1000620f440ac96f101d18ae30383ed0c5618ca10dc9950436264a408ca290c6d1c0e156899e8de314c4397467f8a12269a315c9cf041517ee2ad85630eed089e4c98997044e265203fc07300fd08564cb8993042a26622dbc137001507fe03a8a4283b7076c4cb80e3046207fa299c5a1070a28c20ffc1ff01c6076c4cb81bf02de030432381f4881327044d343a3935e1d543ba41ff83fe268407181db132e06fc0b780c103ea19141c3c31b069f1cbc4d5422f923221c2101c533134507fe07181db0393265c1178992835b261443e40e3935206b40ff87d3070e038c4d587db135e26ac0d2c319060e266c204899e82af093c50d40e3835a038c0ed899702de03040df838703ea17b44d280d5133a0b3c14e85eb0a9a15b42e189a9042e2664114899503fe1f4c04e8013034a07244d786070c5e246c48f8837105621f444e88f5130621940ab81590586))) (q (ReplayFast.packedGroup 6 0x1de4d18077132501e64ca8079133501ce4ca8073132507460e88998839f265c0e7899889f713ec4d345038a06269a099c99f0266264a09cc99f0272264a09dc9a70276264a09ac9a7026a264a0a5c9a70296267a0a3c99f028e269a0a1c99f028626620a4c99f0292266209bc993026e26620a2c999028a269a09ec999133e04f44c9473b8e7626b22d6c5ad132918664d489af0c32269a235c9a708d6268a25bc9a7096e269227cc4f9134d13de27b89a689fb13f44d344ff89fe269a4dcc9a71372268a237c9a308de269a23cc479134d05064d3899f0282264a37fc9a70dfe26aa4efca39135d1c1e4d389ab0e0e267a0a6c9a7133e05344cc413f934e264c09f89988e0b26bc4cf87051355138e27189a489bb13744d244df89be26924d9c9a3132626cc4d2459f934a26a42cf89a28b4b16944ca449d893a268a24dc49b134516c64d485b1132916ae2d589a28b5f268c2d789a88b6b18a40cf84810b69040e4cb89a50206267207cc997134a03e44c9416382c6264a163c2c7133903ae4ce80eb132d039e4ce80e7132503c64cb80f1132503964cb80e5132503b64d280ed132d147e4d189930a3e269a28dc9a9134e146c4d14513934a268c28989a6917726ac4f589928a4f26944d48527134514d64d489a30a6a264a101c9a9040626aa405c9df132514764d589a30a3a269a38ec9ab11762692290c9ab135214844d34539935626a429c89928a4726a44d38523132514de4d58537132514964d589930a4a269a29fc62902aa12fc274871d0a7d085e4d08999042e265a110c999132608844d0421d9342266410e8994843f26644ca821f1351086e10d8998843326644cb82191351190e32189a88463265c4d08231135108a64cb899504522682116c997132608b44d042339326265411989a0846f26544d082371351088e4d482231331192632489a8837306e44ca416782ce264a0b0c161132508ae4cb8995045626a20e4c1c9135105a60b489928c8b19144d4416b82d6264a392c72513551fc64d587f1135d1fce4d487f3135d1fee4d687fb1351201e4d58807134120164d5880513511fe64d587f913591fae4d787eb13591ff64d687fd13411fbe4d089af0fde26b23f6c9ab135e1fb44d64801935626b440089a08fef26ac4d787f713411ffe4d589a90ffe26b2401c9a1135a200c4d447b3934226a440589aa84bf0a0415f825e84cb0afc132410d857e07640aa84bf0219041e0ec84bf02aa041a3b0c99f1402264a084c1d9057e12fc0aa8108847f076431481f702aa108411f4241833e18a4210815503ee090211dc1d90c52067c0fb81550475090e0ec862902aa067c21082428e2f13a438e87b30e2d1c663d9876088fb120423e447f89d211fa169c2d30e3a1ecc38c4711935e1c444cf47478f2e1d1a285c50b134d0bb6176899e93f7268c4fd89a48f231e5c3d987908e370b4c27487b30e351e563d98794942b26bc50b89a8942726bc4cf89a7142626a20eac1d903ee07520e9c1f703b2074a0bfc1d9033e05fa11ec62903b2067c21081f704791f264d689af0f92267a0fac1f5132d0ade15b899e85770afc15d42b185622672381c70313390b96172899e85c70b8c4cf42b385662672155c99d0556267a15ac2b5133d0abe157899c85730b4c15f82b8857b0b4c15e47ab8f5626b2174c2e9133d0b9e173899e85bf0b7c4cf42e185c2267a16ec2dd133d0a36146899a851f0a3c4cd4271933e09c44cd427d850209f213cc279133509fe169827e84f709ec4cf427784ee266a13ac2751335107e16981f70f66107a0cec1f70339066e0cf81f7033526c64d789b1133d0e7e0cf842105020e7a154c99f05522672507c9af135a283c4cf4405934210144d7440f935e103c4cf441b88421ecc0fb841a87ff26841ff89ae87f7267c1fd89a088032684200899e886310c44d0442f885e268220ec2d303ee1ecc210841c883326bc4cc8419133d10464d78411133110364cc840d133d102e4d08999081626ba4fcc9a113f226ba203c9a11332101c4cf44039342100c4cc43fd93420ff44cc45078a0e269a287c50f134d114622889a4888b269422289a2889b11344d24443934a110c4d1444f889e2692225c44b1345111e4d284471345112622489a288a712fc2408452893312644d149ff932627fc4cf429b8536266a0dec1bd132908d64ca82351351128e25189a29397272c4d644a18942268a253c4a71345129625289a29413268c4c98a151351127e24f89a285970b2c4ce47b18f6226b23d7c7af13590b3e167899c938728244d644338866268204bc19f09020a0404b453b8c5213a425f871d090214ea29ec62902aa12fc24084e90a791506314871d090212fc0aa854080fb268c03e899a811f268c4c9808f13350a46148899a837706ec4ca408d9346264c04689948107020c4c94089934602244cd416582ca264a048c091134502064cd8081132501d64c980751335024e140819f02aa024a04ac155033e120404a42638502098a130c281057e098226ac4d51349135e26b89a4897712ec4d342f589d20bd44cf44bd89d212f225cc9a50972269a085c2bf03b212fc085410583b20afc0aa8104829f13a40aa81f7029d054616981f702aa13a40a8421384262662286c50d134d115e25f8456830707640c14181833e060222ac48108a9) (q (ReplayFast.packedGroup 6 0x24d61e685d90fca0df4060858d0b36129c25284350612039c005846f0c0618cc48e892712fa233c43988ef119a07bc266842d095e16f449a4abb861203ea55cc7f1069d2ade237850a956b1fb41a74ab38fa60d3a558c7d30fce0d3a557c4a1094a157422b482f8b4e0a6a12dc25b02ce0e4c14d46218efa1e8a12dc21b0446059c0b48221155e096c1278311044205a40b3822304362abc12d8257049e0bdc52042618c42143212dc3cd0bb21f941a3833f02620cac1be831704c220bc21682fd06120f7412d82c7129e0bc2130c58d0b361ddc3b982610fe216143458718955f26541104aad8fd61eaa130c4a5094219bc2ae826108ae03ea555c4b7155311ec32d489b92fa226a553c16914352a662228670951b1fe45464a8f865a2a3a54ac24f05252a3e1278923059602c415e4a8d86560cb439e85a70afe1dbc54687190d0a1c9a546c73d065a169c3b787270f8a1eaa229c02108a529e61278a78950f0a6c542c04504fd17ae2f5854c94fb14741a740f186860d1c14940e581ca03c40054a798e060b2a539c6f3152929ae1a18347052d293e195832d0e7a1fe42d3876f135e0a6c2bf868d04ae1c64521c95f0e4d26be14a833f05310d061a08345052526564ca89af14860c6c18b8305049e0b4440680f303fe002c13882969487290c4d78995149e093c16882cb016229cc14d829314d626a2539c995135e293c12782d1059602c418181ff053529ae00e808504e2025252cc7ff069d293e17e89950ff2293c1658703141a0cb439e89a2949f096c522c94f0e4d290e4d78995149e29645358a45148529be18a864e94d7093c52582d101620b2a521c2fd062a223c29b8a4294b3293c2948a5905fa0c5407d8a4294b3093c52580ef05a1293e18d8317011e093c14d4a45935e26545228745068e0b4416580b114960bf418a894f0a6e1ca2525c4bf053529164d78995148a0c5450f4a45849e267416882cb00460a6c0588107011d290e168825b1483253c3944a398e0e1ca250fc53714371fe41a74a198b86175c3ff87b0935f265419f839305960bf4381831706860cb44d787f9134524d621183e107ce0bbc0f74683929a24d434149af87260bf418b89a6932f134c21b89968d5b1b0439186ad09a123c64a688f09357292c0af49a981e607fc00582710529269e3f68a0c932b26541848392934b037410a49a38f2a1eaa4d0c3e11341265618882f7132926861f383ed14f922a64b888a90651267e138800a9337095c14d499789a6134421c8a74932b0cac39e87f90ede15fc3938a0d0d0a1c6244fc5a30b5615321a4c3490ad20602288c9a90a22269a386c9a70e1a267a447caa7132d18a644f89a08a13269428489a685030a0444740e38c52038a4a7c9ab14b2267a1c5c38b1329203e4cd880f13411be64d58a6f135112fe4d18a85133512064d3894f134507664d386f9135505560ec8155097e2a320cfc19f02aa1204547495f935e257c4d54999935229cc4d54395872a26624cec99b149e26722dbc5b7133120ae4cf89a1105626724b6ca79133909be4cd899f04de2672458c9ab133e266c4b6899c882726ac4d3841313510d7e4ce835f13350ab64d5899d055a267a03dc9a300f6265215fc2bf1532266a042c995010a266a274c9a5116226a20fbc15503ee13a4543492392462672299c9a90a662682166c99d133e26ac166899a9327264c4cd89ab133a287c4cf4841933a267c4d58841133526f64ce899f137a266a4f4c9ab13d226ba4a5c94b135526ee4d389bb1349145e4d28517135507fe4c981ff133501fe4c9807f1329285e4d289a31486269a4f8c9a71332269452289928e5726ac4cf89a70e5626924d6c9ad13e226524edc9a51346276c4d349f3934e264c4f9899e941b26ac535899e8c9f26ac327899283fb07f44d646f19356269437889928bcf26942f389ac8263264c098899882af26844d7899b02ae26720d2c9a1034a26ba4bbc9a51432268a3cbc9a112ee26ba3c9c9af0f2e1e4c4d446eb935e1bac4d54a0b934226bc50d899a8e5b26ac39689ae8ebb26ac4d6875d13411086140819f0842282a2f7c629097e1e5c2f7470f8e1e269a389c9a70e26267a37ec9ab0dfa26ba380c9ab0e02267a500ca41134d1c264d38709135d1c2e4cf870b135d27564ea89aa8def26bc37b89aa8f1b26b43c689ae8f8b1f144d747c78f8e26ba3a9c753135d27f64fe899a8e8b1d144d647398e7226b23d4c7a913590bae175899e8eaf1d5c4d741998332266239ec73d1359075e0fb81d68a0b14144d345018a02269a238c471134511b64d1846d134d11de23b89a693d726bc4d68a0d133d1c564d3899f0e2a26ba20ac9af133e26a420a89ac8f1f26bc3c789ac882f26bc20b8998872f26544d0839713350e261c4899a87270e4c4cd4391932a0e444cd439d93360e744ca438f871e26821c2c38513410e6e4ca839b1341271e4d189c7135516ce4d185b31329097612e899c84a72674129899a84b309644cd425b84b6267212bc257133516a62d489ac85270a4c4cd4295852a266a127c99b049e2672128c99d04a2266a14cc2991335095612a899a871b266c1c689a08707266c1c189a08b4f169c4cd408b932a022c4c9439993360e644d044e189c22692272c4e5134911ce23989a2832f065c4ca447588ea268a23dc47b134d) (ReplayFast.packedGroup 6 0x1f0215fc0770106126c00580e909bd0956139829305320afc12a8a9a963b051c0054b1b80f22c661388298962f111c2504b1588b21282589c10f08b2142a46ac94111a92c4640a843e95df046c08a8aef09692c3e2bd8624961b03cc0054905920a1522585c79708652c260c38a06960f1de43df4b05831206d2581c39705312c061a7806b04052bfe26884d3095a12bc21c843b103d2a96127882e915b1dbc2af8746903706240c3818b0006204c40d8971128225844568aa514452a561398a9495fb070419e887095f7274442645218a421c1c4f34af98c2e153257bc12914f5109e25584af084d2bd62d784a695e7155400c817c915f22bc1944af1893e129c023847e95df208c4754a8b82e605d439b48ef951613d2472c91d124225f44a688ef11ca125422e845b132d28764b78a1c8e5f25bc3974aeb8886127a480c4b50a9224044734145828a143251ec3fd15d522f61948a3d11792bb63b787750e7616d2575c40306612ba62ad85f095cf181c1fc811904192b9639e879695c714a41a74ae186de0a6254cc25315312b763f88a42809301240de4a318fda290a1a4c29906d206f205dc007017a02ec27184e503ea14a4337856708a90a361cc843281db17542ec8102816b040c16740958b8602542ea85d7016a0c0c17c830705fe20043d887af158e0a3439382cb04a61ad43ae8a3101d90a3635d80bb01d607d41a4822881db0b2c167825301d6076429e84bf158902d605a80950bae17542e180ed051a2b7256fc27105520b8c1c18293049e094c1988aa70cb52b762e180950baa175c05a87f901d92b6e1a3866d04c92b661fd8ad881db054418c831b06261ebc076827115b60aa45648a6495b70b2c175824f07622b66200833095af27e417942bb95060bcc1d782ba95a30e6414d415185ea1ec205ac0950bae17542e1815106260c3c18582f91002085c05a87b10e4e253c38382e90cda07dc14a4a8f93aa1c9a05ac801000e02b405a81f504520d243d84151812a175c2ea85c3151e0c0c18388010f5e054407580b7816e0b3a0a8c30305fe0c1c40082170d760b2c129815103b21c9a35dc6bb076a0af2547c0950baa175c2e18a8f062a0c6440087b101da001414082cb05ca1c9a076cacb01fa002c16882cf00520aa40764a8f812a175c547831b15a12b5638182ce95a32b44569cad304a22b2c0054ad385a203f607580fd00152b46020827115892b361388acc959f0aa41638383052d2b361c18298951f02542ea85d7158e2b2c547800a959703ac3954ac781fa22fa547c27100820a541298a77929e29ae3fc872686cf0bb4175894f04a60b2414a8343808229da07fc2bf0cda0a4a04ac5c3012a176407f8313061e0be440087b110020bd63938739129d03fe2e180950bb203fc1b383b305ea1ec41a1800b01de2afc1678307017a138c27285290d03159422a43438b8602542ec82f50f5e0d9c07f834306060c1c3408a6b0cb609e41cc843305320ec403c83310476100a535c6b50e4d1a06547824f0d010d0e04a85d90b860bd43d880ff04e22b1c1a1899514d610cc03c823b080d2b1e2e180950bb20bd43d780ff06ce2b1c1988ac906362912564c383080210ca563c27105520ec417582ed0082253c18d8ac587320a621afc271129e196c0c08041009a0a641b1869083032a0c1af8181058e0a4a560c7030cb52afe077872b85560b3a1d9c101117d0d9e4e182f58ff20a3618d87fc81ff0c5418582ff063220043d887af0e5603fc080828105960aa438187270f2a1c12140c66d050103fe16882cf068e19b415487030662253c32d8281080209ec01582f509c902562e1826f012a0c5418582ff02060b4416782a91576253c171866f09ce1c94314843281db07d40eb8216812b02541878303020603b407f818185a20b3c127825104a60aa438182ab0662002c32d83f505322a6c023836681ff040c16882cf049e0944129828d05521c0c15583310016196c1af8363009a1a42076c095061e040c181826f017326d44a740958b862afc1cc826f012a02e417c83fb158102e6196810305a20b3c12883af076610cc0fa8725045206042b384e6812b09bc04a810305a20b3c420824f04a21ae415e80bb017a07d427282290ace060204ac26f05f2253c4ea80ed012a0a4c05c866f057602f42724095929e0fd41738271066210cc12b872504520a6c2738451012a111205cc94f0e0e0a4c14c82570cde0cc4272840105d6085c05c81f681db03b407f800b057609c4149829904ae0104198840105d52b0e13a827700160acc32d4ac1900e10ca55fc26f1577201c3934a9b85da2a6c179426f86320c6c189830702060b3c16882a905561c0c128824f04a60e0c198800b0cb610041fa8aa704de0a62553c6850532010c1b6497b823613ca49ac5b3094924be1278391052d2336344827c88c30e3c39e87fd0eed096e110825b062e1182453c46f10e7227c25247b788de1292230c2210436096c111816702d20ccc5538abb1572030449a846100160c240734461805e0f342ec87e50c6e2474493897d119e21cc477897b119a07c40f7817102ea1f941be89c5085a0f9c19488a7115a22bc4b78941123223444a9892f1036241433380030ef61df43db80a70a9218c4490894d11ca133455e8653087e118434b806f09292af636886690f4d)))) (q (q (ReplayFast.packedGroup 6 0x15bc4188b5512261672026c90910e60134402864e90e7201c571404d921201344398077011e0234041800b047a0c2456546218b8e1882439c5311212013444f8b70809b14c44848729009a054e17e808e816f1114270404d82da2dcc17b80b702a601344394b7393d2141458b4b7182da2dbe4bb876096db1dfc3df4b6b8e5227544fd49b38a6226cc5204b69823e07041064909921214c45b3c805069d2d8e2e7862096bf05c403381b696af235c4ad4b558bb20f540f781f1038a2d4e0e08a0692132d5c378890901f203ec1e48b4d0fbe0fb457280e90c0e176417b8633124e2924216830906de07fc58c49098a6224245a84b4782e606da484c531143624242988b4702da2d4c2cd8b5496a714c45a3816d12122d4c5aac07f16be2afa5a9cb63169a1f7c2988b470c0e18d448d8a2f124220b44938869149205b402a890907da08f4559842d036e06d41e583c7077a062c0c48acb115228740ff896110ae2bcc39484970db21a5c3a887c09567246c517892111f22d34298837306f20df40ff872901321b644a787bf0cba1df43bd877f0652297c473881d09661174277490996c614c45a68129121208cc2cd8ab316a524265b181290a622d3430387df12122d4c5aa863296cb0d3c2ec87f896c714c45a8853114720bdc298872903b20bf44da4b5f8612022a5a3c531168e2d425a9c607121218d25a3cb4716a6043c5a686070a621f7c5af890902661d8429882cf05a21c0c0158b61897a13825afc531169a1f7c319863516ab166c1a78b550ff1242649389211236221447c8a2f12112d1e5a38b5696b30b4412e81d896af14c45a84b478a622d4c4f48141168e2d5c50d85c3169a1f7c3038b59119628cc318859b05fa09445aec39d05352d663ef83f916b2089c1e6842d05fa0dbc5adc25105352d6611e82fd158d2d5e27184ff0e512d4e2988b5316a1242637983f909ea13cc3df820d08ba117c25480a70b7a1abc27084e309662cfc2b088e7001a242432e845496a714c450d8531169a1f7c1f6860707960bdc5a988cb146618d4319859b16ab17641134b538ec210b4184836f01020a64174872896a3201c1a74b4f8db21ca25a6c53115712cae4d78b2a96970264001496791ba259a5a4c25105912d1e00f82d084c304fc1304b4588fe2d0e2a585f2827301d409c816c912f23a444b4b4187f625b259fc82311d612ca59ec6350c66166c2ec8228967716342cd839b0eed2ce64fc871105e12cde22185af0a9a18543254aa785e6250655382ea808301044a04b3585d60bc4344871694b7015403b80750b36296a57dc78f0f5d0416002800902092b9607a80e900152b7e0a5827105e51c2638787090cb5091e48289670ea1006e0b882470035298e106820f0382070c0c48930930b1ff44c287af0f1e18a24f4c13b026a002a3c1c9e11046278c3c185489353298c2a649858ffa10cc57287b092fb1f6c303863292e31ff41cc857e92df0b3c35d87ae92d727e421949638eaa186c4ec49578d321a4c40e495587321ff43ba84610eee253439c836b0d1a09fc542800504ca0a6a4a6c0f10eed2506010800a927b020c005493b897213fc0ff816c9023166c40887228d6f16bc31f864a8b17135424d44f995f607c2021c4e30086138c20484b90b5e27ea24dc89f093d010e27e84f90d6e139c4dd84450886126c021865b0a9a1a142c549338d3e2b42496c1c3104f0f0c3bf8826925713a42a6844f09cd24a6494850f0a1a11bc23584b9001613a422384e69253184c274854d0886139a492c5b3094d246607781010015245e1cd89158fea10ca488c2570e820d2a487c5ab15d524361398a9b0531242e3f889e89183039c4d448a59182229244cc8c11131241648c890491d3246447448dd9232237246bc91911ad212648c8848908b2464422486192322182445c941111522564a088949213258c496432992c60ca21ebc96307ad241e4b1895691a7258c469488992c6222245cc971117120c64b88830800725c400148cf92e2255245bc96f116d0d76467835c8037233c00d487b919e21ea43cc92510f123fe4a688fe8af325ac2bc483592d620d2359c97d0d6517064be85c08ab325f42ac43ad92fa0eb2409c97d102522ce4c288b29157261445540ab930a02aa01fc985007d1ace49d86b291ff24f435946539266194a45cc92b0ca522de49486528b83245c2e048b3922a17022bcc9110af122ae48785788ab324242ac483b921a156241ac90b0ab115264838548906323fc2a443ad916e0eb2413c8b907590d76459835c865322ac19440ab907602aa01fc835007d006e418801a9027209c00d40039026000a0c0c3f503010d7e004835e94171fbc50542558caa095205dc0b101752a9e35c8ade882b1fac20a41a5863606924ffc277154d27ae3f589ea917722ec29c449d93fe04f215fc49d057d2bbe0518aee93b7144c4ed49a5879a270a396c7f10e5903fe06a89a481e303c407f4ac9865e2b2250cc5df143129be18b8a6e8de31fe43784a158fe62852599c40705e11876285850d0c3a11f2598c149001517a62f4854c965f101c0a682f288d300042344b2d831618041074b2b84ca0a52594c299164f01540af4b258afa12824c1c98513052c8e0b881f09643117c24a4b1f836a06dc0c4818702e605c4498485d89a2217426949839306) (q (ReplayFast.packedGroup 6 0x1c0048092915b052c58e471d81760004294834f061e201a37bc15f09ea015458a44db800202ec294830316a10ebe0488b0281db0fe43e040bb81761fc450680bb0fe21c9c0008ab301761fc44af86f705fe094c16882cb01de0af41d78303051902ee07680bb14d50d7e087811b072a0bc205dc0bb156603b43fc894f13aa0d3c39c89c31346136c0c6c2a9059d03b645687270e3a000418a8ab30176253c497871d06be094c08180ed079a0632456c8ad15c52d861ca89bc95c72acc05d8b3f0c061c743ef800115c60c5404a841706be18cc13880c10206249c1e68855031a057c1278b6095c701b4571841696c3043c08d839505e522b605d894f13aa1c94456418d80021c7455980bb167e180c3ef8633124e21544348a49123a28b44e880c1020603bc48c81ef02be09c4050810f02360632497c00100d601b4571839d12322102456cab301762cfc301871d0fbe000455f88ad0182040c48c80ed079a18cc48e892715c627445168a4910d221540f7815f062a0284087811b04a609c40c6c92f05260dbc0c64ae380d601b41ce8b1a915b0b443378b608e3b02ec559871d100e0d3c393894f153a136c4e1471d80022acc05d871d100e1c9c301880715c6249c42a8acd00da1b64456811b02be030454ec2cf05c60d92456c60315c6246c517892710aa21a410e8407042e22b40af80c106c922b62cd87d70c06045c08988ad0865272e3bf8666915b0dbc31481b7036a2d7c1d0817314c2297c1aa835b0f811c6e3a4876e883f1dfc3be81cd15390d9616781bb88660aa431440bb80020c0c45687f91566000438e82ff07322a34535834f086628f405d823b06ca0b3c35c83af0e36272c34481ba86cb03bc26d80850f5e0a641d88365083d02ee08180ba92130a7416748ad80020c0c5bc8001023a180c3eb8ab3012a201c319892111f20bfc48d8a2f124e21544428727115a057c0358063121122b61cc80c1124622b435c82ce915b1c6c32a8685115a1dd2484c21d121208a25bccb790e392dee335877296f30c0c0004b778bce1ec20a8c5c302a12ace000830b15652dd639c8adc96e70dbc2194b7187ba10ca5a3c37b168d2dae4e18a3096cb170c4c2471d8e3a2d42559c001061e2aca5a6c39502860bc25a2c5ad0a992d0e3f88a0c807f117c01f4b3f8e3a28e259ec379115d25364a68a878caa1dd4543877695672acc56641bb83760a62571c7d716792b364038727129e0e64564843307f60b9c1988293068a2442559c2f900012a1e3368757150d290e1638294946b0aac0424a1b92da0cc2497c085052a24bc4d9c2c7072a0baa4d0c45b13410d7e16782d1082e1c0c154824f04a60d7a20bc3b3157e002a208c411082e0cc24b7c3b3157e0b3c00582a91599242648481c115cd17b64fc840113460d1c19840bb85a20b3c40085ed017625ba489cacb05a22b1c167825300161c0c154835f86be0cc2486c6ff09e9242608d86050de62b9c1fc81c512f613d43df845f0ef62cfa465c00b010a2d6a439c25314851dae087815e8dff1b6439346f188a2002a362c1850425187625484e08ba710d4270459d8cae195438d45318fee0d3a28bc82d0929054e138814905e504fe001888c82731ca414d80e984a60762026cb1b0015004e25c850c80030134111804d0a6200041108215002603d407480fb15ca059c12d8ae30e520bdc5b5894f0eca1dac22286710942097c0288298802700040268531042a004c09e834f02da1fe403b872913661c1c4a78701088a13845a2858a826f152c23f40138002013429882210e52004c0a9816c802704c409f813702ca111c4bb84a10b461a1c23f4001809a088c2988b510a62286c298804d0436004c09e813901f608540b680550a2e0df42cd8b4d0fbe2d9431b892710d206dc0ba8173036a2d7c490882d1492247451683cd031a10b44e2800107ce268452f857511aa28d228bc1ff13261ca209cc309027105163018634827304e4572802f01f20f2407480f501822d343ef804d002604f410d859b0de209c40ff85d9135e0a5414c8637072a0914132836f0b4e2474493892105e60bac32e83a113a2226c52488f90db21c1c14e80d703de07c4162842d0c0605cc36283e714be2074530845d014213d209cc309009a14c4009813d042a0f240b68055169a1f7c10d859b02721bc428b81ff0102176448e8927124202644e88a2d149221a4416818d06de0dcc1bc81450c062acc1f088af11ae035c4f0845f146a1514108c17505de07b206bc0d716450516026813d0a621c1c25c81450c3a0844486418d8bb21f7c2cd842d138a06dc0da8b5f07ce05cc070c175115e21ac4f0895d031a199c3be89048027013411082fd009a14c45a6859d01f61f7c10a83eb04361bc428b85d9079a2474493891b13a22924517842d06de0dcc1bc85d30c0629cc3be877f115e211437f81ff01320bbc0f781ed0026038237fc16d0536094409845d38a621ca407d89b503b1167629882f716a1145e3788531169a1f7c026821b0b3608542ec86310bea180c09f89f103fe01d425c81450a121bfc23e8b430a2d15460ba85d303e101365a68531121221cc1f6804d018203e407d8ae5079200bc03b8ae30e521f4c40287f90db2154417b842d06120dbc58c45518bb2181c46288c3119627445178a33152e07c43e086310aa2) (ReplayFast.packedGroup 6 0x8cc05281fb00361c9c35086d9092e10dc57b8acc890f201c3278bb1045a00040d08ba70c0a18bc48e8921123e27d447c882d090e02941194487900e193c5d38001175e2bfc06080d901ba03244118a610dea1cd411942d9845a00040d08ba70c0a201c32782330b360294317891d1242247c4fa88f9105a07ec16c86ab090e030406c80c9104629842ac86f50e6b10e424884cb092e116c2558661140e20d437d46f5900e000432984ad09961c9c21b86d915ee2a722acc6d10d86194a243cba7100e193c3028001034208b4119859b014a18bc49088f9105a07ec3558927110a21a448e89f513a2246c05583dd15fe156424346ab900e1174486849502521a5c56644878002201c3278ba7090e116c0c58491036206d4455820b087605cc0ee8353175515664e8859b086e05d42a8879d0ab1121e36886c3103a29d437d81c511661e6454b42d98c0a166c317891d13ea274448d80dd0daa2d544728aff08b6062c33a88aa814b02ac1ee88070c9e2e9c000805500de0e6439382990db2099c17380a50343175c11640a582520174033859b0c0a18bc4938921123e221441988f9041a2cb410782db09ea13cc0d08189014a121c22e84ab095a24c453088230ca61bec39a88348157201c32789cf00de201c1168ba70c9e18142cd80010bae18bc49081fb139e23e4493888510d2246c48e8b4708660dbc3148b5f036a06dc1d08189031605d4258886b14be2c7c48189430a922eb408f80c90b82243427980ab0d5611743da82d90de9273e403828c83f723e45d7401b900e193c2cd8ba70c0a00042eb862f124e03740fd806f139e10ec00d41fb974e1814403864f0bae28ac119859b0c5e247449089f511f207ea515cba70c0a201c32785d717662e9c403864f0466249c4428869123a274430285d701ba01bc2cd8b4716be06d45318bad031207e452f83bf877e07ba0fdcba70c0a201c32785d70466166c317892710d224744e886050bae0374037859b168e06d41aa81fb040a062c0f7890d10ba0efc22e86c70da628aa4e7c60506de2dc45db89cf17692ede2eb80dd176a24744e8823306ea0dec5d18bad077e297a5dac5d7176718bc5d8c59b04652e8e0f78ba303e12ebe22f812512192eb6531811f14c12eae0008807047217545d38bab045a088411989030c0a166c317891d124e274444281ed034608240948a0c975717543eb86030c66247449389d1110a08841168233120607bc0f680c9034627841058ba987e622ba5d3c52516a1048637983f114be298409084af09e52e9619c83350f4d2e8e19b89029743240c0f64b9f87da0fac09e448f8882123a586c0a105dd2bee0738b0c935b1fe44d64a658fd62bec532493187520294498489793c2241404e80a70b2a10dc31b89f709991fb61f4812904191ac6303860513bd0a9e35884b5112e0a9a33cc7ed15f5160e0888a60828b1f6c0a243598286002a136c36b0d1a160c38c4039836a19e41ac803904d92e763aa854c8b5716ac39d877697371db43488b998e72196a011c023062608825cbc5c30f5d2e562d5873b0ed92e4e39c87aa856b0cbc196800902860ad45a68b91919a0baa5c6c46f00152b3e02b806113c1008e11083191722101c01185b785522e3a011c023080e0bac59983f504e609c400587450cb61ad453c85b68e8b094c165402384a20b2c203825105a2007456783f5172a008c154870305c20cc432d874517192b3e56782ea972305240a1800b17222e4a5cac27305292e4e12882d10596007416f8ace97230c6409e4b8f8c521ff42194b8d96c20e0c4ce4b8b8312061c1364b1382be2c4c24a4b89950a0a4a5c3c2e105292e1601281069663050c5984b8391ae10fa5c0c0cd1645031e06381c103dd2cfe59b84e68b47173c30585a295db155c19e883c887b240c457843d1209249659f8aec811b02344924b25964a129a5bfc4e109ee127a554c7cf0b061f2a50bc173140e29843c38a5e896305cc0b8886b115e152425889e08b6f16dc198493d80ee24f2378c7830b811136378854d089e1134554800a8a2f145c490475988e601dc25245a38efa07142e04409942e139c20489bb008e110c222865b008a15343ac86908083168c235849f094a1354020850a96fb12e427085610a991d7e037822684ef09dc3af86908de311dc23c86f10cb52db63bf877d10c90fc61f88b6c96f31cec2a649e588b6164c24a43ef83860fbc10647d189d218e43aa87d08f9320744b2427b8e761cf439c87430a9a0cc432d87c904f627923a1c7550eae15343a18330967f2bec2d34b1d8e7219c2581c20f030e298a30fc7af0f621e3c39e873b066215343ab861f0fa1259e23389670ea10e8e2d283a295c7187c2a649839306212a559c89f094d2a663bd86e90f7d024e00e809294d30dac13e49c380c6204a38eca2f0f711aa6154841a8a5b1dec35487a28a53117c53042598016021412c829a89b70a5414d836104fd12f63bd87a2827f1dec3df40ef827e09aa000c001100a03ba0cbc6130a9903be000852d069d02d61e680b48177065c0de407b94d2119a000c0bb0a52136c1a780010e3a201c59f8729129e2754222807b138603bc27084bd125e0b32077c0ef062a12fa4e1c445094e1d9418a8a9880f702ec26d871d0a521ca44a784450b66129c55f807a80970bc402582ec925f))) (q (ReplayFast.packedGroup 6 0xb44129880700020d3c393853d03b10d1600d80010412035406082d1068a1fdc17f8872868b0ebc00d80010412035406082cf053a025406280cf0c0e0fe40c986f3100e1c9c2ce86b90cb619cc3428345124e18bc2c684010ee90d164428833041e0b6c0c4818705fe03ba104c0170036000410485710a8a17441a28595086e11a4035822888d3057c426884f10a227d44718921099a134c24884970c5e1a9c32f86770c0a278c47488dd08d212d21a2c001041215c42e883450fee006c1d78597090e18bc493885505f2057c02a806907321bd2243c3450fee121a104c345002e18042c382090c5e164411442098c020d143fb801700360004493892110aa221447c815f04520d3c035805700c2062c596851d04120b5c393897b09ea257c05384ad08c6197440f45878ada1fdc00085c30baa26a22b8c3450fee006c0008571075e161c355806b00ae0184298851d0e4e257c32e86d30df62354530843f095e1bac47b89f5012a1332369c0010b8a12ac31788290dd51aae2c38571068a006c000815f10a2248431786350baa171441889910fd1161e1a286b086eb0dd4582458385fe0a322b8c01b068a22cc200c2ff07310ea63ab87550bd629921a2c01b05fe10041fc860700360d144258851035a2064517892115ce083c1cc83f90c0e005c00d8001012a18bc319858d0ae21f4c39382290db21dd42cd874914fa1f0c4bd83ab084d0d16200801700360be40af8229002e2b1c02a801b012a181c000806b07320a6c14c834504a6099c1d4862f0c6616343e987d70eea16ac2a684570b0a128a1d4c6f307f2181c4938921110a20cc47c8ae7165a0b6c4bd83a9084d10063038017003600042a785450ba20ebc2cb862f124e248442a8885106623e417c815f15ce01a4563839902be01a4035806100aa0be41fc800105360a64129826708ae0d1437986f712f60b6c4e383a911f90ebe00b8228868b147409c41938a3a2d420bdc7070a3a1ca205dc17b1042064442d8063041e08340e081c310e2064c05d419187ee2ea2031c1150b05005e00b801b05fe018c39a86070dd2006c00080d30bae201c1cd85b314fa1ddc3938a4502361b6439c866b0fae18cc493892110aa23e40af84f500aa116425140bb82f620f442b885b038a28741fb820b041a06442c14063802e006c03687350c0e1ba400080d305fe02ec493885500c6057a18fc543086e0f6a05dc0010bae18cc3e987d7073610cc40083fb08020cc439e8a8f1345021621983fb08021184198406382361c1c55d40598876125a00bc0010036175c39a860701761f5c319892710aa247451689f513a21ba4069834500b202140af8063002e1b541ea83af03e207bc3d3854315f9005e00d83450002034c2eb87350c0e02ec3eb8633124e2154042815f00c61ba41cb80170532099c14d8059124223e4419888504a20c7c1fc83ef15ce07041eb889315761b6448682db12f612b4152431f872e2c6c18f800b1696228a042c6e9072e005c14d8245053202ec39a801b0002043c08c811b0d561c1c1fa824f126226f200bc0010036175c39a860701761f5c319892710aa247451689f51136274437480d300aa02140af810f0232046c383858712861b541ea86ab09a218840f887a3002e1b4a4a1c2ab05951aae08d81190bae181c3eb8633123a28b44fa889b13a2034c1df86d507aa134431082a70589161e122828f15060a7415586d507aa0b122b3c1c50382034c54486fb1386298202cc11500b2057a1d7c6d507aa2d8c26981f10f4e10ec57643458dd20e5c0008091075e0a6c35585670a9a0d1401580290946161c0de45678122152c4a18567069206f4027819c868b15341a281bd0b0e25342514345868a060a515c02b129b19bc22b4943894e128c28e89378d1e014423f46ab8dd216ca173c2b1077102ee37483970e6a200439389ad0d5602441d785b3149e0a6c34482e712aa1dd4128836b030609fc05d87188d5720041a787270dd20e5c39a86070036000406985d70a7a0764486873910a22cec355493187f60cc2173c2e70865243638381d902320be40af825311ff015414d48b78fee1c9c56e894d0e090a9e05482a68e6b1ba41cd87351167163441ac7f70e4e1dd43e38432877f070c1df47358fee1cd43b8c9df0e4d1cd639a801b000214f429847358fee1ba400d800101a6175c1a7851d0c0a046c317892710aa057c02a87f70e4e1c1417c82ff072e1bd2243c605090d1ac635887f70e4d1bd6393829b04a6257a374c23b00351b4e3578aee8d572484317448793be14744f342d98e060bc20fdc2cb05a21eac05886ba83431564329877b095a1ba447f40ab8db21bcc29289e6814b1de43d5401b8002201c5d3864f0c0a068400d82330b360294317892111f220b4355401b846600040d088070c9e2e9c1168605176218bc493888510d2248405580a503f60f7400d836f073218a40da8b5f168e0e840c48bad14bd006e05583dd100e2e9c32786050002068411682d9090e2ec4317892103f6029400d882d11f2249c442891d0da604a4596820d038207145448a07092e197c1a7872702d21b6416884f3048a12b42648813103d1b4e4fc840107f60cc439e8a5d13462ba432c87710be2152c38c401b80020684403864f174e08b43028487176218bc490882d11f21b1c36988b7126e) (q (ReplayFast.packedGroup 6 0x1b34358400f846e08a40a887430c0e245c493888510aa247451689d10bb209243ed88f5072e07bc0f881bf02de24e456c83130e06003c36684170eca01e402482ea801f092438187a30f4e1de42ab833d05ce02ec198800f07ea1daa49cc16f12721e9c3988313133924e63678a788ed71dac17549178fc2176431947438fea23d41cb891707fe1ddc3a1877491eb16945a24481890215323d9c05f100919963bd87ba8cbf177c11845678bb605d40f5431f91ba24142cc831e84930c1c181815104620344183830302a20bfc3d984130de618444b783f9023228d40af884b035a233c54f820d07de08dc00080d102be212c40c84f508b6117c0e08a0508ba25ec256884f11c621340c48a070cbe125c2cc88f50ace20fc4828249115d197e4fa80d100021a84332865f0ace176c57f46a1917224e43504a3580d608da4b7c30712de0c0c4f3c2031261270e503800f00e126662ef86d50f4526462ef81f092df0c1c4a6c30302a124c63d9834e8df31be44cc83890e3124ae34d89e2925310fc26646a3917224e4351490f8b5e2464237890f094a127c0cb834309ae19fa486c73b032d189e2a58626919f0714305820c86cb1ff41b2832d03fa2b543ca48b3831a0b3c14c8ac3066121c608d86a68b170344137436595b20d92204c527167d034606980010636034205bc9b50e21010e15482ec8083149c02080430e1a13a42c580b68083149c2048871008213a244bc25315aa196a41cc10f023604643898273150628d414c40718e5e20e4038489384a6196a400c187035d17760ce81bc8b9f173c2ee89048fd3061c10746f7905a220a151c65311320a8a068c80101a21fa406986f71125154e2a984928a6718fc29984e8912718fc447c3990eca0a4c1278ad905191a062f086b689cb179440184e50d0121ce4c387be90e314540a38928907b24ac005458b88d6162a35dc2a905911a0641e82cf0bca200c3d887af076a0cc41a382d089cb1ec43d782cf0d76001c05e84e309ca149c335868090af0f0c1e988ae907b0cac56c832f171d20a61dd83c5115d1fa60698001060e1fa2400c0d3060e00023f4c0d301a21bdc0608801047e1fa236bc6a50dad200606980c101a21bdc11f89230eca25bc1d987ff95b22a6a3f4c7e9031a0e0a3f4c92315b21d943f482ce897b1afc25e47e985ca0aac1498251154e002a3e1c38305251d9613884168ebf094414b873585be0b2237bc0d30deb0c6400046eb8fea25aa374c7570f951b4e39c876c8d632c6c20b46ab8b86139a289c5130a0e11bc23584e109c6111c5be800a8d4f1b8c30884f48b2b015424a893c8b1f181c30287148b0f143428784bb17190f6e1ed817a88d3175436a84d2889712942ae84a087b714741a782fd100d09760e3851d069e1ca412e81d9003a009c01286710eca129a1b8c25109b509765ac8728838f14741b88083038e11ac12e8ab286e30be40bd4345839a10fc469886c85431ffc4f342858baa1f5c31b41c78a3a227c0e3425d889615320e3c4a50042127a046c15105fa283202fc15100021f4c1a287f90fe20fb4303808d106e249c490891b10d229244168a2f00be09740068469085a0f1c1de81c70ebe089c2cd8375036a06dc4548a1d0066206c46d8857023e0c7c0be41c7801a089c0a883ed0c0e000441b8927110a083c043891b145e17545968189030e206c45781c7112d097612e815106120bf439582a080bf00043f8860702a21fe40468837123628bc490882d124e2924442891d145a0fb42ea87d3079a0a14216805f050e0dc41bb858f092a00dc01d820e85430d140a882fd00021fc430387f9011a20dc48d8a2f124220b44938a4910d20fb418487d3001600bc142875f044e0df42cd842d06ea06d40db83c7077a062c4548329143a21ac46d89611126215c5118af30ef6125c1ed82a10d3a1a5c0d0428580021fc430381510ff2023441b891b145e248441689271492247451689d107da17543e983cd085a0a1c142837106ee0df42c78497086e10ec5d18ba1019221c212ec0010fe2181c0a887f9011a20dc48d8a2f124220b44938a49123a28b44e883ed0baa0c241a287d30182223c07380f3079a002c216802f050e0a141b883771746163c02c408d8fe2181c0a883ed0ff20c2417e83450fa60232100c189031622a4100408d8a6e000439486d9129e20dc493891b149228bc3e08749011a10b41e68601159603dc16882e502da09742c3408d86de0df42d98b7b0119163e2ca858f16da288c33388cf12c118061e685d181ee0b3a2cec05f1641161e03b800a84c7195c3818ad5059603cc1314571969e1efa2a2c9691445121e06e822688d30df41134345862a054217ac3c7115d097e06289e082a3201c0a8801b0232046c383872683e70fd414c415182a20824566415184be082400b801b068a201c0a886071419054650681510fae0bd43d881f306160b420a8c00108d229c40af8851124205443194469906e249c42a8a7102bd0d1600b801b00d208a212fc80708d2006c1048017045201a41a28001148a0d3c39386570cda19bc28e86d90e0a121c0af884b10a2206449084f508b220dc3d889a3065a227c25181f3003e097c54e44878182035454e44698412006c200c001069e0ebe393853d0e0d0d1630386b08413006c17f801b0002082406a83450182) (ReplayFast.packedGroup 6 0x14342878aab0015107634c89c882ff0cfc336817f0b4215aa009c0210a3204d40094261804214640b2801303fd066e15f851900021f9c0cd844b0b36114407d8261047a107415f80210a3201540b281ff0972143428585f50c36116431a85e91242137c416843509210986010851904c227c427fc4b903fd09de3f589630f1a1e3c32d833108ee09da27dc73b0e81112e0008311011614644ce441d92f614120cdc0010a32066c04584fa8337008428c800103360d9428684b903fe0ae21b2c2d30001066e000819b05a70c140a0419b857e166c28c800103360ae6188850483370afc00087e70bea18d4490882d0042146402a816703fe01d425c850b08b21604248847d086a1a2c26f8a250bd2179c2f988090ac61db2010c2bf0a32000401086550e261c3c34486850d0e0d94169869f03360ae422581ff0a12107418284fd87320884149824f161e1dcc3ba87fd0e8e152c312444b85721464282841d8002008417d871285730afc000836505a61a7c01086890e26059414c83050731074e1cc80f10ee5066e27f82bf00020d94169869f00421a1432a819b0bc2191c32187750eda0e4c3a3419b8392088c11c84ff057e00041b282d30d3e008434386850d121c3c38986550cb2146422585a10f2213f4320850903fe074c0cd8505057210743b98557068e1d1a20ec3890b4e10741dc450581f605b20cdc1ff046a088c2a585050ee60e240cd805315ca20f2282c767053113f601086850a32192c3b684fd032e159426e44ff80421a1428c85e50ff61684325890d0ed9112e15f800106ca0b4c34f80210d1214644f484ff02c2059426f802b05290b4e010871305a600041ffc30504650b4e010870f0e260afc28c8001060a0c0417d80fb05a608e4110859b0c0e18d4490882d092e10d449d84e0802b005459142d381f6008434482bf0a320154037829502da09444f440218896008428c800105a60c3418080fb13e50b4e010800107320b4c57280fb05f62c62169c0210a3200040b689f307fe0bec16944fb89f60c144f944fb89f60002225c001089613ee18880fa8897112c0008451062e0b4e0108519000227cc169816d0d722d244f4445186220002225c001060a1c521ffc51913d20584228436580020ffc11c87dd0e1200043ee844a8043008403a83650883000418b823886cb000401080750a260d94180858e86cb0084039851300020afc36c83ff09f6166c03a869f005e002402a85190a0a0c0431a87150e1a0c3448e89271242246c519865d13a221a451d882d145e08b45a383750e46296c2ca843509ce1aac1b2890908810d962a785f306c911062208019002a06c40f585750386071443244419206110446888d311ae287449f8191104e1b5c3df45138002008427d82208a0b0004280c30d01f513ee18b807489c717644084021804212e4000800b003e07fc5728481861a0b4222ac31700010086010808b00020c5c11940218a322b9427185c300aa0afc010859b07fe18dc490882d08aa174c24b445580420afc000851915ca138c34f8081090208b4270856108aa19ac2a685f312e112060008311060a11ae4da870c87ff00043f087db0fce0ffc39c87088043059428c8ae509c60afc2f084e9032e19fc2be858515ca138c2f0864715ca008427084550cd61db2010c02109c1112e00087e308871ce43a042bf8a32110c23582bf08de14142808ae509c6120427042bf88d6146428989e909f6112c575855b057d144e0418b1689f7153423585190cfe110c000857b093e1294222808f06021c32221c46b088613ec28c850b08de2b94271446b897224f44ed444389f6146450b846b0886227c5bf45038fea1dba235c4fb0a32143c286846b096e12e42a6893d0ab627ea27dc51913d2020c07a84470942140c27d8512942f146407a8ae509b227a455b4a0f841628060ee81b28a0f11ac28345c9838a17240f744d582e2285a221c44309aa1534235850a8903110c26a848088a31c2427f845109c1272634989e2809b039c079804c933b03ec0b6897b917e27a21b6c36d05e60bac3ad86b90e2d25be36786cd01f60b3a49cc12909e51eb63f58b948b8b171425584d08ddb12b437684f28ed71a5c3294743838621923a0c3ff0fd61d045bb43ff8ed61d0c3f583ff0c521dba1ffc78f07fe1eb4513857b0bcd20e63c783ff0f951dae3a187eb0ed91d0e3f5875516ed1d063aa87eb0eda000418b80010af61d0c2d387408e871d543f58305141d1d063f5857e8d63145426f45578d120a5a1cbc15113cd045608a805702bd0cf638c877284b3012c00580ad059d06e6127825315b21c344de40bb8fc22722042c0050012041a007c00f0e86092447a839700931ff4042400f846e05441898743001e1e4411b822902a2181c48b892710aa092447a8397009202ec0dc865b107209cc59441b9872e2c6c129825905260aac1fa8331059202bc1dc40bb872e093c54a829b0cb606e4488404988622b643bb8741152a196a007c2290e86092400783d5009229e456c40498e860924114800f07aa29e4114823702a21d0c124800f07aa01243818607122e248451d88f9123a27d42ec87db072e02ec4de82eb0db228043b287230596046c353853f09a60a3c22c8485126902ee381892710aa043c0af8055053209c41658251001602b456a4049872e))))) (q (q (q (ReplayFast.packedGroup 6 0xccc1ee89b1072a181c41b891d124e28b45248ba50859042600d8727129e094c4c988c103fe0b24154882e800f0424003810c84f71fac13d405f865e017a227c7e109c511360ba84b088970fec2f644418fd6187a21ec399116d10c628a890e881b1fcc3e843ff8fe22daa1e7c527166d09e63738278812f176c04b43b78fd629521d1c3d513310e6e06a848686d31f5425e436587961802055c6e501550d7e08e835e816b0f2c05a43498fae188219ec7ef10710bb60a8893085a7162c00042b5881a0ad215fc3931221096e12d821484df286400041f584de00020ebc3b70f29005e00b822c82d30f1c51b412b88721a7424b401b869e14e4393870502d2005c3ef801a802f005c110401b809e0d3c29b806f00360dbc29c81690b3600042eb81bd0e4e1c14301862f124e21a409a8b47123628bc490882d1492224448e8a2d0e02253c36c842103ae07d4095876c83eb180c3a48363113a1ee438c833107ce1de42b68b6d03f9075e037836f026a166c5af8b470bae19743b48ae90f62269421689c507ce00e44358a1d12ba221c39b824d0f4e0a2c34b855882d3006c1b781bd069e14e439387050c06275402785370b3601bc11682d30fbe108431a892710d206dc0da816f02d21db44d185370a721c14301859b0fbe18d448d8a2f124e292436c81d70b6a153c15f889d085a1efc2bb835b078e2db20ebc0f7000217bc56581f503ae08520b4c0f7129e19b4168401b8e4e253c1a7801b0ede04ae336816905a1006e4a7865d037a14e438286030db2013c29b859b00021d2416985d70c5e246c517812b0036252c3ef889c825701bc2cd86030bae18bc4938869168e246c5178921105a23e4448891d13ea08841be87df16be04d40da889d0f720d541f08039115e21ac50e8849110e0934145869714f6194c01986a515fe032409542d38e9214e438286030db214dc2cd822d0fbe18d448d8a2f113a0afe4a5821485770aac178407f8dca01fa13cc6d90dc626c417841d388ba116c32985cf0979017e4b688cd05e1012e176804b0ea609f2027c04f00be074c1cd838b02d20bf40c6405f84ea08d4027821b00be0d3a13ac1d307360c5c02741d3809e08cc18b8235043608cc027805f037a18140e987df0fca0e8c4d6854c83a708d410d82270466013c02f872703a60bf438241d3809e08cc02f872712961b6400085d70c66246c51787c10e9223d43ba41bd8a4a0d3a0cec3e90252083a0cdc3cd03e1065e0f881ed013a07320c1c7490ee5013e113804f043504e6402808b8a720d3a027c08b073a013414d825304a20a6409c854b0b5a013c00580e7032e1dcc2b483490bb9013e2d6854b073a0a6c129829904ea013c13c81bd0ad20cf456e413981160e740268299053609441278253030604e447a81bc832f0dac346865b04fe2b5209cc04f06d206742c485a50ee61dd43a387f8825b149409c404d873a0ffc026839d01160a641ff8233137e225c1ce808b053503c60f881ef014e281a04dc6cb1521025e21b859902ea20ea03fc6d90dc622b454140738ffa1ec42fd8a1080430cfc338401f879e004e0b981f08013015449e8099163d001600080050a02002400080050a320c040a0816d003e1202004c19b0442074c07880090bb200043f0819b13d20afc002869f00421464119859b00de18dc490882d092a116428584b9001600bc0b680450a32008415f800101e2001434f806f0b361f842ec8637124220b424a84590a1e17d428584a9092e249c4348375168e221448e89d11466004c18086250b460bcc541856d07ba0a74496843d1152083443e8847013604b2009c00106022b5a004c19b13d20afc000800500421464004844b05a61ff40b68233012e0c04023804505e60fec56c850b0e7a12dc4d14009888627a4078851900021f6c0b68073086a14644f480f100420afc00080130bea01fc00484b91376142c2c085e680ff002c03f859b14b6270431a40738a32195c0cd89e9057e0004002802109c212e4005816d008a01cc18082bb032e2d0421885ed05a10b4e30d8b790e810ae62cd806f04c3145c31a41d3845a066e00083170009065e04b804505e5004e4f480210a32004c00580470a1d04d62cc8175036d03c62208005800a08e409a800501e200041cc829905f614644f9827115c905fe17d89f2826b001407885190a0a27a41288ad081e3001401082bf0a3207fc03a81350972004c2858581044211f432a868f0d160e64078829309fa093c3fa8b0a81e30e640e980f1161e140a07ac1870369001600082d30572066c0e48235004214641b280050a22143c25b84b9032e18e40ff850502da03d4572817f0cb609e4595417f82fe1cfc338400586ca066c28c800508f611dc57284e902da13fc358400586ca1464010819b0572072411a80050cb61134130850d02da03d457284d900a211e414a817f0a99113631c84f709b9001601082bf0a32195c25b850d0c2618e423e86b1000a011c0288b2b01f50d960cd844f06ca1132227c19b00420afc28c80090972004c28581970c26190431e8565140611f2226c519004207fc226851109ae05b21b2c19b00420afc28c86570cb212dc286850b032e184c227847d008e014459585048573000428c83650572066c0b381ff04c212e40cb86390c8218f435885650eed112e01085190026) (q (ReplayFast.packedGroup 6 0x180c3ed86c90d7e207451f89650df6137c48d8a2f0f720ba43df43438e1a2cba16fc04514d104de2c2849e80a3014409b859b0b1a0ad416f84b1097e0aac2708293049e2b641758343059d138614789428963128c14d829904a2094c3b2827304e214fc25284a708fe152c22b44a38962023c14c827304e2196c57d8ad480a316342cd8137003a138c128825309c213dc04782990d1a0dac0bf871900a2152c3ac84a308ae14aa27bc3070569138609b84e304a6093c2c6859b05be0ad43ba87730ffa1d1c2a5856509c20a6449b84a289c7166c15a8ad109c30c1c047401d8fea24543ba89f90f2e1d4c127801c85bf04dc2cd84e105360a9415a8299060e09661298251049e2b6438681b905be0962270c2b50b3604dc15284bf060e051c0dc894289af03ac155814703720b2209bc59b056a163426b84e10626023c012829b053209cc1fa827109c62b6c1a3866d00561d1c09b84a289c71dcc3bb87f50e32152c2c284a5094628ac29544e185f60ad226fc5f70b8e18ca26bc58d09bd0ffe3fe83fe856b166c2c68807056a0d3c26b851c89bf255402444d7900e1c9c36c87750e920544000883509ae1f5c26c891b145e2dc444e44d788c228f421942b58b36201c53e8151042e00042cd88070c9e135c26f84d9124e21541cc80690c520544069830b02be04740d7c2b5055206ba26fc59b100e193c1cc84dd8e4e0bfc38244d98c0620da26bc58d09ae0e161c28629100e054400086550da61ce43d887ab0f1e1c642a585f1042d135e2cd88070c9e0e6417f8a44897b054410b44b98eea1d542d5854c80870e540218330896f094c56e427f854a0094186851f05d9071e06d80cb13c1042e2cb859112090096116808f0a3e00944f4816d000a0a9408580b1044208e40e38ac515a209cc13f866f08ae196c3868b390a9618942c3427f8a3e2aca0e3c2a50a3e088417d82ec82ff0dac346827e804b023c152851f038e12dc012817e896f023c56842a5854a12dc0b3c1670e5624f225bc2a50a3e27cc4538afa854b147c00282a50972023c258829b04a227a455784b702d912e628f822106020bb225bc46f15f512c6047825305350a9628f822105da0c041cc426f951607b2135c7f5130a09ac3c7826e84d726143f786290bf617c211bc6950d36194a119c4ab0c1213ca007c00f046508a63068a6c81531abc2dd8a28807b209444c80a905b600f413540a981520a9210ec3fb05520b2c1678263004a1d8459a400f843a08dc0a8822901a20c6400743ff973a1dd21d7c14305560baa080c6af0f11017e154805e8053040401482c886af118c27a42e986ae1d42172c14d0e0e2cca140c4ab095e2772137c7ab0ac617c2109c6d50d9e00020ebc101050106be00082cf170a0b2a0c2c24b1112239a083c11b00d629fc0af817509f103be39c877681171b1c25684d08027041c0458107037a006c009801706f2061430283e9035e166c0778635078a294a0d7c1070c9d03be07b83e90c0a04a41bc80010646166c0d782fd124e248443488851066292447c819d085a061c19d83c7036e29ac03382cf0db20a7427a84f305b6117425780ee830b006c0838017037a004c10a83790002175c1e281850a6e2ae41f58603144210b20d7c0010c6e18d42e185d50c060ffa0c2c59b06f20c9419181730bae0f1431b891d124e274443481f103da06dc0d98b5f0192017400183d710be21b40ca85470399041e0098333030a041c51e8582830b006c0c281730002034c0098119049206bc0838b011572057c322884d13a226141e98990830b06140d78107046106be4a68012830b004c1818216820f0c0c009401b809e004c17f801a804f1ce436987c51559006e009801b009e0924181821c803b0a4c14d836b1509006e1ce804f00022ae43938add13be094c1498479150e14f42d840138026006c0138727069e14e4101894f04a6041c00e85a705520b2a00ec94f04a6210414d8293033e00744cf4107869e14e44a78253020e104c38286110db2046c2d88237073a252c420877501821d244c1815e804f004c00d834f0a721c9c4a782530e0a009c083c05516022d72013c7270026009c10f406d87ea0cc2013c013044a0de400d834f0a720ccc1ca8203064600044a7870113aa01b410c83c502e60ebc01382e905ca0d9a013c2530ce200041a7853901a60e54013810710c6274413781f0820f06bc0c2821303ae1eaa013c0d3072a177c16881f1004e21d408387cd015e1b140d743af81a61cc439c85df03e221d443b88790f9a21444bf8135036e06bc0af85cb0b2600cc540406d95f21cfc30b863b0df1006e0098001003614841a782030e4e1b644a787050cba01b418a822480db01b408d8315046e08c41bd80d302be29fc42787cd0269004e1d78a7d09621c9c36c894f0e0a19b43018013090f1ec43d585c3113e1de4319876d12361d2438e4013875e29f400087270e0a180c2ea8837123a274400983d3078e04261cb82168027121c0848001062a0e5c10b821d01a6004a1d7c34f02120ebc00044b1890e1c9c19982cb05520b8c1988a6f070a10ca243c10900020d3c393894f0e0e094c29e848108fa0b8c165448185c20b2a23ec367052a0aac25f447b85c209c416480c1002603f223cc39d01220a6a23bc25300021e9c3988671086a29c4269410d878e) (ReplayFast.packedGroup 6 0x19b44064043894e05b421a80c115f613340f8802f089900362cd81630002096c02885970b221634006830f05ee023c29b84a7086a21641e582130baa1f9426c891d124e27d4516888508d2132c3d180c101ba1dfc0b68427173e1272006c1630002175412d859b00a2165c2c8858d001a0c0c0478537094a2ae422c860309b21bcc48e892113a223e427a84ef021e04a4093816d050208540608171033500360b180010baa096c2cd80510fca165c2c8858d0a3214fc48e8927123627444428a49145e2d0c301804312b6003403e87290db2253c32e8253021a1b0c4f1847707ba0f841f3847d08f622ba086c163129e094c32e825b0b3601443f2853f123a28b400085d50b2e1e9c39b810d090211f203ec051079a16342c885970b36096c3f281630002175428c853f123a249c4428a49123628bc5a1860300860d34565833e80872d0c51689f513a2000446b89050efa12ac1cf86d10aae01f41e683bd078e108c56987bf0f7a09c42b086d90dde0e240218201154101f62ab80010f421cc41af8ad304e201f42b0836b06de0aa421683dd06cd0d7e5c080d31251003612d859b02c62d0c30180510fca14fc48d8a2f124223e44938a49110a146400085970b220d7c36186d113c6155c3778001069a11dc1ee83ed07c20f9c45780130e4a26f40a9810f028613cc27a800b08ca003414044778f7e1f04216877f0e9a2cf21afc55b0b36058c5a1805104b61f9429f89271492221448e8a2d0a3200042ea85970b220d343d187a706920d7c3bf85490ce6145c51f842d0e6614021a6c3cd077a0f1c2118ad3115e09c403e834d052a094c4a7804303122a7a1afc05104b61f940b1853f123a28b44fa85190002175423b8ac106bd1586138807d05310d7e2ad825b02c62d0c30180510fca14fc49088f9124e292448e8a2d13ea146400085d50b2e164423b87a30692253c32d87790efe15241af86bd0a2e12a421687b509e5156e2cd85578726093c4a18a4a8a7f000426c8b428a33166c29b850c82c701442cd81630baa0c6c18b8305062214ac286451786f20dcc435435b8206248a0b1c0510b360c6c18b83050622023c236816306b614461ca8b610a1e0b3c285c2a905c2169c14c435b80a2058c2cd831b062e0c14188808f08da14441e683bd078e108c07b835b136226f44db871086b701443f2825b0c0a18cc48d8a2f124e221428585970b221b8c44e877d16da0d6c315820f0142210a288c05106360c5c18283110b1a166c28486cd0fca096c3028633123a28b4047846d0f4e1cc41b582a90ba208f402841638b36014418d8317060a0c44286808f02c5142e028825b0b36163418d8317060a0c44047846d0a1a14440b1c76102c6142a288c31b062e0c1418885090d9a023c3f285110c0a18cc48e8a2d0f3e1e8c39883cd06d60aa42e84513936226f2288c5090fca0e545b0850f042a0f343d1897f1466136405b450f95f6230413882c705d514362cd808f08da0144286816d01ee2bec460823d04e226ca286c59b011e1d84079850b84a21cd414a4509811e14ac5b7850489fb0ef41e3886a86e3248c1688b6104a61c421acc25106b1096e028825b06360dc21cfc9f509a2132c1cf89f5145a132c334879e873f033c21f42f5877a0bd21b1ca9514f2196a19fc4bf08d90cae3f5878d0f1e196c1db876d06c6169c1cf875514ba0cfc2a685610ce109f6195827d14f113e61b7837d097e2d6a237c25316390ec64de87030d7a2a0c1d8806c88db0cb455242b3859e0b44159889285bf09f416f83610ee50dae2d3833105320dac3b943718b36147412d8051060628e2132c14b04e20a6414a85a704a60aa43868a8284bb169c1db425b8b1a166c28f825d04b6166c2c6826507b601442cd825b15f60ac2132cafb0a3e0992158c51f062e0c1427c4265811e27cc252816d08da0dc44f4425b80a20c4412d425d80ee1eda12dc58d0b36014427e825d0a1611bc00580b108da14741ed8509094e0ac4072823d04b614345a689b904ca136a286c1d90e0e19bc26d45098b360f6c28480508a17147425283db0a130c3c04744fd80a20c4427e4503811e129a280c3e7115d13f62cd851d00a20f6c18782f709f3023c4f944e386220142158c30f00a10abe0028001060e1c320ebc2cf03ae0b2a028c05107320ad418c821d89c60144314838f07320ad42cd85970b22163411084f90c0a08743f085d9122e247449089f511f228ec27e826b0d9a0c0413c87230d2a1a6c53a84d1099613cc06c80c9087e049440a4279855209e40b082ce84d709ac314421d80a218a42cd858d09fa0874135c52b01f60b3c15882af127a27ea10ec4fd00a213e42718629071e0e6415a8301043a09aa27fc7cf1552188a27ec05107320c3415a44f980a20e6415a859b061a0a9227bc7e10045121e39c848689c701441cc82b5063208b2259c4ef09ea028c259416586320882028c051056a0c340b244e18dc21b744f141378caa19ac09b871889731ff425c416580a20ad4180816489631a5449543ff8b560ffa24fca47131905962c686eb056a166c24f82a5009201442cb8591096214ac07d816509bf05b455f893c82cb14ac3b0816512ed12c637186030fc2175436684d9123a248448d8a2d147628bc39186950d3628fc3cf81838f721cc40c1449f80a20c6415a42e98dc6))) (q (ReplayFast.packedGroup 6 0x26d420b818d15aa2d8403a82710662196c343819900a5103e201821488171fd40d2440380020c1c1b081650732003c1fe80010046101c1ea876505320a4c0cf825100162a6c0a4894087fb0d8410b41f9829a11ac0fc43fb9246144a0b2c001062e05921dbc45b08ba1d421d3c7eb09f6110c3a0841915c61c443e787a908810596000830102ca000437a830d07150d2e1fd8ad90c521cf41a5438b8ffa03ec1c5439f93f21d044f5878f0829075e3fe87b114ba075c56c85b687170b440c68ad508962e3a0bec85b02f905960b286f50471091628a86190e2a1034325416580020c04007816500021f84028806f0d3e1bd400286050c6a0ae4493892108b611744348891105a0dd424b838b0fea27e41168b47061a03ec219800f06de18a40da83a10d762e2c122828a87171f8431a891b145e248451d892710d21b8c39186bf0d920ba440e855512ca06dc3a8837b0f720e263bf8a5e82cb05940004377873218fc4b54045873201121a3c3470cda1d1a1b5c15f10a61c8a1b3c93d088e1d840b64361863600021afc1ef03e22a5c5a9434d8db61b7c40e433f851e2a0a192c78f05cb0e2c1db409d83e207b404e83a70b720bba103c7fd051907e64918b60819b1fd414640338bb20334019800f0fca0f3431b891d13a205640f840cd8bb2218c3e689d1123e02ec31b80010fa61f943eb80d302a2102c0f883d5051a10cc48582ff0c520aa417240338bb206c4019820703f2274c3174033836200cc0db83510bb20cfc06680d3018627841eb80010006256c42b886d0fc202ec42f891d032a274451685430a8e07b40cb832514ad0cfe0d881b706a2176419f89d1123a02ec31b87d30fae05fc506433f806607ac0f880a107860f4c42b82ef10c2151c0ca41f981a207e40f543358fce13da16fcb4706ea21aa15ec5e3135109ee1e181c303dd0976129804585360a4c16880451231090630684f282ff0be4181880706de2534181843305fe28f41fe84031246093c16580b1057a196409ccb89053501e625b81070eea0a4c03c817e820f12dc14d401b820e09ec1818335020e04e413d830f04821f942ea837706f20cdc1b78b1b06720aac16f801b0fe2181c319891d13a2097416743399636232a195cb5b00150b7e083831b04f7041c09c87e50baa0de419a8337009e084c5d2898110f60e6c0f88226846b181430385250e5904e60838379027208d212fc611127104e6083813906f208ac08387e30d9a0cd419b85df01a626444f78ba48273041c09c830f06f22014215801a8483041c1bc821f020e0de4120831b0435090608383790436041c18181070fca0de419a830f00361fc41bb85d5066e0ccc1b78b1b0232136448e89d104ba2104120425d818207c407e424182320e5439489bd0a7a050c23c820984a2002a08cc14d0e0e2d82083c339066a0cdc007837b020e08942ea800d02322aec10b822101a607c443b89d110a22474142870513be04740af82f900aa12dc5684119801e00342ea86cd0fc2299a083c00f06720cd419b832506660904104863f02322b64118823901a607c443b887910a223c44bf81070d9a2e943d2811509a613443ea87790d5e16ec509878b023612bc4ba815f00222982083c23101a618fc0078abb072e148450686d91526041a08cc209023208e2104c00f0482003412e815082330dbc00782410232096c006820904bb1f84366863713ae2e9212dc249060e0bb432488348483175432f41fd8e021c9a0f9c9d113ea07bc26685bd0399042e3df867b0f790166033805880970634086400d80a2012c18d800c80fb0fac44e402186062912006c02100a2012c006830314d61fe45c9894e8043014412d804b00421f7c3018779060600342c68a6b0ff21b644a787390da61ec43a485c3093e1ee2010c00d0ff2166c2c680210da61eb43ba876d12be1cf403e878f0f1a1534198865b08e20d845cd407d801a1fe42c680210eda1cf4369895f009601443e5824108210086006875516f200343a987570eaa1fe42cd858d0eee01f43c7878d004101f600687f90f55008632d854d06621124010404b8b36003450f84e3001a01f4028858d021607cc3f5804b076e07f43c6825d0da61db4388827a84bb1d4c3b1832a83fb1fac5c9871103fa26c4374833083fb1fac0fe404b8fd60cbc21082a9081e03bc3ba8711009507ce085800d00fa1fac12d859b0b1a023c236825d13621e3c15487450e220bc427f813c8217166c0068a1f060a014203ec05100fa0004182807d021600042cd852b00a20c5c286419b81f614ac26f410b80fa138c000407d801a166c50f8051001a26542cd8317060a0c44047807d07da16442cb859b00a2096c0068317060a0c444ca808f021a066c15486e30c061f7c0c685d101822bec2eb85610c660dbc48e89271242246c4fa8a49147628bc26985c509a210b439187c1021612b4331816283370aa437186030fbe1b04365818d0ba22bec2eb802f0ac218cc1b789271242246c52488f9145e10b43e0816311ba241425584ef0cfa119a0b1c9e30e9a20a2086c3310b4e07ca03ec13d0a21010e067825e801b058c00085d504b6166c02887e50b221634006837d06120c5417e8a6f0a6e1fc43d984d9027a2474493821513a227d452483cd138a10b41ee83e7008624f403b82ab05d60bc434482df129e) (q (ReplayFast.packedGroup 6 0x3c016800506e2248447c8015061a020e1cc808f0ac22b9405b4077805201dc3fa89f9005a10cc00a889f04d501de00a8029005a02d407d822d0bb2000401e800f000a0dc44908a3b11f2249c43486050a56014437180f900ee043c08f816d127a0aac04181450e460114143877f163d051600a80fb0a5605b449e82ab12de0002041c3c312de2c7c143872280ef00b400280010dc6005401480b501f6248447c8927110a08b401e860509e612a40a28083127a01dc3b082ab017e06fc10683dd00be07520a2c02d01f602dc01e40f9802a14ac002805502da043c09984f306ce187205bc0150a560014000816d021e04cc3538367162902d61cc84a2805b00041898001063200a41cc80b480530004188802906c200f4000823d04e900a6000831106c2000418b80f9002a14ac047850506b60434099876105520d9c1288029005902d600a8561082d00f601e822100020c4c01e80010632101c00a8765158a0ebc25f403d80020c4401e404593da18da01ec001007a0c6c09e403d8002005418d819a802b000401e82fb016a011411c80b502ca0e6437580b5016e1ff40b28399008a001400a8605001e014400087db0dc6051448d8a2f04be0f7456c87c10e7a1c6a12fc0b5016e0594103414b840e297456c40b7807a000417d80b5008a08e405a8165073202dc37540d189e608a405440b7800200540228005016a003c3f08371124228ec47c891d145a2744302803d04261b8c39180b707aa17645b180d7018e0da420e88e913c2117c25940b7816a08b2022c03d0626000201ec0b5001e00540b28001008a001407d80b7025208b4373814b09ca03444918605124e248448d8885106623e451784f509e6117450583ef07f21f6c46787bf041e04043578189007a25e20a5c045000a000405b8015016a059407d814b03eb1b9c1168129073208e40668605122e0f743cb8927049e20cc164829d0526099c16d414b808a001400080b7002a02d40b286110faa0fe4007822d0dce04a411c8917124e248448d8885106623e4517820f07de2cb412f86a70f7e1f040c4845d0ef61d4401e8968816f059405a8765008a03ec1cc892306da2b645a082eb05d20432022c001060e000405a800f002a0114169806b016e046c0af88511242034440180b502ca223a068c00f00a21814317814516c902de0b280b5082e1d940a581b916821f0a022c045016e07d400a8001016a0594068825d93f20332068c11b001e01ac068815f109628bc40c81ad0faa1b8c353845d0c22046c007863f051a0f7456c8a9f041a1f0419981c3040102de00a8045023602d4007806b00021f841b8892710aa0b4c0af4045808a005405b80b5020501160b280b50eca0e6412e863f055e2b244158331049e0112081c23b001d02de0818165016a0e64491825d06862b4a05ac00106220d840b2800101f60c1405a8995076d02d6000830506c2059405a83ad01f602dc1c983a6875b05941b080fb00020c1405b83fb06db03ec3b080810ebd02d605a80010fc60c1400a8361009e00140b2836d06e20eca151c69912ae0a8c52f81c30efe0eb443943b381f614bc1d98075082d0db61b08005002a184400086e307da1f8c49389211236292447c8a2f085a1efc1b983790efe22bc45488e912c20db205ac001060a0d840278165000a00541e68423039202d430886e3078e0ef41e687e306e2249c490891b110a28ec51787c10f7e1dec3be87990f361c8c3498957040221bc315820f023e072a1dbc18d0b4e0cc412e83f5052609440c685a70e5607fc45943a7874e144a1d9c505074f22fc3b043718c0a003431a436d86c2001400a800107da1b8c30887c10f7e1dec3be83b709650d0e0a5816504e20abc54182650e060aa4023865b06621d6c34840b5879a02d41d9841702060d6c1548271016e26c454d810c84af0e4c4d7829b04e6095c32d433584ca2b4a061c27315050056061801504410ba615581fe83a725642084015802a030c002816500020c141888995027a0e9c07d818d072a169c19883f506da066420b404d80ba2c8200ac001060a00043f180c3000a100c0b282230622013407d8335001a051448e89d1145a0d0c10a85d906d20054390869912ae248c08683490f4e21bc4ac83a1082100560b280c30446000418887e3009a08542ec8005001a0cd40a28921105a28ec47c891d13a21b8c30184030e46074c13089e5092e117422f801505d20dc42a841d38002030c002800d028a248451d86e30fc61c8c36485d9105a23e44938a49123a28b44e886030806019c02e83710aa207c40d58173085a27141f38a1d10d622bc46881d3091d0dc60028a4d102d0d0e0b280c304460014000804d001a0cd40a28921105a28ec48e8a2d13a21b8c301840300aa07fc04c82150bb20da420a85d9001a1c8c13084970d92117422f8015103d0cd609e80fb06e1030e06183610449030e000830702ca0d841fe8001001e008c1898765066a101c0288403073209741a180cd0176247451689d10bb20da406184158e421a6420e895706921e9c3d1822f12b21dfc208ca8b032d030e37180bb123a28b42ec836913a22e04490882d147601ac391849513ca1b2422e845f05d2278c2a880c313c10d665b0835905a1103e28b86528807100c110840302ca0004207830507920ecc09880fb1246) (ReplayFast.packedGroup 6 0xc4c2d7851b007a18fc3bb870d026e1dd212cc26b123a25f418382ba807b146c2d7831b06320c4c13683990c7e00f43bb877504e6096409b865b13fa12ec25f42bb86360c64189863f05c60a32136c51b0b5e0c6c18c8313073218fc01e877507ea09cc13685070e3104de129813707ea0a4a120c1470575051626b84bf04821c34129814505350906224803c80c3101c1798b3304e60aac25f8407166626f4381838d1336196a001c6510dba046c1a1825f11e623b442a887b103204540af823308aa0904030846711b6000c41881c10861115636e834309e1114e3bd877d096911461ad83430dde13b44f18acf02bd11362a5824a800b112c1ca8004889726bc491827101f900165698acb04e226bc002444984e22b4a0a9c7f7141a29f4069811d05fe057c02a872712be054c129808505a1054e4af86fd04a6136a002c4bf15a609c40a48153000a024a223c00d0369014e5b0800b00a60a52173c63713ee097a150c2db056e278a13ec203054107461018a58831f21a442a80d302be06dc0da811702e2281c4f0818f115d002e1fa827104e60b84222865b05961ad413e82510662002c0e882e6888b0b843a242dd85ba0b2a171cad9049e0b2c16e82e30079110e393894f033f142c3a24155833e055200dc3d70e5e21b44a989cb0399000600d8000888326440004043808600020e3c1c7000107ce0f98000887711a4000443989b20002119c2330001016602c8000825704ac000409b8136000204bc09700010a0614080008117022c0004085810a0002003c007000110de2e280008863159c000431f863e0002215c6ed00010e8e1d18000834306840004285850a00021cdc39b0001109e5498000884720dc000412182420002210c5590001105e4728000882b2174000441191de0002206caff000103fe07f800088132af400044038d5a00020aac15500010ffe2a0800087fb14ec00043fb8a7a00021e7c99700010ede5448000876b29d400043b394f600021d7c5cb00010eb65388000874f29fc000439f89860002069c0d30001035606a80008727131c00043918bb600021c5c43700010e0e262800086ef1304000436d899200021b3c4ab00010d862e680008197032c00040c9819200021adc4af00010316062800086b310e40004343895a000206dc0db0001036606c8000819f033c000433d8876000206ec0dd00010be62ea800085d3175c00042db8d960002169c6c300010ade3608000855f132c000429d899a0002148c4cf000109d6269800084d7177c000425f89a2000212aca050001092e22b8000848b1b4400041f78d9a00020fac5f10001075e5b082f107220aac19c41d58496222443640fb81f60c1c0df80fb05f2248c51e89ce837f0c0c07d419580d600340db403b801a06dc0da81bf15e6065401d8490837f06dc0da8af30aea12420cdc9b51461052e0008439086e28a207dc0fb02960c4c0ccc001044a2aec40387070a7a0d3a0b2c2f105e60adc036414b861e03ea029c24f04a2014c1ca8b31143503ee07d8923031a0cc4168805387ea0e54129825116622d8417587110e1a0aac381871700161a1c0cc89ff0522014a0a2c6bb070503ee07d80b981721ca2082ca5111e503ee0008923023214f440280b90e4d03e61298670816f114c000404192460104049c94f04a62e1c1644041872a054c1ac403d90560e0c14c82930112093c3ff402d952e27bc5b14029939a13ca00ac27104e611fa004c3e110d500161ca8a4305d500060008029007a00141838238800b00b40028029002a010401e80b70e8208840948605001e024c00086e70a5601443fa80f906de18a43b483a10f1e00245cb862e8013249c490886911f213d422c8009094903e600a8041007a02dc44f84b8816f00a400082fb005a00a4000830101f600f41108005008200a40fa8000812700b401e822c8107227c1ff4047811e2822020c02d008200f411c4041805a001401480010dca00543ed8603007a003c02083f902520dc449389211236221447c8a2f041e2cb435380ed0312061c33e8966808300f40168220807b00041828028805b00041838029802a00f401485270b5e0104007863f010600b44fc839f048a011c2748533081a1d541bb8a150e221e4c1da844509362bd4239892f03ee2e42023c02900820054016863f0b5e27e412280830462003c29386b70c2a0f3c2a68047016e03e408280930b3d03e60148041002a00b431f8408816f27e41cc880f15e21c4412a40478052010431f802d002a149c1e784e7123200b401480150a4e010435b86150a9a18fc2d7859f008e2baa016c083000200b418980290bca010431f81d70295020e0208029047100b60008313005901de51781ad12ca297c0e1877f0416062c511402d8dea0104014863f002a16bc293803d07321d94016877705260d1c3138680808311441b08455002a00a42d78508805b10c40204029800200a401687d30fc21f6c041402d805201dc3fe802d010727e4221874108662e3c3888763067900b6014802d00ee0e2c000803d001e00141b8892111f20c34014802d007a00540414077800200f4014800f005a00141b8891d145a08b42ec807704260f543d38731016e1fd41868029005a005429580050732023c2b082990afe2b94139847f02da12842238760816f01dc000803d0052)))) (q (q (ReplayFast.packedGroup 6 0xc3e9889f00421b4c5184027807a008400880030fa6227c0418011004200f4013824300bd020e0a682e5004e19e403dc7ab0ac607d201ec0110006017c3f2803c80e327d40f9835b0539017e0108011113e20d41cc80110042000c3e984dc8043000c01087df0fae00443e9889f00be0e14077405f8022008400187df02a21f5c44f8461147a1f4c2c18a448043008400187d900220742010c9e70023004400187d30349001600286288023000c3ed87dd00220924112401180061f743ea87db002100160c6808500be02b40a74003800a008403887f909ba001403887f90006008417f80d501821c9c56a818d075a253c33689a280e30c64010c00500420c1c00180d5000a03044da8a77000a0c6c03840698556030a002c069000601ec0028b4300d30c1c18c800506360972002c00500d2000c03dc0d306060422002c0690006034c0848315000603540608005073a024419c829904e60aca002c069000601840bd8439123628bc4938a49110a180c0698109019e031403d80d501a6001203dc3ed1542206c00083c7085901a618d806880e7034c11540698006034c03483190006034c06a8231001e00341428921147623e40fb80cf018a03040a282170dc6180c08d88710e46057433b80e3030e062c03d400380060c0c00182ff0105009e3f585af04fa009c4af4003800601cc08989a6829b16cc19240838006044c3f583990105044e0898315022601cc0a680030ff21d7428e82ff0c061c9c52286d9090d05360898073062a279a08ac0ef14ed044e001807300431fe4089830300420c3c1c3872708de19bc22284990529044e1cb80f1951a28f410340bf870613ba05ec265065502261ca8b61001625b2029c39500a5008e183802280e70c6c1838003063201c61cc820700372b6439e8072802316bc18c83990091000e008801b00060c5408440118036000c08483030022006c5a140118006006c08483030036000c0088089042600160028071097e02f405982cd12462d32044c011022603c421c891d13ea000c00d82f904be12a4038c109061e001404484bf1662073c07582ab017d0016084830f0009004600d811301e210e448d8a2f124e29244428855123a27d4301800302120be408d83ed1542057c187803100aa112c08683a100222b4c2b0836f073a10b459681890f3213f42a24011886e09d412f801106b623f403841138036000c10c8397003600f2078c01b0a3a2d44181817b00370c6c18c801b060e097200dc0030462006c371800f03ee000c17c805108720b9c48e8921042e0d0c4fa88f9147621c417182748037000c00d80698492085a00dc3990006158418980fd0289000e00d83150036003c0348003100e03c413582ff0e4e01841cb8a450db21c1415a84390c06197448e8927123627444fa8855145e057c0898117006605d40b8882314c22364437843f04ea0a740a684eb05021d2c3dc88ab113a1e641aa841e81e3006c0018315032501861018b6680af2014290401b80060184109811501e20c0c5a1801b073a024423c83390532094c127814304e6253c32d839502c9006e00180f1007a0f34135800d0c6e24744e885511702249c42a89f500c20c0c0bd82d3048a006c377845113c62e0c14e401b80060184078830302f600f430183cd04d6003431b891d13a215445c0892111f227d4122801b053a13cc21f8113022e205200dc00300c203c4181817b007a180c1e6826b001a18dc48e89d1088205cc2a881ef1702248447c892710aa28b408a836706b6053402b815f022e006a02bc15b00ae0d5c4e1414d85a6091421089e310462b3c08b815e81e3018410982d3048a000c135800f1576201c36c834f14fa080c15a8637123a249c490891b13a2215447c8a2f02a6180c0a68b81159a04740af84f509e6015c1b389c713c203c423189e2829b1e6414683dd0f7d04560018397047e00f2057c3cd04d6003431b891d124e274442a8a49170211040f7811502e6240c1f28373085901860018061001e0e7423c830f060600f4129824f0672253c155823f16990186001826b00c202bc1e6803d001a0b9c31b8045123a16ec4e889f5145a2e040f7855104ea102405383ab068902be001826b100e0d3c101851d056a0b9c31b89c706ce247449389d113ea28b413a80af170207c42a884090f4e04de21f8b57151502be15a8399100e0f541e183d3159a0a340bf8a3d031e093c47f4061800609ac1cb83cd007a003431b891d124e27444fa8a2d10aa2e040f7855104ea102408a81c1162100f61018805070d000e001831b0815000e09b803d06361b8c00181f704d60c64112800d0872180c173891d124e248448d836706860d6c4fa88f9147628bc13a8723047619d433b87b909ea1dfc08b815b006605cc503818f034622aa01ec00303ee09ac18d831906260c1c01e8399029a101c00680bb00c206e448e89270e1a2b4414989f5145a215432e8055097e0fd4170827502be0b2401980af02de05cc0ba8171057e10fc19888d5077225643bc87370f3d000e00181378636003a001c1f704d609644fa8275026e046c00186e30c220c6c18c831305760dc449088f9147621c4171c7230cee08ea15dc399060e16bc31f87750e920a341ee8ad90f82093c4c78ad104db2154593423b8cc61a8a09bc307047600f618c831b0732) (q (ReplayFast.packedGroup 6 0x25f4490882d124e21a448d860700de00cc1ba80768093000c002826b002205444be860703ee248448d8a3b145e02d400386e3063a1c8c3df88a30d321a4c3bd88b8800f000c1cc8141037220340ff80bc800b000c00783c307a609ac1fb8a5f000a07dc0038011043a25f448e8927124227d44348a3b105a00cc13f86e30e460a1c34d869505122c7c064803c806707dc037869f02560d342274011800608e2003c00307ee2874450831c800b000c0a88238800701e40198005060600140018087000e0c6c02487e501220fec29f8ab91236180c5178011084a2d3c0414011800a0c6c0488003002206fc0608087073a001c1fd806300aa01243f2853f124e21540af8117067203ac04a83cd123a27440f78441123628bc5248a2d1572180c0a18099085a27141ee83e703ae1b640bc85bf075e23d40c14091800a000c00881bf010e0e7419c80b10232093c1654087800a0c0c0434049800e0014001831b0091021e002830f010e0c540088005000606fc07e827102920c6c45882a9058e169c1494087800a090c003408380021efc3e0877f06a60e02003c00700f30c3c002406b8d2e1a74035852d0ca501ce1da84ee80d71a5c34e81a0800f001418a8011043e004410c8007000a000c00881bf02aa0c0c402844280230014187801080931fe42004033862a0012008c005062a001c0018011023600cc1ce804907f62ae4124834f0ff210e4493885500c601540af80c10171018e14d825314810126019839d000e20142d8804900f2018a024c007100a00cc1ce85b10eea1d24008811b000a0fb41248611022a01cc40280050fb21c9c36c894f0f82094c4c7826d053500ce008811b000e0014001806b009218141fd800d15722ac431a803313550126003804900c60c0c0024063900a2832024c007100a092402480910e4d0126124800300d6004400380490e4e1b644a784450cba094c23783a7052a153c05b4049800a004408d800300d6057c42580070fb2004c37f80050fb20fb4308811b035a083c517881900061efc27a87c10efe010e22e8200804309ac1e6835e8023001c0118011073a001c00282490e0e0ce4155814704822a0c1fa827308360cb416782cb0166094c1d8865a8023001c0088021004600ce06980c1000e09240418159000a1f7c00680031546246c5178927110a21a430383ed019e0314035808701c6076c40d800103290086003802100471fc43b84021800e09243838a6b000601ac0038011000a1f7c0068aa3124e21540af810f049202bc3838ad3159609c456f82ad150606043544011900a104a003c31b000b004410b8011000a000c003830b01f50046008800506260542008c22500220084002830b087a1924298402180220084002824906160e641768649009100860108011097a08c4010c005000e0084008830b000a000c21e80fb0a62054432440218022201c002830b00220014003800301f62aec12480970e0d004618980058022085c0108033000a00440784021800a004401140058022010c0028021042d00163fa800500062ae41fd87708043003c002800d01760c6401040438086004410b4043801e0014006828500420c64019c2ff0022101c4038433035e18a2010c0d3124e2154007800300d6057c008839901f60554010819915760a6c08e80e88043000c007801101f60554002800d00d6249c42a80d302be00cc0b8810f124220b448e89f505f207dc183825f0146008408b8037037224cc24a4021923a27d4097840d0d26105a008c00502a200443fe81a5002200140a883070042030418c8399040e26d41b18ad8804300140a887db001e00340018aa3124e2154008830700d6057c18c810f0236081c0dc8ad906960b741a0401180420014061801102b2033c06280430002181c0a88003001e01ac18c82f9001a1f8431b891b145e038c161881b07e602b2008c04300020be4007800d000605443f08637124e21a442a891d13ea07dc035827502be004419e838b00c605f40d840c3800a102c0a84043801e000c03582f9001a05443f08637124e21a40da818b030e065448d8a2f123a28b40fb860700220314067804314c2030c0c8881a818705dc19d83490df50046303800f0316061c17c800d000605443f08637123628bc4938855123a27d40fb806b013609d40af8011067a0e2c08882050d261c7c3c187be8043040c002c22500420bfc010863f0006003c035823101a600141b7837b01861484077811b0c22057c426884b109e06b4471843307ba2a7c1068b03030e062c0d181a9076e0a0c40940978006003c03580d30236057c42689f513a2214413580d5071605d404b82750f3a07c2002c23101a618fc0108003001e01ac06185210236057c425884f035a1f3409a80ef0c22001421983dd15b22a7c467820d066606240c58742800b10bc00240ef8c7e283206ac00301a6003c035811b02be21344fa826b084e1bfc1d340c38632008611280210732096a010c63f004208c2056ca1d116a0dfa010c0210519024606a894f04a60eb2042c14b092d020e546891280bf0f7c1de842c807b297c435881d0842009e1a1825e8043003c0018ad9085e093c49182dd02aa0a5a008c00300d600441ff8aa3012a0b9c493892110221b642548855105a2c4a008c6e302360daa001c021007a009c1d4803d0022) (ReplayFast.packedGroup 6 0x3ec00b82f9009e00343038631123628bc490882d124e221443483ed0f821efc3be807700aa03bc04780990136111c3158373039608bc17a409b8312061c0c5831f05e901de02780af021e046408d820f04a2080433984da806303ec51c4007800e039c00b81f7009e00340028285124228ec03b86e30e46180c48d8a2f123a28b417c83ed0f7e00c43d38661014500c60278017001a0014142891b145e01dc371860307da1efc3bf81f7124228ec39187c10cea2a6418b892710d224744fa82f9078e00c42148201047618ac0d981db04e901de00380e7000a0c5c00380f7009e005c0068005050a248441689271492247451689f503ee0be41f68077008a0da4216877f06e60de40a588af14be21144ab881100b20d341ac809b055e027c0614077800a0c140038077066900c600283bd078e005c30383ed009e0034142891b145e248451d8927110a21a40fb82f90e461f043df84290d261a64100877b13c6111c315820f014202b2003c04f002e00340028285124228ec47c892710d2247451689d103ee0be41e6830516c601143d383690efe0c5c00386030dc61c8c33080a307ba04bc1f683e7084a021c0a180af07fa1a8c33b84ef06b605340b98197036e07c40d9886d006203641eb414d90d60bbc4ae826e8147246c51789271492013c002842d0f8219d403f4007809e001400b82f903ee00341e680450efe0a1448e8a2d06d21e9c5b18305124228ec4938a4913ea2744048814d000e1ed436f842d0296028c03f80c90135001e391814b0d32001a0a6c005002e08f40274017808e005c1828004802f005c023c10316cd005e00b81128007000c023414b80060ac20a4c00304fd051e00182a4804b000c01241458006287a0a1c0030a1d05060018278827f000c11a413d80062bea09dc0030379013e001804e825b000c09641338006098a098c00306c902ae00180aa825f000c5cf411d80062e9a08dc00313d10466001813a822f000c0b04115800604c2089c003044503de00180f680eb000c03a408f8006023a072c00301c9044600185228213000c29a41058006147a081c0030a7103f6001853681f7000c29240f3800605aa078c00313e503be00181fe81db000c11040eb80061d82074c003044d039e001821481c7000c11640df800622ea06ac0031181034e0018140819f000c09e40c58006264a061c00301bd02f600183208173000c09940b58006039a059c003101502c600180f2815f000c0b640958efe08445b64087800607fc15580af05d5005e0018017039101fe3bd877f081d01de00181ff05560d9200bc003009e00141f683cd010e0c5c00b86e300ee0dcc1bc80b1012a01fc04c81fe81631b8c308826b03ee1c8c4a38951129228b444288e30f462da43bf88af015a27945b6838b0b32125a056c067010301744f0407f86de001418b809505320a6c04c8271041101de00186e30c2209ac00283cd009e0fb40fb842d118a230c46388c913a228b40d687cd14760da43d38b690e46255c349869912b2194c54581f101b2208c02e8800802f000c0438017000a0c5c29189f300aa07fc0408099055601dc0518947015a01fc057c28f101902b60fb80950e45028e001804f000a0de413583cd03ee27d45168b6306d21e8c3d3877f0a2e23ac4ae84b5055e0d6404bc38b0e6d0256001804f000a0de41b9826b079a07dc04a8987145a0da43d189570711025600186990d26013c002837906e609ac1e683ed03ee0254305860f012e145c3bf81c30f761e8c123898102ea21ec0f6409792d2194c3a88664812b1a4c00283cd07da04fc1514077800609ac00283cd009e0fb40fb842d118a231c46489f5145a1f3451d8b6306d21e8c09a877f163e164c48086fb055e255c1ac834d0e45005e001800503ee0fb41e6831701ce2bec0ff827101221b8c00b8ae10859005e001861104d600141e683ed009e231446189d113ea28bc00b80770e961f02048c00315f6039c0ff8264810f000c29a8005079a013c1f6808701220c5c047804702da1164087876102661a9c27c8a5111f50246001816713e5021e00185af0a6a09ac00283cd07da07dc0608afb062e140c2b0843506de041413a40798006086a019c00303910016001822d000600141104007883a255c11781d2800b000c008800f043a0be4002815112fa07dc48e8927008a274451688690ef61e9c03c80070dca204434c841d12ae256454581ed03e2070406c89e100ba061c0d84007800601e40078011043a0be4002815103ee01143bd897d124e21a4043844f0dc61ed4003803300de2d1a043c00302a21a7c34c86930ca6229418e4079800600440a881f7000a0be4007897d123a28b43d3821d008a1dfc3bd891b145e248451d892710d2181c13f86e30e46198403c80b50d4619d40764079846e0a2416f4017800609ac0608afb005e0d7a002c003045a000c0088005002d01de00180c115f600bc20640058006088400181f7000a1b94008800f043a02ec4908a3b0e46246c5178927110a21a41e183d307f2181c07687bf0cea1dec03c82a512ae080403b820b06a6280203cc60707f204a4100820e809303244f04005800608b4001822100060f0c1e9826b001e0014024801102a208744be860703ee249c4908869110a28ec019827f0dc62da43918063850e0a2458f403384d6))) (q (q (ReplayFast.packedGroup 6 0x84c0068423008a247449389210efe27d45168a49105a1e9c01e842d0002145c1b988af12ba00bc06581c7015a117c02684910cc6025a01ec03d000a084c00383cb002a005c01582f9001a01143be86030846247449088f913ea27443bf83e70f6a039c17c821301ba15440f881ef084e10440b98b0c807b001410980070796005400b802b05f20034022877d0c06108c48e8a2d0f4e249c524888513ea27443bf83ed085a000428b837312ba22bc01e802f0196036c0e3812511f900be17c843b084e025a004c3e7001100ae0178046802b00140038309002e015c30182f9000a001c1e58213011e00bc07e8423123a28b43d38731005616cc1ce89350ee60a642c280148057001410980070796015c17c80170c0600bc07e8423123a28b43d1877f124e29244fa89d1011e0184216836f0a2e0a6c14c856112ba00f407280af01d600ac5928015094100f610982f90f4e037401e8409087501860028213000e0f2c17c80170c06108c48e8a2d0f461dfc1f683e701fe01fc0734057805e018201fc08f02120dbc0018af505320a6c337801500561132017c0050622001e0088025002e004430182f9001e014431689211476001410986e30e46001c48e8a2d123e27d4017836912ae25643d3869913a2038c01ec0dd151607c2017c6930d32003c028860305f2084c1e083d1058203b401e843b079e06243a784850af1001e00b80110c060be400780510c5a248451d800504261b8c391891d145a27d44e880070f4e038c33082f901ba035c0f88551026e10ea003c007000900b608f84f2804b05440764019867a278200bc019000a005c184811c8033005c1868004802f00640738019005e0be40128017000a084c1f6860705ee108c48e8927145a29241a487a3085a1dfc1b78001062203ec074800d0a2e0dcc47588af045e00b4077809908a6072c173862b030e071a016c0f1053209c40724019804a001417b8019005e009400280dd05f2005c1098079001a18dc1738045123a1df43bf89d1113627d451682a703e207bc06b843b08120b140b480a703aa073200cc02f004a001406e82f9002e084c303802d05ee108c48e89d1113627d451681f1018e0efc21d825f074605a400c8409054e114c0c282c4805f009400282f7004a015c1888004804b038c012800f002e001410980dd04d6004402880450c6e0b9c3bd877d123a27444fa8a2d0aa207bc0f884270f4e029c0b984b511ce241c39b4017800a0f2c003c3d501c5001603b80e7000a013c017837d002e00fc21c89271492028421683e7138a2484416889110d2247451682f905fa0034003806f16be04ac5a3886b14be00e4035888b049a0a2a003c005009e00bc1be8017007e10e44938a49014210b41f389c510d22474516807705f20bf40678007001a03f403f80c1019203640578055036a06dc5a380e080ff28b44e882f90aa207c40b8817310d622bc46c822f00e2102421f403f800a013c017837d00ee001c00b800d05f20f6c0378285123a249c4908a2d10d22244524882d0256039c1e68b4716be04d44e2842d07ce21ac52f895d1116199c126877b05fa00e43b5828a805f01dc003804f002e003400280a1012a180c21c89271242246c524882d145e01041f586f314e601f421683f10a2e25a40178055011e00fc33a809e807f0dcc03f875106b215cc248402f805e00140278017012a10e44938a490142001c03b804107d610b41b983790c06246c51786f307e222bc117836f14e61df449088f9123a274417c82990536099c1288115015e039c07e819702e2068c0d58121024e00fa017c04f000a005c04a8439124e2924050800700ee01041f5842d06f20dcc48d8a2f124223e448e89d10c060be406080f7027a07c401781710241010602083950147093c06a89228083033c0a1804101de0aac06282f0812b001c07d8b4f000e001401883eb009e005c050800d050a249c524842d06de04b4077809906f20dcc48e89d100ee039c17c80a30bfe17e404a8007000a00c41f5804f002e02840068285124e2924216836f025a023c48d8a2f123a28b407d82f90f761e843a487310e521dcc0ec80f90aba02da051c007000a00c41f5804f002e02840068285124e2924216836f025a03bc04c808f00aa0de41b9891b145e2484416891d13a201dc07d80e705f215c41f887c10efa0bbc0f6817516da1d2c2b9807f06b21242050c077000a026e1e680e680ef001c0278017001a001417c83ed0c0e18c44938921123621a4524882d145e01dc54c809b06fa1ecc2168a6f00de0dd409584fd0ca61a5c04fc45d04c1026e00b807705f2013c00680050c0e18c448d8a2f124223e44938a49110a0fb4003809b085a0de405080bd0252067453986f300fa1dfc04f40a1809e001400b82f9001a181c318892714920fb4216837906e6246c51788a3114a22a43bf80450216108204dc01700ee0be4027800d000a181c318891b145e248447c8927110a0f1c1de809b02520674379807d013f13d433e820081370f3409882ab055203bc225810c80ef005c17c804f001a00143038631123628bc490882d124e29241f68007027603ec3d980770ae210b43be877f06de0dcc1bc812d115e0154077808f045e026411e81cb0c56061c0c5831e80ef001c07d8b4f000e04ec3d98005079a03dc01883bd078e) (ReplayFast.packedGroup 6 0x7e09187e880371de4005401780021ff4008800f00a2000c1fc86070dca18d448d8a2f0f7e1de4000800b80f61eba001c02900f200a407380030002005c012801b0c06003431a891b145e249c5248a8d0052002c1e4801f085a0dbc3fc80310e4d007e301800d0c6a24744fa82e901ba022c1e489d103de007c49088f900020f9c1f08009115e08bc038814506b2194c377845d09de0d6c1b382ee80170e540678b610056002c07782eb1486024a014c029005a03a2018c6d9129e1f043a485a8805b005c00d800306e2246c517802507da005c00087f90006006c3018a6b0db2253c3df8739014900a601480010006005c01283ed0036180c17480dd079218cc48e8927123627444428a49145e0efc0f8842d066e00b41c08353113a1b64535402d879203740f8833701ae0dcc0268b028053000400b8028805702d405c82ab059a06340368a82805329ac062894f01de067a00dc031002f005c000831107321ff421983110002006a00fc0dd003d005e001802901ee00ac4da8ad50cb609cc01683fd002e01d45694017852a005c057402d805203dc051808f009500ae4da8ad50cb609cc05180d308d600ac54182a9021900a60168028805f02440fc402d8006013c000823d002900ae07782ab01a611ac19f8942802b0e641038ad9049e0052014c0a3005d00660e1878704162c240f6401592860b74077829680070004002800306220042003c35b0059000e0008003000b040c52c40038002001c37187fb009e00ac0088005132a00bc3088003006600a400a837306f2006416d82b70e4200d44c4898b008a238c47c81c314be22bc40e80ad08ba124c1bb84ee806b0adc3718611005200043e087bf006a117401e81c3007e082c43f888313a223e4277836d070607ba01fc1a90346069c24a88e111be274440c80bf03d900f6308886b115e25e43c4836700ae27342774035856e0b6c150881d015a259452f87510386062c4f286f7041500663718001005e1844014804f00321c8c4a38951128a25244e889f5110a206451788e30f821efc01e845d0e9613bc27a8367024a00d426a81c303da0e4c0f4403d8c2200f40e187870f0a082c0c581a9034e021201ec86b115e25a405689e50ea100661b786e3005e1844014804f0d321a4c01e87490eea163400c87bf130e01140e1803e80331a4c34c80190ea2258445487851171006634986990dc61844014845b0316014c1d081c30f0a0434105841d00aa220c47c882d04521244092801880a7062c22d802914be22bc40e80ad068613bc47b88fb13a221a444281b1041e082c0b881df03b601360928ba2807b184401480010f82261c4c489f5007a01140e281c3006a00fa022c98f110a261c4e8820b034607b40f483610722036441f403f94be225440e829f06861aca01ec45b0b26062c2bc40158c221b8c21688c51186231c46489d1035a206451787cd11c628ec3e087bf0c221b8c01480150e4600f401f845d09de13d41b3836d0706049450381f0807f0adc16d86e30c2200a415088b9015a258409a8751120a0c8c1938056807b27943a580ad0541005630886e30d321a4c01e813501a2049400a8b5f036a062c3c140158ade122405484ee8007000400387fb00220014084808f007e000c57a842d08b20434461832f055220643a284f5002a043c0574035915e0ca4482897307160e4408082ae8057001c3718001002200142148995005600bc308804f00660eec1e2804505b60adc39080530ada00a40268599006a058c4828361038a0d9c02b887f110627d447c823309de049422e8483053a0364378405786ce07143088029015a233c10581250402278422e833d0aa613ba01ac6110f82263c4c4898b11c623e402b845d0d0613bc27a803506ee0a04033849280af22e440e83b3111a297c092826903120d72026c61100520f141dd8057009a058c3e0402986b62da408f8028809b02b458f8867105a013402c89e080af263c4c48869110a238c5af8b69009a298452f8189141d014e3fd82bc808b184437183bb078a0114391894712a225144a489f510d2221440c8a2f11c62da43e080530ade166402e864d0402015c107405d878a0eec308805d0ca211740b184ef06ce241202ec2010766015e105812503c6078420a40538c2201345af89e1105206243a7805c808b0f141dd86110dc6000434c8693008a1f043df820100ae014c02ec06110fe22044fa87cd036a06cc02e81e703ca1052030c20f041604940f181dd03c210540d9886911e5015e2b7848d091216641da84ef11ee23ec4fa8885052207841054053878a0eec308854708b61d3c414832912e6040427788fb10d222145af81b516d20202022c6930d32263c4c58869110a23e45b4803d163e04d4244859300e500f624580ad09de0d0c20e402f819e0e5404380528057000400889950212023c00187fb15ea043419782a90e8a005405782c9002f09440754015827a02c4239847504961c645ca400782220244069846b01e226d456a80ef00d2196a002c01107da044a000c005000e0bdc0038005061200bc03c803d005e005c015860305f2005400280070796084c211891d124e246c4fa8a2d110a292451787a3085a1dfc000808307021bbc1a8820f024a0e6c206403d805e001c1f68078805f005c015860305f2005400280070796)) (q (ReplayFast.packedGroup 6 0x14076800305fa001c18b8003800a03b40018009060a0042004c00305ee00240018005001a00642fb85fd002a006c17c87e50c6e247449389d11492026c00080090fe2000c00d87e500260be4002801701ce000c002836f0b4e10b41d083e310d6002c04e40198006001400a801b01360024001801500361f9400c800501cd006e00087f116ea2b7412981fa8033000400a87f1069e03f4009801700120034174862f124223e44938a4910d2000c1b785a7085a2d7c1d082d507c60b5c52f84f309ea0d6c294401780021fc41a780f3020d00561828003800a000c0178311002300040114003802200240008005019e10640208003003200541fe808f0536095c04485a6802b00040028419019e050c04380ae80230c44003c001168500160088009000e054417b80048023000400387f10002001c506400b82ea1522003c007061a0012003c001000a001c1cc82fb0dd5001e18880058012000400380050fd60234003800500220c04004800113f22e3c3c7800a800f002400a8151000a0c040048001002a00140a882f90fc2003431b801b0292248451d81f713f2001c3918017071e0504314401780021baa003c0090c0a038c17c81510fc2003431b892111f2249c434891d145a27d40fb869b003a007c00b895b096213841a180070512018c15781b707861e042aa8b470ccd007e004800d00b603d200bc00903ee1f8417c800d002e00941ad82e6802f002417c87e1001a18dc4938869123a27d44e8802513c2005c13d806505be08da00ec0010fea2dca00dc0090002038c3fa81f705f2003434f806f089e0c0436c89f90036034c0dd82f080372484416812b0d3e167420b802509c100560008009002200141be87e505f200343d98ab9027603f400980df0c0a01bc48e89271242006c4e889f510d229244168375036e06d402f88af0316061c4358a5f1042008457984970d2e20742108343055d004618b80058022001400080150fde03343cb873d049e07ea002c005004e03dc00e808f020a02bc45f811a803b0024000800500221fac01380f7136a1c241d4892304ee17ac492400580020044002801d01ee0c140cd401d801200043028005025200441f4800d05d218bc4938921110a23e4416801f165a10ac1828ab501fa007453540118012000417c800d000a004407183e9060a2ae43f8813b027e03f406f8129124e248444288f9105a007c596842b0e4e00760048001001a1b644af823309ea001c32e825508ba278c35080ad092d00460048005001a004401481510fc207dc05d891d145a0072014c009001a1f941e683e90166247449389d1110a2924182842d01f604fc1bc83730252007c1f788af165a0086012802080230024002800d00221f840fb80bb123a28b4182801d8052000400483990fea0be400e802b0ede1cc42af879f068e1de414d89d9011e15ec2da402b80020e643fa87570ea6055c09c402980020e643fa801d00521dbc2af8347019a0a6c14984050d122a12014c0010f8e0332002c003005203dc00282c905360aac077400581ee000c002402980020974013c23d0011009606c804880130024023401180022ae2004c011062e002200cc0010e160b62004c0010012040c55c400980220c1400883110006035416840058d76169a001c00104a2094c12780eb0e22144a000c00300021f7c3ed8024800700043e980110fba00aa000c001000a000c36c86e314d5000e00480050052180c013800300020c2418b82fd132a013c3fc800d03fa18d448d8a2f0f7e1de40998b990f55002601383e107ce0fac00280290c060064001800106120c5c212804f028a1fe4006806f002618d400d8009115e297c493892110c220844458869112223e4416803b036a00e45af8135049a0a2c34b87270ca61b641a183b309de00dc4d04019804e000c00c8029000a184401383ed000600041b88309062e0bf44ca891b0ff228bc0fe81330cb61c9c39c86d9160e1eaa014c0010ff600a4015c103069d00a601383170005009e076800300220544180801102a2000c1868011000200140a886e30c22003c0288635123628bc01387bf0ef2002e3fe800b01c5009e00080050022054400183dd171e0cb41548133031a045c59a401b8c6a270409540198612013a002c001000a1fe409d400580060c5c001811d061a006c08e800f00220144001869f001e00043fe80ed0c0e0ae40378aa301c62474493892105d227444348885105a0dd45a38059092e0e2c00c836f08660f7458180371206082c0d181ed03d60014064839f074a170441f40198006003c037869f000203b45518921105a125c1c5812b00b2038c4938869168e0dd448d8a2f1476221448e89f513a20ba43038447036e062c0c383b7004e00a40f780c9073e2c7c41f80190b8100a6000800503ca0e94201810b0f92288a013c00f088e062c1f98191163e001448280c90b91006e08e8147061a000a00bc2b7004d001645e83d8800700140738001002e0014076800302261fe409d860305d218cc48d8a2f003629ca00bc005005203b2002c003002e0bdc027802d000200ac00b8003000a181c0068635124e248448d888511f228bc3fc813b002602ac09487ed033a01f453984f50756010a002c00100560012016c001028a00ae00b8029860a000a00bc017004a004200bc01701c5) (ReplayFast.packedGroup 1 0xa000c17b8001000e2d0a001c003009d001e00280030622013a002c00f0007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok691977 : (runProg 6 (evenMask 217) (s691977,get4 s691977 0) p691977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  intro h24 h40 h60 h80 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s691977 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3305,(R u1 Z8 1),(R u1 Z8 1)⟩,Z739,Z1584,Z2389⟩,⟨⟨Z179,Z3463,Z179,Z179⟩,Z989,Z1818,(R u49 Z2591 49)⟩,⟨⟨Z292,Z3701,Z292,Z292⟩,(R u24 Z1208 24),Z2020,Z2820⟩,⟨⟨(R Z509 u73 73),Z3879,(R Z509 u73 73),(R Z509 u73 73)⟩,(R Z1418 u60 60),(R u105 Z2207 105),Z3114⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u80 Z811 80),Z1606,Z2428⟩,⟨⟨(R u1 Z205 1),Z3545,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1064 u17 17),(R Z1867 u116 116),(R Z2650 u60 60)⟩,⟨⟨Z316,Z3761,Z316,Z316⟩,(R u24 Z1224 24),Z2064,(R u24 Z2853 24)⟩,⟨⟨Z567,Z3904,Z567,Z567⟩,Z1447,(R u124 Z2255 124),Z3181⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u80 Z828 80),(R Z1737 u33 33),(R u80 Z2471 80)⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,(R u24 Z1109 24),Z1930,Z2737⟩,⟨⟨Z336,Z3823,Z336,Z336⟩,(R u89 Z1317 89),Z2082,(R u124 Z2987 124)⟩,⟨Z620,Z1509,Z2300,Z3236⟩⟩,⟨⟨⟨Z152,Z3428,Z152,Z152⟩,(R Z932 u81 81),Z1773,(R u49 Z2524 49)⟩,⟨⟨Z270,Z3653,Z270,Z270⟩,Z1187,(R Z1973 u118 118),Z2793⟩,⟨⟨(R u80 Z381 80),Z3852,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u89 Z1369 89),(R u105 Z2148 105),(R Z3051 u121 121)⟩,⟨Z679,Z1557,Z2366,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3309 124),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z746 u16 16),Z1588,Z2397⟩,⟨⟨Z183,Z3491,Z183,Z183⟩,(R u24 Z1008 24),Z1826,(R u113 Z2614 113)⟩,⟨⟨Z297,Z3708,Z297,Z297⟩,(R u24 Z1212 24),Z2025,Z2827⟩,⟨⟨Z518,Z3883,Z518,Z518⟩,(R u124 Z1429 124),(R u105 Z2212 105),(R Z3130 u57 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3331,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u80 Z815 80),(R u24 Z1617 24),Z2435⟩,⟨⟨(R u1 Z213 1),Z3555,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,Z1871,(R u49 Z2688 49)⟩,⟨⟨Z320,Z3765,Z320,Z320⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2068,(R (R (R Z2889 u88 88) u116 116) u118 118)⟩,⟨⟨Z575,Z3910,Z575,Z575⟩,(R u25 Z1464 25),(R u124 Z2261 124),Z3190⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3388,(R u65 Z125 65),(R u65 Z125 65)⟩,Z903,Z1752,(R u80 Z2479 80)⟩,⟨⟨Z256,Z3617,Z256,Z256⟩,(R (R Z1142 u88 88) u94 94),Z1934,Z2745⟩,⟨⟨Z343,Z3828,Z343,Z343⟩,(R u89 Z1324 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2999⟩,⟨Z634,Z1514,Z2333,Z3258⟩⟩,⟨⟨⟨Z158,Z3439,Z158,Z158⟩,(R Z959 u17 17),(R Z1791 u33 33),(R u49 Z2530 49)⟩,⟨⟨Z277,Z3668,Z277,Z277⟩,Z1193,Z1977,Z2801⟩,⟨⟨(R u80 Z394 80),Z3857,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u89 Z1381 89),(R u105 Z2153 105),(R u124 Z3094 124)⟩,⟨(R Z692 u16 16),Z1561,Z2373,(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u80 Z760 80),Z1595,Z2402⟩,⟨⟨Z187,Z3515,Z187,Z187⟩,Z1029,(R Z1840 u40 40),(R Z2626 u116 116)⟩,⟨⟨Z302,Z3719,Z302,Z302⟩,(R u24 Z1216 24),Z2029,Z2831⟩,⟨⟨Z529,Z3888,Z529,Z529⟩,Z1434,Z2230,(R (R Z3152 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3338,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u80 Z819 80),(R u80 Z1642 80),(R Z2458 u16 16)⟩,⟨⟨(R u65 Z226 65),Z3561,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1077,Z1886,(R u49 Z2700 49)⟩,⟨⟨Z328,Z3773,Z328,Z328⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2072,Z2946⟩,⟨(R Z587 u16 16),(R u89 Z1486 89),(R u124 Z2268 124),(R (R Z3210 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,(R u65 Z130 65),(R u65 Z130 65)⟩,Z921,Z1757,(R u49 Z2495 49)⟩,⟨⟨Z261,Z3632,Z261,Z261⟩,(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z1948 u40 40),Z2751⟩,⟨⟨Z350,Z3832,Z350,Z350⟩,(R u25 Z1344 25),(R u41 Z2121 41),(R (R Z3023 u57 57) u60 60)⟩,⟨Z658,Z1518,Z2340,Z3262⟩⟩,⟨⟨⟨Z165,Z3447,Z165,Z165⟩,Z968,Z1799,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z284,Z3675,Z284,Z284⟩,(R Z1198 u88 88),(R Z2000 u40 40),Z2805⟩,⟨⟨Z470,Z3868,Z470,Z470⟩,Z1399,(R u41 Z2174 41),(R u124 Z3101 124)⟩,⟨(R Z697 u16 16),Z1568,(R Z2377 u109 109),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u80 Z807 80),Z1599,Z2416⟩,⟨⟨Z194,Z3525,Z194,Z194⟩,(R (R Z1040 u88 88) u116 116),Z1857,Z2640⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,(R u24 Z1220 24),Z2060,Z2835⟩,⟨⟨Z555,Z3898,Z555,Z555⟩,(R u124 Z1438 124),Z2238,Z3167⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u80 Z823 80),Z1724,(R u80 Z2465 80)⟩,⟨⟨(R u65 Z233 65),Z3595,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1091 u81 81),Z1901,(R u113 Z2720 113)⟩,⟨⟨Z332,Z3794,Z332,Z332⟩,(R u25 Z1292 25),Z2076,(R u124 Z2983 124)⟩,⟨(R u80 Z602 80),(R Z1497 u94 94),(R u41 Z2289 41),Z3232⟩⟩,⟨⟨⟨Z148,Z3415,Z148,Z148⟩,Z925,Z1765,(R u113 Z2511 113)⟩,⟨⟨Z265,Z3641,Z265,Z265⟩,Z1163,Z1959,Z2787⟩,⟨⟨(R u24 Z356 24),Z3847,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u25 Z1355 25),Z2143,(R u124 Z3033 124)⟩,⟨Z671,Z1522,Z2345,Z3268⟩⟩,⟨⟨⟨Z175,Z3456,Z175,Z175⟩,Z972,Z1809,(R u49 Z2579 49)⟩,⟨⟨Z288,Z3684,Z288,Z288⟩,(R u24 Z1204 24),Z2015,Z2816⟩,⟨⟨Z476,Z3872,Z476,Z476⟩,Z1406,Z2195,Z3105⟩,⟨Z735,Z1573,Z2385,(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3306,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,Z740,Z1585,Z2390⟩,⟨⟨Z180,Z3464,Z180,Z180⟩,Z1004,Z1820,Z2600⟩,⟨⟨Z293,Z3703,Z293,Z293⟩,(R u24 Z1209 24),Z2021,Z2821⟩,⟨⟨(R Z510 u73 73),Z3880,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1425,(R u105 Z2208 105),Z3119⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u80 Z812 80),(R u24 Z1608 24),(R Z2430 u109 109)⟩,⟨⟨(R u1 Z207 1),Z3546,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1065 u17 17),(R Z1868 u116 116),(R Z2652 u60 60)⟩,⟨⟨Z317,Z3762,Z317,Z317⟩,(R u25 Z1256 25),Z2065,(R Z2861 u40 40)⟩,⟨⟨Z568,Z3907,Z568,Z568⟩,(R u25 Z1453 25),(R u124 Z2257 124),Z3182⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u80 Z829 80),Z1749,(R u80 Z2474 80)⟩,⟨⟨Z249,Z3614,Z249,Z249⟩,(R u24 Z1111 24),Z1931,Z2742⟩,⟨⟨Z340,Z3825,Z340,Z340⟩,(R u89 Z1318 89),(R u41 Z2085 41),(R u124 Z2988 124)⟩,⟨Z621,Z1510,Z2329,Z3237⟩⟩,⟨⟨⟨Z154,Z3433,Z154,Z154⟩,(R Z933 u81 81),Z1782,(R u49 Z2525 49)⟩,⟨⟨Z272,Z3654,Z272,Z272⟩,Z1189,(R Z1974 u118 118),Z2795⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,(R u89 Z1371 89),(R u105 Z2149 105),(R u124 Z3082 124)⟩,⟨Z681,Z1558,Z2367,Z3279⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3310,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,(R Z747 u16 16),Z1589,Z2398⟩,⟨⟨Z184,Z3493,Z184,Z184⟩,Z1013,Z1828,(R u113 Z2615 113)⟩,⟨⟨Z298,Z3710,Z298,Z298⟩,(R u24 Z1213 24),Z2026,Z2828⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,(R u124 Z1430 124),Z2221,(R Z3131 u57 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u80 Z816 80),(R u24 Z1624 24),Z2441⟩,⟨⟨Z218,Z3557,Z218,Z218⟩,Z1071,Z1873,(R u49 Z2692 49)⟩,⟨⟨Z321,Z3767,Z321,Z321⟩,(R u89 Z1272 89),Z2069,(R (R Z2890 u88 88) u118 118)⟩,⟨⟨Z579,Z3911,Z579,Z579⟩,(R u25 Z1466 25),(R u124 Z2263 124),(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z907 u17 17),Z1753,Z2482⟩,⟨⟨Z257,Z3618,Z257,Z257⟩,(R (R (R Z1143 u88 88) u94 94) u118 118),(R Z1945 u40 40),Z2746⟩,⟨⟨Z345,Z3829,Z345,Z345⟩,(R Z1340 u94 94),(R u105 Z2101 105),Z3016⟩,⟨(R Z643 u9 9),Z1515,Z2337,Z3259⟩⟩,⟨⟨⟨Z159,Z3441,Z159,Z159⟩,(R Z960 u17 17),Z1796,(R u113 Z2556 113)⟩,⟨⟨Z281,Z3670,Z281,Z281⟩,(R Z1195 u88 88),Z1990,Z2802⟩,⟨⟨(R u80 Z397 80),Z3861,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u89 Z1382 89),Z2169,(R u124 Z3097 124)⟩,⟨(R Z693 u16 16),Z1562,Z2374,(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3319,(R u1 Z40 1),(R u1 Z40 1)⟩,Z776,Z1596,Z2413⟩,⟨⟨Z188,Z3521,Z188,Z188⟩,(R (R Z1037 u88 88) u116 116),(R Z1841 u40 40),Z2634⟩,⟨⟨Z304,Z3726,Z304,Z304⟩,(R u24 Z1217 24),Z2057,Z2832⟩,⟨⟨Z530,Z3893,Z530,Z530⟩,(R u124 Z1435 124),Z2232,(R (R Z3156 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u80 Z820 80),(R (R Z1654 u88 88) u94 94),(R (R Z2459 u16 16) u40 40)⟩,⟨⟨(R u65 Z227 65),Z3579,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1078,(R Z1896 u33 33),Z2705⟩,⟨⟨Z329,Z3774,Z329,Z329⟩,Z1288,Z2073,Z2964⟩,⟨(R Z588 u16 16),(R u89 Z1490 89),(R u124 Z2269 124),Z3211⟩⟩,⟨⟨⟨Z139,Z3397,Z139,Z139⟩,Z922,(R Z1760 u97 97),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z262,Z3635,Z262,Z262⟩,Z1148,(R Z1950 u40 40),Z2753⟩,⟨⟨Z352,Z3842,Z352,Z352⟩,(R u25 Z1345 25),(R u41 Z2124 41),(R u124 Z3030 124)⟩,⟨(R (R Z666 u73 73) u109 109),Z1519,Z2342,Z3264⟩⟩,⟨⟨⟨Z172,Z3452,Z172,Z172⟩,Z969,Z1800,Z2575⟩,⟨⟨Z285,Z3679,Z285,Z285⟩,(R Z1199 u88 88),(R Z2001 u40 40),Z2807⟩,⟨⟨Z471,Z3869,Z471,Z471⟩,Z1400,(R u41 Z2184 41),(R u124 (R Z3102 u116 116) 124)⟩,⟨(R u80 Z712 80),Z1569,(R Z2378 u109 109),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3323,Z61,Z61⟩,(R u80 Z808 80),Z1602,Z2425⟩,⟨⟨(R u1 Z195 1),Z3528,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1041 u88 88) u116 116),Z1859,Z2641⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,(R u24 Z1221 24),Z2061,Z2839⟩,⟨⟨(R Z561 u73 73),Z3901,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u124 Z1439 124),Z2241,Z3168⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3361,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u80 Z825 80),Z1725,Z2466⟩,⟨⟨(R u65 Z237 65),Z3598,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1093 u81 81),Z1913,(R u113 Z2725 113)⟩,⟨⟨Z333,Z3803,Z333,Z333⟩,(R u25 Z1294 25),Z2077,(R u124 Z2984 124)⟩,⟨(R u80 Z609 80),Z1503,(R u41 Z2293 41),Z3233⟩⟩,⟨⟨⟨Z149,Z3417,Z149,Z149⟩,Z927,Z1770,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z266,Z3644,Z266,Z266⟩,Z1174,Z1965,Z2789⟩,⟨⟨(R u24 Z359 24),Z3848,(R u24 Z359 24),(R u24 Z359 24)⟩,(R u25 Z1357 25),(R u105 Z2144 105),(R u124 Z3034 124)⟩,⟨Z676,Z1525,Z2347,Z3272⟩⟩,⟨⟨⟨Z176,Z3458,Z176,Z176⟩,Z980,Z1810,(R u49 Z2586 49)⟩,⟨⟨Z289,Z3688,Z289,Z289⟩,(R u24 Z1205 24),Z2016,Z2817⟩,⟨⟨(R Z483 u9 9),Z3874,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1408,(R u105 Z2197 105),Z3107⟩,⟨Z736,Z1581,Z2386,(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3307 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z741,Z1586,Z2391⟩,⟨⟨Z181,Z3467,Z181,Z181⟩,(R u24 Z1006 24),Z1821,(R u113 Z2612 113)⟩,⟨⟨Z294,Z3704,Z294,Z294⟩,(R u24 Z1210 24),Z2022,Z2822⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,(R u124 Z1427 124),(R u105 Z2210 105),Z3120⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u80 Z813 80),(R u24 Z1611 24),(R Z2431 u109 109)⟩,⟨⟨(R u1 Z211 1),Z3551,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1067 u17 17),(R Z1869 u116 116),(R u49 Z2686 49)⟩,⟨⟨Z318,Z3763,Z318,Z318⟩,(R u25 Z1257 25),Z2066,Z2874⟩,⟨⟨Z569,Z3908,Z569,Z569⟩,(R u25 Z1454 25),(R u124 Z2259 124),Z3183⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R u65 Z117 65),(R u65 Z117 65)⟩,Z883,Z1750,(R u80 Z2476 80)⟩,⟨⟨Z251,Z3615,Z251,Z251⟩,Z1120,Z1932,Z2743⟩,⟨⟨Z341,Z3826,Z341,Z341⟩,(R u89 Z1322 89),(R u41 Z2086 41),Z2990⟩,⟨Z622,Z1512,Z2331,Z3248⟩⟩,⟨⟨⟨Z155,Z3434,Z155,Z155⟩,(R Z934 u81 81),Z1784,(R u49 Z2526 49)⟩,⟨⟨Z275,Z3656,Z275,Z275⟩,Z1190,(R Z1975 u118 118),Z2796⟩,⟨⟨(R u80 Z384 80),Z3855,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u89 Z1378 89),(R u105 Z2151 105),(R u124 Z3090 124)⟩,⟨Z688,Z1559,Z2369,Z3280⟩⟩⟩,⟨⟨⟨⟨Z35,Z3314,Z35,Z35⟩,(R Z748 u16 16),Z1593,Z2400⟩,⟨⟨Z185,Z3500,Z185,Z185⟩,Z1017,Z1832,(R u113 Z2616 113)⟩,⟨⟨Z299,Z3712,Z299,Z299⟩,(R u24 Z1214 24),Z2027,Z2829⟩,⟨⟨Z521,Z3885,Z521,Z521⟩,Z1431,Z2223,Z3133⟩⟩,⟨⟨⟨Z87,Z3335,Z87,Z87⟩,(R u80 Z817 80),(R Z1629 u16 16),(R Z2456 u40 40)⟩,⟨⟨(R u65 Z221 65),Z3559,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1072,Z1874,(R u49 Z2693 49)⟩,⟨⟨Z323,Z3769,Z323,Z323⟩,(R u89 Z1273 89),Z2070,(R (R Z2891 u88 88) u116 116)⟩,⟨⟨Z581,Z3915,Z581,Z581⟩,Z1471,(R u124 Z2265 124),(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z908 u17 17),Z1755,(R u49 Z2490 49)⟩,⟨⟨Z258,Z3619,Z258,Z258⟩,(R (R Z1144 u88 88) u118 118),(R Z1946 u40 40),Z2748⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,Z1341,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3017⟩,⟨(R Z644 u9 9),Z1516,Z2338,Z3260⟩⟩,⟨⟨⟨Z160,Z3445,Z160,Z160⟩,(R Z962 u17 17),Z1797,(R u113 Z2557 113)⟩,⟨⟨Z282,Z3671,Z282,Z282⟩,(R Z1196 u88 88),Z1993,Z2803⟩,⟨⟨(R Z402 u88 88),Z3865,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1392,Z2170,(R u124 (R Z3099 u116 116) 124)⟩,⟨(R Z694 u16 16),Z1563,Z2375,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3320,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u80 Z805 80),Z1597,Z2414⟩,⟨⟨Z189,Z3522,Z189,Z189⟩,(R (R Z1038 u88 88) u116 116),(R Z1843 u40 40),Z2635⟩,⟨⟨Z305,Z3733,Z305,Z305⟩,(R u24 Z1218 24),Z2058,Z2833⟩,⟨⟨(R Z538 u9 9),Z3896,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u124 Z1436 124),Z2234,(R (R Z3157 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3340,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u80 Z821 80),Z1712,(R (R Z2460 u16 16) u40 40)⟩,⟨⟨(R u65 Z231 65),Z3581,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1082,(R Z1897 u33 33),(R u113 Z2718 113)⟩,⟨⟨Z330,Z3789,Z330,Z330⟩,(R u25 Z1289 25),Z2074,Z2966⟩,⟨(R Z590 u16 16),(R u89 Z1491 89),Z2271,Z3226⟩⟩,⟨⟨⟨Z141,Z3399,Z141,Z141⟩,Z923,(R Z1762 u97 97),(R u113 Z2506 113)⟩,⟨⟨Z263,Z3637,Z263,Z263⟩,(R u24 Z1156 24),Z1955,Z2754⟩,⟨⟨Z353,Z3843,Z353,Z353⟩,(R u25 Z1353 25),(R u41 Z2126 41),(R u124 Z3031 124)⟩,⟨(R (R Z667 u73 73) u109 109),Z1520,Z2343,Z3266⟩⟩,⟨⟨⟨Z173,Z3454,Z173,Z173⟩,Z970,Z1801,(R u49 Z2577 49)⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,Z1200,(R Z2002 u40 40),Z2809⟩,⟨⟨Z472,Z3870,Z472,Z472⟩,Z1402,(R u41 Z2185 41),(R u124 (R Z3103 u116 116) 124)⟩,⟨(R Z722 u94 94),Z1570,Z2382,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3324,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u80 Z809 80),Z1604,Z2426⟩,⟨⟨(R u1 Z199 1),Z3536,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1042,Z1862,Z2644⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,(R u24 Z1222 24),Z2062,Z2840⟩,⟨⟨(R Z564 u73 73),Z3902,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u124 Z1440 124),(R Z2247 u60 60),Z3176⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u80 Z826 80),Z1727,(R u80 Z2468 80)⟩,⟨⟨(R u65 Z239 65),Z3601,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1094 u81 81),(R (R Z1923 u97 97) u109 109),(R Z2731 u118 118)⟩,⟨⟨Z334,Z3806,Z334,Z334⟩,(R u25 Z1298 25),Z2078,(R u124 Z2985 124)⟩,⟨Z615,Z1504,(R u41 Z2294 41),Z3234⟩⟩,⟨⟨⟨Z150,Z3418,Z150,Z150⟩,Z928,Z1771,Z2522⟩,⟨⟨Z267,Z3649,Z267,Z267⟩,Z1185,(R Z1971 u118 118),Z2790⟩,⟨⟨(R u24 Z365 24),Z3849,(R u24 Z365 24),(R u24 Z365 24)⟩,Z1366,(R u105 Z2145 105),(R u124 Z3035 124)⟩,⟨Z677,Z1553,Z2348,Z3273⟩⟩,⟨⟨⟨Z177,Z3460,Z177,Z177⟩,(R Z986 u81 81),(R Z1815 u97 97),(R u49 Z2589 49)⟩,⟨⟨Z290,Z3697,Z290,Z290⟩,(R u24 Z1206 24),Z2017,Z2818⟩,⟨⟨(R Z484 u9 9),Z3875,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1411,(R u105 Z2198 105),Z3108⟩,⟨Z737,Z1582,Z2387,(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3308 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z742,Z1587,Z2392⟩,⟨⟨Z182,Z3488,Z182,Z182⟩,(R u24 Z1007 24),Z1822,(R u113 Z2613 113)⟩,⟨⟨Z295,Z3706,Z295,Z295⟩,(R u24 Z1211 24),Z2024,Z2823⟩,⟨⟨Z517,Z3882,Z517,Z517⟩,Z1428,(R u105 Z2211 105),Z3121⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3330,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u80 Z814 80),(R u24 Z1615 24),(R Z2434 u109 109)⟩,⟨⟨(R u1 Z212 1),Z3553,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1068 u17 17),(R Z1870 u116 116),(R u49 Z2687 49)⟩,⟨⟨Z319,Z3764,Z319,Z319⟩,(R u25 Z1261 25),Z2067,(R (R (R Z2888 u88 88) u116 116) u118 118)⟩,⟨⟨Z573,Z3909,Z573,Z573⟩,(R u25 Z1459 25),Z2260,Z3184⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R u65 Z118 65),(R u65 Z118 65)⟩,Z895,Z1751,(R u80 Z2477 80)⟩,⟨⟨Z255,Z3616,Z255,Z255⟩,Z1127,Z1933,Z2744⟩,⟨⟨Z342,Z3827,Z342,Z342⟩,(R u89 Z1323 89),(R u41 Z2090 41),(R Z2997 u121 121)⟩,⟨Z633,Z1513,Z2332,Z3255⟩⟩,⟨⟨⟨Z156,Z3436,Z156,Z156⟩,Z936,(R Z1789 u33 33),(R u49 Z2527 49)⟩,⟨⟨Z276,Z3665,Z276,Z276⟩,Z1192,(R Z1976 u118 118),Z2797⟩,⟨⟨(R u80 Z390 80),Z3856,(R u80 Z390 80),(R u80 Z390 80)⟩,(R u89 Z1380 89),(R u105 Z2152 105),(R u124 Z3091 124)⟩,⟨Z690,Z1560,Z2372,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3317,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z749 u16 16),Z1594,Z2401⟩,⟨⟨Z186,Z3506,Z186,Z186⟩,Z1018,(R Z1839 u40 40),(R u113 Z2617 113)⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,(R u24 Z1215 24),Z2028,Z2830⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,(R u124 Z1433 124),Z2228,Z3135⟩⟩,⟨⟨⟨Z88,Z3337,Z88,Z88⟩,(R u80 Z818 80),(R u80 Z1638 80),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R u65 Z225 65),Z3560,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z1875,(R u49 Z2698 49)⟩,⟨⟨Z326,Z3771,Z326,Z326⟩,(R u89 Z1277 89),Z2071,(R (R (R Z2892 u88 88) u116 116) u118 118)⟩,⟨⟨(R Z586 u16 16),Z3916,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1484 89),(R u124 Z2266 124),(R (R Z3208 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,(R u65 Z128 65),(R u65 Z128 65)⟩,Z920,Z1756,(R u49 Z2491 49)⟩,⟨⟨Z260,Z3620,Z260,Z260⟩,(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z1947 u40 40),Z2749⟩,⟨⟨Z348,Z3831,Z348,Z348⟩,(R u25 Z1342 25),Z2117,Z3018⟩,⟨Z646,Z1517,Z2339,Z3261⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,Z967,Z1798,(R u113 Z2558 113)⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,(R Z1197 u88 88),(R Z1998 u40 40),Z2804⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,Z1394,(R u41 Z2173 41),(R u124 (R Z3100 u116 116) 124)⟩,⟨(R Z695 u16 16),Z1567,(R Z2376 u109 109),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3321,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u80 Z806 80),Z1598,Z2415⟩,⟨⟨Z191,Z3524,Z191,Z191⟩,(R Z1039 u116 116),(R Z1844 u40 40),Z2638⟩,⟨⟨Z307,Z3735,Z307,Z307⟩,(R u24 Z1219 24),Z2059,Z2834⟩,⟨⟨Z547,Z3897,Z547,Z547⟩,Z1437,Z2236,Z3158⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3341,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u80 Z822 80),Z1723,(R (R Z2461 u16 16) u40 40)⟩,⟨⟨(R u65 Z232 65),Z3591,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1083,Z1900,(R u113 Z2719 113)⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,(R u25 Z1291 25),Z2075,(R (R Z2970 u57 57) u60 60)⟩,⟨(R Z591 u16 16),(R u89 Z1492 89),(R u41 Z2283 41),Z3227⟩⟩,⟨⟨⟨Z146,Z3412,Z146,Z146⟩,Z924,(R Z1763 u97 97),(R u113 Z2507 113)⟩,⟨⟨Z264,Z3639,Z264,Z264⟩,(R u24 Z1157 24),Z1957,Z2759⟩,⟨⟨Z354,Z3845,Z354,Z354⟩,(R u25 Z1354 25),(R u41 Z2127 41),(R u124 Z3032 124)⟩,⟨(R (R Z670 u73 73) u109 109),Z1521,Z2344,Z3267⟩⟩,⟨⟨⟨Z174,Z3455,Z174,Z174⟩,Z971,Z1808,(R u49 Z2578 49)⟩,⟨⟨Z287,Z3682,Z287,Z287⟩,(R u24 Z1203 24),Z2014,Z2815⟩,⟨⟨Z475,Z3871,Z475,Z475⟩,Z1405,(R u41 Z2186 41),(R u124 (R Z3104 u116 116) 124)⟩,⟨Z724,Z1572,Z2384,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u80 Z810 80),Z1605,Z2427⟩,⟨⟨(R u1 Z201 1),Z3543,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1063 u17 17),(R Z1865 u116 116),Z2647⟩,⟨⟨Z315,Z3760,Z315,Z315⟩,(R u24 Z1223 24),Z2063,(R u24 Z2847 24)⟩,⟨⟨Z565,Z3903,Z565,Z565⟩,Z1441,Z2254,Z3179⟩⟩,⟨⟨⟨Z113,Z3373,Z113,Z113⟩,(R u80 Z827 80),(R Z1736 u33 33),(R u80 Z2470 80)⟩,⟨⟨Z244,Z3602,Z244,Z244⟩,Z1095,Z1924,Z2736⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,(R u89 Z1316 89),Z2080,(R u124 Z2986 124)⟩,⟨Z618,Z1508,(R u41 Z2295 41),Z3235⟩⟩,⟨⟨⟨Z151,Z3424,Z151,Z151⟩,(R Z930 u81 81),Z1772,(R u49 Z2523 49)⟩,⟨⟨Z268,Z3652,Z268,Z268⟩,Z1186,Z1972,Z2792⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3850,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u89 Z1368 89),(R u105 Z2146 105),Z3045⟩,⟨Z678,Z1556,Z2349,Z3274⟩⟩,⟨⟨⟨Z178,Z3462,Z178,Z178⟩,(R Z988 u81 81),(R Z1817 u97 97),(R u49 Z2590 49)⟩,⟨⟨Z291,Z3699,Z291,Z291⟩,(R u24 Z1207 24),Z2019,Z2819⟩,⟨⟨(R Z506 u73 73),Z3878,(R Z506 u73 73),(R Z506 u73 73)⟩,(R Z1416 u60 60),(R u105 Z2199 105),Z3109⟩,⟨Z738,Z1583,Z2388,Z3304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p691977 ok691977)
