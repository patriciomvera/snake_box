import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s698356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902398014) (lf 57349) (lf 57349)) (lf 10551960965571011592206) (lf 106115288719529) (lf 136354006106264)) (node (node (lf 40134926016521) (lf 3408145) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 69823216672815) (lf 6778560549)) (node (node (lf 1171471) (lf 3440961) (lf 1171471) (lf 1171471)) (lf 11068532865973856010252) (lf 15503794375) (lf 62129722466349)) (node (node (lf 1237015) (lf 3195253) (lf 1237015) (lf 1237015)) (lf 483383) (lf 14027432137) (lf 69827109511255))) (node (node (node (lf 78582687194285503361908741) (lf 141304359002353) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8191210140627843104918) (lf 9150449853405433594008) (lf 1024077)) (node (node (lf 92919001391241) (lf 3391773) (lf 92919001391241) (lf 92919001391241)) (lf 57728185999399) (lf 140200551866527) (lf 16577847527)) (node (node (lf 96217938927759) (lf 3539273) (lf 96217938927759) (lf 96217938927759)) (lf 11142328850567594852366) (lf 110514274869385) (lf 16175194347)) (node (node (lf 48929945346069) (lf 3187075) (lf 48929945346069) (lf 48929945346069)) (lf 93091568025198314593222676) (lf 132506252353737) (lf 66528440295481))) (node (node (node (lf 4764803079) (lf 141303956250817) (lf 4764803079) (lf 4764803079)) (lf 1008911880453079192) (lf 16845856939) (lf 17114587295)) (node (node (lf 11476770955) (lf 3506473) (lf 11476770955) (lf 11476770955)) (lf 792726454291169416) (lf 106115691389089) (lf 66527500738633)) (node (node (lf 149534722342924) (lf 3293535) (lf 149534722342924) (lf 149534722342924)) (lf 7010555477762724118670) (lf 1925323) (lf 1974385)) (node (node (lf 119309428007063) (lf 1294366) (lf 119309428007063) (lf 119309428007063)) (lf 3691307031) (lf 7986733143) (lf 2056315))) (node (node (node (lf 13355901063) (lf 3326211) (lf 13355901063) (lf 13355901063)) (lf 125905692598437) (lf 8389107765) (lf 876647)) (node (node (lf 3020038157) (lf 3162419) (lf 3020038157) (lf 3020038157)) (lf 129205167055019) (lf 55531042054213) (lf 16846282987)) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 16040845521) (lf 2007157)) (node (lf 12550660251) (lf 35737953558553) (lf 66526426865737) (lf 8389615677)))) (node (node (node (node (lf 1106053) (lf 140204578824415) (lf 1106053) (lf 1106053)) (lf 88521357615247) (lf 136901614297257) (lf 2056395)) (node (node (lf 84122371432583) (lf 3522833) (lf 84122371432583) (lf 84122371432583)) (lf 100617059377319) (lf 96114251522628260181950494) (lf 15369543845)) (node (node (lf 25839664226311) (lf 3547567) (lf 25839664226311) (lf 25839664226311)) (lf 96768634470564) (lf 126457260597382) (lf 110016824881924623630630988)) (node (node (lf 30238247673863) (lf 3211639) (lf 30238247673863) (lf 30238247673863)) (lf 1532087) (lf 15101206729) (lf 13798732086666477748310))) (node (node (node (lf 13221568645) (lf 141304358969569) (lf 13221568645) (lf 13221568645)) (lf 88521357598865) (lf 4094124075) (lf 69825498701855)) (node (node (lf 6198790635083801870468) (lf 3490079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112224777) (lf 140200551768223) (lf 16577781927)) (node (node (lf 10671480971) (lf 3391821) (lf 10671480971) (lf 10671480971)) (lf 131403519221931) (lf 936859236700815496) (lf 132507192058031)) (node (node (lf 48932092846101) (lf 3309947) (lf 48932092846101) (lf 48932092846101)) (lf 12148056213) (lf 22683500628) (lf 13872496543863466033208))) (node (node (node (lf 2617434119) (lf 9482770506747171700928) (lf 2617434119) (lf 2617434119)) (lf 29140078370853) (lf 4362575931) (lf 141302345490649)) (node (node (lf 11476885643) (lf 3309867) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 141300197695665) (lf 66528037642281)) (node (node (lf 97316511015053) (lf 3440993) (lf 97316511015053) (lf 97316511015053)) (lf 8781505959783715618958) (lf 7315497029) (lf 1657386792662171752)) (node (node (lf 7969714099905612644488) (lf 1572928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308727) (lf 7986667543) (lf 1702428837122228282))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (lf 99517413499013) (lf 35738356244511) (lf 1925351)) (node (node (lf 95117487743115) (lf 3326259) (lf 95117487743115) (lf 95117487743115)) (lf 1053944578930204810) (lf 125907840344261) (lf 15772246187)) (node (node (lf 1677893637) (lf 3260781) (lf 1677893637) (lf 1677893637)) (lf 132504104607917) (lf 13624729743) (lf 66528305913909)) (node (lf 4093812749) (lf 66524279136281) (lf 53332287234073) (lf 141304224768245)))) (node (node (node (node (lf 1089541) (lf 140204310257855) (lf 1089541) (lf 1089541)) (lf 105014032031895) (lf 136902151184565) (lf 6510256205)) (node (node (lf 110511187370119) (lf 3211543) (lf 110511187370119) (lf 110511187370119)) (lf 127004935774343) (lf 106115691372719) (lf 7986815079)) (node (node (lf 9961448974183116652550) (lf 3342661) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1433647) (lf 57730333745161) (lf 62129856929839)) (node (node (lf 10256777044239291965446) (lf 3342711) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 3825639461) (lf 15101206673) (lf 140204444672183))) (node (node (node (lf 11074183301) (lf 141304358772929) (lf 11074183301) (lf 11074183301)) (lf 123705863954577) (lf 4228341787) (lf 1843423)) (node (node (lf 1812045835) (lf 3309861) (lf 1812045835) (lf 1812045835)) (lf 10920940896786378440712) (lf 1581121) (lf 62129454243913)) (node (node (lf 11745222791) (lf 3227987) (lf 11745222791) (lf 11745222791)) (lf 105015105904807) (lf 1663051) (lf 17114718443)) (node (node (lf 10330573028832560988168) (lf 3359103) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1499191) (lf 958549) (lf 136905775554777))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 55528894308389) (lf 8389107771) (lf 1153045214564909264)) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (lf 32438747488267) (lf 1153027620231119008) (lf 7449976939)) (node (node (lf 97316510998665) (lf 3539297) (lf 97316510998665) (lf 97316510998665)) (lf 97318524526737) (lf 114362968260804) (lf 141303419363537)) (node (node (lf 7969822190145161560200) (lf 1966192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819292327) (lf 66526963769431) (lf 16980599019))) (node (node (node (lf 40133852209159) (lf 3424519) (lf 40133852209159) (lf 40133852209159)) (lf 1026919682362613892) (lf 69823350956087) (lf 7852597349)) (node (node (lf 112709673787525) (lf 3178809) (lf 112709673787525) (lf 112709673787525)) (lf 59926403964941) (lf 125358017413317) (lf 62129722712109)) (node (node (lf 46732801155093) (lf 3375473) (lf 46732801155093) (lf 46732801155093)) (lf 132503030800529) (lf 16040845511) (lf 139104933028021)) (node (lf 1279055281267048460) (lf 31339638497305) (lf 103972048106303450790821912) (lf 16980590836)))) (node (node (node (node (lf 2483134469) (lf 9445881521099197104318) (lf 2483134469) (lf 2483134469)) (lf 122606218043535) (lf 106115288604825) (lf 794701)) (node (node (lf 110510650499205) (lf 3473689) (lf 110510650499205) (lf 110510650499205)) (lf 1035927981128999046) (lf 140200686117039) (lf 7449927751)) (node (node (lf 9731956875) (lf 3342663) (lf 9731956875) (lf 9731956875)) (lf 61027123585039) (lf 99135754527523827993837576) (lf 69826438324271)) (node (node (lf 100065759912070) (lf 3449251) (lf 100065759912070) (lf 100065759912070)) (lf 4094074901) (lf 114912724066449) (lf 136356019617974))) (node (node (node (lf 1105927) (lf 141304224686305) (lf 1105927) (lf 1105927)) (lf 123708011454617) (lf 12819325099) (lf 15101321375)) (node (node (lf 2885902347) (lf 3309863) (lf 2885902347) (lf 2885902347)) (lf 101716705222823) (lf 1441187619047702584) (lf 57731273269289)) (node (node (lf 9346855575561) (lf 3539287) (lf 9346855575561) (lf 9346855575561)) (lf 131403384971407) (lf 1679563) (lf 140203773452463)) (node (node (lf 119307280507029) (lf 3506559) (lf 119307280507029) (lf 119307280507029)) (lf 7986421815) (lf 5973401671) (lf 1153058410315284664))) (node (node (node (lf 10134610055) (lf 3260675) (lf 10134610055) (lf 10134610055)) (lf 10773348927599102173188) (lf 68723839311917) (lf 9445746397715736690848)) (node (node (lf 3020005387) (lf 3440943) (lf 3020005387) (lf 3020005387)) (lf 102816082665643) (lf 1613893) (lf 7449960491)) (node (node (lf 114910844559497) (lf 3260771) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849705) (lf 114362968211596) (lf 140753663541424)) (node (lf 32437673615371) (lf 16577388695) (lf 66526426882073) (lf 2072701))) (node (node (node (lf 22541666164741) (lf 3211535) (lf 22541666164741) (lf 22541666164741)) (lf 25841275035655) (lf 34638576082975) (lf 7315693637)) (node (node (lf 918813498284261508) (lf 3326271) (lf 918813498284261508) (lf 918813498284261508)) (lf 59927477723149) (lf 1630279) (lf 62129722662989)) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (lf 8855301943827497320592) (lf 1071971074081079438) (lf 136355885383860)) (node (lf 52228882882575) (lf 66524816023593) (lf 136903761928345) (lf 69826975227967))))) (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 90117) (lf 90117)) (lf 10551960982613777399830) (lf 106115288719513) (lf 1827019)) (node (node (lf 40134926082057) (lf 3440913) (lf 40134926082057) (lf 40134926082057)) (lf 56628003266567) (lf 69823216672799) (lf 107598678076773038304034852)) (node (node (lf 17043571204107) (lf 3473729) (lf 17043571204107) (lf 17043571204107)) (lf 97318390292621) (lf 13490512007) (lf 68726792429613)) (node (node (lf 17044108140551) (lf 3277173) (lf 17044108140551) (lf 17044108140551)) (lf 168229171806260) (lf 15101206733) (lf 69827109511223))) (node (node (node (lf 9463472261) (lf 141304359002337) (lf 9463472261) (lf 9463472261)) (lf 8191210140627843104910) (lf 9150418326558640242840) (lf 1826911)) (node (node (lf 110511187435657) (lf 3522845) (lf 110511187435657) (lf 110511187435657)) (lf 57727112241161) (lf 105015642808479) (lf 16040911047)) (node (node (lf 10671497359) (lf 3244363) (lf 10671497359) (lf 10671497359)) (lf 11142328850567594819598) (lf 119310502125705) (lf 132507192090799)) (node (node (lf 31337759301641) (lf 3219847) (lf 31337759301641) (lf 31337759301641)) (lf 12416622757) (lf 123709085524113) (lf 66527500640313))) (node (node (node (lf 1543626759) (lf 141303956119745) (lf 1543626759) (lf 1543626759)) (lf 1008911880453079184) (lf 16845856923) (lf 1843297)) (node (node (lf 13624254603) (lf 3522857) (lf 13624254603) (lf 13624254603)) (lf 828755251310133384) (lf 106115691323553) (lf 66527500738601)) (node (node (lf 149534722342920) (lf 3318163) (lf 149534722342920) (lf 149534722342920)) (lf 8781505959783715651750) (lf 1663115) (lf 62129856946281)) (node (node (lf 88520954912905) (lf 1376296) (lf 88520954912905) (lf 88520954912905)) (lf 7986405415) (lf 6376054807) (lf 69827377979499))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (lf 99517145063557) (lf 8389107757) (lf 194620672491620)) (node (node (lf 5167521805) (lf 3195187) (lf 5167521805) (lf 5167521805)) (lf 129204361715851) (lf 46734412128261) (lf 16040943787)) (node (node (lf 7674638256168252850312) (lf 3391851) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 16040730767) (lf 68727597867109)) (node (lf 221205) (lf 66524816023607) (lf 48933972287513) (lf 8389566573)))) (node (node (node (node (lf 1138821) (lf 140204578824383) (lf 1138821) (lf 1138821)) (lf 122606352326807) (lf 136901614297241) (lf 1663131)) (node (node (lf 92918464454791) (lf 3178773) (lf 92918464454791) (lf 92918464454791)) (lf 96218610196615) (lf 106115691405487) (lf 134155788124324)) (node (node (lf 25840603766799) (lf 3178821) (lf 25840603766799) (lf 25840603766799)) (lf 96768634470540) (lf 1646665) (lf 110016824868412175078228012)) (node (node (lf 47830836371463) (lf 3252619) (lf 47830836371463) (lf 47830836371463)) (lf 12483739828) (lf 16174948553) (lf 13798705064517816729654))) (node (node (node (lf 10000375941) (lf 141304358969537) (lf 10000375941) (lf 10000375941)) (lf 106113677910169) (lf 4094124059) (lf 69825364418591)) (node (node (lf 7379382255801213173892) (lf 3522847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920724715757726105608) (lf 9371810785588751548590) (lf 15503777959)) (node (node (lf 11745222795) (lf 3539277) (lf 11745222795) (lf 11745222795)) (lf 97318524477583) (lf 972888033719779464) (lf 17114734831)) (node (node (lf 10330428896601853558792) (lf 3342715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16443154597) (lf 729173) (lf 113643491687329514818043960))) (node (node (node (lf 4764917767) (lf 9482770506747171569856) (lf 4764917767) (lf 4764917767)) (lf 24741763391493) (lf 68723839311931) (lf 141302345441489)) (node (node (lf 13624369291) (lf 3326251) (lf 13624369291) (lf 13624369291)) (lf 32438747504683) (lf 141300197695649) (lf 62129453998121)) (node (node (lf 88520417992841) (lf 3473761) (lf 88520417992841) (lf 88520417992841)) (lf 8781505959233624260750) (lf 12249124496039062568972) (lf 202317723713644)) (node (node (lf 7969822190145161576596) (lf 1638472) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639143) (lf 103367511432038939215052822) (lf 140204713140459))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (lf 125906229502117) (lf 69823350956091) (lf 15705358564)) (node (node (lf 112709673787531) (lf 3473717) (lf 112709673787531) (lf 112709673787531)) (lf 1053944579064422538) (lf 112713432342661) (lf 1126030764498567338)) (node (node (lf 3556974613) (lf 3309933) (lf 3556974613) (lf 3556974613)) (lf 132503030833297) (lf 16040845515) (lf 13724918087123332661300)) (node (lf 172045) (lf 35737953542185) (lf 66526963769369) (lf 140754468946164)))) (node (node (node (node (lf 872488965) (lf 9445881521099734106334) (lf 872488965) (lf 872488965)) (lf 122606218076311) (lf 101716973658265) (lf 8389402709)) (node (node (lf 110512261111943) (lf 3277079) (lf 110512261111943) (lf 110512261111943)) (lf 100617059360903) (lf 106115691372703) (lf 7047274567)) (node (node (lf 9961448981879698046982) (lf 3211591) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 25841409253391) (lf 12101532535098123534404) (lf 69826572574823)) (node (node (lf 87421443301511) (lf 3375481) (lf 87421443301511) (lf 87421443301511)) (lf 3825639445) (lf 16174948497) (lf 136905775440055))) (node (node (node (lf 13221666949) (lf 141304224751857) (lf 13221666949) (lf 13221666949)) (lf 123708011454623) (lf 3959775259) (lf 17114603743)) (node (node (lf 2885787659) (lf 3326245) (lf 2885787659) (lf 2885787659)) (lf 10920940896786378424328) (lf 35738356260921) (lf 62129454243881)) (node (node (lf 11745353871) (lf 3277139) (lf 11745353871) (lf 11745353871)) (lf 96218744414351) (lf 58829040082955) (lf 140203773485231)) (node (node (lf 10330573028832560971784) (lf 3383707) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 4228325431) (lf 696341) (lf 136905775554745))) (node (node (node (lf 10134560903) (lf 3195139) (lf 10134560903) (lf 10134560903)) (lf 55528088969221) (lf 35738221977645) (lf 1013431976446263456)) (node (node (lf 1140957195) (lf 3506477) (lf 1140957195) (lf 1140957195)) (lf 58827026554891) (lf 1153027620231053472) (lf 8255283307)) (node (node (lf 97317584773261) (lf 3162467) (lf 97317584773261) (lf 97317584773261)) (lf 132503030849709) (lf 936861435992506508) (lf 141303419363505)) (node (node (lf 1269787) (lf 2031736) (lf 1269787) (lf 1269787)) (lf 12819292311) (lf 53332287348761) (lf 139105067163835))) (node (node (node (lf 13745036271621) (lf 3178761) (lf 13745036271621) (lf 13745036271621)) (lf 1026919682631049348) (lf 35738356146207) (lf 7047258181)) (node (node (lf 112711552868493) (lf 3277113) (lf 112711552868493) (lf 112711552868493)) (lf 33538124849165) (lf 112163609419908) (lf 68726792478765)) (node (node (lf 3556941829) (lf 3408241) (lf 3556941829) (lf 3556941829)) (lf 132504104607889) (lf 16040648847) (lf 136905641205941)) (node (lf 1302559) (lf 66524279119913) (lf 136904298930377) (lf 17181942004)))) (node (node (node (node (lf 4630618117) (lf 9445881518900173848766) (lf 4630618117) (lf 4630618117)) (lf 122608365592727) (lf 136902151184553) (lf 1024097)) (node (node (lf 92919001325701) (lf 3490073) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981531652230) (lf 140200686117023) (lf 7449927719)) (node (node (lf 87420906365063) (lf 3424585) (lf 87420906365063) (lf 87420906365063)) (lf 11142112669538808283150) (lf 12101532535098123534344) (lf 69826438291503)) (node (node (lf 100066162565254) (lf 3473785) (lf 100066162565254) (lf 100066162565254)) (lf 7852236853) (lf 132506252353741) (lf 139654554501302))) (node (node (node (lf 1006706695) (lf 141304224686273) (lf 1006706695) (lf 1006706695)) (lf 123708011454609) (lf 12819325083) (lf 140202833862815)) (node (node (lf 80396297311661228071944203) (lf 3326247) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 97318121824393) (lf 175926223028284) (lf 66528037642341)) (node (node (lf 1224988445433233416) (lf 3277145) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 105015105872015) (lf 15772262603) (lf 16040911023)) (node (node (lf 119307817394327) (lf 3539327) (lf 119307817394327) (lf 119307817394327)) (lf 4228309031) (lf 7986683991) (lf 1121531563521802424))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370608644) (lf 8389140541) (lf 1153045214162190496)) (node (node (lf 1140957189) (lf 3457327) (lf 1140957189) (lf 1140957189)) (lf 96218878664843) (lf 46734412161093) (lf 8255266859)) (node (node (lf 6493974569610265067656) (lf 3309923) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 16040730827) (lf 132507124760752)) (node (lf 1270046982769172490) (lf 9076653869361651826838) (lf 53332287332425) (lf 8389615733))) (node (node (node (lf 40133852209157) (lf 3244303) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 69823216705583) (lf 7315693605)) (node (node (lf 918828891648401546) (lf 3350935) (lf 918828891648401546) (lf 918828891648401546)) (lf 11068316684945203691532) (lf 56629748359175) (lf 62129722662957)) (node (node (lf 10201768068) (lf 3506545) (lf 10201768068) (lf 10201768068)) (lf 8855301943827363070096) (lf 1071978771065159822) (lf 138554908639412)) (node (lf 52231030431767) (lf 66524816023577) (lf 136354476007624) (lf 69826438225983))))) (node (node (node (node (node (lf 90119) (lf 14093884494345342271550) (lf 90119) (lf 90119)) (lf 10551960982613777399822) (lf 136902151184567) (lf 2056415)) (node (node (lf 79791760605864921497911300) (lf 3457297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10847144912192706764806) (lf 69823216607263) (lf 16443547845)) (node (node (lf 25839664226315) (lf 3506497) (lf 25839664226315) (lf 25839664226315)) (lf 95119232770189) (lf 127007083520135) (lf 59930162339885)) (node (node (lf 30238650343447) (lf 3309941) (lf 30238650343447) (lf 30238650343447)) (lf 1499317) (lf 16174948557) (lf 66528440148023))) (node (node (node (lf 10000343173) (lf 141304359002305) (lf 10000343173) (lf 10000343173)) (lf 8191210140627843072142) (lf 1531963) (lf 69825498701911)) (node (node (lf 110512261177481) (lf 3359007) (lf 110512261177481) (lf 110512261177481)) (lf 31338833158153) (lf 140200551833775) (lf 16040911015)) (node (node (lf 11745239183) (lf 3293515) (lf 11745239183) (lf 11745239183)) (lf 91277957943849737030778894) (lf 972891882211819716) (lf 140203907735783)) (node (node (lf 48929945346057) (lf 3244411) (lf 48929945346057) (lf 48929945346057)) (lf 12416622741) (lf 132506252353681) (lf 13872496543863466164312))) (node (node (node (lf 2617368583) (lf 141303419248833) (lf 2617368583) (lf 2617368583)) (lf 1008911880453030032) (lf 1126004372998013082) (lf 6510338137)) (node (node (lf 10403045515) (lf 3244331) (lf 10403045515) (lf 10403045515)) (lf 828759099802173576) (lf 141300197744817) (lf 57731139051561)) (node (node (lf 149534722326536) (lf 3375457) (lf 149534722326536) (lf 149534722326536)) (lf 8781442908838841073806) (lf 15772246155) (lf 1657386792662171752)) (node (node (lf 119307817394313) (lf 1409068) (lf 119307817394313) (lf 119307817394313)) (lf 7986405399) (lf 7986667591) (lf 69827377979451))) (node (node (node (lf 7305658333200028598407) (lf 3391749) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229469349) (lf 1564735) (lf 1892581)) (node (node (lf 42334217707533) (lf 3277107) (lf 42334217707533) (lf 42334217707533)) (lf 837765199746654346) (lf 11953940565911115726917) (lf 16846250187)) (node (node (lf 7674638256168252833928) (lf 3178861) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 14966939847) (lf 68727597867093)) (node (lf 221197) (lf 31339772715033) (lf 66526426865689) (lf 8389566525)))) (node (node (node (node (lf 1138823) (lf 140204578693311) (lf 1138823) (lf 1138823)) (lf 122608365609119) (lf 106115288703145) (lf 2056347)) (node (node (lf 110510650499207) (lf 3293461) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 106115691405471) (lf 1892455)) (node (node (lf 25840603750411) (lf 3260741) (lf 25840603750411) (lf 25840603750411)) (lf 95119165653132) (lf 57729259986953) (lf 1957999)) (node (node (lf 47832447049751) (lf 3277175) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 14027399313) (lf 13798732086115580952630))) (node (node (node (lf 11074117765) (lf 141304358904033) (lf 11074117765) (lf 11074117765)) (lf 123705863954585) (lf 8254890043) (lf 1576329145255452758)) (node (node (lf 1138699) (lf 3178789) (lf 1138699) (lf 1138699)) (lf 10920940896786378440740) (lf 9371810785588751548574) (lf 1108016365720617126)) (node (node (lf 96217938911367) (lf 3162451) (lf 96217938911367) (lf 96217938911367)) (lf 131403519221927) (lf 972891882211819656) (lf 140203907735727)) (node (node (lf 10330573011789929414664) (lf 3391869) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16443154581) (lf 5973385285) (lf 13872496543862660726840))) (node (node (node (lf 4765048839) (lf 9482770504547611443392) (lf 4765048839) (lf 4765048839)) (lf 55528357437477) (lf 4094124077) (lf 123709622460577)) (node (node (lf 13624500363) (lf 3391789) (lf 13624500363) (lf 13624500363)) (lf 25841543503883) (lf 869299194036617376) (lf 66527500509225)) (node (node (lf 97317584773263) (lf 3490145) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526761) (lf 112713566560397) (lf 202317723713640)) (node (node (lf 7969822186296669536392) (lf 1671244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639127) (lf 1777753) (lf 17114833147))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 40133315338247) (lf 40133315338247)) (lf 125905692565637) (lf 35738356211759) (lf 1876069)) (node (node (lf 112711552835723) (lf 3424567) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 125907571875973) (lf 68727060930667)) (node (node (lf 5704458261) (lf 3244399) (lf 5704458261) (lf 5704458261)) (lf 106114751733905) (lf 14966939791) (lf 13724936101521842143284)) (node (lf 499733) (lf 35737953542169) (lf 66526426767385) (lf 140754468946164)))) (node (node (node (node (lf 2483101701) (lf 9445881521099734106302) (lf 2483101701) (lf 2483101701)) (lf 105014032031887) (lf 136901614280873) (lf 794709)) (node (node (lf 84122371432581) (lf 3293463) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 140200686117047) (lf 7047274535)) (node (node (lf 87420906365067) (lf 3260743) (lf 87420906365067) (lf 87420906365067)) (lf 61027123585063) (lf 12101460469257547055112) (lf 62129856897071)) (node (node (lf 100615985504407) (lf 3408249) (lf 100615985504407) (lf 100615985504407)) (lf 7852204085) (lf 123709085556937) (lf 139654621749478))) (node (node (node (lf 13221798021) (lf 141304224751841) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 8254873643) (lf 15101321375)) (node (node (lf 1812062219) (lf 3211559) (lf 1812062219) (lf 1812062219)) (lf 101716168335525) (lf 1441187619047702584) (lf 66527500755017)) (node (node (lf 6420178585566483398790) (lf 3293523) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 131403384971431) (lf 181424519471114) (lf 16040943791)) (node (node (lf 84122774184073) (lf 3441023) (lf 84122774184073) (lf 84122774184073)) (lf 3825655847) (lf 7852433477) (lf 141303956283609))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 55528894341157) (lf 4362575925) (lf 1153045214564909216)) (node (node (lf 24740152582155) (lf 3522861) (lf 24740152582155) (lf 24740152582155)) (lf 10994736881380184383498) (lf 9445602264933327044768) (lf 7315742763)) (node (node (lf 114909770817677) (lf 3195235) (lf 114909770817677) (lf 114909770817677)) (lf 106114751783081) (lf 114362968260748) (lf 141303419117745)) (node (node (lf 2080595979) (lf 2064508) (lf 2080595979) (lf 2080595979)) (lf 16577454263) (lf 66526426882121) (lf 16980598971))) (node (node (node (lf 22541129293829) (lf 3326217) (lf 22541129293829) (lf 22541129293829)) (lf 1368103) (lf 69823350956079) (lf 7047258149)) (node (node (lf 112711552835717) (lf 3506491) (lf 112711552835717) (lf 112711552835717)) (lf 59927477723173) (lf 125357748953220) (lf 59930564993069)) (node (node (lf 5704425477) (lf 3441009) (lf 5704425477) (lf 5704425477)) (lf 7084346957107568115856) (lf 1071978771065159878) (lf 139104664461493)) (node (lf 52228882915351) (lf 66524279119897) (lf 123709622395033) (lf 2089087)))) (node (node (node (node (lf 2483200005) (lf 9408965512754617893054) (lf 2483200005) (lf 2483200005)) (lf 7010483411371519295630) (lf 136902151184537) (lf 696397)) (node (node (lf 110511187370117) (lf 3522841) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 105015911243935) (lf 7986798631)) (node (node (lf 96216999387271) (lf 3457353) (lf 96216999387271) (lf 96216999387271)) (lf 11142328850567594852390) (lf 12101532535098123517960) (lf 13503584176538450182190)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 3557072917) (lf 123709085556881) (lf 2039929))) (node (node (node (lf 1543577607) (lf 141304224555201) (lf 1543577607) (lf 1543577607)) (lf 864779649745617040) (lf 16845889723) (lf 2089183)) (node (node (lf 9597722763) (lf 3424553) (lf 9597722763) (lf 9597722763)) (lf 6789194545579406164104) (lf 175926223028280) (lf 62129454227529)) (node (node (lf 1224988445433233416) (lf 3342681) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 131404458746023) (lf 13758980235) (lf 17114718383)) (node (node (lf 101715094462601) (lf 1179664) (lf 101715094462601) (lf 101715094462601)) (lf 4228309015) (lf 5973401623) (lf 1153058410315055288))) (node (node (node (lf 13355835527) (lf 3293443) (lf 13355835527) (lf 13355835527)) (lf 99517413531813) (lf 4094074925) (lf 843877)) (node (node (lf 24740152582149) (lf 3506479) (lf 24740152582149) (lf 24740152582149)) (lf 129204361732267) (lf 55530505183301) (lf 7181262891)) (node (node (lf 7674566190327676371080) (lf 3342691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607919) (lf 14027415695) (lf 1153054011731607728)) (node (lf 102815008776331) (lf 1515577) (lf 66526963769429) (lf 8389615725))) (node (node (node (lf 22541666230281) (lf 3293455) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546759) (lf 69823216705567) (lf 7852564549)) (node (node (lf 918828891447050372) (lf 3375425) (lf 918828891447050372) (lf 918828891447050372)) (lf 11068532857727317475340) (lf 1468229559387750471) (lf 68727060930637)) (node (node (lf 12080840853) (lf 3539313) (lf 12080840853) (lf 12080840853)) (lf 450613) (lf 1071978771065127054) (lf 2023543)) (node (lf 52231030431759) (lf 66524279021593) (lf 123159866572952) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 141837671120900) (lf 141304358756543) (lf 141837671120900) (lf 141837671120900)) (lf 10551960982613777367054) (lf 101717107875993) (lf 1826971)) (node (node (lf 79791760605869319544422404) (lf 3490065) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 10847144912193109417990) (lf 96114251527134608856891438) (lf 16443547813)) (node (node (lf 17043571204103) (lf 3522881) (lf 17043571204103) (lf 17043571204103)) (lf 792728653582860428) (lf 15503777927) (lf 68726792233005)) (node (node (lf 47830836387863) (lf 3342709) (lf 47830836387863) (lf 47830836387863)) (lf 1532085) (lf 14027432081) (lf 69826975031351))) (node (node (node (lf 11074084997) (lf 141304358969585) (lf 11074084997) (lf 11074084997)) (lf 8191210140077751713934) (lf 4228358203) (lf 53332690001951)) (node (node (lf 110512261243017) (lf 3473695) (lf 110512261243017) (lf 110512261243017)) (lf 57728185999397) (lf 140200551833759) (lf 16577781959)) (node (node (lf 96217938911371) (lf 3342667) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510351) (lf 7969930299079227113608) (lf 16175194343)) (node (node (lf 48932092846103) (lf 3277179) (lf 48932092846103) (lf 48932092846103)) (lf 16443187381) (lf 712789) (lf 13872496543863466164280))) (node (node (node (lf 4764852231) (lf 9482770506747171700960) (lf 4764852231) (lf 4764852231)) (lf 1351717) (lf 35738222026797) (lf 193520556818520)) (node (node (lf 11476787339) (lf 3260715) (lf 11476787339) (lf 11476787339)) (lf 828759099802157192) (lf 106115288670369) (lf 66528037642313)) (node (node (lf 88520417992845) (lf 3408225) (lf 88520417992845) (lf 88520417992845)) (lf 8781505959783715651726) (lf 1679437) (lf 1657386792662171752)) (node (node (lf 6789122479188201341064) (lf 1425454) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407757334) (lf 5839052823) (lf 1702429936701104234))) (node (node (node (lf 1122313) (lf 3424517) (lf 1122313) (lf 1122313)) (lf 125905424130181) (lf 35738356244527) (lf 1925349)) (node (node (lf 5167751181) (lf 3309875) (lf 5167751181) (lf 5167751181)) (lf 1053944579064430763) (lf 11953940565911115702276) (lf 16846250155)) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 16040681671) (lf 68727597867061)) (node (lf 499739) (lf 66524279136297) (lf 66526963769417) (lf 14020088513050675347516)))) (node (node (node (node (lf 9262121092) (lf 140204310388927) (lf 9262121092) (lf 9262121092)) (lf 87421577519247) (lf 106115288703129) (lf 137453853294746)) (node (node (lf 92919001325703) (lf 3326229) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 140200686117051) (lf 7449944167)) (node (node (lf 25840603750407) (lf 3293509) (lf 25840603750407) (lf 25840603750407)) (lf 96768634421388) (lf 57730333745221) (lf 69826572574827)) (node (node (lf 10256777044238889312262) (lf 3309943) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 4094107701) (lf 16175079633) (lf 140204444672231))) (node (node (node (lf 13221601413) (lf 141304358904001) (lf 13221601413) (lf 13221601413)) (lf 106113677910161) (lf 4228341803) (lf 1576329145188270110)) (node (node (lf 1006739467) (lf 3260709) (lf 1006739467) (lf 1006739467)) (lf 10920940888539839889416) (lf 9371806279240076607646) (lf 66528037642343)) (node (node (lf 10671480967) (lf 3195219) (lf 10671480967) (lf 10671480967)) (lf 131404458762415) (lf 972891882211803272) (lf 16175194287)) (node (node (lf 10330573028832560988180) (lf 3416479) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1098979476296204436) (lf 696389) (lf 13872496542763149099064))) (node (node (node (lf 79187223900077411688054791) (lf 3162371) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 29139809902597) (lf 68723570860077) (lf 141302345441441)) (node (node (lf 7453250302387237781643) (lf 3440941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827026571307) (lf 1153027620231119024) (lf 1925227)) (node (node (lf 88520417976457) (lf 3514795) (lf 88520417976457) (lf 88520417976457)) (lf 106114751783085) (lf 114912724033677) (lf 202317723697256)) (node (node (lf 7969822190145161576584) (lf 1835104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16577405111) (lf 53332287348809) (lf 140204713140411))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 22541666164743) (lf 22541666164743)) (lf 1026915284316102788) (lf 35738356211743) (lf 7315726437)) (node (node (lf 95117487743109) (lf 3473719) (lf 95117487743109) (lf 95117487743109)) (lf 59926403964965) (lf 125907840311429) (lf 62129722712141)) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 16040681615) (lf 139104933028069)) (node (lf 499725) (lf 66524816023605) (lf 103971162662587912732344344) (lf 17181942010)))) (node (node (node (node (lf 1409392645) (lf 9445881521099733975230) (lf 1409392645) (lf 1409392645)) (lf 105014031999119) (lf 136901614280857) (lf 8389402701)) (node (node (lf 92918464454789) (lf 3424537) (lf 92918464454789) (lf 92918464454789)) (lf 127005338427527) (lf 106115691307167) (lf 7986864231)) (node (node (lf 96216999387275) (lf 3293511) (lf 96216999387275) (lf 96216999387275)) (lf 61026049777679) (lf 12101532526851584983048) (lf 69826572574767)) (node (node (lf 100615985488007) (lf 3424633) (lf 100615985488007) (lf 100615985488007)) (lf 4094074917) (lf 132505178579145) (lf 139654621749430))) (node (node (node (lf 7231862348606289805445) (lf 141304224751809) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863905425) (lf 94905178124558541550600218) (lf 17114603743)) (node (node (lf 2885804043) (lf 3260711) (lf 2885804043) (lf 2885804043)) (lf 92919941079177) (lf 1441187619047702584) (lf 66527500754985)) (node (node (lf 1187857) (lf 3342675) (lf 1187857) (lf 1187857)) (lf 131404458746027) (lf 181426532737034) (lf 17114718439)) (node (node (lf 101715094462613) (lf 3473791) (lf 101715094462613) (lf 101715094462613)) (lf 3825655831) (lf 5704818709) (lf 136905641107641))) (node (node (node (lf 13355786375) (lf 3227907) (lf 13355786375) (lf 13355786375)) (lf 10773348927599370633253) (lf 4362575917) (lf 1153045214564843680)) (node (node (lf 42332338626571) (lf 3359023) (lf 42332338626571) (lf 42332338626571)) (lf 10994736881380318601226) (lf 1153027619828400288) (lf 7449960523)) (node (node (lf 97317584773257) (lf 3228003) (lf 97317584773257) (lf 97317584773257)) (lf 97318524493969) (lf 112713499443340) (lf 140753663541456)) (node (node (lf 3959676955) (lf 2080894) (lf 3959676955) (lf 3959676955)) (lf 16577388711) (lf 48934106505241) (lf 17114816699))) (node (node (node (lf 40133315338245) (lf 3358987) (lf 40133315338245) (lf 40133315338245)) (lf 30239724216359) (lf 69823350956063) (lf 7852630117)) (node (node (lf 774698310208405636) (lf 3211583) (lf 774698310208405636) (lf 774698310208405636)) (lf 59926403915789) (lf 125358017388676) (lf 68727060930661)) (node (node (lf 10182981059645284720644) (lf 3457393) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 8855234388183685070992) (lf 999913480043151502) (lf 138555110105268)) (node (lf 34636696838159) (lf 35737953443865) (lf 136904298930329) (lf 69826975227999)))) (node (node (node (node (lf 4630814725) (lf 141304359002361) (lf 4630814725) (lf 4630814725)) (lf 8191075032088930599054) (lf 136901614182553) (lf 1024085)) (node (node (lf 110512261111941) (lf 3293467) (lf 110512261111941) (lf 110512261111941)) (lf 57727112241189) (lf 140200551866543) (lf 6912794663)) (node (node (lf 9731956871) (lf 3490121) (lf 9731956871) (lf 9731956871)) (lf 11142328842320922066958) (lf 119310502125765) (lf 140203907735787)) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (lf 7852171301) (lf 132505178579089) (lf 66528440295513))) (node (node (node (lf 2617319431) (lf 141303956250849) (lf 2617319431) (lf 2617319431)) (lf 1008894837821472912) (lf 12550758555) (lf 1826975)) (node (node (lf 10403029131) (lf 3457321) (lf 10403029131) (lf 10403029131)) (lf 828759099802173604) (lf 175926223011896) (lf 62129454227497)) (node (node (lf 1224988445433233416) (lf 3244383) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 131403384938639) (lf 15772262603) (lf 9372026984762366017710)) (node (node (lf 119307280507017) (lf 1245208) (lf 119307280507017) (lf 119307280507017)) (lf 7986470967) (lf 6376054855) (lf 1153058410180837560))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (lf 95119098552453) (lf 68723570810925) (lf 876645)) (node (node (lf 42332338626565) (lf 3522863) (lf 42332338626565) (lf 42332338626565)) (lf 102816082649227) (lf 42336097181701) (lf 109412288176133265261412394)) (node (node (lf 7674638247921714299016) (lf 3424613) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 16040730823) (lf 140753663295664)) (node (lf 10671579275) (lf 35737953558569) (lf 53332287332377) (lf 68727732019261))) (node (node (node (lf 40133852274697) (lf 3375377) (lf 40133852274697) (lf 40133852274697)) (lf 30239724199943) (lf 34638307647519) (lf 7852564517)) (node (node (lf 918828891648401540) (lf 3408193) (lf 918828891648401540) (lf 918828891648401540)) (lf 11068532865973856059404) (lf 1468229559387742214) (lf 68727060930605)) (node (node (lf 12080816260) (lf 3178869) (lf 12080816260) (lf 12080816260)) (lf 483381) (lf 1071978770662473870) (lf 69827109511271)) (node (lf 10551816850382935736334) (lf 94300641405253634983526424) (lf 136354476007576) (lf 14093884496544902529086))))))
set_option maxRecDepth 524288 in
private def p698356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe141c483c905120baa1a2c345138d2cce23a8b2e96631efc4e94b2f8bda06cc52884bc86970d2c4e349598d5a19aa42dc85b12b12cb6560820496570644594c5a91122268c4974acf8cc62b3c0034b2789722b0c5904b2588ea2a2245dc5ed0d82147242fc3ab04e1217642f851510ba137c003486390c622ea591c3830322238c4d188909643200c40287c3163f1e043bf8ab6963b0b641a04a899512051258dc47304092c66435899a86a70d4c4e84b17850e2c561c188b51346238a0e5c1cb03a2014c589c023001d026e047809b001d2c460e589be8c7308b431c8652956f16a43318ab712652c3e0368077000d135611984d4961b18ec40c4b0b9032275a584c45b097d2a264438a8909792c1e06880e5061f0c3c4e24b058d3e1a5428d445f8e0e117c1804b0384ee12041914b018d8a0aca57fc2cb08f60c8257ec4d709a61234206495992b2198a57dc9570cc52be6207838a95ef12342684af58c5211dc1024af3812202740074af189fe001c48989a310a51c9639289ca95d32ba44ea47258b021c92577c9d513ae1f343f7475d82161d72576c08102851d764e385850e5e0d4c3ae48e991d216a4431893695d723941c14ae98ee21fca54dc35915352b9e2c289e495cb1b2c28e49e58ab2155401489e495c72b24441481b9036275a570c9fd0705284e1ab8a1295bf1dc456ec25d075d2ae62c38ab8823707742224115822a046a56dc735138d22ae43788aa90c3001c431886095b3145428d867309cd2b5e0cc821c8e6f1cdc4eb4ad58d4a19aa55fc2b704ba2afa251c4a307152b4e1c1866311ca2ade4b78958923b2adc46b486b90d624724fec00713fa23921a3c347138d2b463a687a50d2e276240ac81513ad2b3e42e894312b521a6434891b0a3914ee29d89cc8e731ce44e14acd8452048c0ae4acb845204840ad4aab84522aaa564c99912350a261a68349068e0a2416c838a91e31c343a5472987fe0e0c39488f0958f01b428d804702852b1632e871c9587293447e4ac1914a21fa55fc38b09460d0255ec66309ce254c4d0890a95770e0c43188e89573048c0af492d925a05da55bc9b311f92ad62e1818e9463275c51889c68fd71dc43f54ab394961d2a558c6cf0cc52aae555808902c90b7616e89c6949302245244aaf8e2e1d2a08dc11b001d025e0458096955b235c4d98970955705840b2811514912aa60a18321154f298c43f475f8ebe27423abc75713a1226e4ce894f11352a964a1889e8b4316844e54aa391fa22964d988a4952b098412e8a94931326243c54aa193860a244e34a9f84f20c6a54ec3d90331215e42b800695371cb43ac4a9982862a5e52a84b4952b1254267841b081a1de43e787ea892b123c24a838a952709741874a9190761d7a349c51d0a2a1a4c27f4a8f8e421c9c3354a7594ea191a392c5390aa91c7e392871e951b27444eb89c70e5a1d6a51cc9c51472270a545ca5d09792a264a7890491c323841c14a8793fa001a454c86d115124b62d4888b134224b2542c1c9079a0742394c9a111c11c8e39487230cd5029e05389c29507174c2ef85a89503295425d4a7f897e29f652b874e94f706040d84a79897629de52a814294eb050c539c94b14e325e44424a6f897e295652a888494db2544535c4bb14d321bc4834a6780de09e40d882b114cb226445fc979117d1ef63de89d290a3214449685a88e3f1c7c3354a639366235a04bc097001d29864bc89768e571cac4e84a5f83960744029819a904f209c4e94a5d920a296e4a7894c94b312ec52bc97714ab25e44814a53836229464808a4f9332225a461c86f118529364d989b0935b26bc4d640998132272a525c97712f2252a40bc81713ad292604a800e948f200440186970f15028605089c2948b1b2c3a74a4388ca11dc4e0812104492906275852e947f116c25d4a3d89a6135c246849308220e2a51dc6350cad28e612f830e860f0c1c4e24a378e1a04941a34a35846e073a252c19f0342147224fc49f094928ae3e68a2a9467168c2f9852c8c6f18dc518c73d103128be22b8a2104b623844d088ac945b127c3e78816945718cc40c41c7838e26fa252c4a5071520363b787f2901320344048348945311a425a4a2782d205b44ff4a2589be136c4ffc00713fe16a2511c6330cad288622a84490705287e08e8117001d2876168810d0641286e1b2875e8e730dc43af47338e661ce43354a198ec61eba468c97911a1285e297852d09d213ac3358505001d28563188650893312644e34929935e24a2509c12502bd28463ae89d0941f0b2417f4a0d92b6198a505c2cb0641282630d89ef13d624b44d0897e940f19dc33f8300940b001c42f885c940718642c389cc940327bc00389ff926627f64b7885893f7204c4eb440d880210341c549f98e46271a450c9af114127de3df87bd0ee21e4c1c549f5882a10241c549f38d8e1eba4f8c6c90f5d27be30a85a8846308c44de48558d2e0f142e485a9125e24cc42a885b131225643c6870f0cc527b62f985f7139626fc04181b293d716c43b6453b8a7615524f4c3ad0ef1279e36385e70f490a364e1828d138d279629e800e93c70f741fc82c38586270a4f0c6c70bce144a4efc9c3138a0984187455d8ab215742ab49dd861a0c3c19382ea93b71c043a749d98f5e1e941dc878c80831474289804109fd) (ReplayFast.packedGroup 6 0x271416d89c685bf0b7c4e342e385c6271a172c31105da0b92175c31105d51fc63f889d4867f0cfc4e3433d867a271a199c333138d0cd619a89c686630cc44e342b5856a270a15bc2b713850a2e4e3828b13850a6614e829886570cac4e34297852e271a196c32d138d0a4614889c285370c4414d4295852a271a147c28f13850a4e14989c685770aec4e142b98572270a257c31103e61fd425747998f3a1e620cdc1f3033506660ce819882fb06740be449f93ae127c4e347778fb21e743bb44218f3a0674258842088471e7414e819d08450b664e382d9138928b64eb89d5145a271a3ebc7d713ad1f563ea89d483c307844e044ad89621fd40f984ac891f272424789d686770cec4e3448b938e122c4e44491939212444e3421b8436270210bc2171381085610a89c0898b13144e444c389862722260c4c1139112ae18884b10fea12aa254c9d7138212a44e344a193ae12844e0449b9392270424d89d68933272424c89d6892f27244e08497138d124e4e48493138112364e4848d138108f6258819d026e07cc11e44ef89de2732274c9cd09d2272a278c50b0a8e13c22a7c54f139913ae4e684eb139513b627689ca89e7151c28584f2908f1f643ce86430fea1d04423484d8f3a1d0432187f50962213251bc9bd146e271a163c2c7138507460e889be839b07344df41cf839e26fa51ac9bf139e28d44de44cd899a27223ddc7bb13a51ee63dc89d28a5714ac4e549f793a627dc4ea45298a52272a297c52f139514b629689ca9467274c4e589bd1466273a292c525139527764ee89c486130c244e2430d861a27123f9c7f313a91fbe3f789d486170c2c4e2480d93a620344ea44d789ae2722268c4d11391133e26789c88a4314844e540939396024c4e140a5939626f405289c2813b272c04e89be837f06fc4df41c5838a26fa051c9cb137a028c4df4099813226f204ac9bd012a26fa04fc9cb013e270a0a8c1511379052e0a589bc814f029c4e5408b937a022c4e1415782ae26f20acc159137902a614e819d026e02a2055c137033a142c055437786221d0409b829d05da0dda138c29d04e109be14e82ed04dd27b64e789ed13a515362a689cc8a7f14fc4e6453d8a7a273207ec2ed0a8e03f207bc2ed026e03da09ac31103e604dc09a415b82b626f2111c2231381089e11389c0844b08944e0415d82ba26f20b1c163137913de2a384f682f706740bd44f58a1613d2181c303138903ce4e689bd01e627121b1c9c513860d8c4de434d938e27141a689c286d327144e4836913a10d9e4e489bd06ce27121a7c9c513920d3c4e340f5938a03d44e640ef937a03bc4e24351938a26f41a889c686f30c443a084b1026e0bb41bc4375862212c414e813705da0dd20b0c1611379057e0af89bc82cb05944de4a3d93a6270451e89c88b0f27342c389bc8b0727342c189ce81db273407689c481d7273407589bc81e3273407889bc8b33272c4de8599139916764e689cf0b3a26f22cbc9d11396165c4e6459b939a27442cd89ce8b3f27444de859f139918ce4eb8633139d18fe31f89c08c83275c32089c0900f201c4eb420d841a270231dc9cf13ae18ec4e04635938218d44e7465b8cb6273a329c653139d194632889ce8cb319644e7475b8eb627423acc75913a121263ec879d09621fd43a0884890971f643fa84b10c861e744254a3b938228ec4e7435d938e27241ae89d086ab0d544e4435b939226f41ad89c6846727244e08233139d20ae4e989d710562722421c9c913a6210c4e7436f939227441b789c286e727444de8373139108ee4de89cf0476272239ac7350e7619aa10ec2250c0e08723dfc81f0ee21efa40cc7ad1292204e4cc899687ab20641ea8812972f18a4323435593860d544e34b95810201f44e585f58bea26fa5c9c07f02892e463e5873110312e3e2c48b86971b18f429c857a97170e740bb4b898be617dc4e5807f137d2e1e2fa82390cb52e16208840507152e0e3b28763163d2e0641c86568177040c05d489b8eca05b42f288778366226c3d740bb81a6075409d80bb10fe26cc43b4b7f84f609e456748df8a7a15da437c86f11bd07260e489be96fb1d345bdc14116f325ec443c94f110d2dde5bb87a70f4a0fd42f288e896ef1d943b388e8962702f45894b758b2a195a5b9cad700be08725b8c16501e204540b148e991d20e0a5b7c5eb0c8d2db6085862914e92dae16c848b06852da602880c7001d2d9e16282bf004e09ca5b2c2ff06020b2c1678249049a2b4a5b1c3f909792be61fc8a888807100c57c4b61843a270224ec02301f1077609381dd093a088a58ecb1d138d134e26b840d091e134a44ec86f11392d7e0eb81d515c12d760c3834896b724cc2d4421f843e2702110c22113812d6623b8a3e814f029c4df4b57830e17640d84aab95562702537ca6f02892d56483851d10de24825a9ca8102892d464448144969f2c4c5734b4987aa1ab248fc00b169121b6436891e969b163c50d4b4b87f62a225a4c00d01552d1e5648900869316a4499896f0306216400342198432086c1a44b4589ae103c24a84d28fdb1fb44ea4b4391d228825a0c45b167f0fe425f45598ab2273259ec349138d213e42780069677247419044a3938e1274251441789a62722205c40b082e0e2a59cca55027922264378888966f027c049800e966b)) (q (ReplayFast.packedGroup 6 0x270410c89c683bb271c0ee89c0959b27244e08afd13852b2e4e58af3137d0bb61768b6713852afe4e48af7138113564e489cf09aa27024dec9c1139a2dc44de4403937e100c4e4409b937e026c4e14ab99392275c5a289be8c73273c4e08639137d2aae4e689cf16ea272a549c9c51526270a144c9c5138e0a244e14a9d9386274c4ea8adf13892a6e57489d28ebb27344e2875d13a127964f289cc952b273457389d0812f26f404b89c2949326f452489be8e4b1c944e64a919382273455c89bc950b26fc55589bc94bf067454e4a13938626f450989c6948727444e389d71536270a520c9bd137e2b344e04a23937e26f44e38acb13811fae4e987eb13a9287e4e189c7138a2afc4e04115937a04544e041f3937e07cc52f4a159392275c4ea89c3152a2712501c9cd1482272a24ac9c9092a275a4fcca85137d27d64e889d5152227224f4c9c7148626f239dc73b138d1cc639889d6902327e44e847218e4227423e8c7d113a91f4e3e989d49017202c4eb47cb93aa1f2c4eb480f901e275a3c9c79313a51e3e4eb878f13a51ec63d889d28f671ecc4e947738ee6274a3bac77513a91dbe4e9876f13a91fa63f489d4841f083c4e0421384262702108c21113810d061a089c68f23274c3c889d6832f065c4e0477193a61dc44ea417982f226fa0c9c9bf032627020dac1b5137d06564df81951381101e4e18407137d06ee0dd89be8a0314044e547cd93ae1f344ea473d938e1cf44eb480993ae20244e347f59022275a3e7c9d70f9e2752253c9d7094e27023dbc7b713a510664df89c90832270a204c9d30812270a20ac9d3082a270a207c9bf081e2722209c9bf0826270a20fc9d31386107c4df41bd837a26fa208c9d308222722202c9d3080a27220dbc1b7137d07060e089be883b274c4df841d139117e64e589d30bf226fa136c26d138909864e282611385099e13389c284d709ac4e2426584ca270a134c2691389149e29389ca857f0afc4e142c18582270a15ec2bd138509764e1825d1389097e4e2825f13850b1616289c284c7098c4e14401939210044e1440d938610344e4479d93a627d44e140a1937e02844de441b93a6270c20d89c88e73274439c89bc8aaf155c4e645058a0a272a046c9cb011a26f2048c9cb012226fa047c9bf011e270a044c9bf011226f20efc1df1381045e4e38117137915762ae89cc823b271c08e89bc823f047c4de4119823226f2098c131138d04ae09589c6824f271c09389c0825b271c09689c0825f04bc4e0420984122702094c129138104864e089c7024226f2105c20b13811e5e3ce87f50f2d140e28189ca824b271c09289bc8e4f1c9c4e8472b8e56275a397c9d10e5e271a099c9c702662702091c9bd02462702396c9d7138e1cb44e8432f865e271a0a6c14d13790d5e4e389c306ae26f21b5c9c5137a0dac4e84361938a27241b089c286a727141a989c686b3271c4e8835913850dc64e889c306e226f23a9c75313a10d7e4e389d106be26f21b6c9c9137a0db44e14365938a27441b289c2899313244e444c7898e272229cc5391399211650a89ce8c7b18f44eb46318c62273a2aac555139915462a889cc8aa7154c4e6465793ae288c4e746558caa273a321c657139d17d64e585f5139d06e60dc89be8a47148c4e545f793a6273c2fb89be8a3f147c4e545f39396273c2f989d28bfb190c0ce850b0bf917fe0ce86430f3a17fa2fdc6430a161e742fd47b58f6a274a182c305138903a64e280e9137905260a489bc82a7054c4de458d939616344de4589939e16244e54581939a16044e54595939a273c2ca89ca8b47273c4e585a3137916864e785a113a1210650189bc8b1727442c589ca8b0b27442c289cc8b1f27442c789ce8b4b27444e785a5137916464e785911379164e4e8859313791d563aa89d0845f27044de822f139108ae4e489c1045626fa116c9c1137e08b44e74229938226f411489be846b26f44df8235139108e64df89c90472273a118c9cf04622702326c64d139d070e0e189be829f053c4de4147828e26f211bc9cf137e08dc4de415582aa26f2324c649139d192e32589ce8ea31d444e8482793a2209c4eb482993a6273c41489d6906b274c4ea8835139d208e4eb89cf1046275241fc9d313a221044e4483d93a2274c41f89ce906727444e9883313a9207e4eb89d3103e275241bc9d313aa20dc4e448259392275c41289d4904327444eb882113a920ee4e889d510762722417c9d113ae20bc4e4482d93a2275c41689ce907327444e7883913a9193e32789ce906327244ea883d139d132e26589c88fb327244e7884513a11e6e4e489cf1062275a3cac79d13d11d063ce87f50f2918063ce850b033a1802139c2ed04e503fe17681370a8e03fa07cc547026e03e2258c9c7143e26f21bdc2ed053a04dc3a084b106f503ee1768547026e03ea121c64303e604dc2588242847f190c0ce81f3026e08fa122c643026e067425882448e7f1fd43cd45098a161422188c3110e821fd439f473393ae1ccc4e3477b8fb21dea3bcc79d0ef128ae4ea89d71456273a1a1c343138d285e4e58a171399207640e89d68c6f275c4e38637139d0906321819d096207cc12042e185c2271a174c2ed05d10b9e18882ed05cd0b7616e89c486730ce44e343298652271a19bc337138d0c9e19389c685b7) (ReplayFast.packedGroup 6 0x1f443f8407980f217342f585e9067e09bc344852e867f03a400783ab07460e143dd87bf0a5a141439f407987ee01e436486cb067e09bc5614bad903e1fca19fc3ab048e03441358457097e23fc48289af129e23344a683010e02191c075800f0fe60cfc40f407987ee091c0688ac308ae09bc25f866d11fe24044d78999119a22f418082fb05660ab437882c900f209d41a28ba1859a2dfa561c61901e50cfe281833e8ea3054c0aa875114ef20cc3af4751846208a42f5822f029e054c06583f702aa18643a8495790421d7a3a8c24701a203cc3af845704de208425f866d11fe24044d78999119a265c18082fb0daa1c244b3898b12ae198c3bf86b70f591ce60cc822689e718a423b880315862d8a1d2ca7716c50b8e5d080cb00ce0e92065c0cb0e7220e4171875110660e145b986a5175a127413282c7082613cc03f872f0536140c499c5ff0a5913ce5d08739104220e441980cb071a24cc2794bad96e61a941c285eb173a104c03182c7053609943914ba185c61cbc39c80cb05c6208424e82650cca199c1c28475175e2eb40338ba3057e0f745d04bad88ea2c3c13282c707ba104c03f8ba181c22a22592c27506452c3e3ba8265160f13a4345485989b21542171cbb70eb6032c583806705c6097442c42e381962c1c03382e310b30b1c209807f0b150b8e5d68b0701961ce441c80e5071a20cc410806717722e844bc8885028200ec0808b73070a0e1c13282630cd6162c42c828b001e02b41718b0f068e214c25689a310f2044a583c739019620e44108833071a13cc5dc893289e70e9406587391042097427982c6874b1ce441088391066032c1c68bab126609741d28a930612015401180c1001d0e9612e80cb0e7220841d28325138a13ce58383dd164a13ca5d6cbad17620a345dd4bb1976e19a45d8875a977b019c5a580a6975f0e1c5d74bbb864a1fc25dcc5e70b152ede2c2875a976b097415f4bad8eb616143ad8669175a2dcc1468bb19762162a5d9c86f13752eb639c8821106619a43ad80cb10720e34033858b0bce2eb41d28bb1176624ce5d080e512652ece39c87e909e627125d8c739104220e441980cb071a0e1c42c8baf84ba2a4c18480c105d52eb639c875b019620cc41c88210b161824302838d051a0a4435588590afe2c4c5494bab8bce17ac0534ba988ca206a5d3c7cd0fd92e7e2c7875e973729c40a0493392f222140a248e584ba2e6a42cc4750bce2e840728979110a05040a28105161e21644b788e512662e7c482894f129a191c31286110b511ce63ac873909392e961638ba380aa0a6a5d0c9031296191c31286110b5224d44a188e7173e11ac2388382973f12f425d83e3088e0e0a4eac58b0ebd1ce63ba87f28197164c0658738864b0e9c1d582be81fb08c411240cb9042275406584750e5d032e07e80a11072029441985ed07f612f4482894f129a191c07e80a100ce20e405288330bda0fec25e89011332225c0d88181123623f44d988d710422cbc4ea870d012e02b42c98385070e188c31486250e5e127409184ab0cda1dd4132868b044a089c26c814f01962a4c0b4816d0aee16a427c8935126614644a1896f0d6a256c42c8663000e0b3c0248043064903f65b985930e72164c1c280fd01161d6c352829b0e5d0cfe3148123067d2e762e685e70a5903f62c980fd0eb50cfe311857c81fb0cfc13a83850d4a0a6c004800d00b6018c07e8265093903f62c9815f0e1a208423a82c707ba0e9c25e88fd1366235c18e82c9061203f424e868b0a9a15dc5cac6050fe10cfe41c85930eb62e5419f872302c60994163824108252e6e16e8308973314fc2bd4b958b26048441c815f0eb62044391877504ca2c345c8c61901d52e3e1d383ab05792e3613182c6971309741844b8788e612ea5c2c3a70fe52a2e545864697032544437832296eb1c7c3ac4a5d94ba12fa5b9c2c107460b121d2c3a507520afa5b8c0ef09612dae41c875e96cf09741634b4f8a8e0b1a5a6c7230eb52d16397875a966f140c2be48518eda21444bf4b358cc6259c4c58956963b1dfc4024a218302067c03284f90a3527f64fe8a209487265c4cc89b492b32394510479795ba181c11244f3870e0e9c1d18309061e0304521841505ba2c3416080230a8e003c02b80510fe20e1430286090f2e13cc345872312b113ce279854f0aed2c36146828b0cd6003c017868a948720843f687cb05d6290a57ec6b50f592a3e3b687a893af11ac23884771645238e4d188e3070527562c9875a93a70ea416349cf84ca0b1a4e3c49d0ead270620b84d70916103239ac735138d087610e89c08f7f274c4ea87bf13ad0f561ea89d693972e544e749c993aa2e444eb49bf937e272c4e78b8f139127364e68b8d13ad27464e98b89139d270e4e489cf137e2e1c4e5491f93a62e144e448df93a2273c5c089d490bf237c4e6429d853a217a391c9d10e46271a205c9bf0816274a2a3c9cb166e270a285c9cd169e274224eca8f13a104de09b8547093906760ce81370a16247a38fc9d70e3e27420e5c1cb137d2b5e0ce8ad713812b760ce8b731381128e25189c0938b270c56e89c48237046c4e04af7938e27245b589c495e72c744e244d39392275c26989c2943727444e18a1b13892ba64e889c513862d344e74ae7938a2cd44e14adf9382273c58689d68433))) (q (q (ReplayFast.packedGroup 6 0x179c53a4c2d8256003a615c08f05160b125d9c2cf0f861c644018bb3064126ce2758528921b09ec13b8ad291af25bc48648cd97f6220443f89af1366233446b8c2996062d92613c5390ae9309603e814498470a3459e834509160ba2610c16302ca03bc08a4c1f81de003a60ec0e90232058249ac9350b51306e24a84ce983318cc2be4c1781d203bc08f800e982b1f044014c1382c60584074809698230fa4607c1850361303611584d70806123420b4c0b85b20c2a601c4d71806100a604c4190589301e31a812f0af922363618a188197032c44646738d0219ca602c77d0f79300e245841698030a345da489f83b60b5c44f894311912ffe24b841697fb163c3978a1097f701f409d48d5921223525fcc4170916247c26b4bf784f60ac25d0cba106412fd6318864297e717cc297444f889e239e16582fe88bf092422f438391ce0e0a5f8c49509a12fbe072814497db042c53a4beb87ca0ac2470c9a111c1213e4d0884e97d32d444a84bc5821605025d0c323059e2e825bacb1102fe00960e7802516212cee11c865a95f304a42bd49ef8bee196a249c48d09260e2a339c673056525de31484850216081245ec77109290b9e373844105cd22164cc88bc84e309c430c89788ad721fc0a04271910a186c1388bc501a20c140608bd10fde1fc4419882108ea25dc30c858501ea1d6c00786e3093a2be417586850582109421c843f0aa2016c02f89ef0ad6042c1134af980ce2d2c04748858c3609c45e2858b0c3222124d8c5e914e925e62c288db8ab21d6c24e8689061d22163af882108ea20cc164875b0e1a1b8c24e84e90ab2154407a80c10ade159c2b5800f05d614a421c843f0126014c1138b6302162cea279c97911b5110e4138b74853b14fc3754271978a0c24185802d01a2186c5f4829d0fe61fc4419882108ea2fac1388beb07f212f44818979110a23f44d989b10f821d6c386849d100613cc13586890c460e2c57c8977028210f4221806700fa040429782270376088a138c02d070a09c434486090c3215425f5c9770b152fa61848261093a1d6c30c858497cf20cc3ac4be380ce01fc20382c493df03440a0888512f2240c4a584bb097a0e3c1f1838311ce250c49a89ef17c317443128646978b186c5e28be3061220ec3f9830b005a0a745f04bc58c3620ec3f787f3178a2f4400580c1053a0c3a5f2c68909e92f1630d883b13ea1fbc5e8800b01820334187861904c22f125f1c61b10761d625f0c30917bf098424e4ab185ba0a2c16c8337081a0afc12e826107162ac43354bdd87561a1c1394bd989162f625edc57d0c0615e25ecc49107152f5e20684ce97ab0d1459e843905d12f4e3e887ee97a31b9c22082ea979f0b741854bcb85162f2a5e6c2d9060a103415e4bcb881a0b12589c05116252f261768687057d2f1e05e834091f323ec47c4bc58aae13d42cb4bc381a20c2a59bc40d0922133a573c17f038d0f3e14587230cd62b9c028805d058a0f3c3564ae7868a2b9c59b8305057d2eee3bc87f0977303b416d830a976f03d451c4b69881a0afa14ec68705392d26343829d006a18242ab4b299652063a59bc30f0616097412f826105b20b7416d838b001e19ac55082c5160e015c5a44b0786862da459e4ab18d420b1402983da9507019c040807d0b16253a510c583132f1bf43a5497781022be24a7c5f90a59253612e84130585246e3528298920f01f43648897828a2de43a6441188221dc441b8b3080f308c430c807882ab16a412d89350197250c4584079845e08c411480cb07ee01e408a814f02aa03cc0758457097e003c4808903120a26644bc894f112e22f448d8977129a241c4cb8a20946f1c5c51b4a219506020c0d881b3056209d45104a838e9a1c343238623166d265e365895b8a0614e431f8576920f17342f48a83126a250c4ad89070d7e1acc5588a16920f1d3c3a686f10df61c3433185030e262ee203cc2310c3601e2105c8270ebd01e6117822901960fdc03c8153046205541058833120e03cc0758457001e12fc01c89011332225c4cb89330eb612743ba8b06926717ac04186cd036206cc3d683c50b9205b459549078c3208c2105c15302aa1d7a065c07902a604540a78155045e032c4a88909120e2edc22d845701d2003c4998bbb041a082c3208bc305162cf42b88064978711d425e83dd058d2f0627b8528977715dc0318b7292670e1c18486e905d60a2c3048b8f0fe1032e0a782310452054c03c8155045e18640798457176e23fc48089af133223344cb8b731266186c0654933871a0e1c4998b918f3a0b1a499cb91001e018c5dd86c712652eee2f583fb0f5a2eec3d74bbf8a9a14a25ddc0d10c3203cc5038a090b82191a5dbc07902a6053c5db822e977319042be4bb7858e1d461ee84be80f308c430d80788a0b19042bd426f88ea12ea03cc247045208c40a78155045e1d4403c870d0a0a0fdc5d7826f0c3203ac5d8c503001d2ebe04186cb05661d3445e899912e909be294868904de13dc079450582a608c40a786190a090e8e3048576867f26bc4664079845e05540a78231045204540a9875100f2097422b83ab07460e145d784bf09760fec2328b73067e00340608347053611d43c7881f0f712ebe12e824702a6053c06888ff135e233418087010a0b03ac19fc00f04ca0eac5b982910cd6) (ReplayFast.packedGroup 6 0x236a67fccd90c5629dc2cf8cff01e2329464e8d031a0334045b54d03846e02240b14d0199ae240440983fb19fa1bcc381861f15fb24d458f8afd141933fe53b859f16d6336466b8901149e167c53b809507f633ec44288fd14c618ac67e8c798de61c0c63c4b838f5e2e0c3d64c798b3e29dc04a8cd9090a1d6c386855518f21b3404182b1174204345bf4cfd99ae240452788ff067e115c30f80d919fa16a204ac23702ca058404a8c9c99fb0fec67d886100e20d2267dc16900f606ca06cc2cd01b20bfa67cc76d09ce32e64878984952b32e42a84a7794ee167c4fa4a77952a03cc66c86290b3e11dc22b861b14ee179c536864699ef1b4c17f4cf587ea33a60b581b28f8b20144018b210f061f140b68ce915d52a562cf8a9513e933a61fa81b2952b167c54a8b4491b7167c46d4a958b3e186c54a85e714ed2a562cf8ce90c36057c66c847700ce167c2ac875f152a136441980390112022c1fd8b2f0d9a337c4808a4f110a2b244098b5705620acc28c87af04f619fc1ce84ff13d623d44894cf381122792678c61b14ed33be1ee8ced84be0b1a675c3f7097933a62cf85550ade1d6a4fac61b13e9339e425875e99cb184c5ad4ce38bfe285a622cb731889338648b898e8f1b11a42378abb13221e3266fc47316c533761fd83f9045202844de4cdb8b3e1d6a66cc59f0e561d6a66bc457170d3356417875e881f0724207817e99a7235c5754cd18dfe1d2a667c6330ca133363cd82390cad332e0408896924b24944644cc989162bca663c5cd0bd210745984cc58f221ef2661c07f0bda32f2660cb3d197f250c1a04cbd8d8e147263fc05118fd2b96033808d011617a45724cbb8d8e01fc44b4cb98ede13d265bc7150e2228323e5c8250fe61fbc26787cb092a1dd43354c95904a325265ac7cf0fdd32464128c90996718542d44cb18b0213a42a84caf883230aa656c13112c316044b04cab80fa2fa46214ca98012003407b4ca78012003407b8587023e022c0b14ca581e203ac0074ca382620a2c59e47318e6e1cc43354ca1926a263c3c54c9f840a081c0ea81d7030a2b82477c6fb049a23ba64ec11f0232003a64dca4b0e991c7638e890912d922f645e87f2993316d42734c978b06260264ac7ef0f9e1032649c581184d324624c84ce991f1af4358885a991b1bc4645c7110e9509ce20d88370f7a10445988c850ede0f5c354829b1746002413982c6991305140a180d501ba041c5434c879056317a642c3251661320e3188c818a7215da63fc029001d31f60b08165023e046463dc099001d31e629e856f012e057a63bc16102ca046404b4c758e9a2de40a14c718ace154401784e918e131ce2f988430ca11d8e37b876311df1d1c477897498e31a8c281866b001e1b8405f860e98df159c5df4ad5858e0b143448ad498671b1c3658be588360b1a59bc631166e14e42aa8551017a00bc0074b3780ba309a599c8430d8e1d3a57dc5390c6215ea558c6310af928562ec89af8f021eb24d1c93516b628341298a86934303b407a800e93332efc2bc498b806a2f924c0c5390aa925be274852892d308d46194963823e2586281895f8a7215e24aec82b099d256e1a382d9081a13324aac2650ee60eba134c297052a003c134838a879f0d941e7495386c228524a1c34f156125062c0895a92730fec59949379062270a47dc355166d21d647d8874911f23ec44748b391f622ca465c8fb119524d64a189349263250c4a049259286249248bc943122d243e4a1890e90fb250c43e489592862252497c96f12d124564b78914915f25bc45748c792de231a45bc96f116d24264c58afa90e3262c43848579316215a476c9a311d9219e4d18866800f268c00348f593462602475c9a111d5228e48488a291df2664477486593322192027c999009d214e4cc88528dbf26bc36f4021935e008236fc9630dbd1a0e4b0868291df257c341466392ba198a476c9550cc523ae4a986628b9724e42e545a9926e16a2438c9310b51219e49785a8886f23d421b43c791de0f1a432c8ed078d0e8647583a0809f21c4027402190ca0082429c8670041001e429800698db2a140748229149230821e7c00d079d28564128a14965f0fec5974c318cca30c24adc12f12b52cce03f8b32943f0d3450f4c6b903e1fba510ca210b1d27b62e689ec98030d346004be381022f8a5e4c45b1019270e2ca89c291cb0d344724325864a2f2259bc389166d27a623a89e89637042c58d4a1d88f22872517c397145d27c61fc89f098d320c46244c678b06312255cc8251571319641284d293830d544e04c1386c6304a631c34f18052fe61a78bf898c30d3c26b4c5f86c2134a62ec835147526fe41889be98b70d845664af7869e2bda62cc8290cad28ae4118a2a98af0d643af4a9d882a2a7262ac36913e92e2e00e8b8a98a7125c1a34c51950a03ac5244c4f9596285a400c129001d1f6e3ed8800989b14f42bc4c4b84ee0ac2624c23917e929ce5398bc486932d5c1a481b091cf1134473418b8316081a623c7811009311613982c0988717ac5cb4c418832135a61fc7cd13f530f658f87ac987317342f3865a97672ecc61c4c3b8b9a179c32c4c39963e2c8452187ac986f18343f64c358f061eb2619ca4902c5045e0b28161022e2922618c28d057e0b141768263160d29ce5398b96985f)) (q (ReplayFast.packedGroup 6 0x32d42014cff87e61eba67ec2cf10b5339e2db8b2a89df13bc0074cd98326003a64cc4030999315e19f830093eb184c2d44245848a27d2628c1b307d206440d64b6d8c2618942d448c195422f8a269c82f09a509c633e8c98848b01e41228cd9151a09c44604a9190d6146a546c3f901021b342f380d1028a220c53888851592204c481894b0566146c3d784bf0c8e0e5c33f85bf1411230666c824500f2020436685e716da2a4454680af07f2020436685e7061e091c15988c1117e21b44438a5b1336146c28e8ac70c8e16fc425c01b134915ce46b8b5a85e7020436682f301a2115c62842f387f2020436685e716da2a4406a80dd05e624844a8899f0a36147432385bf008e2692179c8c314d20acc17984be848b01e42b9898119b203b44d0827118ae0a2c096875b0e5a1c8c425826105c60b04251809b00a6091410e4cd999b21d6a66dca69111229b40a08105140933663958b4500f2260423a8cd900da01dc66d8cdd88ae09ba66dc0d10bce240c4828a7114b6050432381050c4a280266cc0d108ae2d4a669c28b025a2cf2628c5e7028a2d4c4418a7108d611c456489031296147425f86470b5e0fbc31288e8988f12ec25f846b08e20fbc575443b844a10ec10f4bdf81aa2812548ca9102852db62f381451523220c5648559150b136428e4a7795d622bc12c4a6d897612fc1d9846707de0e0a4d2c007109e244c48584ff0cba1dfc64c87a492af001c45a48db8cf2139a2b9c5e700f215cc66a8b97129621ac4a8888911b61b3404081451267147406884d90ab1236e5a288db0bce01e42b98cd516da019c03f841911eb1d6c5ef82c691b701e42b98cd5168a179c0708a728f4326943e4457380f215cc46d85e7172e2514526894b10d625444448a6908ee18a446884bd16c60f741c783fb07c62edc3ad870d100a1e8456388f5177230ac00748f5972e254444488ab02162db44bb814100ee02c42158ae091b7179c5cb8945149a254453484770c52234425e8453088e0f8c57588db0f421d6c38688048ae701e42b98a8c91b725444a5888910d62b1c6448077150e040c06a81408ae7255c138810b0bce11645c38903120a29c452d8bc50ae6050a468cb9708ee29b2467c53d0af5204646889028ae7191c30980d501ba01b431389fe88f7018c1624095900629dc4024079812a329403c808d0b3e336c1bec50319f902562cf857300f302542cf837d046201e441e8a3a80f3167c1be83490b3e025435a85ed06fa236c11889bd00ce336466e847b02420584652807908ae00e436684bf1202293c442881303620ac43d68a1507821dfc0c88287116e224a23dccd908ea167c04a8cdd0d6a17b41be8231137a019c25e8b2f11fe240419f8a4f110a204c0d8847b01a203ac652845719ea05b404b80390d9a1eb415987af142a1e0c3bf824d03222d9444888f511da1bcc3b6447b8b3e02541188cfe86fb0df42cf8cf086fb02542cf837d045e26f423d8121092e058407580f3194a01540298b3d06822d8440888b9887e0ba223dc37d0b3e02541178cff01e6167c66c80950d6a0df411789bd00ce33fc06880eb012e329401c8933093a19b438683fd0d9a17a445c88cf136a2a144cf899b1186227443582b119f606c467a81b304ee05b459586250f02171c402851908f6334c2734a8587fa1eb43d78a150ec22794231883b0fe527963bf87830c2a2d9458f8935059e1bcc4c282fb04921db245cc3fd117124ce50886618c3620ea1bec59f012a1ad466e866106fa03cc6528457007201e425f89011173293c409893280f302540908ca501e603ac078859f0d6a025c14589bd00f2128c59e834110220ba41c4842105891ad61148c5113790df666c866101e6115c2cf826f1202204c5278ca50072025466e89330b3e198406880f308ae336413788ff0c2a179c04a8cdd1202293c67d881311fa2934531833f08ea329401c8cdb0e1a127433689e50d6a0df43128c4686fb24d457e88b911620b3c1be825905f527963d68a150f061dfc45ccafd126a0b3c45c8285063919862cf8b450b3e1d7c66c86610bce212c2cf875b012a2a440338cd908ea167c5428cdd093a19b44ef89e512022d8a4f2c6cd149e22144098cf519f606cc0b687af0eda261c15988b304b5198604a859f19b2179c66e8475150a12f447e89011522298c5268a4f1026019c0d88cf5165e05b466d8ce70e1a12743368661100a1e0c3c089e500722caa330c5e70c4a24d457e88b9130a1984167876d06420c743d487af00860f0c366828499ff048c0b045738eb615cc0468099001e14f424e84e90aa515ce0af8c9d0ae626ca67bc75b1022285a53bcb1f0db633da258c16502c20264258440f881e073a04ac09514ee167c652808d01e23274281895f19fb25bc24e4c79993a058a53bc0950e49172e11b81168a1b075410240958b3e2d1453b80950b3e20f43af409594ee167c04a83498fb21d7a04aca770b3e02542f68348812b02540788ca5193a340a1a4c8db19fe336453b859f069203c46528cd7193a24045348d03149e204c1fd8d01030e1e0450a850d16ad0d2653b859f16d63364242859f14ee02541fd84bd1202293c67d888511fa298c67f8c79090a0fec25e8901149e33ec22b881311fe0cfc534861f01b233f41a481870f022854286c50d0b9533fe67f88db81e6) (ReplayFast.packedGroup 6 0xe9604083a4862717d4053852c80f334ac03c82450fb20f3c085882d08ee20e451f83130b3620f43e28b550eb6240444288fd14c61c3424e832105920c1c123826107f2020449c4b558f8a1c9253dc4f50aa125e613082c08f8b34ac12287d91072116c0688079079e20b423b84ab82162a02210cb9b12050f3e3e284ab048a20e441e87d90626166c03c845b0842156426c8979079e253603f86cd16a9108612287d91072116c41e84ab07f601e406884210c9301fc53744218f8a0c4c4d0812d0956091441e87d900f21924033807d05160b145b9830506820f2421046498f8a09142cd86490c9e253453d4be392022d3644282b094f70c4c4d080ed048a166c67b80570a491926122859b14f61f1418989a1025a09143ec883d0b3619244bcc2450b3625362748b4c8f8b1f14189897892731b3415947c5848a03446b68be30c9e0c4c4d080390fb220e403c883d09560fec4168475097a240c5388901149e23f4526859b129a01fc2f6893919f604ec0d8816d020a2a1c603875b0e1a127433687c4980f170c5ad494d8b36140c4a68c069adb091431a4be386262684122883d0956166c5f186529a47001c16888e297c704bc64186010a05253624e84e90a4912ae12283130b3612ac2ac8d7113160c3a255c2450c6a0c4c4d08193095604b407680d100f209143ec883908b608b42cd8653044a11943ad833d129a272c5a944ab848a1f64416847500f220e441e83130b3628fc4808ac9045a18d431c85cd0bea14e42a8855509b2262c4d0812f0326089410f8c8303c213e4031805709562f8c16086cd0a3127e629c857a86270914189882d13f10c4e1898d229433262c160418990c2062455d46c18d822862540ca8102812d561fd85ed16aa12fa698c00f01362b5613382c6862709142cd83130eb51a26080810b0c6a15ea189cd6f00f235e403f80671ada091441c84590e5e09bc47e8a6308ea0c4c3978721093a1c9c3868d6f048a166c03c8d310d122b54160840704ea0a6c191805b021635da6bdc5390aa135d629c8d749af301e40708d6d048a20e422c872f04de240c53880790276040408582450e4e35bc2cd80791aef14e431a8d758aaa15dc65485089a6309142cd80790aa2156429e8ca90a16003c133892785820b1c1e5829a862709142cd8b6b0626348a36fc6310ae90c4e6b78245107a1b346b683f908b22cfc480888511fa298c18988fe8a6b34c42bd431380f235bc04082b3049a092c15882450b3634ac3ad847504f21c345d08105062621844dc89270de61f0c29a86de9ae7042c242813b1ab621fc5278a6319f62e826b8c5f50c7117be3c085ee94f718d432946498b9a17d4324864f07f6154425f860b1202087c5278a7a92af255c1424b37966e2bea6b7c2450b361d6c24e8d4d00f209142cd875b01c212742748d2b1ade019c4e5852e9adf09146918d6d10721164416847516a601e26b6c2450b360d224fcc59b0ebd24fe0e489f903351c260998504848b09142cb87090eb518be317887190e224fa6b5c63d0ae91c26384872a9ad332b44d04d67868e016c1a140a9801600340544d658bfe14ba6acc1311859355e5028d389aab0fdc03e8a6e9a4b2c7c3d34a838c4618a4099857a8e1334ac54182450b2e1c243af8d57106530260538c089507359438482450b2e01e43ad849d09d2356469284750ab203444d08a3f0a0635544818a8314e204ea6acc2450e12165c6abc75b0a72127427485970aa626842818d591aad359603c810b020209142cb87090eb6358e24e84e90c7e14e42a985770a0626826b0c485100926e615982b1049a2dfa470c8a91371222e470888b02ed2b86125824915c1357e1258a0499e30404085863f0af91c266788079048a165c3af875b0c3620ec2cb849d09d2159c294806701c2115c3848b3904dd159e2b38cb08e13115c13788fd149a23fc19f80e1093a19b423a870d1ac2357c58e880510061e0c5b286d31212259c3844d61893a165c6a64d5f8c4a041408480e108ea0fe454480751401357627988a69ab723644418ba101ba04ea6acc5ff0a49355e2cb809106f935562cb809306f9354e6288d5182d206b26a7c49d1a9b13a46588c6f8ab231bc6a5c53d0a8d352623384ba9a8f106c2674d4589460a226a1c4710979350606d8a049a7f0c2c26782d9123d2c9659282c49a7b0b241854d3b820a2d6c06d8a869a7312fc25d83eb07be34de23583829a6b038422b8a6e9a6712ec25f847108d60fac55d4d318a7a2f52697c2fb06020b3c3844ce987e233a2122c24519e316146784d2d8bb616a2694c46b1a5134ae2c28b449a530fb41c14d27990a2e9633287bd174a2cc25b6c861150e2db42e785db16b52db65b686469a4b20fc691c5850ebd34860e282c4974b1a1c3c88ba4848b16141224305860a0b024a6c09b0582253418284a306810f3e185830f17720b7416c825d04c20f3a5dccbb71772003a68fc3e308da12f2253c4a1094e0e2a5e5cbb717720c2c00782d9179534764448142879f0f3c1c54d1b910a220a68cc00f013633b268bc6790a3931464308a870b52224c0b68c509a2b2bac689c3e31a2311bc25e4d0f897e12ec1f783e308d22baa686cad915c6050a685c19b038d33fe3b38cfe9a1302041fc8a6e9a0f2aec6594d058932105a243cb290402081c0eb84869a03)))) (q (q (q (ReplayFast.packedGroup 6 0x165c2cd805b00f21d5a14ec85b131901e614e805b093a203403c805b0b2e166c14e8bf502a61cbc395870d14aa03441d0836506d226840408475147e00e447e8901120629345278a7102761d74082822d0c6a0fdc32889ed0b9a05a40b681b1150e301c51385c910090e8603c805b0b2e166c14e8bf502a61274336872f0e4e1cac3868a5501a20e8423a84590976240c538870300fe08f409d8635020235d2381c5f710890e861b78233047202042318485021604ec440887f14e20cfc53186f315fe2c0c1918ba104f6092c0b488cd0cc61f8c55d83f107411b0603b8a0486fb1804328429d951a165c2cd805b00f20a740a98bf4853b165c2cd805b0d820a743ab870d00f21cbc24e837d17ea11d4336870306ca0fe43668b630fde1fcc47e89010f821d84526881310061ebc311896b8b9a1942381c4750b2e034422b84bb11fe2404481833f149e29c46c0845700f20dd41fd85ed00fe33ec09d8cf50212041450288b112d6096469746c180f20d741b7836900b6165c2cd87570e1a034424e8c490cda0ff403e837d0bda2fd46b9823286fb016c2cb859b0eae12741be89e4853b165c2cd805b0eae165c2cd805b01a201e4386829d06e60dac1af837102a6115c23a83f9096e23fc480833f10261bcc3818aab18761b34360470388ae11d41fc84b711fe0cfc47e8a4d0c46201458e878316ca1c0c590429d97661c342cb805b01a201e4397849d0cda0df46c28d8708ea32a41b283f901021b345b1845b1202240c527881314e20a7409d8b270eba2cbc1164d8799520da26c2c5970b36016c5fa437d8b2e166c1be85031626320a1f9c24907e60aca5d9c9a108c61c342cb859b00b60344397849d0cda27945d9847504de23f45268b210c4636143214b218c3e2c826c2c46304de240c5388901149e2cbc6c0cbc504592cbe23a807f0bda2cbc1fd8cfb036204ec0b68c071aff04245fdc105150d2ece2cb859b00f212744f2866d0e5e2684386805b18ce0dbc03f85ed07fa1b3444d8bfb1766356e1198bf497670ff4085848517652fee63383fd00fe1b3444d866d1342118c068862317f608cc3214bfb87fa17b403f810b090a18ac5fd8d5b1102204c19f86f315f927964d084e913ca008c07b853d19612796294857118e1167e3b78ba68b2f186c02d85970b3e1d5c6be85970b3e016c6a580790b2e0dcc1b5845706e20fe425f8901102623fc19f835f01a235fc2f386cd05e61eb43d78a0713c935fe03c859700b605446c04d6390261d843d749998102179c5f445978b2e1cbc4cc4cc785221e3c16180570d592db63eb860507161e4440d4a8d8e5626662c28d868b2f016c2c28d4b198e016c2c28a8d1436115c2cb80d108ea2db454089991afd2a362c2805b1a96331c0688597151a11d461e858500b61d5c5e4849c9a9f1f043f74c9f840e060c64f4597998e016c2cb8d8908ea36146b18d4f0ead358e2cb805b01a201e41ba83f700fa12f44818a71027604043ae8d630ead362639585971b0f016c3ab4d8580b636140538d809b0b331c02d807906ea03b45658d809b0719045854d818b0a1d5c24e8d7789d2159c2944c4b87ce312a663c58500b6352c30d8a550b0a016c6bb8cc700f203441b7808117d135de30d8a550b0a016c6bb8cc78bce331c3ab876f093935de03c836906de186c52a858500b635dc6bfc58500b61d5c6bec80d093935de31280d10102051444188131592220419f86cd0a3a136430a8cb30aa22d6c29e88d70fe603dc3b080110f5e139c1f983e70cf2239c55d4a558b0a016c3ab8a550939352e39587569a5b08ac2684d2b817a04d259cc49309a1295629c8cb0935f089c261821e8ecb204c3d6475588b22ce459f405b80b62952285c10313fd0bce2ea89ae853b1d942f087ae80b701e402d83530c360d7c419875506ba0d6441082f3053a1d4c654850b0af204ac58989b301ed142e03c805b06a6186c1af88330eaa0d741ac882105e60a742a6853d0a1614a266ec5cf1a59258631e857a80b701e43aa8753166e016c079807906d226841b287550ea6034430d8821106611d45468b630a06240c5388cdd0276019c03e852912c21534274812f00b215d430282430fe21e543bc83a7038d337628180790eaa1d4c6784c3d81022d4a360c7af0eca1b0249cc93907051b063608c3c94e71c6c506405b80b6295603c87550ea62cda330c93513521f220a4c14114aa09ba02dc0790eaa1d4c06886610c362084419847500b6179c539814906e20fe43668457097e23fc47e8901067e293440987af0f5a281c66e862313f1337630a8b1f0e3202525ddc077150d29ce0688a73028229c44818cdc94e703442f38a731aed266608281090bce11d422b826f16a6241430a807714b62a1c323862516b5016e30d88330cc201e43aa87531a560dd414e8c93133202f4589852d0a5213ac27485ff001e181402d8bbb08261fc45ee82c2853b01e43a987551a56140429c8551196213ac33580f70fa2030414e49999332352c2bc4b6d88ea11641378b5312062414036807714e2296c0a0810516d935e627585509aef04046b7c539048935b631e8c928de70b3c37982fe9a5705240a88ca50a06266267bc66d0cd52fa65f4864696ab09341804939859a2812122c63f0af501e6122859b00f21d7a3e2c23918c50f3e31d822d0c85) (ReplayFast.packedGroup 6 0x2b24527886100d206c41fe87390d8e330c46d874e8e7318642c08a830e821cd2265c141028a00ec089807305db215c43d411b824e003424b8293104a133c1768623052e103416f87cf02350bb61ee8825092e089c0c08a5f080228b4206426b84d60bb4220849709961cf44128d82899704cc13582ed05c20864115849705260aac0de826901c2132c5b786230c3218541138da103021ce41fe84008e731ce465d870d0e1e1c4c6118cf714191ce62a38738899704cc13582ed08820b841648497052606f4134821901c208ac4a3895112960cfc4448a61028a30945c9806700e61e5c35d86af11721d2c38084cb0e6a308c33544cb8b02132c2748bb10a51132e1338b4f09961fba45cc7430e1e0bf417f8663072e1f4e45982588f2f09a43a787010e73160467142ed84d60e2424b8293055606f4134821901c208ac22282ed0fa604cc629870d06820a2c3cb874d12f6296c39c47978d8e1c34146828b0cd61ce44a58a610e961c04174473996de188c39c47418c320ba62c08d4c84d706f4134821901c20ba4176840d04d61b1c5a78547058a2a84145838b04c6003a135c1bd04d2086407082e905da10340998c530e1a09ac303c067112d0bb61158497138a1b243868a8d04ea0d0a174c21904d20ba433386e705da132c3f683a70ef10bb624b8293037a09a410c80e10456133c41282ed07fa1b2414b8401151a189430a8d8685db125c13482e90dc6199c15582190456181c1c58aa105d9181e66983850266158631f8738855706f4134821901c2125c149820903c22e641558c53167a032415682750cce1b9c3748d1b0fe210346698779001e0eac1638029004618642ab42ab892e0a4c0f08b99043208240de826901c208ac38689c5197610341358547019218641a08aa107162c3c39a426b858a0b1c550838b04ca1cd210cc269037a125c14984cd082e0f7441b8219026609ac155822503020f3407084010806064c21f83411236314a200c07d0bd605140d883cb949e220a155c60704d50a5e03e85eb17d109ae24b81331b3508660998497099a1064200840d04d208641358ad715ba0024029834108820b0462286870fe109ae20c8401081a125c1354219892e08720dec497024208bc26681bd043a100420c840d045e048424b821904d710fc1a0828b03310866090822315ae2b7410c8053052d06f624b822f082e20dc266812104d20aac0de8b3d0dc60ab41118b61079a09ac1748c99001a2b5a135c3cd092e048459e838705be108c2b08968837b0aac24b822f04d213340908293079609ac14c8669055a2b5c5b08403037a0b7c0ad800f0c3203c2156c0c911710aae24b822f099a04841a08c5307961a9414c826b80be0872134c497069e04cc4a182690682314c352826b045e13341e5829900be015411282978ac2058a149c8311b4d09ae099834f04d2314c386849712860d0413588370d921d344be88c304ea0c2c06889c5099a0f741568247061109ae13a8c0d099e01f41ee830b01a205144418309110a091c1554269928604cc1a7849705b20b6c5cc86c9193209ac149873b167a09d41348a8d01a20c3a149c26b092e0d3c16c82db02660a4c39d8b3c85270a5c134800f01de0c3a135c497069e0b6464c82dd128604cc3358741167a09d4135830f01a20a4c14c805f1a3608bc3cb4d1b973232643648a8d87fa01f41588d1b02890a4e1a7849707960a4c26789a10c3220c2135c2db05b209ac136838b0526003a3a0c2dd0cd60b6c16c894302660d3c24b870d066a2a341c58dad061e091c1368687001e065c6d787f317321b24412874d12fa230c6d8874107b536c61ee840300fa0aca6d7c22f02c215841124dad973203444e284cd079a0872546c70d0cd62e64135830f01a22a344e2c22b045e01f44e24a8d9732133420b8403106203443868907158527163648897045d250e099834f092e271454682db001e250c6694a8d938a0d3c24b834118a62a84146828b001e2f3433586e111ca2a325e6c261061127161a7825f0612125c12f8daf00462f345508dad00560b6416e8335071619ac3ba89c4979b0d3c5e683409b5f0d3c1874dad851a0d3c1604dab80ce0b025a7c6c7169d32661158c989b5320c420b4da78466105a5ccc91f106e133a4e2cd45081a271229acb990a69369623b8b6297f716140718449028a050403b8bfb15d5368e36680810a393686312893497472e8c15f4a6b88ae29aa6cfc19300c9367645f899a9b3718fc1114d998a06024c296486587ce09dc3c188649b2f17cc6674d95846228ea6c9c3f70565364631a813313f1363e11b8bf49b1b115c66b84bf07f608b26c5c059001d36262f28b5a9a6f28142388d369b0f01241e08b2a9b0b15dc400c12f100136060c88895116135d615882b304f609345064d738f1e19aa548c7ef0f9e2a426abc685174d313606a88608c07180c6264d2f814617e42974c7b84f60c8a52ec3fb14ba2dba626c60913f527763458777070e277261dc4e90ab1301e39787569767051406e8a04965f29a46ab4b278146253a590c16b11d12aae22383829523100c2684a8d82360e2a52ac53d1491161603681090285016e02d85851301279612682b2919b023463d475d9522252a2cdc12b1899165e22b80e1150113be277866a8743075c23c820480f31dfc3c1828680b7)) (q (ReplayFast.packedGroup 6 0x1962301c237127d117e304860307aa1e62227c92703132234383845f0de60bfc227830117060b3435b82a90cc606240d84ddd8b1637724eec0e302751d5601b868b075a1dda1d1c00b0b1637446ef8de3133217cc31883a317b615d42a0866b1baa13b429480670a8e02640138dd30202016c4ee80e50ea90e8e4cc858b1ba217d42f985cd00161cac397849d09da14a403385470132009c1d18de78c42016a1d1c3fd0c62016c46f88390d161d841d1847516c624044818a4f102629c40d981b10f521e043c1823d01c605b409d810916550e8e318800b001208cc09a83a30fdd379641984ca9bc7008c01785288eb70d643ad4ddf9332377a6f0cddb0c85377e2c587271bbb1d5c6edc05b1bb3188441c4dd7961220e26eac7d90ead374e41c87569ba314b401485249b9f06c40fc81429b9b17a43234dcb88ae12ea6e4c36b13a9371e1f584550971371608688609313238c4c44dc389b6137455b4dc18a062f6a6dfc61700b536f606b8a049b772a841624db980fa308a607c3e5181d354e3868d529b6f162c47a4db586d227526d9c35d1689307e2418c1e8803041c2004db18b4e136c3494daf899e122c2488411071536b626f851c827b01b409e4d27875205fa417c4cf11ca23ec245838a8887019c163429986de20bc14c84431a4e1cb26d3c4ff09ba145a6c5c1d703fd361e39587589b071cac6a9c58b0ead2d162c58b4489a70dbc2694d1b8fda0eac67bc6870ef1338e0e881cf017a00ac6c54c998e5e1d62405c7cf081a133c4058758903317ac40c8b6e98a7164c3af4c37846a107426b4c238216050a60fc47d07052dee41f8b4f86d21d7a591c61b106d2c5e1648308917b22f426843d3870a0f4c5734b0f89361342556c323155a1d3256ec5910c8516962fb85a495af20d432a4aa388ee11d409049ef906a27ba32dc1ff154628fa2d2c5a5107a196a541c641094e088a511c351144528b640f8aee938b03a460f47b58fde1ed43f84939859624e24ccc61900b5250e31385cf0c8d246e05789fe91b716bc2d447398b3a195e41186568dc7163c46f45b38d8e276a202c88914d205140a08d0f00da01dc200c103150d0f3623b8b52855b04040718b7b0e9d0a661b7875884d312641aa84ce843b1c5c09941dd8dc60ab20e9c1d30c6a07740e98233092e0a4a0eec1d30466125c41884d1079a07740048635033208660e0865483bb074c31a81d30466125c41884d1079a046c1aa8219043a00340ee8199080508761e6800f025a064c1118423074e30da0e9c26902360d541ad8219052e08ac24b81d309a2100c109c7d50fdd074e134811b06b60d5410c829701c208ac24b8825099204cc6cd821d032a064c0e986c90426225c3a68ccb00ce01d44b9897512f622844098a5b0c32185414c81f1089a117420085cd03a2101439244018c8e36841c1878307ce1eb214cc16703a2173432381e10c4a0e2c1c6892c842708740ca8193042604cc20086190e1a16042bd857d0a7e140415682990e711006389870f010210040a28a0d110e25ec45c4405817e00ac007440193320cae30a8da0843b04cc10e42978d9203841fe85eb00fa309454682970802220c2e183c100922cac52783278b6606ca149c13304490866193811b04320cac1aa835b092e20dc14982690c7e131c11984d1044a101402f8198898f038403e8c25110e25ec30a87b31172236c5068da1098d236e38986b3112d22e637d887b8d7e1d3a3d9c70f0de21d2a263c0e100fa2fa4222c5d30bbe24d2196c3d706531aa439f4327823608641968497106e1f346c14219892e20dc149811b06b60d541348219064e247c268823301c22e4c2f4888712f6131c3e6826902360d541ad8219106e125c193891f09a208cc14980e11726221c4bd85e9098e31aa193c11b064e07843e78497106e11141708329102a1e3c265866a864f1f5408d835504321b2c1ad8081092e09a4193843f01c21ce444b432782360d541ad8497106e0a4c134844501c20c9c612888712f61ecc2f484c68f6708cc3a0c63504451ce6386813306951b9e38786f10e9115861e080491645141e0d88b050782012458b44c781c21b2c040874d0e9e2fa438787130df6189430a8ab685271074696426b8a72183a10cc219106e1fba10cc837092e086448f84d1045609a408d835506b608cc03e813304d618fc149880d0e690a4e1a582930dce0ab2135c0e10f7a1ee42e6876f0f9a18245f486190b021cd454142198faa20dc24b821904d61e5c268426b843204cc41b8497045609ac11942ab83c21112135c63f04d60d2c21f8293844e1d0452f4219871204cc41b811b06b60d5413484970432131c11582330f721ef4070807d0ede17345f481e10c4611144d7873505c2066433585070d59086609984970c7e06f60f08222823704cc24b811b173220dc6a38219045609a40de80e1052630944418885099e0f7403e838905561ce459e827505621b2c2b047978f661fb22b0c5610e8318644a047398e821ce4222834100be181411347418712246c1a08739888209aa265c76f0fd909ae3f6876f0e69046e15581bd04d20864070822b092e0a4c2f5826b015a049c08d84cb110629c4527894b16de188c3128619044e14f40c08739000201cc6a947398bd629c44a5861516de18945ad88d70b521864443897b1106) (ReplayFast.packedGroup 6 0x12ec47e8903149a2984401874b0da61c2a4d8c9b108ee12ec48288a903ca2bd24d8c409009603841a680d118162a4c1c58aa1038a1ccc130830705b626c46d58cf088130344070804b01c60d3454981c501b62f2c2048465093e12ec46888fd114a18540f28af5040610042de8b5a8813038c06880e100962f2c1a68c0b038a0a241c5810115420d0c16d89b1058a102452e840699e3090c0e2814314ea21fc53881e50b9a22944818201097e06041ee81a7039d26c6033809b1362151a5e5c34d152630ec5e58bb719832f645834c8797b2133219cc3391816103219cc34d15262f6461d830b069a0ce416d8c8704be33040074c87869a0afa61dc34d05162ee2562c205077a08024b6c34d1525012e30d804a925f0ac4157839104b504e635f86f70e9d012e071805b038a036c06980d10272012c3928c3b0e261c3c3648081185e041c4308d16827304e4516467d87d612fa025c0e301a21c94071805b038a036c07080d30d96020433e896d020e050c53a887f1106221c30a81e50b9e2294564897b04022d6c3a7804b125e1b44678870a92db016c04086cb0cfa213c42b886112ca25b46378951129622245308c230e9e1b44562870a98df3374323413981c6016c0e280db01a6034409c870f0e26321c63781070e4a21843658d178cc6343665985cf0c8e252c530886b1a2e1d3a678c6790a2d04e607180d1027231bc643c0810e4904e6071805b038a036c06881390e4a1b2c33e4ba5974a1cd2637c0e1038a03440a1887f03ca22944bb8af5040a0d3c41b84651a7d167e40f859e98af042c39e4c3b8d921d344ff897d0ba232cc4448861020e2d5603581428cfb1d344ff897d0bb6173c4448b5b0802050a0e2c0e300b6036c07080d301a2189c314867d0e1a2234398810b0cda07145d286cb01022d540a18af110fe220c531888506460abc15883b308f20e4412d88af15d52e962c08c3a838b18a439881c50b0213a46378552838b016c446870d0c4e0714363874d12fa22242c28a00838b18a4398888d0216189c0e28473174a315c53c4ba588b6207c5e441c584c20d84643841b10560b1c11f82bf038a2e9233ec6450cf9326e1a68bb88cfb034407187250c4e036c069867d18af01b4500467d81a2038c39280db01a6315c33e8c9a95e31a7c0268af0993718a4313862301b6034c30a861b03ca32cc5ad881f10c2100454d804b028621fc45281ff08ca206c58587910f9e0e2a33ec6290c4e185402d8b5b0802050c4418ac9102632f402d86c716b624d446b8a87131e139c27d867d13b1315e06880e301b61c94313861518ad2e0e1a6841f1705315e5ad88d70802343262ac34d170730ac5dc4b5581021b2c3138c231106221c564897b0a2e146c2ed89350e9e1d3433c8cb696130d845494a118e5a0d4c5084af987f20fdc2fb492d83fe07c430e8b29000224b2555c6fb16a927fe64d864693bb170434b8ab6927f019c28d88cc911b18a439e45458af615f42a28bb08eef249c02f82c08eab10f430744ab80b618642c584ab1bb61d7a390c99910791a1e071845b16a512ae02d86191bba162c25585f50ea62112291c635045a1962255c36906d6162c02d807d07ee12ac291870d0e561d4c23a84bd0e4223f448089030c6a293453886510b9a17cc52780e302760414343472188ea1a2e1fb84bd120629c46dc4687836606c432780e3144e042409d464f8f02170c402452389560da41fb836b0046162c3ab882d08ea12f44818a710a46140c00786310a8636e457c452386d20fdc1b584ab0b161d5c4168475097a240c538807d00b633c44ee44ab8a460dac1b483f700fa162c1b5805b06d2185c3088757106620842f58475097a2a244808903120a037c255452386d6016c1b483f700fa1cac24e875308ea12f454489011206037c06b881314e2050c0848a870c2e18443f98b5b0ec21dbc2e9893e8957035c5278a7114b606c40a18b6f0b8612aa276c3f7097d12ae08489fe889f114c55543a387f612f2136c4730955062647f817d848e315a011c05b0c32008a013c4730216165a011c3a30016162c02d8ddd0e561cbc24e85710cda13b46da8b83090a0624011802701f6188441c817c804f06245c1858b0016377424e84ed1b6a0e8c2b8802711be08f462a40279bba127413684ed07461a2c2c5872f0e4215c4336800b1b6a2e0c39584850312008c5f9805b01c6042c3bb8755070e01f41fe82eb061204ec1b48a7112062c22011c05b01c6042c38680110016019c2a380270046148c09d887f14c62e841878753111a0da20c4cddd093a13b42c580990a5e17345f9800b1b6a0e8c2b8872f0e56140402d8de10c9e08ec6e483fb08ae09bc07388ff12020cfc527881303121d7c0a9817d82fa1a1c3f941898022002402d818906e2099c2274b838b1637741d1857100b62e0c1188db78c42237a5c1c58b0016377424e84ed170636d656585f50a5d2e0e02d8ddd093a0e8c2b8872f0e56162c3108b8298a31f646da47559bba1274276800b0b16016c2a3826717e6314407d875498a30d946db868b074e1dda5c1c05b01c613b400588df107208cc422875f0a4617cc5c1836504ce03ec0bec68b006e1dd40be4b8388ea0fec25e890314e224044098a4f0b9a00444e58375036204ec1368043020a1a2c6288761127f1e043d4488d847a))) (q (q (ReplayFast.packedGroup 6 0x298c4bd832106461d343a586af0d921aec377870111da198c45a8997000a02e459682848b5f12ec25e8d1308520e3c1c143c592fa222445342a3854625f4444810b114d0a8e2d7816f090a042c1e2804b028221fc45282a3189207fc103862b1629312630e8b5c962b12140858717016231242d7804b028221fc5318321064637c41518b15114a1a544418a4f110224a441a82070c46385470c86d50dba383c2a5807f0a1e078c0d64e19941a385e30e89349c2b1af4709c5f31c2316243284d8b8d2a060c0c28a0512ae1afe35f8a0c8547312415180b10e2e042c242804b028221fc5318323064220d458a81e5101a03d46c585830a7229ea151cdf10e2e042c24280b1189216bc025814110fe298c19183211106293c52688a5078a05bc16782a30d2a20d4311862b1b16160c03f86bd191e19445068b5b0b9a28140b6804903590f1638b848502160f146f6c32111ba2e6e44388a7809605021e2c0051be216bc38b8485021602e40598b9b1206229c0ff8ded097a068c1e2813a9bdb16bc08580b9090a02cc5cd88a703fe061405982d3000a37c40588717090a042c56081410c4621fc53183230d2a383c35e86cb11da37b2707c58918e537c638b874c964305b45904b05960a146c476891309fd362e41a85950be621125d8c5510a4a030c5d84d3f8be62684281852d0a4a18c4589854d0aed31264bb85ae965b0f040ff499786460c844308283009210cc0ff49778e2e1d2c37f86ed0e9a19bc0b784850216012c0a0887f14c60c841918695141a362c560862b1bf116be38b810b00960504443897b12ee265c05888350216121438b804b028221fc531832106462c5420e8239114a17dc20885af16e92c560a0888712f629c44818a81097a1d343a5844908aa0ed434a866f0daa2b4a4bbc48502161c5c0258141110e25ec5388903016217dc4bb8835162a2a0425e8bc907ba380c3f74b158162319a4bbcb59108608e420e84d71a7e1d343a586cb0dfe0d82492c83510892386025816f0e2e12140858457170e23fc47e8903067e298c5388321064604ec16782cd007e021c5558b7e8b5f02c4242810b0302081c3118654878b21fc5388a6312060c8c25e84bb0d2a0ed4150838f08922c54142429f8f0237c20b7c717090a042c009887f1106221c4528a6312f60c8419183c50c5616bc0ff874b0daa0f0452780010e9a1a54337885b11da224c5ad88b5031e0a14039816f05420a7c0d985ad0096214a2d7c3c50c561c5c0858485002621fc53183230642221c4bd8883000602c4219874d0e961a5433786d51212216c4628b5b05aa036c0ba8701004e0bbc37f8583106231242d7807310a522a636e82d5124a14da1e2c71702161214009887f14c60c8c190888712f6293445280030547081421988030e9a1d2c70786db0cde216c48489a7118a1f2437f82d481631c5c242810b0c520f1470788e101620a8c009887f14e2221c4528a4d129625ec1038805172e1d342de85ab0f3e3282009c10b0282004c61140b18c521c5c242810b15820c8446e8887115205040588976958302cc05c8b2d02810a8e08584850e2e18a41e288e11c1e2b0413c800710c22244708832105461d344ff897d111222ac6dc82070b7a063a151c2a30d7e308c33188870daa25ec3a54e1191ba298c443897118460a8c3a643c58c521c5c242810b155a0c8c46e84f31152296c4db8207172e20142de85ab0f3e1a441e28ca0958318a438b84850216383c4708957007e01246118ac1040d23861e183c111c1383e34a869d0e9a201452689709c1b20d45b64e0b8e9e1be465b4e09835606cc2f28b5c90ef0fec03f85ed10ed381e3cc881c9c0b0eac3bc4e039c061f443354e038faa27da662ccc5071538061f684be9b2f0d34187487394ae1d2a427c5951052365a043c84f10e6021a0e6c19b039937fe3a6874f0dee32da6fec5e10baa24d26fdc6c7181137e630f89349bef0fa41fa83829beb06b467a818316bd37ce0c1820685070c8419182d5118a242414188569be318ac0c388e1900a23841034def936e29843a54d8b8e961bb44848663118a218408580690306050c554887f05aa22946c54ded916a0a12620c6ed0e95118611c8c4083cb20c423081e49bd7060c6f4c16b0355378e11c85f50b2a149a6f0c5950a59377e376870f0e8d01e64428813056201e43d345278c62194a04ec4eb013a149a6eec25b1bb722cc3314dc99592145c28d85ad09cd012e071804b1b57034464b4d3f8be616544218b3a9a2f0d3c16c830699ef23ac5bf88ad125d33c63768ace92cb17dc32a44098b2a31ca0f2c1e512ca102262bc14317972de43a74b4986360c8c36c82d49363016c38b879b18cd259641887f30fde11041c583ab0eea0c3c1a78bd1001603342aa855709ea1652230c7f30fde10245e8800b019a15542ab85950d0a13d2204c8310fde1fcc185830d16920d8219cc45108c20e0a0f2c38517b20d3c1c4883117320c3c67b87f2838b112422a8382809707bc0e283390216012c23984bb11fa22940f2404b8216038c02d80e10c36012c0e280d106c22a4c18582c90812319424a8825047e106426744098e2e121419088dd115207960f282048673038c070804b01a20d34204833908121c3430d81c501c6016c06d80e101a626c40838c570e6a213c23b866d12ca) (ReplayFast.packedGroup 6 0x1b1412984330a3a0acc0d381fe84a3076431581750782020401f805b0216050c4418ac9110a21fc5318485000a0a741408aa906462874169827b141a1b141288b03070509461f8825105650a0601f8175078202040c7858f00b6042c0a188831592121438c871b141a1a2c26e88bb16f507660ba83c1010200fc02d810b0286220c564888510fe22942428205040e06140c1818705021c6438d84e309c2076414e8383141a0fc41288b0089c7061c0c18ac90102037c26f829d141a1b1412984a510a513865028861141a24643628da68503121408581750782020401f805b028621fc4528883159222044948aa9050208142708433040e061c0c1829d144a232416a86d50096152a270c433115110863b087e50fe50a060858ac101ae0a0419043c1807e05d4085804b028229c4481818f02e201fc21041a190722ba20b8c03f00b605d4242810b0096063c0a1888110fe220c45088a514c62b241e0838106fe075c1d081ff0c5605c4496844905e105c62c781d700b6060c14e861d16b624542708693034207c4224817089c313745128a1d08c31c6453943c18216121401f805b02ea050c43f88a511062b240c783c108c2138431584e303fe060c0c2829d0705138e311858f149e07d402d862103c620e44b581ac89c3081c0c281871c2e0e0a230c03f031e042c0a18a7112061086242858f00b6188441c8c691b962ba21e2c4dd0e0a152a1e0c485007e063c085814314e2240c1e283c115d10fd61b78b9e878b20f43ec83ef09790f0601f818f0216050c5388903090a0f045cf8dcb06dd0f062cb87d884ab09541cf8d2485e31f641b78460853f0fb422984b4853b245c49a85e31b61068e22e830082eb012c085814114e2240c01f818f0b4205d42558a1b02e22d6441c417582ea042c025814110fe29c44818a63031e00fc66b81a284ff16d42d687a483471f6431585a100b612140b88dd51aa6127419083230cda0b3c13d8e1882eb042c242804b028221fc4528a4d14c6220419f8883007e063c2d0805b040a081c1d081d503461f6413f829f02e2354c581832106462014167827b0b9205d4614878b0e0a0a720bacb0306462014024827b15c230a43828b7f163e01d40ba84e310a50a7e01f818f0346314213fc03f031e068c3ec85a1169e068c085804b028221fc45283a1149a298c0c7803f08c611743ec85a1090a05c46a98b030642200c55d82cf13561f220d1c10b0096050443f88a5074212141038a7112062934531818f007e2d6454084bd107211541db8d5315760c8440189ab0db61f220c7c03f133105c63ec836f0ebd05be3c0862b100902ce37c86628163173428d403f890a042c38b803f1bd9013e35d86fb0e8d00fe45382a30162013c0b886c70d921654189803f1846221c4bd819f01621c5c4708cd1126d00fe15181710d8e229c058804f0bea16543648313016605bc38b84850216021c01f832314c623f40cf86310ca6363411c41718e2e042c1e2874c809f02cc151816f0e2e063c16582cf009e05c40d1807d07fa2dfc4dc86fb110a25d43a341718216121438b82a3053e05bc35786bb1b1628343318a0500d209fc55d8171113229c41e0417187ea06ac0b889348347042c0d1806905e225f444483c085e3013c0d1827f00920a8c38b8069031e0b2c0858485053e02cc0b7874705e204ec43f8883114a293c21081fe8347013c0c782cf0596042c242871705460a7c059816f140a26a46fb85af0cba1a740d1856b136a1384564807f0bda2c122d7c861140a0a7c4ab8a0d0f061bec3a385a912ea17943b244e1809e063c16782cb114e0a8c05887170cba1a740d184e08ad7121427e41a38dfe068c3a38a61133513866fb89a90e2e12142708a4d09fb1f243ff44e18b2a23f44c983a30f5a20c42e68844809f063c16782cb01660a8c0b78717090a042c19188dd14c613cc4438971136e013c3a386ff05e21bec09d8069140a26a450687c90efe1ffa027c7170216121419188d905460a7c0b786c70d5e1aec4768a0d12262814034818309fa013a0c7c10b1736063c4bd897688432c847048df51bee179449a43c1809604ea0c7c10b090a0a8c025818f08420e8a0c7c7170546229c0258cbb016202cc164883103ca1fbc4d087c10072063c08584850e2e0a8c14f816f027621fc4418a63149a293c19187ff144e1a741e18e0907fa255a0c7c1a50b2a01f459b83611a9a381418440b38e2e121408580b3031e0c8c140c8dd110e05020c7c0b30216063c2b541a39bee2834140869d07061d9c3d3419f8a062684392418f81660b4405c82d3059a001405688a7054605bc0588717090a042c4528a4d03fe193c1e08583033e348c43381a311da1aec34a818f1126225445b828504a216bc3b184d909c236d22d7c583016631a421085ae8d2b0e3433687790d761da41fa85e50f5e267c4cd8a6914c20e8c3a386f7034b20c43f941a3821602cc38b869516f9067e1e087170c9e224445a818f12ce04ec03e81a5033e068c14286950d3a1ffc3d687c1132a267c4cd88a114d229841d1874703e21f7c41887ee92cf1c5c4418a71110e2214409890312f60e8c4cb828500fa0ff436482b30e8e19ec4848a0d0cc6259c49a8abb0e16179467f49978d2a1a745bb87ff1062353a453c2a302de1c5c242810b0096050443f8887114a)) (q (ReplayFast.packedGroup 6 0x9741308bd90a6d1f960a0814500e610023b4c82b1a8d1a3e0bb868f0c361da23d0c6c700fe0e923b4c769083610346218b6f091e1f3c412862314611da60e68c43172e1734178474388360732347c95111120504083810302ee05140398a051162215c462886100fe04044a28a4d129629844a3833f0d1e1bfc37886fb0e02198c2c087430e9a1c3438989cc8e870d543a186af0d22106c41b81cd099e18a423288048d1f1d2c3a7868f0ed2197c33a830105fa10a416b47698cc61b640e1c2fd05fe0e5c12c417782ee08e430d81c2878318f470341c383860d840bb8239083218643b483c1104a133c3f7849504ba2c2418480ed17a11da60e18177047218641b08caf177114de39a828889c70d8416341cd904a09a20e1c177047226640e181cd0d2a0d520e6c177047226640e184190a6e251c4a8894b128a252419f888914c229344098bc5028a050427187b31856019c08182c5058e2a8412381cd0c2a1e84180844d0ed11e8631486fb163e1f943a186af100a1ff4484847d0f411f964ff87a50f5a1c4c1ca88eb12fe27aa3efc7430d5e20143bcc6630f062aea3b4c74f0e960bf435d868f0ecf0b5c32cc8cb0cc5073630c81cc8a6f05dc11c81c3083214dc2f38bab18120b1c30c8659004e30ac55081cd9756179c2e685811406349c0e6465982ee08e44cc81c30a6e17742b5841909c63244443897b0d2514de0e18177047226642b58b9709c61854443897b0d26209429b44e388322f146484329910e25ec3d9874f0df6138a0e1c1770472186c32c802706aa070c0bb8419106e23ec2678bd90ee21ee41948d2119091a764158aee8cb31964415817704721a7430d87ea8d3b186c3e64659905605dc11c89990386125432c888712f61a743e68b6d0dfe23c238cc61b0fdd1a7630d8c6a8cb32f1439e863d0d39070e20c8361038620ac32c810b178a21fc5318719183609d44158361083209742678465162e0c6a3b1c009001a03e238cc36108322ed44158c1a8cb320ac29bc41904d1070e0bb8239004e186c1b08419106e133c5ec882f03850bc641b83551b5d070e1aa841904ba3004163866b038625520bbc2f1078214dc0bb8659178a29c4443894b12f618f41e084190e3217342fc876310561d94268880f092a1dc43dc476393321bfc3b147658f9a27ec3d887ec8ec72664646874f0c8e323c313861516b51d5e02c819a8e33106438c871a80b3018402c857e8e3720ac2088bf08e33266441586ff0e961c3459887bd0f2207cc1d684950d3b2db4585465985e20f040bb882b0bee195417883c10c65134e319865882ef0bc41e0869d09a5032e12c80cb02ed1a7617883c10a6e2f14443897b0d3a1c64668874d0e961b1c38089368e331e6c4d887010c661d3c36385f50dbb162432c469d85e20f0429b89990d2b2f145388887129625ec2b586150d2732345ad89350b5e1bec65b864f90b61726357874c8b5f1d3c3a586bb196d15ae2e886270c8d14de62f84918f36108630d882485e30bc420c83550841110e386834285e31064178829d01360b6c1aa8b8917b110ce3638917140a137c28b8cbd0baa13fa1d0c9990fb10bc61d0899905e10e861d088d3110e0d5420c814500ce10861628c2b1542108464343a186aa10641d0849909990e861aa8419099a0d5420c849117b20e8437f8c03106220dc31484330885138e3148a71110e252c4bd86470e9a18542e884e18e262ada221cc2b084110ce0338bab17d10e865ec849106aa10641d08c03106e30ac2108067014e1b1c1d24421858e0ea468543a186aa10642318301048e110c1aa84190c360e841e2c0a7058d0e965e5814487430514443897b1666135a1bfc35509990ce63878a0c85a713e42bb42cd979604fa14ec34f09990a063648a7d16c506360c689991bb1094e57c884484a31b1426e824d0e0a1a0c2108300834f16843af418f8b16374a0c6c999004e05d639781738b1e1d5a013c10b090a00fc0ba83c10102050c0c7887f14c6069c0c680270b1e094c0b982511605094e2c7825115fd05ce01f8175078202040c7858f004e042c24281a7031a05cc1668251155105ce01f818f0b1e009c0b982518e1a37520b9c485021605d41e08081007e016c0a1887f114a063c0d3818d01ca220c5648a63110224a45548323059e09e413d8ae102e60f140c58a0c82e714dc0c589230706283442b84dd02e60082013c10b090a00fc0ba83c1031e069c013818c834f20f41d287d8831b05d41e08081007e016c085814314e2240c4418ac910fe298c45288811142063c24281a70096062c464818d04a2001454f827904a62d241bf8429086624b20c6c58f090a18ac10383a1031a0a72128c48500b6062c464858f04a2094c14081d7053b0e0c14e8b4f07d612d214ec455067231a2140c1ff0c3a2ca2129c38104ee2d22128c4850316075410281ff0c4625ac30e88671652244c58186930e321c6c26e8a0c8317062c70b862b040a081c0ea85bd0b8e21720c5ce170c56062a0d3c1750782020401f805b0216050c4418ac9149e076431581a7053a24d40c185e302da06b20d3c25103b218ac311803f02ea0f04040818f0b1e016c085814311062b24442887f14c622944408929090a0a04554832304f209ec51281a70daa1b742a580df0ca22bc42e68514834f232450682d509c2) (ReplayFast.packedGroup 6 0x20403383c10292106424981e10c160e2c0ca81c702fe00cc015855b0c4220c4268417d872209520a4c3c102fa0cbc31a807f045a01b403b80670ac6052410a88a903c218341c58195039e071c0bf80330e4e224c325871707a90856429807f065e05f41e081490c6a08b431085390c8618e42bd85750bee04bc10a850910921834353881c829318d4116805b0b1e237c30580e308b61a2432181491059158e1e0807f0102101c2bf43c1865e18d403f822d010201b403b875507820f7420c841f0d8e21742b181010446119425384bd0e2e22423a9ca610e99158e03f8081083e1b1c20c83dd065e18d4116806d00ee219c3bb875314e2240c25f845b104608621e0c3c100fe08b4033856303a10f06197875502fa18d403f822d010201b403b80670bee1b1c42e8195032607041c588bb0446040440083c111a61f5c38b874d12e60cfc470864b11e215d428486ab058a0b0c1b0824701c2118c37f830091e3188429c48e180fe23663108c668faf1e6c3eb8ade87831ddc3eb881d07821aa416282c306f2097a3bbc4750eed22ee363863508ca129c249843d0e2e1d344be888914d212ec68f84550c1e2fec29c485d8442087c23284a7092604043bbc7170e9a25f44448a69028212ec68f80d313f91d5602d86350b1e01fc1168db68ea7160c07181408ac701fc1978635045a01b403b85630dc622a436387270b06038c3a986551062208c38b874d10ba25f41f183ef11122fec66d475380fe08b431a88a9065e01b403b81b902fe088401984a709261c5c449472798d2190c411817f0e2e22ea2b1c07f0c6a08b42b181b902fe088410f803300561194249810108b62a0407185830ab1158e03f8635045a0f4e429865283930d84266417d80ce01fc0e483d3045a05f40f0860b071606540e3817f006600ac310855b8b06154a0bec06700fe02040e483d3065e18d4116817d039e088410f85f7094e124c08085630eaa190a0bec06700fe0724116817d03a2156c0bf46e18b0618e22adc08100fe08b403381d10062064c0ca832f0ab60a6c161455b8d4a0b0a21dc267058505f603f85f7032a0e2c0c98067010207241e9832f0c6a08b421d800f02fa183c2ad856f0c862a0c111848d10921274393875304ce1dda0bec07f045a18d42fb870d065e020403386e1087a1f5c11181010ac6190c3aa87d9099a1b1c18883610e9a1a9407084630dfe25cc0be82c28eab11d442485970ea623d221dc1290a861d5411143d380fe072431a822d07a606541c588a90876234e4188abe9153274456b443b80fe0f4c0ca838b045a18d4371870d065e01b403b81e10faa224c30785390a8215bc2788a830cca0c421e9c07f045a18d403381c90dc61c34197806d00ee071c0e785f711520f4c45d880087a701fc4548067045a07240e785f7038e18d4371870d065e01b403b843b044a0e2c1e988bb8066224a454c635045a124c63485630449224e363874d12fa22245348d1f1126160c0718cdb114f11545fd48939a3e190c411885d08ea0fbc25d8bfb1af5224652b874c839318d4040807f080e0e2c0e4856f0ac6219c11681e10eaa0882433c1c10c71072631a807f045a10ec0e081b7065e01fc0408419083e1c3431a822d00ce0724433841907ba1c3422d84bf12062984510863890cf0f74116821910bb208c41c84750d8e215e3a68a5709790cbe31a807f045a04cc19784a3044a088c0ca857f83c20e2a15cc34705720d2a197c1330c6a01fc116808100ce104c2bf81c7043e08940e783a9065e182c30681df0af6215c429c6210b0515fe31a813300fe019c040822d0326219c42e8413114e003c131889310a615dc2c1857f0446183432587350372224407d80370d0a18843f648a780fe019c040822d0c6a064c4338413026601b403b80ad03be001c111887908ca125c08988930b2e0972449c853065e15fa42ec4130266074442e83a910a615fc0ef832f0445219e03f8081082608b403388670a862172433c53100fe064c0408413026618d411680670bee06e42a185390c16003c111826310a60cbc2be858f10ce22461a682c690cf019c2d9870101ca25cc494854b09b203ec01b432f867a0cbc15e485d83a2073c0bc8cd890af104c0998635045a215c0bc81b907520eb400782250fda0a2c32582bd065e15ea42bc4130266071c0c9800f04c60ebc3ba87350afe214e284828d058520be1f18d42901f1ff406e8a868ffb05040a2803b17751a3e2f387130e1e115c34786470c2a36843fd8a0d0976295c3d1468f8e261c3c4a8894b14d2298462387a310b513864a8894b111229843d985c90f46283407084e08b931c4c2e4403d915622240838143007a081a270c68f09c205040a281770076040c3efc07514091386314802708ee1ff4270894712a2252c4a2833f111229a45308a4d0282344c25d87b30206111c2298aeb1576231c20082d7002a0bf437d87df0cc61e7e389874c89c311dc3148b970ad617744078a610f66138425e88fd149a24d43cf88050e2628343d1c6fb0d761d3a3cfc7b30f3e2c7c37d874e89c3203c53087b30f461d3c3a686fb09c1203e23b89031a2612ec223845311d11ff623b814515122d4c53883e307de111c4a58383172e15ac2ee89348d1f18a40138cab16de1a3c4a8847714d20e8a3f5c3551ace003c05e830a8a6f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec0ac849b044919be02d866f120629843a5874d0dfe1b1c2cf466f88ae12ec66b84650452089207ecca501e2327429c85870c7a15dc03180610e7a03cc386808d00b608dc39c8ccd0dfe03f228cc8df01e232740798ca50a721c34046858700b619bc641863100c2018c48a85190e621cf407e86ff0aa2208c6ab40fd88ae034407e88ff12060cfc53083010e8e091c36386cb0582054c62c40fd88ae12ec66b846501f9146646f80f300b619bc48a8ca50b0e03c464e8c8300c6034429c870d011a23d428c874712e625f419f8a6912252456318808d0b0e08ec32986011086190a489c457097613b413782ff08ca0d5c16483408a33237c3378587011a14e40788ca5193a320c03188f509f203cc02d86ff0aa213644c584f50cce0c444898083122a20d441885ed08ae13b45a38518922b023407885870a72154427a86850fe523d602d85510d96262c27a82c10cce0c441ab466f91be03c464e8ca50a721c34046858700b617a4337863f0aee13e403188f511e2154426c898b11f61b2c489c357058123ee3a6886d0a2523d629c85870e621544342861b0f9a1fc2337c70d11be03cc04685e9194a03c464e85390b0e238447887310c7a15dc27c80630aa213644c586850cde17a402d88f50106219c28a886d90da25ea47ac05b05820db423984bb12022b2430d89e1175923c602d88ef8622199c53d48e1811a016c29c870d0b0e22344ff86cb0aa20d5c1458a1891bf14e42c38554908311cc51f408d8b0e14e4420808c91770fdc27687b594a206ca046c5870f6a327404647b5813226ca1ecc15d02be09041b6408d8a72161c2bb86050c620f643928ca5011a14b42ff861b0f6921763598bf69083140c3f0cca50aa91f762c389f88f0f060c533466f88ae118c41287f287b31c9429c83d90146161c0688ca501d603cc2818bdb190615dc311863f0c0a18f45938529173a136427487350fba19bc3c347dd890a016c38686c90fba1b3c37882cf0cd61d1c352897312fa019419f88ab03020bfc0f382028fbb016c36484850c361fc43b088ef0c2a2c7c3d28a4310091e1e1b689688cdf016c330c84d0e310f660518587193a13ac2948c9d09d603c42c385690aa50a86311873113f507ce30c81f3054205642c385990cde0f6456d866112c63292337c62908ee1b2c2c381250cde0d44079855514aa057a337c61508ae1bc437d84bb120624145308a5b0e9a191c38985cf156d16662c3841f06ae02845098c2b194910a63588a0c854321040ac862908ee0a842cc84290c321982214c6cb0e9e25f44bd8a6914b610a463746618a760f622ccc2a102b207cc23b85990e1a186465280f3195a115c3658a7d09750a860ac81f308ee107c0508a130c3206261ab80d1194a03cc1458457057a062425d41f382b21c5c2cc815903e6210430c80a1054212bc2f8c36301e6057c2ddca39193912be38b861b0c2a18a423b8cd70de223f44818905149a298452d880510061d343238691095e173c65045ab86c6057a2ccc62908ee09543a5897d12e229a452684bb097a20142dd83b90c2a2d0a214cd33097a371c22485aa87b32c9c697850109d219aa150cb270a06329439241f38e2e056423b8429054207cc3a5874d02721bb41ec42a18e2e18a423b85990e961d3415089bb0fba200a2ccc71712fa25c45348a4d1a661f8440144298e2e18a40ac84770b3210a44be897114d2293469984bd10060e3c21685ab87be2aea214c7170c5211dc3a5874d0d660a844a889bb0c8e201440185ab0b761b4c2578ca0854321bc5348d33097a0e3c1ef82a1157610a418e45998e2e056423b81f30e961d3443385990d6619bc33186ef01e61c920f9c93d0e2e18a44b8897b149a296c32381f3100a16ac2dd85f08b331d3464688b907b31acc33141f399ba20720acc85d11260dcc1b381f30e0205642ce88ba82b3237c449837307b20db41ad81f306ce1bfc38087870e2e1214378841d046a16643308181039e05640a88cf28b331b2c2cc46618c521d344be89710c2a22ac5268203100a200c0eb85bb0cc1237e449837307b20db41ad81f306ce1bfc38087870fea166605188df0b3222f620888a9940605fa3fac6290e2e20723c3c717090a17dc2fc86290d961d344b88a4d182a1ed21ecc89306e60d9c0f986ff083a08d445e41f3883a08d445488bd07b2224c1b985cd03e60d6c314871704a912be1c087870cc10f664498373083a08d40f988a906b61c6c31487170e9625c45268c051ac107ce449835b083a08d42fb88bb02b2073c47083d90caa13443fa84af070e07ca470c41d0bee1ef2454c61b0bee22a420e82350f7a2dd41ec81f3846a2dd40f9817f0012066a0f9c23503e5237e20e82350bf2028c0e848a9912622a40ac861b117717dc59d48a9883a08d430d85f703a20eb4598489390ba30da02fc05f0589219e365874c90bb2c8c421481d8d9627fa40ac5d712691f5e3df8cc4854f0a9c1c88a768eef29a4495475586b22f9a393cc8f15d515fe03f8bef15c6146a2b1c3e115d50cbe04184bd12020cbc5278ac90362171c28d455b85b603b418343f184920fc46748a650565138e3a78a4b0c8d0f063e7848f10290cbe36580830bd224044818a4f110a2b2453081b105660ac43a6874f009219ec3688b0484ab2acc323421584ba138a0a4c07f045a) (ReplayFast.packedGroup 6 0x12bc1b6800d0b0e14fc01a8ca5028e11ec2bc40358a7e00a40468063095e08d4117805b06da161c1ec8a13193a047c01a8669083617a461982bd05360f444ae808b8e2e13d2032c02900c60db407e406380520db4006808d0b0e016c03380a1012e022c08c853d031215e431184f90a12199435586a700c61ce449140638bd21b1c3ae8b6e805302342c3805b0052054c03182290142025c075818918ee0d5c14f80648453018c0148153001a02342c3805b029e0a7c0918d6e80cb188c032864082a7161c079836318ed053e092835702c50536411864280c7018c0a5c587001a03c464e8afa80c7018c2c380970a7a1552031c587001a14e436f8587005205742b48554805300342c3805b005208c4114847700c60f740a78101193a04940a3814b029a1c5c25e88fd14c60c8c13a81530ad21f8201ac0350aa5054e29c86de829f00a4006858715f5018e0148535029e237c0068587194a054c16280631561053e0148631029d10a635e84288a6b00a4118822908ee016c0808c9d024a052c0a68717058e097c66b88fd14c62c92114c229028e237a28ac509081f1aac1604229805218cc00687dc831300342c38119119d053e00685870296233c04b40fd81e6161c07e4029829e00a400685870482048c4e6414f8052016c006808d0b0e0284114814f053e284c0928357194a328c1458465093e14d42098b8f1012201c0c486ff0fd90a7e66b8903120a298452d894302af323430a8b5b126a323c3a6874f0df632da0a7c0a10b0e17c207ec5bb0b5500a602d808d0b0e03f405082290c52055c079866f0e2e053c0144157845218a4014868f029f1b1c48940fd801a02342c3805b01fa053c2bd857d0a7a025c2d5815714260d5c29a820d80c632920abc71700ca189422b826f120629843d9874d0c2a05420a7c08d0bd2016c0918c9d024a052c0a68aa30c5201946778a8a81fb02342f4805b0c46191c4a88945115621bc52680fd0202048c64e812515462bd410380110e2e27fc401825506460c8436980b91b1503f6311808d0bd200342c3805b01fa16ac0328a1306ae32941458b3d04820832032c5e90c8e1c5c23a806513fd03f604686230c8e252c435800d0b0e019c0a780970a7a15e427c851509b2154a006c08d0b0e016c38680fd0d1a199439d87370d4a1a8435186b50d8e1af436588ef001a15bc20780a102ae025c2f4885f0c46191c4a8894514d2293414f892308ea095425d84bd10061b4c1c7842d07c22b4a491c41b057e09742fe87bb0f7a1dec41b429f81fa023402d86b50d96103c05088ef0d8e1a84352829f0e7317f449b440f8ade023402d86b50d961b1c07e86a50b0e16ac14f836d08360b1214fc8ef011a016c07e87370d6a1b1c006873b005217a423a80650c8e189439c8615191a05466478b5a80cb25444a58a6914c20a7c25d84bd191a111c1f08726805307cc114400d8ade24b4477808d00b61ad436586c701fa1a84352870d0b0e304c49b800d0052016c07e873b011a23bc35a86bd0d8e1a8c35287370d1a3294207815108ae01941378193120a17a439c8a5b191a1854491400d80b605840b1800d194924de1b6841b064a1eea496c08d00b623bc35a86cb0d8e03f435186a50ade00a4652808b095e019420785fd0325248e50689159b42191a2b7c587193a15bc078855491df03f4351858711de320c64e80f1005123be07e86a30b0e23bc64145ab81e616aa477c08d00b61ad436580fd0d4a161c64e856f028e052c0a687e18aa600d416046b591de1f8435a8237005123be07e86a30d6a161c47746b58fc203f435186a50b0e245409186b5124632940a88d9e92471f842c38915024603f43518a41149218fc42f491580b61c3407e87e1011a1cdc31481f31227179c4ff48f586da31da27ac62913fd00a607e8665011a161c2ac85550ade057401484f491e31bfc22c8a590e8d1f8607e86a30b0e1f844c088ef990603c464e48e190862fd2446c5bf0b8a2012438c475147d1f8602d870d011a17a407e873713fe1a8c31185870c52048c640473988ae25f4534826f097e1cc41fd861b0b3d1666191832104f633f2257c58706da05946528ca701e5103e046805b0e1a03cc39c8903120a298452d874d0e961b2c37f8599095e103a2ccc08d111a37342cc473988ae335c25d84770e7919be092835102bd146614383bd90c6198a197c2b1056609ec1ce801d1bb90226438862c801b02242f4808b0d9600e4006806707ee27fc3a6832f12fa25d444e8ac9036206cc572893f0b8e07ec1de8ce6881f2eb43b7873080a3014402b857681fb103c07e85390e1a02342c3805b0a32022c02880570d96320c2bb85e90c4627fa28cc5390b0e1f82207c0fd0a72161c52480eb0aa903f629c808d0b0e016c46f80f1194a03cc64e851901fa19bc6818c830c620184031840f046e194c2fb85cd08ae27a425d88f50e1a016c4808903102629843a3804f0de215444c589e305e627cc2d88afc8cdf237c28c80fd01e2329429c808d0b0e016c478866f0c7e23842f381f28cdf237c0798587011a14e40788ca501d6327428c80fd0cde115c2bb806100c61ce44be8a69097611dc11489e88e731c3402d88f50e9919be02d8969081f23bc1ad40fd81e232740798ca50a721c3404685870e621cf431e857700c203f43378235081e)) (q (ReplayFast.packedGroup 6 0x34c06d875c8ef72bb45bc88668ebb2d6c6bf8b55150d1c1e386871716151bfe38386ff00b5046e115861b0c2a2ae441d811b0e2e225c3a6807512fa25ec4448a5b028235fc5f08b5a8e77188c30d8837104a179c38b89fe8e730ddc0e947098c6a1c5c418823909a2119438485cd0bee17d44e586c910ce25f44b8897511122934564813f0a3a146c082810918ce22345124709906208e432a4031847210640e78193032a07442c4803106260b0c163850105360d5236fc41906c2099a0a3c70d0e2e051a35ac36f13a91a9e11c8c028d4720d43f9444384ea110a350c6311c211a2e3b78b308cd309ec35b82b08ccf11741f584bf10220232332c58f0a45196e16c8308878b169c2f18191036103fe20f83c481f703ec00580fe84cf08ac13346578ee23832321c5811761180e1a987588be3209454845cb9042202a2ddc5831b21157e2af8c708b7316044af45ab88e61a2a14cc41b053116962c18d3e860b375c3ec430386060c122c3c8251a0115be1b0895a8adb1c5c6a945698d9237ea240c48110c914d623b878c89eb160c59b44d38b06195a257c23311a50a9e33a82a6878320941e044a18b062bea23dcb1319c50f962ce8d9487b316446c7429d86de3352148c73d0e110a3e1a78cc8849f160c641422f8b0623820f9c58d18f900c60188d2682bb1374362851c80bf017c0ae417f892e0a72059c2db068d028613a80618e2e08ba02fc0611492017c07480a080cb1dc4598405f8b220a440c4805f00ca3172051c81f0fad017e0f98061149203a40bf80a300be1b2c056806708e60f64059828f089212ec4808903110a2b2453088670e9e1c4438a800d0df233dc42d84df0c3a145c28e85b916b502ce23986cb07d6371c4808903110a298400682b1056602cc13c824f10c10f661ef827705432f8c25e428f83e6018452480e902fe11cc051805f0d9602b40338abb15d60e0c006828f01671b2c433874f02b61c54059428f918e25f4437828f021e09e45a4428f92ea2b2454384df0a2e14742dc8e1683e70d9c44940658c4201920bfc351022d045608a8b6080c301840aec72102b10186030817f0bee08dc0f9800d0b221bf41e383d9120629840ae87470e2e0a3a0aec00d03e61bf4030805f02fe16441e383d91206298452282370bee0a845198503138a29040ae8603006632721ecc41d08b617dc1ee84b7108211d4414852287a31bf452243c786a208dc2e58b7102c50a8636585a317e507ce0bf82370b2227ba0bfcac300c2102c30d841d00be0f740bf8a23054207cc3e784a10c821e5c40b42a1883a0f7440f81f388ea1c5c25e890314c2219c2c68a4082ff102c0f987cf18d5056e3778c8a80c3056c030817f03e60a8430d881e8543018430d815b02fe018402f81f3174e1dbc3e682a10f7a1e3c1c2cbd30cd50a862e685f90f621b2c15089ff0e1a0cb631e89fa82ff2664030415986d6314a030c2370b4a08dc2fb81d1146a056c0ac805f0b2227bc030817f051f20a4269417f96b2240c530817f0c4203ca0bfc16506a21c5c3a386fd001901863658d2f164e00cc030817f03370e140cd415b831217dc51a85910326271452040a18c32237a02fc15b01e6017c30c823680bf056c14780e9001e107c0508363065a017c573432d883e2d9a193caad0e9a295c14fc4bd09760e3c1da84490e51056e14780a106c6056c148c189046d056e64e815a851f107c050836319d9099e2668b67092508d611d84d6845f1c346ac8344845320dc3f941a38e2e37bc6b041898c3200320a9c731103e206c4e48d7281d7207c3d88c3e811b09240d1402988fe0f940c28277078d00362c3808d001a00a403288df01e232741178229031208d407581590c46191c4a5886b0106016c365815281d708d4311808d00ca08bc114818911be00a402d80f3194a00e40788c9d01d61b2c2c384e313fe191c37886fb12a2252444e863d0d96062430d87f50e260d6c42d866312d2260c431808307e20ff408c876d00f108a602d808d0052019411782290c7a08d646f8587001a03c464e89f8845f237c0788c9d001a161c6b7422988ee18a41148a8b0bce17a40f9422987f20fdc0f9420d8ee22eb20c4c5e70bd205620a9c51b09f22f6a0a5c75d0c8d04662f1832681fb18cc4fc408b87ee020c27685d7030e294a031c0630cb501962c3814b1301018e2e18204806b1c4c3878ab68053161c014836d006a08ec0a988f5194e329201ac02906da00342c3806300ca00d40928a1301fa03c40758bd50cce311201ac61b0232016c046802900c612bc11a822f0bd200d4363808b06da3254162411f931a01044ec85b516b5046602d808d0052018c2578235045e17a401a86c70116186c412805b011a00a403184af046a08bc2f480350d8e022c1b68119192a047c65282910f95047e0148063095e08bc11a858707b215b42aa411980520db40068119193a047c0a3829b0d520f042068b8d0715051e1e883d710350466006858702be08342be403580ca02340148063095e08d42f4822f00b60db40068587083600d416382c504ea03f408c83d90202327413382630cd60a3c354838b028e1ee43bd83c10c521c5c2428b810c8d051e41588370c521c5c37f8254823308d404680f117ba04642fe87ba82330cb430d8bac81fb161c509828b194900d6014841b00c6) (ReplayFast.packedGroup 6 0x12c0948081047205fc3658145074a332c44186fd0dee1bb43898813045e283430f87e31bf22c7c2ea87a482ff008c094818d00b504fe24c85f082531e6c0948aee82472d444be4025940a10a2011c0230c360094115812282531e6c46c41238c6a0f4a08dc49706fd00960118025025100ce29c863f0b0215ea018c007140a21e465b8112804b00c408d80330d92008c01280810c36048c37f813d81c20e92091c033004a0204018811b0d92008c2e68123020204fc09e89b11002160c29c886701ea154c4ba84d9159232f2091c123080608ac0bf8033004a0204018811b0d92008c2e68621049e26c427c886710da146a0c9c5bf16b504fe37e80e3059904f60918403045605fa019c13d0456048c201837f004600cc094c61b0be900ce08d85fb045604a436f811b00621b1c01180250b9a1bfc23180e10e9e25cc4be8975067e2224564881306020bfc06c86f30c3e00cc0bc862118ce1e6c0be813e82f301dc00f851c827f281449c88b10f06096433f87a4827b00c401180250936125c38b813d0dfe118c070874b12e60cfc18082470c36188463384c50246100c11582c7025318d404d8129037d04f6249849b023600c40118123080608ac62d836104ba211c31a8215013606fc06380bd060d046e011861b0bed033e0698d40818b007c06e83008067042409e40319bce008a015c5bf0c5d009601186210019008e01186190061008e00680231076074c4128717106e00c40918403004a06540c9838b00660ea41d681b500561d3436482c305361aac30c86a50fe218143638c92805700940918195071600cc0c98179001e077c1d683a90062008c01584c5107608ac062813f01c21ec2062c7390c32077c076830d0fe2031c3c64033806600c4011883b03a6209438b88370246100c11580c503a217ec30c8724818b019c062874d112e25d40718ac90a721c942ab85e7150900ce0188025004600ac262819502460e2c0c98837080608ac01983af0fd218fc067847b0396077c11140cf8bf61864067820f04d5033e11180bf0c16003c2c08d7880670094011802b098a0654091838b032608ac01683ab001e077c05e8b95044500ae11581230806133423280231076074c4128717106e00c401588890236041401985e70d8e27fc30a862516b61ff406d8d7e806700c4011883b03a62094012822b0246100c2668211042e086c0de402b804a065411581230806133410d8193004620ec0e988250e2e20dc4be874d0e961b243638569014e099c14d87010d4a1aac6494025804620ec0e988250e2e20dc0918403045600942328493098a033c0158101023625f43a686c70065046e444886f02820c8406880e11a7900ce3648032819f00c40118025098a124c41d81d3104a1c5c41b8123080608ac0dc811b0067029c4e981c6805700942498123080608ac10f802b16220eb401940c58d921b1c0534033843e18343f8402b8062008c0128493106e048c201822b0c1a077c2fd8acb038e0eb43f84025845618fc1128221018a008c41b80310246100c3058801004a17ec56581c7005600cc30c80ce83731b1c39d40238246100c115802309a1033e2c08552806f183430282208047124c0e080310246100c11580230422077c58881c7159617ec10c40238062303401b822b092e126c091840300462c440e8821b042e019c10c81c90bce2eac2ee85d115962d6c0dc805b06d203ec06741b98e2e1b2444b874d01b625f46bf8d1c804700c411584930246100c2e681c90372071c0c98217004617ec54d40238062303401b84970936008c0dec6190b0214e4307857b0aee1f440de402380b60da407d80cf0046003a0e4c031181a00dc11584970936019c10c81c9014e2b2c131805b06d203ec31f8129019d098e38b86c90eba225a10cca9b092507264cc849b092e1c5c36389ff0e9a225c312897d12ea038407180d301b62224564881318b616146d189a50a3507061d687f2837b140418841b9843618140dc4037831200c64188031045618d456e40318c6a08ac41881c10246100c2688493037a2b3462d80310392319c0df8037042218340dcc1c7075a1fb201bc22b037e0d540918403135e064c0dc80fb019e003c1318037075e1a1427840cf8a86033c173860e837f026c0df81df043d072611588310ca900c62fa80a7006107060de88310456048c20184d10252085c2498123080608ac04d81c702f220020dec8310246100c1158b0f106206f424b822b0246100c0e087090dc5070606880e101c607920dec123080634b20dbc81300f21e9c3d780810bdd048e3e58635037a0784091413f88320722091c7cb0c6a048c3e5822b091a088410c87d90f36087442181b7020212bc266841903821b24329874d12fa222432587e1027d12be3e587d90f360874418822b0202132425781d10ca6019c325813f110e25ec510464b81c6160a257c7cb0fb21e6c10e884302020e1c2e685f50c961b1c3a6897d12ea222456484af029224cc09f44af81c6052409f4219843213420dbc7cb091a08ac11081b90ca606dc42984ae8fc302042c441bd891a08ac0de47dd84920bea3ebc7af0f5a0e7c3c08d068f9718640f0861b0c7e1f5413547b9915207423d8c97d111205040808d9a8f1b1814111475d81a2038c392411b8d921d344be88890c4627fc08d86150ba2))) (q (q (ReplayFast.packedGroup 6 0x16042f585cd03e614940e885810a4a13a40b880a90ae905c6006805b0e620a8c39a40a98b0214b4033800d0af208ac054859b02e218f20f9c5e90b9a07620f0c47510ad07662c085251ba2200431f857703a3153439241bb8bd217340dd81d109d2160400689a10a9a140c2968b1300a215e4311863f0e62076439a41d18bd21c920ddc5e90b0217342928503134215620c4c61b0bd620dc0c48213123d067e38b862e831b03940c64189840207cc2f5819f0c3628b42638188833f17ac5918263040207cc11c85e90bbe174c2f585cd03a201f41358717007e186c3458e03033e27dc0f08b5b0376080a0cfc66b033e06ec5ad419f8c7e080c2c0819f0a7e08242bb41bb8376038c091426b8bd6186c51642678d661afa131c1f3047217a41318267007e0742133c263040207cc11c85eb0b9a20ac38d87bd1662135c3c783671b72042c268887f110e119424a8a6312f61dcc09c866b088a1b3c65b8c7b1419098e2e685eb0c3620dc2088b38847317342f5861b044908ae63f85810a4908961a788371b5d083e130825f04ba2f6439a853706661faa100c20f0bd207441b085eb0b9a186c41b84d7047e0802110c1df0f75083e30d820e8437084406a80dd042f35fc5438069028508566bf8320842305140a080731afd083e2f581f30b9a0bc4139836d019200fc11f871a81930bc441b868b1c06186410180c9106e10443458e0309260aac4fb8384819310fc06482e4840718fc13542018822124c26741f39b7e17ac41f85e903e620fc40641f38b16271a0f3c06d0d81078e3fe8aea83971b243a741c7801a0db42c680a5039632740e3816283bf0f5c354829a839716340ef802d039623d20efc009014a0db42c681df047607cc0a7802f124e140429441df800e0db40528be50b1a077c509802f000e35945f241df8012249c28085ff1ba107461b381bf0397062411d41c9814a098416341c78c3208ea0dfc1f30b1a307407788cd18f106f6191842f063d06ee3a5874d02b61be4359885a82ef17a440e413f88f2282a094c41b108608d208bc117078e03a452440238d761d12003c007001a188401141118406081c0ea81108047001c0c480070b2231a2003c0070c36008c41b841d025206f43f787f317a61dc43b7866b17b21f541c582950f260f6c0dd8e02813b1a7401387d5069e2f645cc4023800e185430c80231332012c0bb86c9038e1d34386813f013a15ac4a8888902820514080808103c50276003861b027e008c4cc804b02ee18545ad81b9037a0d3c04e8499104a161c26741bd800e008c30d8027037a06563e68718827f008c0038999009605dc3648615038e1d3c09f8195037d071e4be897b1112296c0dc856b16b506fe01180071332012c0bb86c90c2a04fc2b58b5b0372221c4bd874d0046001c02581771332185409f856b16b606e4443897b1106204c4428881114224d44c789850df61bc442d8cb3111e1b2430d87130d2e1a6c0e48645037e0fcc15782b105ea2e2c1f381ca837f008c003804b02ee18545ad81b910fe229465988f900ea01ac2008861090e075456241b98282051403a8400827f1bec37886c90c36185402589511296252444488c314c2204c0a081450e9a041c081807503be10040e085d11306283434b81c70f4904a601180071332012c0bb81b9037e04a436481d1028205140808107020601d404088610c3232cc313856b0ba227fc38685b9033e138409f41e38b02067c5ed41d18046001c4cc804b02ee04a40dc809d03a1077e30a8cb316b6218442d807504961a6c157409d8d9229c44a5804b06522e5c30c85cd0bce067c04e41d1837e06e409f41cb9576075c0f841c995a2071e3d683950ed904a60df81b9083a20dc09481b9037e20dc631841d0046001c4cc804b02ee06dc4be897b1112296c0a28b9700ce020430c85cd03a2160445e41b78c52012c45c87b3036e24244758a0d10b6231448581c70206070403a824b028a2fa4440887f067e229430c861516b6173c2de84e50042078c0f6820305f611f416b41c7836e22e43d98909118a216c314804b0282220443f8a71067e22944a58b970c2a2d6c2de8207040211f424181d503ce0b5c3ee8aea8383041c0818a04837f186c00341b9800e186c0dc8023000e06f401384d108061f3c38c41b98046001c0de899900962f14443897b14e2252c4418813004e05dc24a81b90b9a186c30a820d0d9215ac3f989350ec2263c56841bd804e10820dcc023004e1254247840308ca001c4cc804b178a221c4bd8a711296220c409888510fe229408581770c3606e42b587f30d920e343b087750f2a074458880670302312c0ff81d7157626442d485dd15a106e62088494836f1acc3cf41b58efa0f0204ec5810d9202740da870d0c0e14b20dac5810b36003c0988bda832b15ac349417f80d63132094c49909a1031e59e80c70685001e0118007009605da003c239025217d4003879b0c661b72003c023004e04a46d9817f108620c40038db30dfa378a003c04b0d92009c2fa83a50e9e019c03a806b12e625f44b88975067e22245268141020610040038a05127622d43108de1033e118c04683010c3e142c60f82a5036e18ac3c087da82ff04a40bf8621137d05fe4e18129804604a4013817f10621a9c3e2835d0d96012c0408c67031b1c041d2417f8046) (ReplayFast.packedGroup 6 0x160c41b884483031264515413d80b601540e980070106012c0a2888712f620dc11f8bf9036e18f424c81a8822b03740e04055801a04f40038115000e04f41fe85ed00b6015404186cb01120f94483877b0e9a2ebc44c899b01a600640848975036606c43d78861159212944888270827b003430d884300b60154003813d1b72220c4438ac912f61024433413d8c3603c6119822e80ab003400380f100aa045602d83fd0bda1b2c0258b930f42241c54688830dda1bdc34d8a4f1592204c5068cfb19861ebc487827081e3003402a805b000e020c365804b1726220444188871142293c564897b01e2303c674851d022a146a090c5830c661cf461341158096016c1d2889702721bb434c885b141a2bac487845103ae187c0f8816909cd03c600380550c36012c02d8b93110e25ec04186cb0b9a175c2f180f081e7160c66740f18096016c44b88430b06333c02d81390069015630d8233092e04f42ce835b024212444de8ca501e603c40298055160e04540ee8340827b001c09e83fd0bda016c24b861b0466020c1f288990362060414943e587fa17b404186cb14e2298445f886b17262bb4563874d02720acc0bc84c8852718d4149413d8c3608cc25786ff1086001c041805b07ca1b2c09e44e5911222746e742f58c520bd43c08818899b09dc5f544c981a600c2262c6c7080a25f43a7421d8e1a08742bd44af90862fe2248c2330b3a04841ad8160891b0fec3638a7e890f13a439a44838f6617243d1866288fb1c3c389885a88171e3c28443cb8796026c39e834d04c50f2e39e829b04ba0e1c1a68b908147102c05143b7908221c430d82d18c7608b4414896483f720dc6a341f592da35120dec40f0e69067e018874c8093001c0c48615079629d40a1888110fe220c4508a63149e06cc0d683dd076e170c6598863157607d40fd8b2b0092067c0de41fb800e060c5ae81fb05a2287418d871501120a120fac00703a6012c11f862903ea07c4412844d18c10f2e30a8007031211f40e9804b02062d740a283cb035911f630c8615000e06246bf8109020a2d6c430891108fa06b444c8a4f14e221ac4a481450c8e03442df8ad90e4911f630c8615000e06242e185c70c8e25444a5888910d6051456c80d10e49112e0b583910365108631e81a887ab1be4380825a832b09e403782b081131c5c003842108620654225807d0096042c09d888315920f5404486210811113e6748c0f1575102638b8633000e160c204847d0ca102261ea80070e2e10842188195089601f4025810b0276220c4428a4f10fe229438a871107fa1b2444d8b5705620acc18a8279011214344d143d5800e1c3438b842108620654225807d0096042c09d8883159218cc22785830ca211f463987cd0a7227ec1ea85750a021e6223ec5cd0b0601f438b86330e1a1b2c28d847b89f2309a227c4310e2e10840ca844b0096001c388847b0d96113c516447b8842065438b86331c26108421881950e2e112c025847b0efa001c03e810b0276220c4098885149e0ff43648b57056611f42e68ce903661eac0b6867f10a111f638b86331c2111ee38b86330e1a30fa227c07d021604ec4418ac9149e17b41fe8b57151a05743c38b04889718cc11d8adc887f1c5c31e843e832b186c2108717032910c621087170936190438384310f99111638b8641093610fe3e687068863001c21087170936016430d823288431c5c24840598e2e19043868707103600dc52f860900b110762df851a883332dc0e08105021200c2196c141028a041408487de85cb1f341fc881f065a1e3c3c884190ede1dc4335838b0c7a15041728b0a88330fe41ee881f16610cb640f832c83271bfc1d2874f09c603544be89750c2622245648ac70a36203c0c9401d81061b2c1fb88bb09da24045278885159206c46c9851d0a3600742db84e70b8e15ca207c34d04c20b1c15f8d9700aa2682201c45502d60fb40d78a510969100641c8a3a87cf08b42fb83db8c6a2b5a1ebcba3058d0f4e2258d4881bf161406f83c78282051408281e687830d346158d18875b0d3461583ad0256026a1d6c34d058e097c61643ab8e2e0d5c51b43a9907a2ba21cac5f7107a19921c2c25f001d0e06099872f1a890dfe25d84bf08d60fbc55d4333846628f2194c3df09790c4601d88d514d20c0417f84bf09760e4400a80b71a6d0c36080814102490c1e03d8dac85eb016c054800d0c8e2524409894b10d62544444807f0a3630bc5638cc3028a02bc42542f198160b5a173c7230ea90b9621c86ea8013002412f840f124d0b5e1c5879d1b75085e056844f042d037e06f8dbc859b0a2c04982c485870fb41f08aba85570a947008aba854b0f84688429b893e0a2214acc0104e72394335426b870211c427e4217815a12ec69484be84230d344ef873481af084406f80d7042d098e16d8345056e0c2211cc6230c523612115c34d02620a2c16282c10f3a098416c82098e6a0d12101c42d086a12ec48e831c84031acc158869b0e9907ce35987150e99074637c887a837711cc23a86410375054e3b8876f094e054a0ddc46508ea06a640f880d02a502b61f08d42815318642f485d30b9a00342c081bb0152140c07081a900ce01a40398a03001e02b450041a98312115c2e98d35028a2d4c1f683e10352220445081f1196610c455d40a98bd2)) (q (ReplayFast.packedGroup 6 0x41418e83b90ffe201436d8da111920b52057c457170500de047822a803f25444a5888910d6050c0a28ac70a3a02bc00d8a048033003409c8019006e007c0258d08827304e400641cb90462bba09cc019006e007c1fc805b0d9602040fe897d0e9a1d3c368804b028a2a24441846f08d222141598201072e19ec56940198032003200ec939063d006601b801f07f2016c00c801d008b02043658045097d007600c8081006e007c1fc805b0d960074022c901120622145388a6105622bb418b874c803b00640408037003e0fe402d86cb16c6347c0e281ef065a225c44183151699006601b805b003e011400c85ed129a123433c801c803301140408019006e007c1fc805b0d9608142f38d09097e24044818905110a2b245388a5b05660ac428d81cb15d9011602280370102007c1fc81391b562a2209cc045006e083400f85ed01020fe402d86cb084e04e422a845715d622dc64b80d113422a3448380390d360a1a106c0810032016c3658045040b08b402d85390c6a134c2c1821d112e03442aa4045803e179c040803707f2016c36580451202240c4828885159229c452d82b30562146c57681450397191c0bc85bf015e2bc2022c01f006e016c36583f90102179c5b18139084e115447188f7091201144be89751186204c3eb82b282730eec1df82b11b3a1eb2022c6cb0e9a2d8c04087fb105e0bd200cc00d006e007c02d820501020fe43658d09167e2404481888514e2298415982b115da072c09c8201003201140578cf0840b116c01b414b966a1c2a00fc01f001903ae44884ba808f127c3998a2a803f011c040803701d6007c085847314f1007e075801f008e065c01b808100960f32075c01f008e020402d80370d9607f44be874d0e1a012c0a28a711206052c38b8473175a18f425e80eb05c9052e02d8037008e020400f86cb03fa25f4025814514e2240c3a6870d029620d43f987ef040a11dc25e858304a508163b8849f0cad07f6444804b0289052e00f80470102016c01b86cb0e9a1d3c025814510fe220c53888a5149a2214481894b0296065e106849f0841052e02a80810d9611dc3148b97097a173c2ed83eb029608140838197126a10b44c78a46829710ac474405588de0ca200fc0470102016c01b86cb00aa012c22d83cd112e0e945a98d5514de1bfc37686f708d20fac00f85f701e720a4079401f81021b2c5758abb115e216c34d8699003e220c57681fd13ea173c0a5405581021b2c23783df097a2a244808903110a29c453082b305622bb43a781390402006413e810319e1011e006805b006e01540d282a3008e0d046d58d54854700dc02a805b034a0a8a1a0c05b006e01540d28047106a2f2439a85ba834b020c1fb86cb08b6355427680d301b62404481888514e229841588aed0e9a04e40d241e18e2e07820d2c045006101560068055034a0a8e01b805b05261c5c23a82a314b2219a151c6cb0e2e0a8a149c20d094e10820d2c05507ce0154023c2a10102016c01b86cb034a011c3a783a512fa25d44bd80d3111229a45648a5b05260d02023c05b006e020436582a1008e0d040698c3d112e29bc238846b0ff60fac17a404780b600dc36580470e9a25f44ba897b111229a45648a5b05272b1c6998d390bb63684637404780b600dc1bb86cb01020d6c3878713052611ac023437781021b2c1f5867d1202240c4428a7105620114576429395d62aec149847c808f0004040805b006e1b2c53c84bb008a011c480888515920abc28b851b0d0216b455e435b88e20f7c13e8be309750d0604086cb05da0d043a68ccb12fa036c597434188d611c404086cb0ff60bd41f5867d14de241406d8a5b10c231ba17acaeb1576343423e42ed94f22d4c089c11301b60bb20d2c05b01021b2c0d281ef0749069601b84550892016c04086cb0542069400280d3028a225c4418885032e11c41ef8a88832f1c4c57588b7032e11f2150c4a90841069604086cb034a0bd423883df04fa0a8217ac45508921b2c5758abb052611f4151c1ef19950a4e04086cb0cf219ec66e851d124222244618aed008a0aba0d2c1a508e20f7c54484bd10ae036c480870f0e2628144428a0d03cb19ec15941a588aa11240e28aeb10fa281445b811301b6050c44b88830e2611f44428197850e19ec157409d816e02bc17f40558c3617dc370401f910a2b2449782af003e145a01bc00d006e001c02a809d1062160c318837c827b267c4ce84e514b62dba01bc05500b61b2c0038037013a0ff417a88250bda020c02581451106358c3f94037801a015402d81d3013a04f44188233034a126c01b8377082d00de1198831000e1fcc0f287ef09a20e9c4d08037032e108a0d2c05b000e02741fe85ed00aa020c3658717175e219c4be897511862b244098cc302f21ebc339839f0b6a33e20bbccb90ed904f602a805b03a6001c04e85ed086205da04ec00d00b604f402a8837013a0ddc14982a30665027602a88370526069454d87ef013a08cc24986350caa1edc268429380b604f402a829305470a8c34e4293800e062409e8055106e016c222817781061b2c0bb88670ef6332c4ba8109020a2b2428e851b003616fc43088da827b04f400641dd89162f6448f8771075d04f602a805b03a6001c04186cb009605144418ac9027a06a62c181a90b9a147429c88588353) (ReplayFast.packedGroup 6 0x12fc4f087a507de02d65038cf88063016c00c801700da01dc30a80e10c361e8c0bb8889028200c405b80b5019505de2f3805b0d8e24844cf89e10f5a1e9427383ef02ed032e45188d503e20bec1ce80ca825b03844a389511296228419f888914d229840a084bf0f460fbc01880b7016a185417d80cb03e1049e34781268137023c02d86c70c3600641a6809b095204b414f88970e1a334c4d08294853f186c047809b00320d340688295952609f639e8133053504b62548019069a019c13e89a1051604b45798039058909f61a68a93181623041c5409b80320d3402d8017109a04cc093870d1a8a09742ad8c9b0fe6026c1458b8e824f179c363874d13fe25f43128a69097612fc417846b015f0fbc683408f8c36005c150808f024e03840574127815201fc5c98a6f16a629c41f083ed08d6252c1c18615122902be00c80b901a202ba05cc415081e0a52047c61b0542016c00b8019011e038401a8d35028a2d4c1d98881110e11ac450833f12f61ca43d9839107260bec0f880b9113d00d6070806d00ee00d4093827d08521ecc378828684fb01dc07081e70c2a3684323894712a20cfc4448a69028212fc25d80b7076611ac15382fa824f0384093827d0e9e0a1e137897c824f1d344ff8625024d09f637886fb01c21c4c23e8663141a23cc43086151b42191c4a3895111420cfc4448a69028212fc25d80b5016e0ecc0f882fb073a0ffa01ac07700da173c2ed8511024e1d343a786fb0069049e070897312fa0cfc4448a69028212fc25d83b308d61ca41c882fb016e2802047c019069a09f4047809b1342049c16d855b1816287a13ec34d083e05444d08a9305e109be44483110281046e5388887120625ec08d874b0f661d3437d86b10cc5094e1a682c4833f2b245388a61158e067c0a141ef84de1c5c43941e98bda0fec3da84be82f71f8c30989dd0f4903ae23a871701d5006e3a6889712ea006c434414d8586198a08dc4bb097e11ac16140af826608446a24017801a005c057814d002e001c0bd85ed00b61b1c057823300fe0064231845118b61e6c08d8717112e1d340f480d301b625f4444889d0b0a06cc5028df68237046c61d840d051e04b409389a1001e097c68b417b802e03c4057c017000e01fc02d818902f61b1c30d81d303de083422e844d01c202bc3d08cbb11321bec0f6802503660fa455d420d904a126c00c8361192a133a0f7c71703de225a0bdc17b03eb186c149417b802e001c0c4801900b607d40abc61b02f603845c98a71110e252c4bd86470c4a055a0bdc837000e0d846a38bb7092605ec54e41f5802e006420d800700b6074c24b835508c630ec16282bf033a097c0078b07025a32fa0a6c8310b06356a07ac5fd0821007e37f87170e9609544be86251112086c672401780b6007c363845708b6005c0fa80f507f617b40f088230fe61d8443b89f303d2267c4448b9281eb160c31a805b045a14e4370814d0aaa15442e6871701ea136440082d311f507d602d801f08ae006464d81f5069a010c03f83fb050d007e22b845b002e20d43f98583192e14e407a8a94802f09f422a8449002e179c02d86c7003e0a7c10681c515762bac48b8253040a07bc65d429f84fa01fc22b8017003e016c00c8c9b069a010c143c0d119762a24386846519a509f622a8449002e179c02d86c7003e07d410681c515762bac48b8253040a1d344ff897510261eb42e08cb2841b078468f846d12022a2c40986150f5a170431741f588ae00640998c9b03ea0d3414584130072128c579413987320e6c43b40af94e229840a282f90e9d00e620384130715005e00f801908b6112422a8457052604e464d804300720344057807f0152005c5c981c5110629c444a8a4f12960f1448a413980b611d438b84bd10ae23f448186bd0d62298c5268a610e96052c36a86d3063a200c3ff862507862622021c1330271005e054807f08e202b45448a8b1202240c3128a4f14e206c40d981190286010c00b891a803f007c1f183fb00b61b1c1c783dd089207140fa8abb15d6245c1298205041a1d32102c715040a0092129c6c70e9e08364be81ef11121ff40828140840b179c36386790cee08143238cb30b8216fc3d28b1913c108162f386c712962524435881313c201042e287a483eb115c00c8c5482a30d3461540258e221c54331401f89660e3c02d801908b60a4c012807f07c202a400f86bd0d62054438b8449038a0b0c575866303ea1b54195825483eb22dc55481091afe0a1406d831d154e05120a8c3dd0266115c2078735052a351209cc21103e9007e05483e100fe11240e282c3003e0cac637402588b60a4c259838f00b6006405787170272009422484570e520ed41dc81510e9625f44b8886f149a0c743ff86db0f92323c4d341518d621af438b8151063a0c8c05b86d50cb20b520a8c8dd09e6296c4db86470ffe18546d086d30851009602d813908b60a4c00c80af0e2e12cc1c785cf0a22176c2248729076a0ee4012874b12fa22242c281431a760512012c717004a26ec3ff86d302a10096444886f0b0a050c0a2831d020a036c36a80248273116c149805b003202bc38b84b30e9a25f4444813913fe1894193861503de04143fe8b5a8273016c22d8293003202bc38b874d12e229344be8a6910de12cc1c785db0892115c193829f0e52)))) (q (q (q (ReplayFast.packedGroup 6 0x24044818a691592204c5388139028a0c3403b84a113c209fc0bb41398096005a096c05b00ae1b1c3a681150f461d3c368801702a2044c38e86970d321c3405c8d131a1e12ec25f846508d20fbc55d8383130e04b4202899f027228aa096c8d7002e037406a81e7025a3222089c4770225054622b811482872bac4818d12827327ac4f341278382050208ac05b00ae1b1c00b804b022a032e03f85ed07f632ec0a280cb14de2a244418921133e04e4527851b0f5a2d5c34c8534822b006464d828b069a04c40a8803905b22f3410440b980b6015c36380170172116437f84c50e9e037406a897d111229a468780f3950e01b464440cb87f6222444e8a69028606c40fb83a28173116c00c834d00b6015c363801701961cf405c858301e612ec2328ca31342012c20284c512fa1bdc376874d0a7615642aa871d0a7a1a3427740f38e7a005c4818a7100960c3425040b988b6032c39e8019069a016c02b80f30976119465189a1017103ce2f386c71202240c482881314c2296c3a6874f0c8e1bdc376817a8197016c02b86c7002e11dc25d890314e229843a78ddf0dee034c02581451502040c0f340b98e7a0d3464d830f0262097414d4057802e015c02d803f145a015c22d80ca80af03cc0cb805700b6005c23b80b9022712ec0cf89030df61bc4530811501a72834214879e8173115c02bc0190172034c03f811300ae326a089c0f3002e0064207859f08ee044a02bc13100320a2c1a6801702e20d1411582dd05b2015c335838b0f261ab2079c0f300fe186c02d8017024e116437f819f1052160c319873d01fa14e408081310aea29e42058ba881e7186c2fb861b00b6005c09384590dfe03cc0cfc4770976240c53087b30e9e10a408ac19f079a045453c419f80ee079c0e080d51501055e15584690975049e069861b024e005c069847700fe116c0258b52824f160c00b823d18b1044e1a683dd0f3a2a2416c8bc281b70b7c1708d310cd5034e00c8b82816b0a341a2401b883e0eb41e54017801a016c05a801b002e08cc00c81130d8e034c3a680cf0e2e134a069c017000e044c2f6805b0d8e02d403f801b046600644be897511122b2440985851726330c28d80d301b603844308c5b12221e6c13887a50f022692067c2330e9a1d3c38b80ce8227005c00d80f0816b005c0038019003600c42f6805b0d8e08cc05a40cf8f361bfc62d40b5892e074c003807f026602d44be897511122b245c98ac70286034c08940b58e9a1d3c38686ff0add00c61aa84970836210c26a40178036005c02d80310d8e033c07580b5104602dc490897d0e9a1d3c38887150b060f3c03f83fb198634d433c814a816f2224534804914d902d636380b512060f4c68f84bf14da0fbc0248abb110e25ec05b40cf80b600c436380170032033c03f85ed07f607a469a84bf14de05ac1a68901120603440698a4f159229c454981b10a362b1c176827d0b8e275a067c01b019e016c01886c7045a016c31a85830266134c37085390b9a15dc10e84f910b223ea067c05b00621b1c00b80cf00fe17b424683fb03d21bdc25f8a6f02d2240448180d3033d033e00d80cf024d04b66e48882824f160c08dc5390521033e02d8031003621242c1822d147500c600b801b0062032c1f3807f037636ac5a940cb80b602d448183d3097612fc1db846d07da0b0c57583830092221c4bd80b70d7a323c0128c40816f1d343a786f7004902d65388a61009237fc21486ed191501262c280cf078d00c602d801b002e00c402480e11a6a05145a983b31102221c19f897b01361bfc37d82a108d60f9c08d83ed08fa2baa04dc3b30e961d3c17f83010db210bc1c88726809300641a68031002e04cc02180d1134229bc5a9828b07ba11940de8b3c8063006c03f89d10dc100ae143874a8037016c0158007031201fc018809b0d8e006c0708b93110629c444386151592252c4bd851b16de16fc349401b80b600ac018809b0036186c106401b800e01fc0c486c70c361c5c65d874d003607ac4be8049113a33d204dc1f500b600c40158007031200640ab4035820a2182018c02b00b6186c0e9402b802e016c01580310d8e179c07580350136042408280b501b6006c18c8b52816b179c3638a0510c229b448c8901120624145648a6114b6146c3a686470d3216fc27f409b828629d444186150c5e2b2420e40358d8e00d4069810515020504236846714e2221c481897b14da12fc3a6874f122e0fbc55d8204806b01b4363807703ce21845368919120629843a682050e9d00c6015861b002e00c403f8034806300ac30d8017006200d604d8292806300c430d805b002e006401a8292806300ac30d8017006228b404dc475097629e45a989050212041406d8a5b10c231bc047c625196500c6015861b002e28b403b805b08ea03ac38b84bb0d7a1ac428888fd120624145318a6114b61d2c323814b0c2a189436a821516b500ae00b808f005601fc1fd81e903d629ba015c08f0bce016c3638017013603840938031028a18544418a711592252c28d802b0c8d00c603b805b002e049c07085e70d8e186c018874d13fe25cc4be8975067e29a440984bf07de185431785c10b7e1e9405a88fa806301dc036805b002e049c07085e70d8e186c00c812d0c8e185431785c10b7e00c44b9897d12ea0cfc5348ac91026) (ReplayFast.packedGroup 6 0x15c02d803d01e2001c05480ed003e106c00b8a711296191c06485390aa213ac28f8238807b005c04785f3003211d402b802700b61c5c37086350ca220d451f845b11fe240c19f8a7100c601f401e80e10de623c437f813b04ce0c0406c81091abd018e00c8027011e005c2f9805b08ea015c31a8651106a28fc47f833f08b6018c0ec8501007a0de464b80e10dfe0c041238927013e1484321403d802e00f2047c05b003211d400b808f0e4a03b4068859708ae04240828b5303de03ac03a86f1140a099a047c05b003211d402b802700c603b41bc80f3015203842cb8457021204145a984bb00e624144308a5b011e191a079c017003217e4053841f01fe280c1628bdd044103b600c802701e5018e00b894080af005c2c0402182d2008200cc0570032005c42185f30d41015e00c8017109e003400b80190be6165449280ed00b6015c23b84590dfe12ec47f8903067e26b4538811f023603441808aab0492092c03186b3055204ec0e08985141a1f0c09c40638dfe11dc22c84bb11fe0cfc180824b1556240c5308a7111fa22944788ddf0e26198c50681c1027601ac43081d500c637e208fc057002e00642f98595023e029c11e8526823f005c00c859517e6121c27a411b8032325a076c017003200f62d287248033003402d803d00ae0064003823f0c3620dc0cb84c7138100f602b8019000e08fc5918bf88033003402b80190152186c0cb80fd07ba0fdc07680a908ee18a44688b9701fa114c223895107c22bac1c18889007a1f9406e8bde81fb11dc3148a8a81db0d3400b82cd1935006600c861b032d006602b82430032115c02580170b0217e402d8477079a12ec033890314c206dc20f894f039e1ee4281819a8033005c2c085f9003203f456d80ed189d03f600b8ba5003103de31d88290ca1037603980dd028903ce00b80f301eb005c39240f392822682055ccb10e6900ce00b8032805f00bc00b85810235015e09980170b0214e46588735048900be02d80170b0214e431f821c8033005c6b48724802f015c00380ab0bda016c36380f501e6006400b800d0b0601fc0858c2310fe220c4438a63149e2b244bd8cf51986146c26c802f027e1d2437d86f10aa2156429e80f70022304400ecabb0cc613ec34f801c805f016c02b8007001a01fc05585ed0d8e005c00c8c2311062b2428d84f91986136407a802f0c66160c079870d0afa15d429e81351952157207ac05b01561b1c0178057000e005c0c480f30032003403f810b18ae31d45f68c230df61bc438a8627110632dc42d8ac91026245c08f40ab80ae03f434e802f802e0064013800c8033003400c805701ea03f4418802f093218dc3e7840d039900be07e80f50b06016c02b8007106203cc00b804b1726220c564802f198613642f6807f0d8e146c27c8a4f19ea221c4bd881310fe22943d188970dce1c3406987f30ab2166c3b08ca9001e1e9400887f70ff2070464f402f81ea160c00c805701fa001c00b804b1726220c564807f06aa06a429c80f300ae001c02d85550aa232a4017898b015630ca07ac05b00ae001c0c480f300fe03f400b801901ea1b1c08e88250e7a09a41ee840d027a06d43d6411d89c22e5a07ac0fd00ae001c00c835503f603d45ec40fd81fa003208ac11d02c503f607986ff00ae001c00b805b00fe048408580fd0d8e315a07ec1150c36160c02b879b00b6005c003807f0242308c440833f01e61bfc117804b08c61bcc18080fd098601fc6118881009618cc443897b1106293c4d683a50e961af46478707130604b43e0844b02731f9c2d8876a81fb03cc00b8057000e01fc6118881067e012c18082470c661e6c07e412d8c6625aa07ec01700ae012c00c841b00b6001c03f8c23110e25ec1d2874b0e1a0afc0a380fc8243045402d80f300ae001c00b86ff003204b402587a100ae12643cd801906aa1cf431981211946102c40d412d89320d54003807f0312064c3638768822b016c00b805701e6001c37f8019022a012c3d04115822a009c1aa800700fe1bfc20d88430096118c6a38145074a2f6444088870d7a1ac41c6833f12f60c043d9824711d60afc16388ad0516096400880aa822b001c03f86ff03122e5c314819312a2252c53a82550d7a22245308103020e1c3c5d980d281e7003402b805b002e03cc01f812d104a00641b0800700fe308c43f8a63021604e42c18633192a1fbc26787cf08ca254c08a413980b6015c003801701e600fc096801906c208fc632412d81e6186c09680170096016c01f861b0c66015c2c1800700fe308c4418ac90d8e17b465d851b0e1a11ea096c05b002e03cc01f86330b06015c003807f184621fc531810b00320d8420d876908ca123c24a825d022b0c3c18489a101da0b24175831b0a7e09d402882bc81fb015c00c841b0b06016c00b803f000e30cc1eb819d01fa331c09a40f38032015c64d8361187604c429b828f16d1015e02b800c817321cc66b4057802e02e408584730b2e005c05c8057009609b202bc05b002e02e401f80570d8e116c0258bc5110629c44438ac91026252c4bd874d0e9e1c4438a814b0cf219dc0e586c70bce15ac0208ce115a102e608a8057002e054405c897d111229a42028d0f01ba035407940b980b6015c363874f0e9a1b4438681150f46005c0a8811301721c7434c8697025a)) (q (ReplayFast.packedGroup 6 0x27401886c701b611b423380b708aa037205bc00d01c61b1c05b897d0e9e1d3437c802515760e341f7814914dd036e006809d0d8e00c406a84550892036c1f180dd914e2aec443897b0e9e1d3437c802481b7003436384bd10ae240c5388a6101be382a06ac00d01c61b1c05b8b53150225f403b874f0e9a1be420c409d8096027441c8d7d0b1e374a057c7cd1456379438f40ab801a038c32440a7902a0e0a04ec04b107200c42c78ae908ae027c04e846508ea1cac515409f845a100204ec03507f62a5a04dc07f1695024630086548073370c0064033905a2ba2018c043007200cc0e9861b001a00cc380800701ca1e840184033806620ec1aa8c988067003430b803280c708cc5664039801a1864025803906b2018c02183e7011f003422b870101ca16cc4b9897d067e22245348141097612fc17f809d085e0ecc1f781e2810f18d4099822280c7010c01c8359006a221c4bd8062807300e402bc619001900e602b80390096021c1f380910086023c39e408780ae00e4043804b008612a4251808f00cb17dc41a806481230034021870101ca0f9c2d986c712e60cfc1568457141e0d1a047c00d0e0203942d986c712fa063422b826e810f0034021841f0b6625f453484570ea100e602582e300ae010c01c872f1856128c6188133068e2cf455080db071500e6397800d0086012c02b8087083e00e41ee82e3094603943ac882102660d1c59e82c905c20a34335866d08ae00342f384bf11fe2404482833f1026296c17f86470dea18443128afc810f00341ee82e30946039441c822d08ae12fc4818a71028204043f7860d0e8101ae25487cd0c6d015e0218035110e25ec02b806394e2240c440833f00fe115c02dc00d0e0203945a9809b097d015e397804b008600d4538894b120600343ac8be7107220842f68647042e18446d0404b8c42003201ac00d00fe2fba019c7d904662702016c6c907f2078200fc74b0056048a00cc8cd0229005e3bf877880272bdc206834d058a0afc04f825d1981003600b800d003e004c31880f5005a32a400c402f8d5e2b3a00bc0170026165431880f50a72023c043401f8a72007a016c5390026003400b85951342140c127857501e600d200fc0170156004c27a40199a56004c00b80f50a7216540314013805e016c048801f00321b24006801301520ff403e813d0f5e00b44a8897d0ad622e41f88a08805b01f405488891186139461282b305ee138a009c00d005e016c048801f00321b2400383f9006625444be899f0ad622e43a6874f0de2004c025802d08ae1c7425f869712061eb453885dd03722d6a009c05b0032024400f86c9006625f43a688b9005e337c012890314e22f14009817f184500ce00c801f07f200bc048888914d201545b184bf08d2114c0fe838315d601d40358a0501aa06e2017c00d00b6024400f802f052e0062017c05b0122007c00c86c9000e0fe40178457097e240c5388a6111721d3465b800d01c20cb2017c019003e001c1fc805b01221b2422b84bf12062984017874c803f0034019801f0122016c00c804b0d2900d665887308067016c00f8091003200cc054811d009608fc30d803507f6115c25f8a5d1206189c53886150fca2d6a01ac35518c900ce0038091003e00640258457005a00cc080830d0b2e29c423784691206252c25f856b015d00ce39e8539002e16044b0402d80b6024400c811d08ee17442ee8dcb1206298449a87b30f461724506401f801a00b40198035003e005c2c08057011f35e440040578c82005c2c085050aee159c39840358122038402d801900ae25444a5888914c203740a08145090600ec01a405780322dbc30a862500ad021e00b858100c500ce00f863f0266005c2c0857b0aee159c39a401f8066007a02bc05b012200645ad869316f2086a019c0f1005b003429c809101ea00cc654805b01fe001c1bc8017014e023c3208057002e16042828801005a249a019c0ff0122001c00b847501ee160429c80f501a2115c6e5859716a62414080803b020a021c52d80330022191c096823881ef03fc048800708ea005c05380f50b2e040401980f7025b15c42af4121905e0dfa08fc46b1575046e00a830081ff005c0538581026600cc6bb873481ef006400b85cd0a56153c5ce40938d5e1aec331409180b6006400b800d0b02024c36480f501a22684281811b012214e407b870d0a5a1d342e6897d13fe22243118141020215da07bc0170a0603dc07f411b81ea034400c805b01261b24006807d07fa241c5468145074a1b4434d861b1106052c44281e481ff005c2c08d6a81ef005c281800d0b0203cc5ed4093802e160407b80f51342024c28180ff12de1cc207fc0170a0635b207bc0170b02003402d801901ea2684049850301e603dc2bb80ff0bfe001c302866081ff005c2c08d9881ef005c2c08bbe81e704c4013812e81e317fc00c401f802e160429f853d0a8e285a00cc01f002e213c30d8019003e1a72076c3610ed1006600c800c8193012c07640198192006400f80f5145a0344076c45b04d9032600b8581003e03242f980f68193007c0fa408f85d21cc202bc0170a021cdc649403d814a28ca00fc00d0032016c013803d000e03c400f84c701d9007e00c8057004e005c07680e10c7e03d400f8141020214e4031c57b0abe15da00fc019004e) (ReplayFast.packedGroup 6 0x221445a88ad0566091c184830f05b603e43f980110ec206dc6f580788027015c00980431072360a021c04300e6038c00985a1004e027c1fd8635031e1274336870d10722ba422b84750746240c5388901102623f452688ff067e086c4c181710ca202545ad85cd0f02170c3d4840313d501ce009883b0d69010e009804280d3277c5e682db01f1010e1ac8b44805f19c43b6401380ae004a015c6af0d76283200fc8ff12e60484241401381c6004c015801f017a1c3402188230e62024c33683fb018a03344818a7114c205140a0815b0e9a01cc0348105005d033668f80c3097a119c57540c581ae221c4bd815b0c9d030e1f78455097d02f62c486350086208c515809308ca0e8c4818a7102820404344811b0af9010e2c4871708ea010c4818a7114c205140a0815b0b921d2c08281090276283450280731ae1024e2c485f50a45010e2c483a31ae1007e01585890c6a007c1a680430e6a098404982c10a8e0b6c5e64093869a041a021c34d026635142bd857d04ba140402188e5018619ac2a380bd16e5007e009801f0e7a06a200fc1310026115c07180930e1a007a049c1310026115c015863502661624071857b0a62024c23284a30b2e372c5a9838d062223fc495897d067e04bc3d18483060203143e940938b1218d4099857d0a0614042bd819d012606641a580cd0dd2151c007843b0cd5066629886350266162415d8aa1033218e429783fb09b212fc3bb812e833317d40cc860b044d024e1a380cd0dd2151c0078ad50cd500ae00980e300562f141368a71110e1154224890312f6344c0ad8abb012606e63a6874f0276009205ec775161900ae00980e300560d3405e87350e7a098423b8bbd0582041e19a8bcc817b0d342c480e3017a28ac232849f177a097416080c7869a0cc418440bd81c611dc5de8477017a0d3407180c704a62a84146833b066212b45e6843d061219ac375825f0a8a15940cf40c788ee0d341ee83c9097a12b448182d914e20c341a282b5061102f61a680e31946041c05e80c7070a0af205ec34d051a02f44e78272817b2a841a6838b017a302a083c34d07ba12f44818a71061a0a2459e834704ba0e9c16d82dd161a2a4a05ec34d07160a2416c80bd0612097c07c402b81c6115c01581070353208c3198589145611942cb8101183215ec08dc50108bd041e098845701c611dc1e6826f0b2e372c4be8107020623fc241833f02362182015c1310e1a1cf401583cc833b0f7425f88ff12060cfc53882ff061a0b2415c40138026030641885891ab5004e0608355106227040ce8bd90982004c19e873504ca0afa009c0c1106227040ce84c100260d540d483250fe506a65ec88310b120a3419d87ef0fe61dd433586310dca15ea0cec0c110620d5426782130819004e06083551062004c267840d05b22f340ce87351a2e083c1a1401397b209741aa830906620cdc009419d86aa133c20682d90612097c15a8bc701f10306003883101c600fc0858bc5110221fc4418887067e2294409897b02b603040ce81310f4616bc473874f0e96009449886af10b6260c21f8465092a0e3455d818507d2081c31685a70bb21e14547419d90620d84549830f0616125468d844117ad030601f81a901f634ac1b088310b1218cc0ce85470182030c5e687310af5067662f8361033a133c20687cf102e2c2c0ef89790e6106761b0849509822d9a09bc19d026d00360e8800c81af035c00641b787aa00320dac307001906360c6800c82bb0574006415b82b600320d4c763001903ee07d800c83430f44006419f978200320c5c18b0019066e128800c832f10cc00641938afe00320c4c8a7001905fe2d9800c82f72fbc00640f981f2003209bc1370019038e071800c81cb039400641778a9200320b8c61d0019054626d800c8297137400641498a6600320a3c4df0019039e073800c827f185c006413d8e0a003209dc6f9001904e637a800c826b1bbc00641318e020032097c54b001904b64ed800c824713dc00640ff8dfa003205bc00d006203ec05b81a081c3003407d83650eb2003407d83650e462f3416d8335026e0c0a05bc00d006203ec1b280e10066003401880d108b602dc07d84750d0e019c07bc14904ba104c16340e1801a00c407d83650ec604cc39783810c6a163c2be825d0af6030c09b851481bf18d437140cf86020bfc2258259059e376a02cc771045100c60068619001a0274119800700fe00c407180df1726221c4bd80cf0d8e210c62d87010e961c5c24d8058819f0034119818d019e20c462d40df813a08cc1b787d91599036e0068a7114c2036c06f815b0df232dc214874c813b003430c809c816f0fec324409d801a00c404e80b701c6048c236846701e2116c22a83e715d62aec03f80ff01c103c623a82d1001a119c23680e31726221c4bd800d00fe19240ad83ed058603c457586f901ed048e00680e3016e027401880f308b61154224811507cd047600680e308aa112408ac00d00fe2a241f082c301e22bac07fc6f90dde03de0128c8f112d03ce00680e301e503d60068749004a137430e88150a3903ce0068a8101ba2d4c25d810502121be4377807703ce240c430802508521d4a078c0e10ac5036e06d800c81c3003406b888712f61d3c0ad8c8e81bb003425d890301b729c453080df0e9e056c21440b7801a))) (q (q (ReplayFast.packedGroup 6 0x61c0d6816903da033a01fc0130092001c03f817b110e25ec0988a45007e012c019835500b1012602b8033108601341198a3d06d2038c0248033009a08cc257800700262e4c443897b11062214527884300fe10c4365874901fe01dc1ee821909a101de09a813b0d96133442e8195065e024c0d981ab112a175c0c8404d800e01240268db9110e25ec013803300ee0da42c7820a80ef004c0448866809b01341ee803310860d3c02584cf15362f62026c03310860d3c5fe803301c6210c1a780490026001c03f86cb1726220c52788850566091c0268077099e07740b389ed044901de1a780330cb6247a026c01301c62e4c443897b03410126019884300920334013804b01da12543b886a2809300cc421803317f20d8409b8d46806303ec018403380ae00ca021c8510f5d00ce021803307f2026c03b80e500261b34040817b08ae22044418a71067e2214481807d189619a41f982b1096a2d942338139121900ce0038013009a00cc1198049105a18ec048409b808601dc0098081009200cc026809b105a08cc06d404d808601dc0098081009a026e1fc8d34809b001c02183fd002617b404d807701ca1b34040803302f6220c0c98a8d149e013413b80730362171c595409b81aa0124025804300ee0394019858f013e355422a809a80ef038c024804300ee0fe400980810b1e02dc07b8a6e816f012401980c3008602dc04f40f788b601da04dc0130bda0fe43668081151a051404d888308d6293c5648506818701241a9804300ee0fe4009808101c605145388903060a2ff203bc043000e01dc05bc3fd002617b436680810066038c5c98a8d110609dc13c8a4f110a2b2467a81b119f60acc0ae851b04b6171c6c0407780920da401982330fb22ffa021c0330092004c05b8033002600c402487d9046603ec62d403380ee00cc06180068067004c01986cd0102010c6118883110a0fcc0728c4b1592293c440833f0bda0ff45ab851d0cd2054407b817716c903de22688e880ef010c00980330102308c538890319be01da061c0330086004c04086cd1846220c44283f9056209e4159810b08e62a641cb8c4b159221fc45281c5112a030c5af8dfd02f1030e239810b16362ad40ff4077808600cc00980810d9a308c44188851592293c00385ed07fa06d428e815d16ae06cc1598151073a0552019c049133201dc021803301ca2f145388903170e010c0138049105a0fd203bc0491332010c0138049006620b422b846306de172c3f740338086009c02480328087038c02b80c3000e0124009807701020fe40a28a7112062d046d28305000e1cbc2c78a1108ae010c25a40c381c601244cc80c281b70d7468240c381860ff400986cd0bda01fc06a8145151a220c5388a4f110a2b244818c0f19ea33ec159815d0a0e28bc51440d580920d741d08bfc818701dc0248998811f20e4082407780921cbc2c7875a8093038c0a9804907f2004c04086c71a120e940a28a89027604d44418887084e22144bd820105620acc33183bb072e2aea036c78304d501260a9806d00261b1c06d89030186347c024888712f606e455d846708920352024cd1f002601240c48a6c80db01b40a9804b00261b1c03b8145074a225c5388887027604d4386890312f6023c25480571455023e061882f0b9211f43318aeb0892048203bc057002601b40a9808f002601fc033834d01ed01b603680130d8e0e9409a813b112e01dc38e8013028a220c56486c7074a225c065c69902ee145a03bc013028a221c4bd88831592050c04a85c90002000c0cb406d802601dc03680cb02a604242f085d50206220453888a11206030c6898b5f168612ec0f884691115040e00981090baa17840818b5a8213004c03b8153021225f40a186c70e9a24840b6813502761c74009869902ee144a084c013111229a420281411a2604220a1c15308ee05b409a813b0b92025442d81c102822a0453884550892050a0b6c15300261b1c262874f08aa11244be888914d2040c68a40cb82a6004c36380ca80c7015c418806282a7004c003807f028a220c5648cc30d8e05dc1d24137800e004c5ec84c104ba2a4c06381370579040e009814102061ff2095c79713f502d616d80b480ab2f141368a71110e1154224890312f6015400681f302b62b4a093c78f0cd61cc431e854102a61d5c1218b7482371a2c173401380ae004a02cc1fb00b22f62084c1c10389004e0258013020f17cc41a86a0820b0d645fe40f9851a1cfa059c12b0165035e0b88934819b08cc62d40138096004a062c0090245030618082fb02720b2c58f84fc805f261c2d487810f5a00bc3d440bd8746240c4828a6114b602541958b6e812b1724049874f0e961aec19c4093827604d4506407d8d862792009c057002501d60a283a5112e220c443813b026a22144bd82010e3901ce0b685e50365010e2328a2a8027072c02b8013008601cc23a8b631206298403a84ab06ea20e40d340758d9237c2039c043004e0302021c05700861cbc0c740438026038c021807300f2038c6aa8455089201d203cc5891ae101d61fc86c900fa241c54483a50e261c3c238813b15a501ce1fc86c908ee0a045b18a8910ae04ec09a890300ea1c4c53881271419010e36480e3000e20c40e983fd00fa241c0c68145074a1c4c387834f110604ec47688eb149e) (ReplayFast.packedGroup 6 0x2c2c8407b8016164a03bc00b146501d6005809680e3002c1ab406b80160dc2034c00b06cd0196005823a80c3002c1af405b80160daa02cc00b06e50156005812480a7002c042405180160262026c00b02c5012600580ee808f002c0af40458016059201fc07b00e2281201ac00b138a03a404b822a8067002c0ac40318d8e03aa009c00b06a2004a00cc05300a2182c10f40138016168c00980e900322712013c3e918690086005823b0b22304c60b88f4803b002c05282c104c2067a00dc00b024a16440b040138016168c2584011801604942c88c128017015c00d801d0022115c009803514e2240c00580fb09da0272008c00b002200cc1ca801d00420fdc00980ab004e0044019883d001618d42c78650804f0074071802100262e4c4418a4f07ee00cc0f689ec8023004400dc00b004d004600e802100260fdc00880450022008400e83f700261b2c040800b01c62e4c22a84491106221c5278885159225ec03b84cd038a2aec07a4011803a0084009800b01c606940188011003500c600986cb003a02040718b93110622141fb82b11592293c00584550892141c2eb856103da06aa010c00b0042009e019822d0bee012c1ed402180660ea400e8013001602740688021002200cc025801b01e203ca008c01d002601fc0a2888712f629c44818b530c9200c423583ed0021008600e800b0066008422d83e680430074019845b106a2ba400e844908aa004c005809d01a2008400e801300fe0514443897b02b604542368aeb1576323c0dc4021803a004c005809d0066116c22a8449106a038400e801300160274068807f028a221c4bd8a711206006c0188010803700cc41a800b00d5004600e8013015a2bac23e874b0e9a04d4647400f82622912005c057001603940078bc514e2240c66b801c801f009c005801b01ca004c0408145110e25ec441888511020cfc01980110bee012c00e8131001e1b2c3a4845705fe2aac36c870d05ca1c7434d82b0803700cc00885f700960074005841f0036115c010800b003a044c009401b906a046a008c03300960074005801300fe00d4440888314e2221c19f8885120625ec00d83f7002212d42328477015e0074072801302621b2c1bd82ff05621d241648442804f012c0198025906a05d200dc04b011e0044009800b003a00d4443897b14e2240c440833f00fe016a008c00b08ae0072005c01b0066002c3908011004e009400e80330e5618f43b280a3070e0e243e787ed13f604ac3b78126804f04fc012401b803a006c2d58011001600cc1a9872d0e421d62012c03300161c84008858f1a95006e019800b06ca00444138d868023002c01980270e5e012c41986028017038c008801d0016015400e801301021b2c1d2813519961c340188145110e25ec00d888315921c7403a869901620b9200dc1a10025004602b800b0066004400d85f7105232d405140218bee20a43df868b008d006e00e801100160324019801a8023004c03f80310016012c00e814514e2240c4418ac900220e9444b8135004211cc1368025097a00de22482c28043007411e801300fe00cc005871d0d3218cc28d85cd15ad004600e801300fe05145388903054a00c43588011026a216c331895902ad004600e8013002211cc08e80dc80230074009807f028a221c4bd874b0e1a1ac4018804b14e2240c4418a4f110224a438e86d90dae04bc05d8171028e143c5ae8a2b035a11940f684ba8017015c00580e3001f004c3658081003a11dc1e68a890062332c1c783df08fa1124575400b81c600840258027069a007423b8033002601240a2803110fe220c44388a5159225ec005813501a6062c08081c1002201a439a8037001e098c01f400b828a221c4bd8033083e0d343a5870d078200fc00582db0166018415b80c6809300cc010804b004e019c01fc41f0bee20d41a6806505ae0b143de838901f1008600e8477002601fc0a283cd1512220443f8883071e0f844528ac90062004c03f801d08ee11240e28aeb031622bc0e08257028e0082018c01302761af41d24029859e070a00ec0570066012c00e80310466163c62e401d8066012c018803f00b2042c02480e50026001c03f804d028a222441b8881067e066c4418ac9110a21fc531801d027200a435c827b055e0bbc065831e805301240728013000e01fc0a28883149e221c0258a0d0cc6216c4d38171126a1f1c2eb844f08f20b2c0eb844d086d0076019804b006200fc02c810b00920394009800700fe01340a28889106e220419f819b10fe298c473801d059e0bf4125802917420c7c23f827915c2052405d40298e1a05ca00ec04901ca004c003807f028a220419f88e7011a042c4418885149e21fc5318a71121a00a435c84cd055e092c0b8807d0d32007203ec00700920394009807f028a220c44284cd11020cfc473808d014e064a014c01300fe00cc331885b1576113c4c680290bae1e2202cc72d0301013614c829d06de1934632403f806600c40258837004e0d745fe40318066012c41b8049002600fc1998739006100fe02481310096004c003807f02f6221c4bd803f009a1b2c3a4870d01120602026c033009600fc3a180490026001c03f817b110e25ec0ad8033009600fc3a180490026001c03f817b1106293c440833f01ca06340b881310d7a1ac421489350bae)) (q (ReplayFast.packedGroup 6 0x39c22b813115561d1c23e8d89000600146d2890314c21b24098874701ce23fc19f8457155611f44c1808d1202204c025801593d627c2003c003000a369448088850d920fe4003870d0e2e021400a80670146014415882db0141005602a80a51b8202aa005c0030d9200141fc8da51202204c3d680070fee27c44818a61149e23f4452847700960254006887d08fa260c005806f016205c442a400b80e633d43b640078006001423b86c907f2215a002c057000a163c02c8348800b00140988003000e00542f6800b14890056032804b106200462c48bf48017000c364800712ea204c01383fd0f5e2854002813101ce25cc19f808d009605c44288015089a2aaa002c057009601a4064883100ca135c003800307922e14211400380ae012c005804b000a000c02b8009812201f462e4003800a000c38b8009000e11d400881310e9629ac4be40118112026402b807c80130024008800308ea04c438b80050096039c22b8dcb11fe23f448188a1067e293453088e701b20bfc0278747059e1abc015885b154a269c0368aeb02d6076c0f840118096001404080628013000c00884750112001400480af017a0242008c05700410016002806b009601ec3af80571071002e035858f16d500261fd8028800b000c38b80110012001402f801100061c5c2428057001600c43638029089211543a683e312e229340b780388017022404b858900160114055805d06250016001871700220014004c1310171001600e801100060014314862b0012007c1f0801701d6035c0e24017803e0f841f68485002e056c4be8a690976112401c401f890a12f40f0890314c2056c00bc0d70851002603e85f30011001600b80570009005e0018011003a007c1ee802307c20fb438b84850e9a03ac4be8975089207144558ac915d6005c01a8a87036a178c40a40058096007441a80030022007c1ee80230e2e121435886bd006e1df43de803b0b9a0014401403b937626dc5348a610976056c224814c800b0f8401d810f002e3574002403b87c200ec0ad866310c60b0c1428202807725f444e88ab14d205c401a84bb194207140c3803f1aa2281201bc717090a20140d189bb026a29a433180370975008e044807f01860b1c12f8023048202ba011c58902462fca00fc01100061c5c24284bd11fa229452680171ac2200c3e0803503c200440018023090a12f44818a611202293c00e804b0d22007c35e8aaf02b6024c42d898d007e28140b48cfb0356175c0c2878a806b04342864023815203f200fc07f0112162441a807717e6132c062401d8022000c1fd80290046007c00e86290b11008e38b84850746240c530802311fa29340b788ff067e04c407384570e8e0bfc35782cf005f035c50640298d8e078200ec01f0006004438b8485074623f4526816f1202293c53183fb00fe022400e827506460404086810f03f2011c51381af015617346cc401d80fe0224160825f013a007402385030155001619080290db610d400080050505007e00180110e2e12141d1890314c223f45268a63114a0fec58e80171ac2200c3c1801e804704ec011402986460c8414286db0779007e0018717002212140f0815b0d76198c43188cb050a0c8c18e810d086a0b52008c04b010200444cc883b173d005e0878df28023015c04080bb0042039c0018131009620c403280070e2e121403e80c70e9630e4363897312e225d419f8a4d1592204c473816f004e005c18082ff059e004200bc007009620c403280c700fa30e401381b50006039c473808108ba029c57583dd115e1eb400b865f005100560258abb005d000e02b804b0006023a008c17102fa23a2001c011009602fc098808700e2015403e845701ce12ec47f890311420cfc530830105fe1ecc096874b0cea0b24386871301660d145508015106a000c0488c5c8007198c45980e708ae04c417f8301095a10943b3800303aa09640f8816b013d0056008804b017e115c04384bb120629840bf801101ce012c05f845700aa04c40438071009a011404b83a3003e0fec47e890112060cfc0b888a5149e29841808483012a21d449a862b16ae061c103803b002a014a008c04b011e004403e803500e900e606b83828023004402580bf010e01c403e80b707f612e448089031592204c53085c900821b1c2f6848d142a00e2020c07f014a02ac02480b4802f1dfc1c18017122e052c0204039826a024c48b8039008102de04b80b68023012c05f808700fa00442248455012e01d40558049006a0fec1d189011206204c53080b50d8e17b43a6874f0f5a1c3c09d8016816b0a2c03880ca80eb01540388211014a277c5e78075016a19aa065c503003902fe0328831138102b604880de810f11940258071019211dc0488071003601f404380ad017e01d2064c0651b51016e238811e809b01c40488133008b162403f804c807b016c3af400b8b1201fc0224009811201fc0058d99001202ac04e80468017002c01e40c78016071a061c00b039102ee0058128816f002c08b40b380160eaa058c00b022102be00581be815b002c0a740ab8016271202fc00b00bd029e0058234814b002c33740a38016233204fc00b07b102760058c9c8137002c6104099801631b204bc00b046d024600582308113002c1b1408580160d42040c00b06d901fe00580a480fb) (q (ReplayFast.packedGroup 4 0x39c66f88ff067e29a422b801307f22404409817105e6012c04185ed07e2010a00ac04b000e20e42c7803c802704f41268a0702961a0a008c00700c2012c41c8bfc8017012c00380ad000a001c2c7804b1072000c6d288fd14c6293401e845701ce2404409888511fe0cfc60383f90022025c0058013142a06540b885a9126a2d6c00a865d027a2d9200ac9a908c2001423b8003009603042cc824b1b89004e00180051b4a2404005845701ce23f452688ff067e11dc35b86c30ada05bc5b28139005d002e0c28480800f000c00283f90096001c00580170026039c22b813102fe25cc4be8975067e29a4409808d096e016c4c38aab012218d403e8014802f001c001800507f200a2009c00b010a04cc048863500fa006c04d80190155002e0038003000a0fe423b8029050204c403e8085016e17b40054007800e01e4003809700061b2400283f9009611dc25e88ff1202240c19f881314c2005c00980e708ae04c40468aab0e8e11f4387898302e227ac6924017800600b400240078b12000c364800507f2012c0038091002e039c22b8131097e199c47f890112060cfc4098a6115561d1c23e86351306005632985cd0029005e2c480070122001400186c907f207840094007800a000c36483f91b4a23fc4808903067e204c5308a15000e) (ReplayFast.packedGroup 3 0x570002000c02588228007012c577800180ae001c00280030096002423b800b000200341fb8ceb010623fc4808903067e293c4428a61001e009408c845701ce022c0088013126a35d2009c0e70022000c36286b9156d0046167813905fd003603e88350e0500060058007009600140048477106a000c019805f0d960fdc675808310ae078448089030e1a1c3c3898055010a293c4428a6105660ac400682750cc62cf41a288b3087212b41d885190002060c6f4825a8017012c0028106800f00140258057106e019403e8bf4800b015c0258007015a002c003804b002200540028839013d001600186cd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok698356 : (runProg 6 (evenMask 217) (s698356,get4 s698356 0) p698356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h14 h16 h24 h39 h40 h46 h64 h94 h109 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s698356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3234 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z746 u16 16),Z1425,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z160,Z3393,Z160,Z160⟩,Z954,Z1571,(R u49 Z2532 49)⟩,⟨⟨Z300,Z3616,Z300,Z300⟩,(R Z1121 u24 24),(R u103 Z1797 103),Z2750⟩,⟨⟨Z512,Z3843,Z512,Z512⟩,(R u25 Z1261 25),(R u103 Z2057 103),Z3005⟩⟩,⟨⟨⟨Z61,Z3292,Z61,Z61⟩,Z773,Z1443,(R u46 (R u14 Z2349 14) 46)⟩,⟨⟨Z184,Z3452,Z184,Z184⟩,Z998,Z1595,(R u113 Z2612 113)⟩,⟨⟨Z334,Z3660,Z334,Z334⟩,(R Z1172 u24 24),Z1848,(R u103 Z2816 103)⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,Z1314,Z2073,Z3061⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3308,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z826 u78 78),(R u89 Z1491 89),(R u109 Z2424 109)⟩,⟨⟨(R u65 Z226 65),Z3514,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1038 u116 116),Z1638,Z2642⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3755,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1195,(R u109 (R u103 Z1911 103) 109),Z2840⟩,⟨⟨Z601,Z3898,Z601,Z601⟩,(R u25 Z1355 25),(R u41 Z2182 41),Z3105⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,(R u14 Z1519 14),(R u49 Z2495 49)⟩,⟨⟨(R u14 Z261 14),Z3553,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1083,Z1726,(R u113 Z2718 113)⟩,⟨⟨Z403,Z3783,Z403,Z403⟩,Z1238,(R u103 Z2011 103),Z2946⟩,⟨(R u109 Z660 109),Z1400,Z2237,(R u46 Z3168 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3251,(R u65 Z19 65),(R u65 Z19 65)⟩,Z752,Z1429,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z172,Z3399,Z172,Z172⟩,Z967,Z1579,(R u113 Z2558 113)⟩,⟨⟨Z306,Z3620,Z306,Z306⟩,(R (R Z1143 u94 94) u118 118),(R (R Z1815 u97 97) u107 107),Z2755⟩,⟨⟨Z520,Z3852,Z520,Z520⟩,(R u89 Z1277 89),(R u103 Z2061 103),(R Z3020 u57 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3296,(R u65 Z65 65),(R u65 Z65 65)⟩,Z808,(R u25 Z1452 25),Z2392⟩,⟨⟨Z188,Z3465,Z188,Z188⟩,Z1005,Z1599,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z341 103),Z3672,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1178,(R Z1867 u116 116),Z2820⟩,⟨⟨Z581,Z3871,Z581,Z581⟩,(R u89 Z1322 89),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3312,(R u1 Z102 1),(R u1 Z102 1)⟩,Z894,(R u14 Z1503 14),Z2467⟩,⟨⟨(R u65 Z237 65),Z3524,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1042,Z1650,Z2646⟩,⟨⟨Z382,Z3760,Z382,Z382⟩,Z1199,(R u46 Z1941 46),(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,(R u89 Z1368 89),(R u41 Z2186 41),(R (R Z3130 u45 45) u57 57)⟩⟩,⟨⟨⟨Z146,Z3333,Z146,Z146⟩,Z926,Z1556,(R u113 Z2511 113)⟩,⟨⟨Z276,Z3561,Z276,Z276⟩,(R Z1093 u81 81),Z1750,(R u113 Z2726 113)⟩,⟨⟨(R u14 Z470 14),Z3814,(R u14 Z470 14),(R u14 Z470 14)⟩,Z1242,(R u103 Z2016 103),Z2962⟩,⟨(R u14 Z688 14),Z1404,Z2241,Z3185⟩⟩⟩,⟨⟨⟨⟨Z35,Z3256,Z35,Z35⟩,Z762,Z1433,(R u46 Z2340 46)⟩,⟨⟨Z176,Z3424,Z176,Z176⟩,Z972,Z1584,(R u49 Z2577 49)⟩,⟨⟨(R Z323 u39 39),Z3641,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1148,Z1838,Z2791⟩,⟨⟨(R Z538 u9 9),Z3857,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1290 25),(R u103 Z2065 103),Z3032⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3300,(R u65 Z69 65),(R u65 Z69 65)⟩,Z812,(R u25 Z1459 25),(R u109 (R u103 Z2410 103) 109)⟩,⟨⟨(R u1 Z199 1),Z3495,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1014 u24 24),Z1606,Z2634⟩,⟨⟨(R u103 Z345 103),Z3701,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1185,Z1871,(R u103 Z2827 103)⟩,⟨⟨(R Z590 u16 16),Z3880,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1341,(R u46 (R u41 Z2123 41) 46),Z3081⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R u65 Z115 65),(R u65 Z115 65)⟩,Z898,(R u14 Z1510 14),(R Z2482 u110 110)⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,Z1056,(R Z1655 u94 94),(R u49 Z2682 49)⟩,⟨⟨Z391,Z3764,Z391,Z391⟩,Z1230,(R (R Z1971 u110 110) u118 118),Z2874⟩,⟨⟨Z617,Z3911,Z617,Z617⟩,(R u89 Z1378 89),Z2229,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z150,Z3343,Z150,Z150⟩,(R Z933 u81 81),Z1560,(R u49 Z2524 49)⟩,⟨⟨Z286,Z3581,Z286,Z286⟩,Z1105,(R (R Z1759 u97 97) u106 106),Z2738⟩,⟨⟨Z475,Z3826,Z475,Z475⟩,Z1246,(R u103 Z2020 103),Z2985⟩,⟨(R (R u14 Z692 14) u16 16),Z1408,Z2247,(R (R (R Z3209 u94 94) u110 110) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3261,(R u1 Z41 1),(R u1 Z41 1)⟩,Z768,Z1437,(R u46 (R u14 Z2344 14) 46)⟩,⟨⟨Z180,Z3436,Z180,Z180⟩,(R Z986 u81 81),Z1588,(R u49 Z2587 49)⟩,⟨⟨(R u103 Z330 103),Z3651,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1168,Z1842,Z2802⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3861,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R u25 Z1294 25),Z2069,(R (R Z3049 u107 107) u121 121)⟩⟩,⟨⟨⟨Z88,Z3304,Z88,Z88⟩,Z822,(R u89 Z1484 89),(R u103 Z2417 103)⟩,⟨⟨(R u1 Z211 1),Z3505,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1020,(R (R Z1629 u16 16) u64 64),Z2638⟩,⟨⟨Z354,Z3724,Z354,Z354⟩,Z1190,(R u109 (R u103 Z1899 103) 109),Z2831⟩,⟨⟨Z595,Z3885,Z595,Z595⟩,(R u25 Z1345 25),(R u41 Z2172 41),(R Z3100 u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z907 u17 17),Z1515,Z2486⟩,⟨⟨(R u14 Z255 14),Z3539,(R u14 Z255 14),(R u14 Z255 14)⟩,Z1070,Z1712,(R u49 Z2694 49)⟩,⟨⟨Z398,Z3771,Z398,Z398⟩,Z1234,(R (R Z1976 u110 110) u118 118),(R (R Z2888 u116 116) u118 118)⟩,⟨Z632,(R u89 Z1383 89),Z2233,Z3158⟩⟩,⟨⟨⟨Z155,Z3384,Z155,Z155⟩,Z942,Z1567,(R u49 Z2528 49)⟩,⟨⟨(R Z295 u78 78),Z3612,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1115,Z1765,Z2746⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,Z1251,(R u103 Z2026 103),(R (R Z2996 u106 106) u121 121)⟩,⟨Z742,Z1412,Z2269,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z747 u16 16),Z1426,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z161,Z3394,Z161,Z161⟩,Z955,Z1572,Z2548⟩,⟨⟨Z302,Z3617,Z302,Z302⟩,Z1124,(R u103 Z1798 103),Z2752⟩,⟨⟨Z517,Z3847,Z517,Z517⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u103 Z2058 103),Z3006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3293,(R u65 Z62 65),(R u65 Z62 65)⟩,Z774,Z1444,Z2382⟩,⟨⟨Z185,Z3458,Z185,Z185⟩,Z999,Z1596,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z335 103),Z3665,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1173 u24 24),Z1853,Z2817⟩,⟨⟨Z573,Z3868,Z573,Z573⟩,(R u89 Z1316 89),Z2074,Z3072⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3309,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z827 u78 78),(R u89 Z1492 89),Z2435⟩,⟨⟨(R u65 Z227 65),Z3515,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1039 u116 116),Z1640,Z2643⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3756,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1196,(R u109 (R u103 Z1912 103) 109),Z2841⟩,⟨⟨Z602,Z3901,Z602,Z602⟩,(R u25 Z1356 25),(R u41 Z2183 41),Z3107⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R u65 Z130 65),(R u65 Z130 65)⟩,Z923,(R u14 Z1520 14),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R u14 Z262 14),Z3555,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1084,Z1730,(R u113 Z2720 113)⟩,⟨⟨Z404,Z3803,Z404,Z404⟩,Z1239,(R u103 Z2013 103),Z2957⟩,⟨(R u46 (R u14 Z678 14) 46),Z1401,Z2238,(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3252,(R u65 Z20 65),(R u65 Z20 65)⟩,Z757,Z1430,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z173,Z3412,Z173,Z173⟩,Z968,Z1581,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z308,Z3632,Z308,Z308⟩,(R (R Z1145 u94 94) u118 118),Z1818,Z2759⟩,⟨⟨Z530,Z3854,Z530,Z530⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u103 Z2062 103),(R Z3023 u57 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3297,(R u65 Z66 65),(R u65 Z66 65)⟩,Z809,(R u25 Z1453 25),Z2401⟩,⟨⟨Z189,Z3467,Z189,Z189⟩,(R Z1010 u24 24),Z1601,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z342 103),Z3679,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1180,(R Z1868 u116 116),(R u103 Z2821 103)⟩,⟨⟨(R Z586 u16 16),Z3872,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1323 89),(R u46 (R u41 Z2118 41) 46),Z3076⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3313,(R u1 Z103 1),(R u1 Z103 1)⟩,Z895,Z1504,Z2478⟩,⟨⟨(R u65 Z238 65),Z3525,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1044,Z1651,Z2647⟩,⟨⟨Z384,Z3761,Z384,Z384⟩,Z1200,(R Z1947 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z614,Z3907,Z614,Z614⟩,(R u89 Z1369 89),Z2195,Z3133⟩⟩,⟨⟨⟨Z147,Z3335,Z147,Z147⟩,Z927,Z1557,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z277,Z3568,Z277,Z277⟩,(R Z1094 u81 81),Z1751,(R Z2731 u118 118)⟩,⟨⟨(R u14 Z471 14),Z3816,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1243,(R u103 Z2017 103),(R Z2970 u57 57)⟩,⟨(R u46 (R u14 Z689 14) 46),Z1405,Z2242,(R (R Z3206 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3258,(R u1 Z36 1),(R u1 Z36 1)⟩,Z763,Z1434,(R u46 Z2341 46)⟩,⟨⟨Z177,Z3427,Z177,Z177⟩,Z979,Z1585,(R u49 Z2578 49)⟩,⟨⟨(R Z326 u39 39),Z3644,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1160,(R Z1839 u40 40),Z2792⟩,⟨⟨Z543,Z3858,Z543,Z543⟩,(R u25 Z1291 25),(R u103 Z2066 103),Z3034⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3301,(R u65 Z70 65),(R u65 Z70 65)⟩,Z813,(R u25 Z1464 25),(R u109 Z2411 109)⟩,⟨⟨(R u1 Z200 1),Z3496,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1015 u24 24),Z1607,Z2635⟩,⟨⟨(R u103 Z346 103),Z3703,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1186,Z1881,Z2828⟩,⟨⟨(R Z591 u16 16),Z3881,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1342 25),(R u46 (R u41 Z2124 41) 46),Z3082⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R u65 Z116 65),(R u65 Z116 65)⟩,Z899,Z1511,(R Z2483 u110 110)⟩,⟨⟨(R u14 Z249 14),Z3533,(R u14 Z249 14),(R u14 Z249 14)⟩,Z1058,(R Z1656 u94 94),(R u49 Z2686 49)⟩,⟨⟨Z393,Z3765,Z393,Z393⟩,Z1231,(R Z1972 u110 110),Z2875⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,(R u89 Z1379 89),Z2230,Z3140⟩⟩,⟨⟨⟨Z152,Z3351,Z152,Z152⟩,(R Z934 u81 81),Z1561,(R u49 Z2525 49)⟩,⟨⟨Z289,Z3585,Z289,Z289⟩,Z1112,(R (R Z1760 u97 97) u106 106),Z2743⟩,⟨⟨(R u14 Z476 14),Z3827,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1247,(R u103 Z2022 103),Z2987⟩,⟨Z724,Z1409,Z2266,(R (R (R Z3210 u94 94) u110 110) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3262,(R u1 Z42 1),(R u1 Z42 1)⟩,Z769,Z1438,(R u46 (R u14 Z2345 14) 46)⟩,⟨⟨Z181,Z3437,Z181,Z181⟩,(R Z988 u81 81),Z1589,(R u49 Z2588 49)⟩,⟨⟨Z331,Z3654,Z331,Z331⟩,(R Z1169 u24 24),(R Z1843 u40 40),Z2805⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3862,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R u25 Z1295 25),Z2070,(R (R Z3051 u107 107) u121 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3305,(R u1 Z89 1),(R u1 Z89 1)⟩,Z823,(R u89 Z1485 89),Z2418⟩,⟨⟨Z218,Z3506,Z218,Z218⟩,Z1021,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2639⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3729,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1191,(R u103 Z1900 103),(R u103 Z2832 103)⟩,⟨⟨Z598,Z3886,Z598,Z598⟩,(R u25 Z1352 25),(R u41 Z2173 41),(R Z3102 u116 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z908 u17 17),(R u14 Z1516 14),(R Z2487 u110 110)⟩,⟨⟨(R u14 Z258 14),Z3540,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1071,Z1723,(R u49 Z2699 49)⟩,⟨⟨Z400,Z3773,Z400,Z400⟩,Z1235,(R u103 Z2006 103),(R (R Z2889 u116 116) u118 118)⟩,⟨(R (R Z644 u9 9) u45 45),Z1392,Z2234,(R u46 Z3164 46)⟩⟩,⟨⟨⟨Z156,Z3385,Z156,Z156⟩,Z943,Z1568,(R u49 Z2529 49)⟩,⟨⟨(R Z297 u78 78),Z3613,(R Z297 u78 78),(R Z297 u78 78)⟩,(R Z1116 u24 24),Z1775,Z2747⟩,⟨⟨(R (R (R Z507 u73 73) u78 78) u106 106),Z3831,(R (R (R Z507 u73 73) u78 78) u106 106),(R (R (R Z507 u73 73) u78 78) u106 106)⟩,Z1253,(R u103 Z2027 103),(R (R Z2997 u106 106) u121 121)⟩,⟨Z743,Z1413,(R (R Z2270 u106 106) u107 107),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3236 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z748 u16 16),Z1427,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z164,Z3395,Z164,Z164⟩,(R Z960 u17 17),Z1573,(R u113 Z2556 113)⟩,⟨⟨Z303,Z3618,Z303,Z303⟩,Z1127,Z1801,Z2753⟩,⟨⟨Z518,Z3848,Z518,Z518⟩,(R u89 Z1272 89),(R u103 Z2059 103),Z3009⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3294,(R u65 Z63 65),(R u65 Z63 65)⟩,Z775,Z1447,Z2388⟩,⟨⟨Z186,Z3460,Z186,Z186⟩,Z1003,Z1597,(R u113 Z2614 113)⟩,⟨⟨(R u103 Z336 103),Z3668,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1174,(R Z1865 u116 116),Z2818⟩,⟨⟨Z574,Z3869,Z574,Z574⟩,(R u89 Z1317 89),Z2076,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3310,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z829 u78 78),(R Z1497 u94 94),(R u46 Z2436 46)⟩,⟨⟨(R u65 Z231 65),Z3521,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1040 u116 116),Z1641,Z2644⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3758,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1197,(R u103 Z1913 103),(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,(R u25 Z1357 25),(R u41 Z2184 41),Z3109⟩⟩,⟨⟨⟨Z139,Z3330,Z139,Z139⟩,Z924,Z1553,(R u113 Z2506 113)⟩,⟨⟨Z263,Z3559,Z263,Z263⟩,(R Z1089 u81 81),(R Z1733 u33 33),(R u113 Z2724 113)⟩,⟨⟨Z405,Z3810,Z405,Z405⟩,Z1240,(R u103 Z2014 103),Z2958⟩,⟨(R u46 (R u14 Z680 14) 46),Z1402,Z2239,(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3253,(R u65 Z24 65),(R u65 Z24 65)⟩,Z760,Z1431,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z174,Z3418,Z174,Z174⟩,Z969,Z1582,Z2575⟩,⟨⟨Z314,Z3637,Z314,Z314⟩,(R (R Z1146 u94 94) u118 118),Z1828,Z2787⟩,⟨⟨Z531,Z3855,Z531,Z531⟩,Z1288,(R u103 Z2063 103),(R Z3025 u57 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3298,(R u65 Z67 65),(R u65 Z67 65)⟩,Z810,(R u25 Z1454 25),(R (R Z2403 u39 39) u45 45)⟩,⟨⟨Z194,Z3488,Z194,Z194⟩,(R Z1011 u24 24),Z1602,(R Z2626 u116 116)⟩,⟨⟨Z343,Z3697,Z343,Z343⟩,Z1181,(R Z1869 u116 116),Z2822⟩,⟨⟨(R Z587 u16 16),Z3874,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1324 89),(R u41 Z2119 41),(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3315,(R u1 Z104 1),(R u1 Z104 1)⟩,Z896,(R u14 Z1508 14),Z2479⟩,⟨⟨(R u65 Z239 65),Z3528,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1045,(R Z1653 u94 94),Z2648⟩,⟨⟨Z387,Z3762,Z387,Z387⟩,Z1228,Z1957,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z615,Z3908,Z615,Z615⟩,(R u89 Z1370 89),Z2223,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z148,Z3337,Z148,Z148⟩,Z928,Z1558,Z2522⟩,⟨⟨Z283,Z3575,Z283,Z283⟩,Z1095,Z1754,Z2736⟩,⟨⟨(R u14 Z472 14),Z3821,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1244,(R u103 Z2018 103),(R Z2971 u57 57)⟩,⟨(R u46 (R u14 Z690 14) 46),Z1406,Z2243,(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3259,(R u1 Z38 1),(R u1 Z38 1)⟩,Z764,Z1435,(R u46 (R u14 Z2342 14) 46)⟩,⟨⟨Z178,Z3428,Z178,Z178⟩,Z980,Z1586,(R u49 Z2579 49)⟩,⟨⟨Z328,Z3647,Z328,Z328⟩,Z1166,(R Z1840 u40 40),Z2794⟩,⟨⟨Z544,Z3859,Z544,Z544⟩,(R u25 Z1292 25),Z2067,(R (R Z3046 u107 107) u121 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3302,(R u65 Z71 65),(R u65 Z71 65)⟩,Z820,(R u25 Z1465 25),(R u109 Z2412 109)⟩,⟨⟨(R u1 Z205 1),Z3500,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1017,(R (R Z1627 u16 16) u24 24),Z2636⟩,⟨⟨Z347,Z3704,Z347,Z347⟩,Z1187,(R (R (R Z1893 u33 33) u39 39) u45 45),(R u103 Z2829 103)⟩,⟨⟨Z593,Z3883,Z593,Z593⟩,(R u25 Z1343 25),(R u41 Z2125 41),Z3090⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R u65 Z117 65),(R u65 Z117 65)⟩,Z901,(R u14 Z1512 14),(R Z2484 u110 110)⟩,⟨⟨Z250,Z3534,Z250,Z250⟩,(R Z1067 u17 17),Z1657,(R u49 Z2688 49)⟩,⟨⟨Z394,Z3767,Z394,Z394⟩,Z1232,(R (R Z1974 u110 110) u118 118),Z2886⟩,⟨⟨(R u14 Z620 14),Z3915,(R u14 Z620 14),(R u14 Z620 14)⟩,(R u89 Z1380 89),Z2231,(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z153,Z3359,Z153,Z153⟩,Z936,Z1562,(R u49 Z2526 49)⟩,⟨⟨Z292,Z3595,Z292,Z292⟩,Z1113,(R (R Z1762 u97 97) u106 106),Z2744⟩,⟨⟨(R u14 Z477 14),Z3828,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1248,(R u103 Z2024 103),Z2990⟩,⟨Z737,Z1410,Z2267,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3263,(R u1 Z43 1),(R u1 Z43 1)⟩,Z771,Z1439,(R u46 (R u14 Z2347 14) 46)⟩,⟨⟨Z182,Z3439,Z182,Z182⟩,Z989,Z1593,(R u49 Z2590 49)⟩,⟨⟨Z332,Z3656,Z332,Z332⟩,(R Z1170 u24 24),(R Z1844 u40 40),(R Z2813 u39 39)⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,(R u25 Z1296 25),Z2071,Z3052⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3306,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z824 u78 78),(R u89 Z1486 89),(R u109 (R u103 Z2422 103) 109)⟩,⟨⟨(R u65 Z221 65),Z3510,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1036,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2640⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3732,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1192,(R u103 Z1901 103),(R u103 Z2833 103)⟩,⟨⟨Z599,Z3893,Z599,Z599⟩,(R u25 Z1353 25),(R u41 Z2174 41),(R Z3103 u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R u65 Z127 65),(R u65 Z127 65)⟩,Z920,(R u14 Z1517 14),(R u49 Z2490 49)⟩,⟨⟨Z259,Z3542,Z259,Z259⟩,Z1072,Z1724,(R u49 Z2700 49)⟩,⟨⟨Z401,Z3774,Z401,Z401⟩,Z1236,(R u103 Z2007 103),(R Z2890 u118 118)⟩,⟨Z658,Z1394,Z2235,(R u46 Z3166 46)⟩⟩,⟨⟨⟨Z158,Z3388,Z158,Z158⟩,Z944,Z1569,(R u49 Z2530 49)⟩,⟨⟨(R Z298 u78 78),Z3614,(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1118 u24 24),(R (R Z1786 u33 33) u39 39),Z2748⟩,⟨⟨(R (R (R Z508 u73 73) u78 78) u106 106),Z3832,(R (R (R Z508 u73 73) u78 78) u106 106),(R (R (R Z508 u73 73) u78 78) u106 106)⟩,(R u25 Z1256 25),(R u103 Z2028 103),Z2999⟩,⟨Z744,Z1414,(R (R Z2271 u106 106) u107 107),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3247,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R Z749 u16 16),Z1428,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z165,Z3397,Z165,Z165⟩,(R Z962 u17 17),Z1575,(R u113 Z2557 113)⟩,⟨⟨Z305,Z3619,Z305,Z305⟩,(R Z1142 u94 94),(R u103 Z1810 103),Z2754⟩,⟨⟨Z519,Z3849,Z519,Z519⟩,(R u89 Z1273 89),(R u103 Z2060 103),Z3018⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3295,(R u65 Z64 65),(R u65 Z64 65)⟩,Z776,(R u25 Z1448 25),Z2389⟩,⟨⟨Z187,Z3464,Z187,Z187⟩,Z1004,Z1598,(R u113 Z2615 113)⟩,⟨⟨Z340,Z3670,Z340,Z340⟩,Z1177,Z1866,(R u103 Z2819 103)⟩,⟨⟨Z575,Z3870,Z575,Z575⟩,(R u89 Z1318 89),(R u41 Z2085 41),(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3311,(R u1 Z101 1),(R u1 Z101 1)⟩,Z883,Z1502,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨(R u65 Z232 65),Z3522,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1041 u116 116),Z1649,Z2645⟩,⟨⟨Z381,Z3759,Z381,Z381⟩,Z1198,Z1924,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,Z1366,(R u41 Z2185 41),(R (R Z3126 u45 45) u57 57)⟩⟩,⟨⟨⟨Z141,Z3332,Z141,Z141⟩,Z925,Z1555,(R u113 Z2507 113)⟩,⟨⟨(R u14 Z267 14),Z3560,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1090 u81 81),(R Z1737 u33 33),(R u113 Z2725 113)⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,Z1241,(R u103 Z2015 103),Z2959⟩,⟨(R u46 (R u14 Z681 14) 46),Z1403,Z2240,(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3255,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z761,Z1432,(R (R u109 Z2326 109) u110 110)⟩,⟨⟨Z175,Z3420,Z175,Z175⟩,Z971,Z1583,(R u49 Z2576 49)⟩,⟨⟨Z317,Z3639,Z317,Z317⟩,(R (R Z1147 u94 94) u118 118),Z1832,Z2789⟩,⟨⟨(R Z536 u9 9),Z3856,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1289 25),(R u103 Z2064 103),Z3030⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3299,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,(R u25 Z1458 25),(R (R Z2408 u39 39) u45 45)⟩,⟨⟨(R u1 Z195 1),Z3493,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1012 u24 24),Z1605,Z2633⟩,⟨⟨(R u103 Z344 103),Z3699,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1183,(R Z1870 u116 116),(R u103 Z2823 103)⟩,⟨⟨(R Z588 u16 16),Z3875,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1340 u94 94),(R u46 (R u41 Z2122 41) 46),(R Z3078 u64 64)⟩⟩,⟨⟨⟨Z113,Z3317,Z113,Z113⟩,Z897,Z1509,Z2480⟩,⟨⟨Z244,Z3530,Z244,Z244⟩,Z1046,(R Z1654 u94 94),Z2681⟩,⟨⟨Z390,Z3763,Z390,Z390⟩,Z1229,Z1963,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,(R u89 Z1371 89),Z2228,Z3135⟩⟩,⟨⟨⟨Z149,Z3339,Z149,Z149⟩,(R Z932 u81 81),Z1559,(R u49 Z2523 49)⟩,⟨⟨Z285,Z3577,Z285,Z285⟩,Z1102,Z1757,Z2737⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,Z1245,(R u103 Z2019 103),Z2983⟩,⟨(R u46 (R u14 Z691 14) 46),Z1407,Z2245,(R (R (R Z3208 u94 94) u110 110) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3260,(R u1 Z40 1),(R u1 Z40 1)⟩,Z767,Z1436,(R u46 Z2343 46)⟩,⟨⟨Z179,Z3434,Z179,Z179⟩,Z981,Z1587,(R u49 Z2586 49)⟩,⟨⟨Z329,Z3649,Z329,Z329⟩,Z1167,(R Z1841 u40 40),Z2796⟩,⟨⟨Z555,Z3860,Z555,Z555⟩,(R u25 Z1293 25),Z2068,(R (R Z3048 u107 107) u121 121)⟩⟩,⟨⟨⟨Z87,Z3303,Z87,Z87⟩,Z821,Z1471,(R u103 Z2416 103)⟩,⟨⟨(R u1 Z206 1),Z3503,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1018,(R (R Z1628 u24 24) u64 64),Z2637⟩,⟨⟨Z353,Z3706,Z353,Z353⟩,Z1189,(R (R (R Z1897 u33 33) u39 39) u45 45),(R u103 Z2830 103)⟩,⟨⟨Z594,Z3884,Z594,Z594⟩,(R u25 Z1344 25),(R u41 Z2126 41),Z3094⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z905 u17 17),(R u14 Z1514 14),(R Z2485 u110 110)⟩,⟨⟨Z251,Z3536,Z251,Z251⟩,(R Z1068 u17 17),(R Z1658 u94 94),(R u49 Z2693 49)⟩,⟨⟨Z396,Z3769,Z396,Z396⟩,Z1233,(R (R Z1975 u110 110) u118 118),(R (R Z2887 u116 116) u118 118)⟩,⟨⟨(R u14 Z621 14),Z3916,(R u14 Z621 14),(R u14 Z621 14)⟩,(R u89 Z1382 89),Z2232,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z154,Z3361,Z154,Z154⟩,Z941,Z1563,(R u49 Z2527 49)⟩,⟨⟨(R Z294 u78 78),Z3608,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1114,(R (R Z1763 u97 97) u106 106),Z2745⟩,⟨⟨(R Z483 u9 9),Z3829,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1250,(R u103 Z2025 103),(R (R Z2995 u106 106) u121 121)⟩,⟨Z741,Z1411,Z2268,Z3228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3291,(R u1 Z45 1),(R u1 Z45 1)⟩,Z772,Z1440,(R u46 (R u14 Z2348 14) 46)⟩,⟨⟨Z183,Z3447,Z183,Z183⟩,Z993,Z1594,(R u49 Z2591 49)⟩,⟨⟨(R u103 Z333 103),Z3658,(R u103 Z333 103),(R u103 Z333 103)⟩,(R Z1171 u24 24),Z1846,Z2815⟩,⟨⟨Z567,Z3864,Z567,Z567⟩,(R u25 Z1297 25),Z2072,Z3060⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3307,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z825 u78 78),(R u89 Z1490 89),(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨(R u65 Z225 65),Z3512,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1037 u116 116),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2641⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3753,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1193,(R u109 Z1905 109),Z2835⟩,⟨⟨Z600,Z3896,Z600,Z600⟩,(R u25 Z1354 25),(R u41 Z2181 41),(R Z3104 u116 116)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R u65 Z128 65),(R u65 Z128 65)⟩,Z921,Z1518,(R u49 Z2491 49)⟩,⟨⟨Z260,Z3543,Z260,Z260⟩,Z1082,Z1725,Z2705⟩,⟨⟨Z402,Z3778,Z402,Z402⟩,Z1237,(R u103 Z2009 103),(R (R Z2892 u116 116) u118 118)⟩,⟨(R u109 Z659 109),Z1399,Z2236,Z3167⟩⟩,⟨⟨⟨Z159,Z3392,Z159,Z159⟩,Z953,Z1570,(R u49 Z2531 49)⟩,⟨⟨(R Z299 u78 78),Z3615,(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1119 u24 24),(R (R Z1791 u33 33) u39 39),Z2749⟩,⟨⟨(R (R (R Z510 u73 73) u78 78) u106 106),Z3842,(R (R (R Z510 u73 73) u78 78) u106 106),(R (R (R Z510 u73 73) u78 78) u106 106)⟩,(R u25 Z1257 25),(R u103 Z2029 103),Z3004⟩,⟨(R Z745 u16 16),Z1418,(R (R Z2272 u106 106) u107 107),(R Z3233 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p698356 ok698356)
