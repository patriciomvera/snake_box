import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117024664420122792) (lf 57349) (lf 57349)) (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154597) (lf 16040730767)) (node (node (lf 40133852209157) (lf 140203773452463) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894308389) (lf 3424553) (lf 55528894308389) (lf 55528894308389)) (lf 9150418326558640242840) (lf 1761367)) (node (node (lf 9887797121270128132100) (lf 1693419988264583224) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1400875) (lf 3424585) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 68725718605901)) (node (node (lf 936845489248256140) (lf 69827243729007) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524477583) (lf 3441009) (lf 97318524477583) (lf 97318524477583)) (lf 119310502125765) (lf 141302345441489))) (node (node (node (lf 2483200005) (lf 16846282987) (lf 2483200005) (lf 2483200005)) (node (lf 14698373275) (lf 3178765) (lf 14698373275) (lf 14698373275)) (lf 12416639143) (lf 14027432137)) (node (node (lf 92918464454789) (lf 132507191877809) (lf 92918464454789) (lf 92918464454789)) (node (lf 1026919682631049348) (lf 3457327) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1126004372998013082) (lf 14430036119)) (node (node (lf 13758734477) (lf 9445854497302812229816) (lf 13758734477) (lf 13758734477)) (node (lf 102816082649227) (lf 3277139) (lf 102816082649227) (lf 102816082649227)) (lf 140750441922744) (lf 15101305037)) (node (node (lf 14295408773) (lf 141304358985919) (lf 14295408773) (lf 14295408773)) (node (lf 97318524526737) (lf 3375481) (lf 97318524526737) (lf 97318524526737)) (lf 1663051) (lf 7852630117))) (node (node (node (lf 1006706695) (lf 68727060930637) (lf 1006706695) (lf 1006706695)) (node (lf 52228882915351) (lf 3293461) (lf 52228882915351) (lf 52228882915351)) (lf 66524279136281) (lf 132506252353737)) (node (node (lf 1006739467) (lf 139104933028053) (lf 1006739467) (lf 1006739467)) (node (lf 100617059360903) (lf 3211577) (lf 100617059360903) (lf 100617059360903)) (lf 35738356211743) (lf 123709622395033)) (node (node (lf 96216999387271) (lf 139105067032763) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856059404) (lf 3293535) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 112713432342661) (lf 12913153249393756520478)) (node (node (lf 100615582834823) (lf 141304359002305) (lf 100615582834823) (lf 100615582834823)) (node (lf 132503030800529) (lf 3441021) (lf 132503030800529) (lf 132503030800529)) (lf 51132458688581) (lf 7449927719))) (node (node (node (lf 13355835527) (lf 13503584177088541573222) (lf 13355835527) (lf 13355835527)) (node (lf 105014032031887) (lf 3440927) (lf 105014032031887) (lf 105014032031887)) (lf 106115288719513) (lf 6241820693)) (node (node (lf 11476787339) (lf 69826975031351) (lf 11476787339) (lf 11476787339)) (node (lf 1333096278779002888) (lf 3440961) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 106115691372719) (lf 8255135771)) (node (node (lf 1224988445433233416) (lf 68727329366077) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61026049810447) (lf 3391845) (lf 61026049810447) (lf 61026049810447)) (lf 1468229559387742214) (lf 140202699579551)) (node (node (lf 1261038683667218452) (lf 141303419248833) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1482805) (lf 1425454) (lf 1482805) (lf 1482805)) (lf 121509793849541) (lf 16175128777)))) (node (node (node (node (lf 1106053) (lf 1117024664285675688) (lf 1106053) (lf 1106053)) (node (lf 32437673615371) (lf 3424517) (lf 32437673615371) (lf 32437673615371)) (lf 4228325431) (lf 16040845515)) (node (node (lf 40134926016521) (lf 1974385) (lf 40134926016521) (lf 40134926016521)) (node (lf 10773348927599102173188) (lf 3244331) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4094124059) (lf 7986667591)) (node (node (lf 11610988683) (lf 16712130805) (lf 11610988683) (lf 11610988683)) (node (lf 58827831877675) (lf 3195211) (lf 58827831877675) (lf 58827831877675)) (lf 1441187619047702584) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 69827243532351) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218744414351) (lf 3539313) (lf 96218744414351) (lf 96218744414351)) (lf 14564270279) (lf 1153045214564942032))) (node (node (node (lf 9463472261) (lf 16846250155) (lf 9463472261) (lf 9463472261)) (node (lf 10403094669) (lf 3244303) (lf 10403094669) (lf 10403094669)) (lf 12819292311) (lf 15101206729)) (node (node (lf 110512261111941) (lf 141303419117745) (lf 110512261111941) (lf 110512261111941)) (node (lf 56628003282983) (lf 3195187) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977645) (lf 136904298930391)) (node (node (lf 25839664226315) (lf 69827377979451) (lf 25839664226315) (lf 25839664226315)) (node (lf 1053937981860438154) (lf 3359063) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 46734412161093) (lf 16980353237)) (node (node (lf 1237015) (lf 140204578889919) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 3473785) (lf 132503030849705) (lf 132503030849705)) (lf 58829979607051) (lf 7852564517))) (node (node (node (lf 1543626759) (lf 68726792429613) (lf 1543626759) (lf 1543626759)) (node (lf 52228882882575) (lf 3293463) (lf 52228882882575) (lf 52228882882575)) (lf 31339638497305) (lf 8855446076609772716176)) (node (node (lf 1812062219) (lf 139104664461493) (lf 1812062219) (lf 1812062219)) (node (lf 1035923583082487942) (lf 3391803) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823350956063) (lf 9150593986187843240088)) (node (node (lf 11745239183) (lf 1144052860663447770) (lf 11745239183) (lf 11745239183)) (node (lf 95119232770189) (lf 3408225) (lf 95119232770189) (lf 95119232770189)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 118208171532423) (lf 141304358904033) (lf 118208171532423) (lf 118208171532423)) (node (lf 8855234388183685070992) (lf 3359103) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 51132458688525) (lf 13208400242012120989734))) (node (node (node (lf 7305658333200028598407) (lf 16175194347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 122606218043535) (lf 3178789) (lf 122606218043535) (lf 122606218043535)) (lf 136901614297241) (lf 12544308438262509764628)) (node (node (lf 13624500363) (lf 140204444672215) (lf 13624500363) (lf 13624500363)) (node (lf 101716705222823) (lf 3547567) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 16846135515)) (node (node (lf 149534722326536) (lf 14020088513050675347516) (lf 149534722326536) (lf 149534722326536)) (node (lf 61027123585039) (lf 3506535) (lf 61027123585039) (lf 61027123585039)) (lf 15503909063) (lf 193520556818524)) (node (node (lf 84122774184073) (lf 9482770506746634698944) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852204085) (lf 1835104) (lf 7852204085) (lf 7852204085)) (lf 990906280989769924) (lf 15503794345)))) (node (node (node (node (lf 1089541) (lf 7315742763) (lf 1089541) (lf 1089541)) (node (lf 1270064574955216906) (lf 3547567) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 4228309031) (lf 14966907023)) (node (node (lf 79791760605869319544422404) (lf 202317723713644) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905692598437) (lf 3391789) (lf 125905692598437) (lf 125905692598437)) (lf 8254873643) (lf 14967054551)) (node (node (lf 95117487743109) (lf 16712130777) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994736881380184383498) (lf 3391821) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028280) (lf 15101305051)) (node (node (lf 1243039680132456452) (lf 69826438225983) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 7010555477762724118670) (lf 3309941) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14027399365) (lf 876645))) (node (node (node (lf 10000375941) (lf 62129722712141) (lf 10000375941) (lf 10000375941)) (node (lf 10335977612) (lf 3440913) (lf 10335977612) (lf 10335977612)) (lf 16577388695) (lf 15101206673)) (node (node (lf 110512261243017) (lf 68727597867093) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266567) (lf 3326259) (lf 56628003266567) (lf 56628003266567)) (lf 11658630518499585720364) (lf 136903762043033)) (node (node (lf 25840603750411) (lf 13946306041455445885018) (lf 25840603750411) (lf 25840603750411)) (node (lf 24741897609229) (lf 3391835) (lf 24741897609229) (lf 24741897609229)) (lf 55530236715013) (lf 69825498701915)) (node (node (lf 47832447000599) (lf 9445881521099734106302) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 3187075) (lf 106114751766697) (lf 106114751766697)) (lf 13758980235) (lf 1876165))) (node (node (node (lf 4764917767) (lf 1957999) (lf 4764917767) (lf 4764917767)) (node (lf 10551960965571011592206) (lf 3473689) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 66524816023593) (lf 185823505596500)) (node (node (lf 5033385995) (lf 1135041811574325428) (lf 5033385995) (lf 5033385995)) (node (lf 31338833174565) (lf 3309885) (lf 31338833174565) (lf 31338833174565)) (lf 34638307647519) (lf 6376104027)) (node (node (lf 96217938911367) (lf 1144052309766652090) (lf 96217938911367) (lf 96217938911367)) (node (lf 792728653582860428) (lf 3514795) (lf 792728653582860428) (lf 792728653582860428)) (lf 1026937276696404100) (lf 17114603743)) (node (node (lf 963870386419851398) (lf 141304224751841) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 450613) (lf 3473791) (lf 450613) (lf 450613)) (lf 59928551661581) (lf 1892519))) (node (node (node (lf 40133315338247) (lf 132507192058031) (lf 40133315338247) (lf 40133315338247)) (node (lf 999903581552459926) (lf 3162407) (lf 999903581552459926) (lf 999903581552459926)) (lf 101716973658265) (lf 14564368533)) (node (node (lf 42332338626571) (lf 140204310192311) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318121808009) (lf 3293509) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866527) (lf 14967070875)) (node (node (lf 114910844559503) (lf 14020088509751603462204) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328850567594852366) (lf 3244397) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1646665) (lf 23623114846)) (node (node (lf 119307280507017) (lf 3187075) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557072917) (lf 2080894) (lf 3557072917) (lf 3557072917)) (lf 990904631520952460) (lf 16711983305)))) (node (node (node (node (lf 4630585349) (lf 8255266891) (lf 4630585349) (lf 4630585349)) (node (lf 12550660251) (lf 3260681) (lf 12550660251) (lf 12550660251)) (lf 7986405415) (lf 1071971074081079438)) (node (node (lf 92919001325703) (lf 16175194321) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905692565637) (lf 3522861) (lf 125905692565637) (lf 125905692565637)) (lf 16845889723) (lf 14967038151)) (node (node (lf 112711552868493) (lf 16712114361) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 3539277) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 123709890928845)) (node (node (lf 99516071190661) (lf 14093884496544365527102) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715618958) (lf 3252619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14564335817) (lf 1925349))) (node (node (node (lf 13221666949) (lf 59930564993069) (lf 13221666949) (lf 13221666949)) (node (lf 120956615032972) (lf 3178773) (lf 120956615032972) (lf 120956615032972)) (lf 35737953558553) (lf 114912724066449)) (node (node (lf 7379454317793297612932) (lf 68727329300565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218610196615) (lf 3424567) (lf 96218610196615) (lf 96218610196615)) (lf 35738356244527) (lf 136903762026697)) (node (node (lf 87420906365067) (lf 140204713140443) (lf 87420906365067) (lf 87420906365067)) (node (lf 59927477723149) (lf 3293533) (lf 59927477723149) (lf 59927477723149)) (lf 11953940565910847266820) (lf 69825498701855)) (node (node (lf 10256777044239291965446) (lf 9408965512754617893054) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132504104607917) (lf 3342715) (lf 132504104607917) (lf 132504104607917)) (lf 14698504331) (lf 15369543845))) (node (node (node (lf 11208302727) (lf 62129856897071) (lf 11208302727) (lf 11208302727)) (node (lf 86441664369572064459407374) (lf 3277083) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 94300641436780481776877608) (lf 14631485652)) (node (node (lf 10403029131) (lf 69827109511223) (lf 10403029131) (lf 10403029131)) (node (lf 10920724715757726105608) (lf 3326271) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 96114251522628260181950494) (lf 6376087627)) (node (node (lf 6420178585566483398790) (lf 68727732019293) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 3228003) (lf 1433647) (lf 1433647)) (lf 47833655336967) (lf 14967070879)) (node (node (lf 31337759301641) (lf 141304224555201) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499317) (lf 1245208) (lf 1499317) (lf 1499317)) (lf 12249124496039062568972) (lf 16577781959))) (node (node (node (lf 13745036271621) (lf 17114718443) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351717) (lf 3309863) (lf 1351717) (lf 1351717)) (lf 136902151184553) (lf 16443416773)) (node (node (lf 42334217707533) (lf 2039929) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416589993) (lf 3260743) (lf 12416589993) (lf 12416589993)) (lf 140200551768223) (lf 9224371956933029609626)) (node (node (lf 114910844559497) (lf 140754468946140) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015240155307) (lf 3285391) (lf 105015240155307) (lf 105015240155307)) (lf 1477220814650114056) (lf 141302345490641)) (node (node (lf 119309428007061) (lf 3252619) (lf 119309428007061) (lf 119309428007061)) (lf 12416622757) (lf 16040730827) (lf 16712081577))))) (node (node (node (node (node (lf 90117) (lf 1080990369708572840) (lf 90117) (lf 90117)) (node (lf 972878684850667656) (lf 3326211) (lf 972878684850667656) (lf 972878684850667656)) (lf 16443154581) (lf 14966939847)) (node (node (lf 40134925950981) (lf 16040911023) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528088969221) (lf 3457321) (lf 55528088969221) (lf 55528088969221)) (lf 1531963) (lf 6376054855)) (node (node (lf 9731940491) (lf 1693419988264583224) (lf 9731940491) (lf 9731940491)) (node (lf 32438747504683) (lf 3457353) (lf 32438747504683) (lf 32438747504683)) (lf 9371806279240076607646) (lf 53332555767885)) (node (node (lf 936845489248256136) (lf 69827243728991) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015240155279) (lf 3457393) (lf 105015240155279) (lf 105015240155279)) (lf 13490512069) (lf 9445746397716005191888))) (node (node (node (lf 4630683653) (lf 16040943819) (lf 4630683653) (lf 4630683653)) (node (lf 102815008776331) (lf 3244301) (lf 102815008776331) (lf 102815008776331)) (lf 12416639127) (lf 15101206733)) (node (node (lf 110510650499205) (lf 17248952529) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 3506479) (lf 1368103) (lf 1368103)) (lf 35738222026797) (lf 16577650839)) (node (node (lf 7527046280383705464964) (lf 2056315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 3293523) (lf 129205167055019) (lf 129205167055019)) (lf 140750441922736) (lf 16980386013)) (node (node (lf 14295670933) (lf 141304358953151) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849709) (lf 3408249) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 7315693637))) (node (node (node (lf 1543577607) (lf 68727060930605) (lf 1543577607) (lf 1543577607)) (node (lf 52228882915343) (lf 3326229) (lf 52228882915343) (lf 52228882915343)) (lf 35737953542185) (lf 123709085524113)) (node (node (lf 1812045835) (lf 139104933028021) (lf 1812045835) (lf 1812045835)) (node (lf 127005875364007) (lf 3277113) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 136904298930329)) (node (node (lf 9731956871) (lf 140204578791643) (lf 9731956871) (lf 9731956871)) (node (lf 90673421238057828838834188) (lf 3318163) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 125908377215173) (lf 12913288357382577635358)) (node (node (lf 118207768879239) (lf 141304358969585) (lf 118207768879239) (lf 118207768879239)) (node (lf 132504104607889) (lf 3473789) (lf 132504104607889) (lf 132504104607889)) (lf 59928551710789) (lf 7986798663))) (node (node (node (lf 11208417415) (lf 13503521126143666995246) (lf 11208417415) (lf 11208417415)) (node (lf 122606218076303) (lf 3473695) (lf 122606218076303) (lf 122606218076303)) (lf 136902151184567) (lf 7852433477)) (node (node (lf 13624270987) (lf 13798705064517816729654) (lf 13624270987) (lf 13624270987)) (node (lf 97318121824421) (lf 3473729) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372703) (lf 104576584825608357357895706)) (node (node (lf 1224988445433233416) (lf 68727329235005) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34637770711055) (lf 3424613) (lf 34637770711055) (lf 34637770711055)) (lf 14430052551) (lf 17114587295)) (node (node (lf 10330428896601853558792) (lf 9482770506747171700960) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094107701) (lf 1572928) (lf 4094107701) (lf 4094107701)) (lf 112713566560397) (lf 16175128745)))) (node (node (node (node (lf 1138821) (lf 1925227) (lf 1138821) (lf 1138821)) (node (lf 50029859659787) (lf 3449251) (lf 50029859659787) (lf 50029859659787)) (lf 3825655847) (lf 14966939791)) (node (node (lf 40134926082057) (lf 202317723713644) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773348927599370608644) (lf 3260715) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8254890043) (lf 5839052823)) (node (node (lf 13758472331) (lf 136905775554777) (lf 13758472331) (lf 13758472331)) (node (lf 58826892337163) (lf 3244363) (lf 58826892337163) (lf 58826892337163)) (lf 1441187619047702584) (lf 12839492372788973043788)) (node (node (lf 1243022086067363844) (lf 69826975227999) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 131403384971431) (lf 3178869) (lf 131403384971431) (lf 131403384971431)) (lf 119310502125705) (lf 1153045214564909264))) (node (node (node (lf 10000343173) (lf 15772246187) (lf 10000343173) (lf 10000343173)) (node (lf 14832328853) (lf 3326223) (lf 14832328853) (lf 14832328853)) (lf 16577454263) (lf 16174948553)) (node (node (lf 92919001391241) (lf 1153054011731607728) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239321546759) (lf 3227955) (lf 30239321546759) (lf 30239321546759)) (lf 68723839311925) (lf 123709622509721)) (node (node (lf 17043571204103) (lf 68727732002907) (lf 17043571204103) (lf 17043571204103)) (node (lf 1053944578930204810) (lf 3490135) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55530505183301) (lf 16980353229)) (node (node (lf 17044108140551) (lf 140204578824383) (lf 17044108140551) (lf 17044108140551)) (node (lf 106114751783057) (lf 3506553) (lf 106114751783057) (lf 106114751783057)) (lf 1486246157188947978) (lf 6778560549))) (node (node (node (lf 2617368583) (lf 59930162339885) (lf 2617368583) (lf 2617368583)) (node (lf 52231030431767) (lf 3326231) (lf 52231030431767) (lf 52231030431767)) (lf 66524279119913) (lf 712789)) (node (node (lf 2885804043) (lf 139104664330421) (lf 2885804043) (lf 2885804043)) (node (lf 1035927981128999046) (lf 3522875) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 34638576082975) (lf 9150562459341049888920)) (node (node (lf 96217938911371) (lf 1144052860663447738) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 3440993) (lf 97318390243469) (lf 97318390243469)) (lf 117111747289221) (lf 15101321431)) (node (node (lf 118209782210711) (lf 141304358904001) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 3383707) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 59928551710733) (lf 1958119))) (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 122608365592727) (lf 3260709) (lf 122608365592727) (lf 122608365592727)) (lf 106115288703145) (lf 14832836821)) (node (node (lf 7453250302387237781643) (lf 140204444672183) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 3178821) (lf 12416524455) (lf 12416524455)) (lf 140200686117023) (lf 14832853147)) (node (node (lf 97316511015053) (lf 14020088513050675216444) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142112669538808283150) (lf 3539303) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14430036103) (lf 193520556818524)) (node (node (lf 101715094462613) (lf 9482770504547611443392) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074917) (lf 1966192) (lf 4094074917) (lf 4094074917)) (lf 8117504253868195217548) (lf 16712081637)))) (node (node (node (node (lf 872488965) (lf 8255299691) (lf 872488965) (lf 872488965)) (node (lf 1270064576834289691) (lf 3383707) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 4228309015) (lf 16040648847)) (node (node (lf 84122371432583) (lf 24696987758) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517145063557) (lf 3440941) (lf 99517145063557) (lf 99517145063557)) (lf 94905178124558541550600218) (lf 14564384967)) (node (node (lf 112709673787525) (lf 17249018101) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994736881380318601226) (lf 3440973) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 175926223011896) (lf 139103053766861)) (node (node (lf 10268876933) (lf 14093884496544902529118) (lf 10268876933) (lf 10268876933)) (node (lf 8781505959783715651750) (lf 3342709) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455598217) (lf 876647))) (node (node (node (lf 11074117765) (lf 62129722712109) (lf 11074117765) (lf 11074117765)) (node (lf 120956615032972) (lf 3457297) (lf 120956615032972) (lf 120956615032972)) (lf 9076653869361651826838) (lf 16174948497)) (node (node (lf 6198790635083801870468) (lf 68727597867061) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144912192706764806) (lf 3391797) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 11658900736126696767540) (lf 123709622493385)) (node (node (lf 25840603750407) (lf 13946297033705294348346) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403964941) (lf 3490139) (lf 59926403964941) (lf 59926403964941)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 30238650327047) (lf 9445881521099733975230) (lf 30238650327047) (lf 30238650327047)) (node (lf 97318390276241) (lf 3219847) (lf 97318390276241) (lf 97318390276241)) (lf 129207314784459) (lf 1876133))) (node (node (node (lf 4765048839) (lf 69826572574827) (lf 4765048839) (lf 4765048839)) (node (lf 10551960982613777399830) (lf 3490073) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66524816023577) (lf 1761493)) (node (node (lf 5033517067) (lf 2023543) (lf 5033517067) (lf 5033517067)) (node (lf 22542605918217) (lf 3326269) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672815) (lf 6241869899)) (node (node (lf 10671480967) (lf 2072701) (lf 10671480967) (lf 10671480967)) (node (lf 96768634470540) (lf 3539297) (lf 96768634470540) (lf 96768634470540)) (lf 1026937276964839556) (lf 15101321375)) (node (node (lf 1253401) (lf 141304224751809) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 3506559) (lf 483381) (lf 483381)) (lf 59929625468941) (lf 16577847527))) (node (node (node (lf 22541666164743) (lf 17114734831) (lf 22541666164743) (lf 22541666164743)) (node (lf 999903581552459918) (lf 3211559) (lf 999903581552459918) (lf 999903581552459918)) (lf 136901614280873) (lf 14832804037)) (node (node (lf 42334217674763) (lf 1144050661371723990) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879653541) (lf 3342661) (lf 11879653541) (lf 11879653541)) (lf 105015642808479) (lf 16846119115)) (node (node (lf 97316510998665) (lf 139105067245789) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142328850567594819598) (lf 3211631) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 40136939708425) (lf 23623114844)) (node (node (lf 119309428007063) (lf 3195139) (lf 119309428007063) (lf 119309428007063)) (lf 7852171301) (lf 990906280989720716) (lf 16711983273)))) (node (node (node (node (lf 1409392645) (lf 8255266859) (lf 1409392645) (lf 1409392645)) (node (lf 14698143899) (lf 3293449) (lf 14698143899) (lf 14698143899)) (lf 7986405399) (lf 1071978771065159822)) (node (node (lf 110511187370119) (lf 16175194289) (lf 110511187370119) (lf 110511187370119)) (node (lf 810742502202318980) (lf 3359023) (lf 810742502202318980) (lf 810742502202318980)) (lf 12550758555) (lf 16577716439)) (node (node (lf 11610988677) (lf 136905641107641) (lf 11610988677) (lf 11610988677)) (node (lf 102815948431499) (lf 3162451) (lf 102815948431499) (lf 102815948431499)) (lf 141300197695665) (lf 139103322218709)) (node (node (lf 117108257235077) (lf 14093884494345342271550) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959233624260750) (lf 3277175) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14027399305) (lf 1925351))) (node (node (node (lf 13221798021) (lf 68727060930661) (lf 13221798021) (lf 13221798021)) (node (lf 14765162636) (lf 3195157) (lf 14765162636) (lf 14765162636)) (lf 66524816023607) (lf 132506252353741)) (node (node (lf 7379454317793767399558) (lf 13724918087123332661300) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 127005338443943) (lf 3473719) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 119311307448473)) (node (node (lf 96216999387275) (lf 140204713140411) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068316684945203691532) (lf 3342685) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 11953940565911115702276) (lf 69825364451359)) (node (node (lf 87421443301511) (lf 141304359002361) (lf 87421443301511) (lf 87421443301511)) (node (lf 132503030833297) (lf 3375485) (lf 132503030833297) (lf 132503030833297)) (lf 15772246155) (lf 1892455))) (node (node (node (lf 13355786375) (lf 69826572574767) (lf 13355786375) (lf 13355786375)) (node (lf 87421577519247) (lf 3293467) (lf 87421577519247) (lf 87421577519247)) (lf 94300641436780481776877592) (lf 1744981)) (node (node (lf 11476770955) (lf 66528440279127) (lf 11476770955) (lf 11476770955)) (node (lf 1333096278779019300) (lf 3350935) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 106115691405487) (lf 8255168603)) (node (node (lf 1187857) (lf 68727732019261) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 3260771) (lf 25841409253391) (lf 25841409253391)) (lf 56629748359175) (lf 140202699612319)) (node (node (lf 31337759285257) (lf 141303956250849) (lf 31337759285257) (lf 31337759285257)) (node (lf 1532085) (lf 1294366) (lf 1532085) (lf 1532085)) (lf 12249124504285601153036) (lf 16577781927))) (node (node (node (lf 22541129293829) (lf 140203773485231) (lf 22541129293829) (lf 22541129293829)) (node (lf 29140078370853) (lf 3326247) (lf 29140078370853) (lf 29140078370853)) (lf 136902151184537) (lf 14295802005)) (node (node (lf 42334217674757) (lf 66528440393785) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879653513) (lf 3293511) (lf 11879653513) (lf 11879653513)) (lf 7084410014100092207262) (lf 1810525)) (node (node (lf 792713258540826760) (lf 139105000128732) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524510351) (lf 3342703) (lf 97318524510351) (lf 97318524510351)) (lf 1477220814650114056) (lf 123709890961617)) (node (node (lf 828746454143238280) (lf 3260675) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622741) (lf 14027415695) (lf 16174882985))))) (node (node (node (node (node (lf 90119) (lf 1117019166727536808) (lf 90119) (lf 90119)) (node (lf 972878684850651272) (lf 3350935) (lf 972878684850651272) (lf 972878684850651272)) (lf 1098979476296204436) (lf 16040681671)) (node (node (lf 22541666230281) (lf 17114718383) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528357404677) (lf 3506473) (lf 55528357404677) (lf 55528357404677)) (lf 4228358203) (lf 7986733143)) (node (node (lf 95117487743115) (lf 206716307161144) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841543503883) (lf 3490121) (lf 25841543503883) (lf 25841543503883)) (lf 1581121) (lf 68725987057749)) (node (node (lf 936845489248239752) (lf 69827243663455) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131404458762415) (lf 3482023) (lf 131404458762415) (lf 131404458762415)) (lf 110514274869385) (lf 1013431976714764496))) (node (node (node (lf 4630814725) (lf 16040943787) (lf 4630814725) (lf 4630814725)) (node (lf 120407194820747) (lf 3293453) (lf 120407194820747) (lf 120407194820747)) (lf 16577405111) (lf 16174948557)) (node (node (lf 92919001325701) (lf 17248952497) (lf 92919001325701) (lf 92919001325701)) (node (lf 30239724216359) (lf 3522863) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311931) (lf 9076798002144061472918)) (node (node (lf 1171471) (lf 69827377979499) (lf 1171471) (lf 1171471)) (node (lf 129204361715851) (lf 3342675) (lf 129204361715851) (lf 129204361715851)) (lf 140750441873584) (lf 139103053717709)) (node (node (lf 117110136283269) (lf 141304358887615) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783081) (lf 3424633) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060747) (lf 7315693605))) (node (node (node (lf 2617319431) (lf 62129722466349) (lf 2617319431) (lf 2617319431)) (node (lf 52231030431771) (lf 3211543) (lf 52231030431771) (lf 52231030431771)) (lf 35737953542169) (lf 132505178546321)) (node (node (lf 2885787659) (lf 136905641074869) (lf 2885787659) (lf 2885787659)) (node (lf 127005338427527) (lf 3326265) (lf 127005338427527) (lf 127005338427527)) (lf 35738356146207) (lf 136903761928345)) (node (node (lf 96217938927759) (lf 140204578791611) (lf 96217938927759) (lf 96217938927759)) (node (lf 11068532865973856010252) (lf 3342687) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 117111478853765) (lf 15101321435)) (node (node (lf 118209782161559) (lf 141304358969569) (lf 118209782161559) (lf 118209782161559)) (node (lf 7084346957107568115856) (lf 3506557) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 42336231399437) (lf 7986798631))) (node (node (node (lf 13355901063) (lf 13503584176538450182190) (lf 13355901063) (lf 13355901063)) (node (lf 122608365592731) (lf 3490079) (lf 122608365592731) (lf 122608365592731)) (lf 101717107875993) (lf 5704818709)) (node (node (lf 11476885643) (lf 13798732086115580952630) (lf 11476885643) (lf 11476885643)) (node (lf 92919941079177) (lf 3506497) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117047) (lf 14967087323)) (node (node (lf 149534722342924) (lf 68726792364093) (lf 149534722342924) (lf 149534722342924)) (node (lf 61027123585063) (lf 3539301) (lf 61027123585063) (lf 61027123585063)) (lf 15503794375) (lf 9371954918371161194654)) (node (node (lf 1261038683667218440) (lf 9482770506747171700928) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639461) (lf 1638472) (lf 3825639461) (lf 3825639461)) (lf 121509793849485) (lf 16711999689)))) (node (node (node (node (lf 1138823) (lf 7449976939) (lf 1138823) (lf 1138823)) (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (lf 3825655831) (lf 16040681615)) (node (node (lf 79790579942186610048679940) (lf 202317723713644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 3309867) (lf 99517413531813) (lf 99517413531813)) (lf 8254906427) (lf 7986667543)) (node (node (lf 112711552835723) (lf 136905775554745) (lf 112711552835723) (lf 112711552835723)) (node (lf 32438747488267) (lf 3293515) (lf 32438747488267) (lf 32438747488267)) (lf 1441187619047702584) (lf 123709890977997)) (node (node (lf 1243039678253408260) (lf 69826975227967) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015105872015) (lf 3228021) (lf 105015105872015) (lf 105015105872015)) (lf 13490512009) (lf 1153045214430691536))) (node (node (node (lf 11074084997) (lf 1126030764498567338) (lf 11074084997) (lf 11074084997)) (node (lf 14832328845) (lf 3375377) (lf 14832328845) (lf 14832328845)) (lf 12282290327) (lf 14027399313)) (node (node (lf 110511187435657) (lf 2007157) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724199943) (lf 3277107) (lf 30239724199943) (lf 30239724199943)) (lf 68723839311917) (lf 136903762043081)) (node (node (lf 25839664226311) (lf 69827243630683) (lf 25839664226311) (lf 25839664226311)) (node (lf 1053944579064422538) (lf 3539287) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 42336097181701) (lf 9298167940976811344076)) (node (node (lf 30238650343447) (lf 140204578693311) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 3539321) (lf 132504104607919) (lf 132504104607919)) (lf 14698520779) (lf 13134604257418382180388))) (node (node (node (lf 4764852231) (lf 68726792233005) (lf 4764852231) (lf 4764852231)) (node (lf 52231030431759) (lf 3375385) (lf 52231030431759) (lf 52231030431759)) (lf 66524279119897) (lf 745557)) (node (node (lf 5033287691) (lf 1135043461982748884) (lf 5033287691) (lf 5033287691)) (node (lf 1035927981531652230) (lf 3178813) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216705583) (lf 9150593986187708924056)) (node (node (lf 10671480971) (lf 1144052860663316666) (lf 10671480971) (lf 10671480971)) (node (lf 792728653582860428) (lf 3473761) (lf 792728653582860428) (lf 792728653582860428)) (lf 125907840311429) (lf 140202833862871)) (node (node (lf 963857191877664902) (lf 141304358772929) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8855301943827497287824) (lf 3408255) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 59929625468997) (lf 2023655))) (node (node (node (lf 13745036271623) (lf 140203907735783) (lf 13745036271623) (lf 13745036271623)) (node (lf 855771350710796430) (lf 3309861) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115288703129) (lf 14564368581)) (node (node (lf 1155085) (lf 136905775308983) (lf 1155085) (lf 1155085)) (node (lf 11342766217) (lf 3195205) (lf 11342766217) (lf 11342766217)) (lf 105015911243935) (lf 14967070923)) (node (node (lf 97316511015049) (lf 14020088513050138345532) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594852390) (lf 3359083) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15503777927) (lf 193520556818524)) (node (node (lf 119307280507029) (lf 9482761497348356702400) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074901) (lf 2031736) (lf 4094074901) (lf 4094074901)) (lf 936861435992506508) (lf 16175112393)))) (node (node (node (node (lf 1409359877) (lf 7449960523) (lf 1409359877) (lf 1409359877)) (node (lf 1270064576834265098) (lf 3178761) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 7986470967) (lf 1071978771065159878)) (node (node (lf 92918464454791) (lf 24696987756) (lf 92918464454791) (lf 92918464454791)) (node (lf 99517413499013) (lf 3457325) (lf 99517413499013) (lf 99517413499013)) (lf 12819325099) (lf 16577667287)) (node (node (lf 11611021453) (lf 141303956283609) (lf 11611021453) (lf 11611021453)) (node (lf 102816082665643) (lf 3457357) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 14832853197)) (node (node (lf 12147957909) (lf 14093884496544902529086) (lf 12147957909) (lf 12147957909)) (node (lf 8781442908838841073806) (lf 3162487) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564270277) (lf 194620672491620))) (node (node (node (lf 13221601413) (lf 68726792478797) (lf 13221601413) (lf 13221601413)) (node (lf 14765211796) (lf 3490065) (lf 14765211796) (lf 14765211796)) (lf 1515577) (lf 123709085556937)) (node (node (lf 7379382255801213173892) (lf 66528306045013) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912193109417990) (lf 3473717) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 11658900734477227950124) (lf 136904298930389)) (node (node (lf 9961376916589078724614) (lf 13946306040904549089338) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538124849165) (lf 3195229) (lf 33538124849165) (lf 33538124849165)) (lf 46734412128261) (lf 69825498701911)) (node (node (lf 47832447049751) (lf 9445881521099197104318) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 3277179) (lf 132503030833321) (lf 132503030833321)) (lf 129206375243915) (lf 16443547845))) (node (node (node (lf 9597689991) (lf 62129856929839) (lf 9597689991) (lf 9597689991)) (node (lf 10551960982613777399822) (lf 3522841) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 66524279021593) (lf 1794261)) (node (node (lf 80396297311661228071944203) (lf 69827109511271) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31338833174537) (lf 3211583) (lf 31338833174537) (lf 31338833174537)) (lf 69823216672799) (lf 8255152219)) (node (node (lf 11745222791) (lf 68727732084845) (lf 11745222791) (lf 11745222791)) (node (lf 95119165653132) (lf 3162467) (lf 95119165653132) (lf 95119165653132)) (lf 1630279) (lf 140202833862815)) (node (node (lf 13745439023113) (lf 141304224686305) (lf 13745439023113) (lf 13745439023113)) (node (lf 483383) (lf 3539327) (lf 483383) (lf 483383)) (lf 12249124504285601153092) (lf 16040911047))) (node (node (node (lf 40133852209159) (lf 140203907735727) (lf 40133852209159) (lf 40133852209159)) (node (lf 999903581552427150) (lf 3227943) (lf 999903581552427150) (lf 999903581552427150)) (lf 136901614280857) (lf 16443482325)) (node (node (lf 24740152582149) (lf 1117028512710705334) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416524453) (lf 3162439) (lf 12416524453) (lf 12416524453)) (lf 140200551833775) (lf 14698504347)) (node (node (lf 114908697043081) (lf 140754468946164) (lf 114908697043081) (lf 114908697043081)) (node (lf 91277957943849737030778894) (lf 3244399) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 180324806475844) (lf 141302345490653)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (lf 7852171285) (lf 14027415751) (lf 15369576617)))) (node (node (node (node (lf 2483134469) (lf 7181262891) (lf 2483134469) (lf 2483134469)) (node (lf 12550627467) (lf 3358987) (lf 12550627467) (lf 12550627467)) (lf 93696104730989123407757334) (lf 1071978771065127054)) (node (node (lf 110512261111943) (lf 141303419363537) (lf 110512261111943) (lf 110512261111943)) (node (lf 1026915284316102788) (lf 3408175) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 16845856939) (lf 14967038103)) (node (node (lf 13758472325) (lf 17249018073) (lf 13758472325) (lf 13758472325)) (node (lf 129205167038635) (lf 3195219) (lf 129205167038635) (lf 129205167038635)) (lf 106115624272048) (lf 15101305045)) (node (node (lf 117110136316053) (lf 141304358985975) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 3309943) (lf 97318524526761) (lf 97318524526761)) (lf 14564270217) (lf 15705358564))) (node (node (node (lf 7231862348606289805445) (lf 62129722662989) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1302559) (lf 3227925) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 123709085556881)) (node (node (lf 7379454317793767399556) (lf 13724936101521842143284) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 3522871) (lf 100616656707719) (lf 100616656707719)) (lf 69823350956091) (lf 136903762026649)) (node (node (lf 9731956875) (lf 139105067163867) (lf 9731956875) (lf 9731956875)) (node (lf 11068532865973856059428) (lf 3211615) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 141304359002353) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751733905) (lf 3391869) (lf 106114751733905) (lf 106114751733905)) (lf 1053962173263995018) (lf 7986864231))) (node (node (node (lf 10134610055) (lf 69826438324271) (lf 10134610055) (lf 10134610055)) (node (lf 105014032031895) (lf 3326235) (lf 105014032031895) (lf 105014032031895)) (lf 94300641405253634983526424) (lf 6241820741)) (node (node (lf 13624254603) (lf 66528440279095) (lf 13624254603) (lf 13624254603)) (node (lf 1333088032240467976) (lf 3375425) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 106115691405471) (lf 8255135819)) (node (node (lf 9346855575561) (lf 68727731888189) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 3309923) (lf 61026049810471) (lf 61026049810471)) (lf 1468229558448218118) (lf 17114587351)) (node (node (lf 10330428896601853558792) (lf 141303956250817) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1532087) (lf 1376296) (lf 1532087) (lf 1532087)) (lf 100344827939107644646129676) (lf 15503777959))) (node (node (node (lf 40133315338245) (lf 16040943791) (lf 40133315338245) (lf 40133315338245)) (node (lf 24741763391493) (lf 3375401) (lf 24741763391493) (lf 24741763391493)) (lf 136901614182553) (lf 16443416725)) (node (node (lf 9887652990688889487364) (lf 206716307161204) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416524425) (lf 3342663) (lf 12416524425) (lf 12416524425)) (lf 9371810785588751548590) (lf 53332555817037)) (node (node (lf 936828446616682632) (lf 140754468896988) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403519221931) (lf 3375473) (lf 131403519221931) (lf 131403519221931)) (lf 180324806475784) (lf 141302345474265)) (node (node (lf 972861642219094152) (lf 3285391) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443187381) (lf 16040845521) (lf 16711753897))))) (node (node (node (node (node (lf 141837671120900) (lf 1117024664419893416) (lf 141837671120900) (lf 141837671120900)) (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 13624729743)) (node (node (lf 40133852274697) (lf 9372026984762366017710) (lf 40133852274697) (lf 40133852274697)) (node (lf 10773132750418941878276) (lf 3522857) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 4094124075) (lf 6376054807)) (node (node (lf 112709673787531) (lf 206716307144760) (lf 112709673787531) (lf 112709673787531)) (node (lf 58827026571307) (lf 3539273) (lf 58827026571307) (lf 58827026571307)) (lf 35738356260921) (lf 68725987057741)) (node (node (lf 1220629) (lf 69827243663423) (lf 1220629) (lf 1220629)) (node (lf 105015105904807) (lf 3506545) (lf 105015105904807) (lf 105015105904807)) (lf 14027399367) (lf 1153045214564942040))) (node (node (node (lf 78582687194285503361908741) (lf 16846250187) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 981886983952621706) (lf 3211535) (lf 981886983952621706) (lf 981886983952621706)) (lf 12819292327) (lf 14027432081)) (node (node (lf 110511187370117) (lf 16174948529) (lf 110511187370117) (lf 110511187370117)) (node (lf 25841275035655) (lf 3162419) (lf 25841275035655) (lf 25841275035655)) (lf 68723570860077) (lf 123709622509769)) (node (node (lf 17043571204107) (lf 69827377979483) (lf 17043571204107) (lf 17043571204107)) (node (lf 1053944579064430763) (lf 3391829) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 14832804045)) (node (node (lf 954862087250813060) (lf 140204578889951) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97318524493969) (lf 3449251) (lf 97318524493969) (lf 97318524493969)) (lf 58829040082955) (lf 7852564549))) (node (node (node (lf 4764803079) (lf 68726792429645) (lf 4764803079) (lf 4764803079)) (node (lf 34636696838159) (lf 3277079) (lf 34636696838159) (lf 34636696838159)) (lf 66524816023605) (lf 132506252353681)) (node (node (lf 5033271307) (lf 139104664461525) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981531660455) (lf 3359035) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956079) (lf 9150593986187843240136)) (node (node (lf 10671497359) (lf 140204578660539) (lf 10671497359) (lf 10671497359)) (node (lf 97318390292621) (lf 3375457) (lf 97318390292621) (lf 97318390292621)) (lf 125907571875973) (lf 140202833862875)) (node (node (lf 100615985488007) (lf 141304358969537) (lf 100615985488007) (lf 100615985488007)) (node (lf 8855301943827497320616) (lf 3539325) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 59929625469003) (lf 6912794663))) (node (node (node (lf 13356032135) (lf 140203907735787) (lf 13356032135) (lf 13356032135)) (node (lf 105014031999119) (lf 3522847) (lf 105014031999119) (lf 105014031999119)) (lf 136901614297257) (lf 7852433429)) (node (node (lf 13624369291) (lf 140204444672231) (lf 13624369291) (lf 13624369291)) (node (lf 11342766245) (lf 3522881) (lf 11342766245) (lf 11342766245)) (lf 106115691307167) (lf 14832853195)) (node (node (lf 149534722342920) (lf 14020088513050675347548) (lf 149534722342920) (lf 149534722342920)) (node (lf 61026049777679) (lf 3424615) (lf 61026049777679) (lf 61026049777679)) (lf 13490512007) (lf 1843297)) (node (node (lf 1261038683667202056) (lf 9482770506747171569856) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825639445) (lf 1671244) (lf 3825639445) (lf 3825639445)) (lf 121509793800333) (lf 16711999657)))) (node (node (node (node (lf 9262121092) (lf 8255283307) (lf 9262121092) (lf 9262121092)) (node (lf 50031738707979) (lf 3514795) (lf 50031738707979) (lf 50031738707979)) (lf 7986421815) (lf 16040845511)) (node (node (lf 79791760533807327459983364) (lf 202317723713644) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119098552453) (lf 3326251) (lf 95119098552453) (lf 95119098552453)) (lf 3959775259) (lf 12618104422856248573974)) (node (node (lf 9731940485) (lf 141303956299961) (lf 9731940485) (lf 9731940485)) (node (lf 58827026554891) (lf 3342667) (lf 58827026554891) (lf 58827026554891)) (lf 175926223028284) (lf 139103322218715)) (node (node (lf 10182981059645284720644) (lf 69826975096895) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131404458746023) (lf 3277173) (lf 131404458746023) (lf 131404458746023)) (lf 119311039013061) (lf 843877))) (node (node (node (lf 13221568645) (lf 68727060930667) (lf 13221568645) (lf 13221568645)) (node (lf 14832279693) (lf 3408145) (lf 14832279693) (lf 14832279693)) (lf 16577388711) (lf 16175079633)) (node (node (lf 110512261177481) (lf 68727597867109) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628540203047) (lf 3309875) (lf 56628540203047) (lf 56628540203047)) (lf 68723570810925) (lf 119311441666201)) (node (node (lf 25840603766799) (lf 69827243630651) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 3359067) (lf 1417261) (lf 1417261)) (lf 46734143692805) (lf 1826911)) (node (node (lf 47830836387863) (lf 9445881521099734106334) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849681) (lf 3162491) (lf 132503030849681) (lf 132503030849681)) (lf 15772262603) (lf 2007269))) (node (node (node (lf 2617434119) (lf 110016824868412175078228012) (lf 2617434119) (lf 2617434119)) (node (lf 10551816850382935736334) (lf 3424537) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953443865) (lf 745559)) (node (node (lf 2885902347) (lf 1117027413064843444) (lf 2885902347) (lf 2885902347)) (node (lf 1384489) (lf 3244349) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 1794139)) (node (node (lf 11745222795) (lf 1135045110511911098) (lf 11745222795) (lf 11745222795)) (node (lf 96768634470564) (lf 3490145) (lf 96768634470564) (lf 96768634470564)) (lf 1026932878649892996) (lf 123710025162911)) (node (node (lf 963870386017198214) (lf 141304224751857) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8855301943827363070096) (lf 3441023) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 51132458639373) (lf 1892551))) (node (node (node (lf 22541129293831) (lf 16175194343) (lf 22541129293831) (lf 22541129293831)) (node (lf 999886538786652302) (lf 3326245) (lf 999886538786652302) (lf 999886538786652302)) (lf 136902151184565) (lf 16443449557)) (node (node (lf 24740152582155) (lf 140204310323415) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716705222821) (lf 3260741) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 16846151899)) (node (node (lf 114908697059465) (lf 114852565098911132447113276) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328842320922066958) (lf 3391851) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1035945575462789254) (lf 193520556818524)) (node (node (lf 101715094462601) (lf 3162371) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852236853) (lf 2064508) (lf 7852236853) (lf 7852236853)) (lf 990906280989769868) (lf 16175112361)))) (node (node (node (node (lf 2483101701) (lf 7449960491) (lf 2483101701) (lf 2483101701)) (node (lf 10671579275) (lf 3211529) (lf 10671579275) (lf 10671579275)) (lf 3691307031) (lf 999913480043151502)) (node (node (lf 110510650499207) (lf 17248952559) (lf 110510650499207) (lf 110510650499207)) (node (lf 125906229502117) (lf 3506477) (lf 125906229502117) (lf 125906229502117)) (lf 12819325083) (lf 14564384919)) (node (node (lf 13758505101) (lf 16712114393) (lf 13758505101) (lf 13758505101)) (node (lf 96218878664843) (lf 3490125) (lf 96218878664843) (lf 96218878664843)) (lf 141300197744825) (lf 16980353243)) (node (node (lf 14295441557) (lf 14093884496544902398014) (lf 14295441557) (lf 14295441557)) (node (lf 8781505959783715651726) (lf 3211639) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 13490495625) (lf 1892581))) (node (node (node (lf 11074183301) (lf 68726792478765) (lf 11074183301) (lf 11074183301)) (node (lf 14765211788) (lf 3522833) (lf 14765211788) (lf 14765211788)) (lf 35737953558569) (lf 132505178579145)) (node (node (lf 7379454313395251101828) (lf 66528306044981) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 3359031) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 123709622493337)) (node (node (lf 9961448981879698046982) (lf 140204713140459) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 3244381) (lf 59926403915789) (lf 59926403915789)) (lf 55530505150469) (lf 53332690001951)) (node (node (lf 10256777044238889312262) (lf 9445881518900173848766) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106114751766673) (lf 3309947) (lf 106114751766673) (lf 106114751766673)) (lf 15772377291) (lf 16443547813))) (node (node (node (lf 10134560903) (lf 69826572574823) (lf 10134560903) (lf 10134560903)) (node (lf 10551960982613777367054) (lf 3244315) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 94298575369917379513745432) (lf 1794263)) (node (node (lf 9597722763) (lf 69827109511255) (lf 9597722763) (lf 9597722763)) (node (lf 31338833158153) (lf 3309887) (lf 31338833158153) (lf 31338833158153)) (lf 69823216607263) (lf 6241869851)) (node (node (lf 11745353871) (lf 68727732084797) (lf 11745353871) (lf 11745353871)) (node (lf 96768634421388) (lf 3195235) (lf 96768634421388) (lf 96768634421388)) (lf 56630687899719) (lf 17114587355)) (node (node (lf 31337759301653) (lf 141304224686273) (lf 31337759301653) (lf 31337759301653)) (node (lf 168229171806260) (lf 1179664) (lf 168229171806260) (lf 168229171806260)) (lf 12249052438445024641036) (lf 16040911015))) (node (node (node (lf 40134925950983) (lf 16175194287) (lf 40134925950983) (lf 40134925950983)) (node (lf 8191210140077751713934) (lf 3260711) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115288604825) (lf 14832803989)) (node (node (lf 42332338626565) (lf 1144050110474928310) (lf 42332338626565) (lf 42332338626565)) (node (lf 11342749833) (lf 3211591) (lf 11342749833) (lf 11342749833)) (lf 140200551833759) (lf 16846119067)) (node (node (lf 114910844559501) (lf 1153060609606975708) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510375) (lf 3260783) (lf 97318524510375) (lf 97318524510375)) (lf 1477220814650114056) (lf 141302345490649)) (node (node (lf 119307280490633) (lf 3227907) (lf 119307280490633) (lf 119307280490633)) (lf 93091568025198314593222676) (lf 14966989003) (lf 16712081609)))) (node (node (node (node (lf 4630618117) (lf 109412288176133265261412394) (lf 4630618117) (lf 4630618117)) (node (lf 14698111115) (lf 3391755) (lf 14698111115) (lf 14698111115)) (lf 12819308727) (lf 1071978770662473870)) (node (node (lf 84122371432581) (lf 141303419363505) (lf 84122371432581) (lf 84122371432581)) (node (lf 1026919682362613892) (lf 3440943) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16845856923) (lf 16577650887)) (node (node (lf 112711552835717) (lf 17249018041) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498123) (lf 3227987) (lf 129204227498123) (lf 129204227498123)) (lf 1153027620231119024) (lf 139103322218701)) (node (node (lf 12147925125) (lf 141304358985967) (lf 12147925125) (lf 12147925125)) (node (lf 106114751783085) (lf 3342711) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 1876069))) (node (node (node (lf 1105927) (lf 62129722662957) (lf 1105927) (lf 1105927)) (node (lf 17044242358287) (lf 3277077) (lf 17044242358287) (lf 17044242358287)) (lf 66524279136297) (lf 132505178579089)) (node (node (lf 1138699) (lf 139104933028069) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 3178809) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211759) (lf 136904298930377)) (node (node (lf 87420906365063) (lf 139105067163835) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532857727317475340) (lf 3244383) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 125907840344261) (lf 12913288357932669026390)) (node (node (lf 118208171548823) (lf 141304359002337) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607913) (lf 3416479) (lf 132504104607913) (lf 132504104607913)) (lf 1679437) (lf 7449927751))) (node (node (node (lf 11208351879) (lf 69826438291503) (lf 11208351879) (lf 11208351879)) (node (lf 122606218076311) (lf 3359007) (lf 122606218076311) (lf 122606218076311)) (lf 106115288719529) (lf 7852499029)) (node (node (lf 10403045515) (lf 66528440148023) (lf 10403045515) (lf 10403045515)) (node (lf 1333096278779019272) (lf 3408193) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 140200686117051) (lf 6107521051)) (node (node (lf 1224988445433233416) (lf 68727329366109) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34637770743823) (lf 3342691) (lf 34637770743823) (lf 34637770743823)) (lf 12027736550504451858438) (lf 14967038111)) (node (node (lf 1261021641035644936) (lf 141303956119745) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12483739828) (lf 1409068) (lf 12483739828) (lf 12483739828)) (lf 12249124504285601103884) (lf 16712081639))) (node (node (node (lf 22541666164741) (lf 17114718439) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528357437477) (lf 3408169) (lf 55528357437477) (lf 55528357437477)) (lf 9150449853405433594024) (lf 9003002018649834291348)) (node (node (lf 9887797105876965343236) (lf 1693419988264583224) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6789194545579406164104) (lf 3408201) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548574) (lf 68725987057755)) (node (node (lf 7674638247921714299016) (lf 2089087) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015240155303) (lf 3408241) (lf 105015240155303) (lf 105015240155303)) (lf 180324806459400) (lf 141302345474257)) (node (node (lf 972878684850667668) (lf 3293443) (lf 972878684850667668) (lf 972878684850667668)) (lf 12148056213) (lf 14966988943) (lf 1117024664420122824))))))
set_option maxRecDepth 524288 in
private def p700641 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b60c08185027232aa6d5c3ab07862f845f58da990b622326d3cc6b08c6332a652c7df194936960b383711a1a28b262ecbeb11562f8462e8bdc9b4702141704da19756294e5a88a5294b72d0c52d4c6598ca2faa6cfc64117c936765e58a5e9b3708346394d6f842a35bc3284d9997ba0adc5f04d838ed62d1c5a58a131416297c5278d829b2f17442bf4d95854e0daa4fbc9f7000d364e0b38d9199b614226c7c4df09ca0f7a617c371185e0daa6c6cbdd1b170a341ab4c158fee30526c4c8771155361e00382151adb35b44fb4d8590d221bc3ce4c4797d62f94455886910de311a699cd330ee129765028a5c9b0706b412b840903c9360656684b4966f2cdc3854d7f97322c7a6bec41303c935ee18c8d798fde1f8c3ce4d778e6e1dba6bac5ad0bdd35566aa81909ae713bc43a83989ad735ac5f24d4d97d6114c2278c5a9a2b113c6a6486d90da34526b8cbdf17ba0a3c1ab4d6f963e35b65cc8a569ad71fdc5f64baf97622eba6b4ca2101fd359e67685109acb1dbc672cce50a21358e5a88ae496372c6c48346458c8a2f9264fc7fd193d30de61b8bdc9ac32a9c1eb4d5f8cce35763b98c1d12e12c6e1fa8667032228e44f88aa716360f5c10686509ab7308c0034a65941e2992439c75d10e61852620c7ed188135663288a3917622c6a62ec87110d631726abc1fd084608126aac3d71472354e5d88aa69aa321c4435879c9a9f02c45ee4d4d8ff22f726a5ccdb0a1d35262898d4799ba22526a2c4531a81350e0d481e49a831dcc69fcb4f141e2b942894d3d8a1e34ee66d81669a73348c2864d378cce25aa69ac7731a67059c698cb4d1a5f2e145194d2d82ce144c66dccdb146534ae397876e9a5312dc693ccf10ee534962878d2394222b9a690c18701da081c1184d1f80e60a9c0f28d1d85be2944541cb851505346e6588bec9a3334043b94d1793e22c6c3284c4b969e312c4b64cbb99762242653c86d194d3456433879c9a271ccc3b64d118cce241a67dc72f19f62faa687cb471a1b2f2c54d4d0b941e2d3c3b64d098142003a683cbe70e4e1c5432c4d0597322aaa681c6530cae1cb2680ccb9112933fe5c28b8299fb079466a8b4a99f71ce45f88873136933e64398bea99ef0fd44b84cf583fe081402b81d09387270c5f64cf38eda33c65a78a0f15ca143a677c4530a1a33b65728ceb941e2d3c3b94ce98a1a339e3b68ce595ca338e5a88b4e989331245f58ce197f2337e2878cdd9706336e5c28ae2989331243fc8bdd089e143c66cc1e519af2b8466acba7149d334e3a68cd1936626dc410894e999f2e24666c2df150f28445434ccb91da32c2664c461038a3312663cbcb1791331635581fe998728345c1889499832dfc65fcbbf1779028e0518be4997b225465dc76919732e0c65bcb85169932d64d98bf0983b30745de4cb38e5e051c1394cb1924219d43d788d0995f1b943358cad8d221962655c09f001d32a621a8451193207ea653c867194b1fac3ce4ca3977a281c5a487689943265c4cc87bd11c5327e2bf8be4993b2b7c2854c9b886a10dc1028c9981562f7264bc96b12da1e8445d4c9590822252649c4b709922f6c0a28274992324843e587af0f39323e38e8658991b148c29284dd09c611bc1ef4c8b99161e2c3c4870f18d5322e3a4874f18d6321c3c64c898ea222140a486310c390d361a68bde990721440a4839683ab07542bf44f59182230c45f865907be22043a688e909ea26da63cc9771186320c277c4ef18f1320649c8c80990f1c6c3878658990722fc641888111d226c2642cbb114d1320e46088bf0cb22204640c747136931fe0fd8bd898fb21ec49b89b098d71aa46354c7b935e26dc49d8c7989ea0f7a63bc8bf12f931d610f823298e714b42948c25800e30943284c718f9e15ba637c8e90d4931b63c4878d0d221d1c635c6b50cb131a60a0813b001d1e4e1eb8aa9155627d44fc8a7315121e4c1b68371056609243e2899a8f270c443c9881b05662664124837298cf0c34098837098cb02140438be518c71fec5ee4c618f9617bc2f988230f621e7262dcc5b17b9317e1e087e31156219c62ec7ef0f391f963f887e50f39220643d88810f39316e3fc8bec98b32fb4624c7f70ff2312262bc8af120d2a565c28a9498ab25c44838c53977a2efc5d144e989d22f82628cb49189f2efc5884c4d86de0b4c19f4c4b96a22f12624cbdd01162f92623c7ed0f3931164558bea98872fac43a88aa98831f843ce4c3f86020d0261ecb5d0f2930ee1818370987321cc4554c378ffa2f9261ac70d0cb130ce124877098630dac1b88a73185f1f041594c2d825e0592615ca6d1853001c50089fe984f1ce43b84c259642308e5bc89fa984326bc5f84c1f88be11ac1ef4c1d977e2d2260dc86b17c1306645587ef0fc621a43ce4c1794be2f2c5a3447390ea2fc2233c47308ce0f7a60ac90717d9304e35386b30cb1304625c8508981f1afc3618be517b2022c0f34c0d8cbe22f2605c105062e0d42604c5af0bdd301e21881bf11e9301633e8403119d0aee5ee82bb17c1300e31085410c2a30062d8800e8beb17c42fa85f297ff2f745ef829106ad2ff631c853f0be517ee2f985fb0be10dee1aa835706f60cb25fdc6150c3a038c2de4bf9908a22525fbc61d0c3e189c2de4bf5920e23f420788e497e715fc2ba80470ac1) (ReplayFast.packedGroup 6 0xb3c5ec86fb07ce10d400d8187031628e44f88aa70ffa16fc39387150cb21dcc5a38b4d169e284c5068a0f14be28cc5728a3d08760f5c252850f03f712dc25d84bd17b62fc40df876104ea07ec092806b02cd28f61f3801b031628f44fc8a23147627d45608bd9086a34840c38bed08ba36cc206840917b6143c12784ad024e0402476c0710afa01340b347fd87ce006c0c58a3913e22a9c4f78be917de2f6437d8435030e03b45f380f1000e00fc3fe8bed1bce10ec5ed83d709761dcc2528cf08ffb2fa45f38bef0df60f9c3fe8be500e223b26f3cde50cd636ec3964de5840a029400782170461378e3f787e30ff61e745f2880b00e21dcc5a58a0b160215f42bf855b0a561e520c7c0ab17c6063c5ee4de1998e2b726efc1671bbb34c43b74ddb947229044f88a01154e2e442464dcd9b9a28e2246c48d07ad325e31285af0bd9063e2288bed086e2f645f483e7086a348400d8187031628e44f889ef154e0f5c64b87290e561c5c5f3865901e21ac4003806f1b662f6c25d812b1b8e059c0c78d379b3a28b264bc3e7086e006c0c58a3913e22a9c1eb8a4114022e442288be90df62fbc3b9848d894a2d245a78a07141e2ef4572850f091a34dc64b4dd987ae28145584dd78766342417b831f06a1063e12982550092001c4f789f313e227d451c8a45031e192c0db4dd594be09526e9c6910d3a08026e8c6fb0ee5329e65388aa98730eec61c4dcf800e28846e6cbb113dd372e5a3876e9b9312dc26484c517e22f844748c7d124232444b989b09b8f1cbc39c8bf111d224844b989af10f232426e0cbcb15b936fe46189749b7b1dcc65cccb9112136b64498d2999721dca68acdad0126061264fc7e7122e1e7449b89749937327c2e8889493670c645f048ed8ff21f9c3fe87f317d62f943ce884110161dcc5a58b4d141628345808b83193e15f444586650a561efc07ec1910f2a28e45d88b548157061c0768dbb17c62fa447680ab08a62fb42278bdd047a2f5c37d818701da26cc1ee80fd0e5634545f38beb0ee62d345068b830462089c0728bf91b7903f65f188ed015626cc1ee83d917d210e40eb845317da113c5ee80fd0cb2076c11e86fb07ce10d40c380ed1a06332c2df86ad17ca08c4694822693672fa421c81d708a62fb42278bdd01fa196469086fb182e2fc447481db047a2f5c21a818701da326c3958d1517ce2fac1188773169a28345c18dbf0d2237044d983de9b830f6c4618227080a037c17b82f302f536fe49088c307be2fe424d8dbd97be0ecc1a94c9b97d203f432c8d210df6305c5f888e9047a0f9c0c380ed1a0616fc64d86ad0d222f941188d29044e26ce24f8497136534a6690801b017e03fc5108a2313e227e44f78aa7147a001c1eb8191097619943b98b471696284c5058a5f1602093c026857699a31fe45f58cb19086346260bc73909921db460b825299371bec1f384350036061c0768cb107b608c411380bf0ee603fc5a58a23141627e45808a3d193e19940c840fd8df60f9c690801b0cb61c9c394819117ce2fbc51c8a3d0ff227c44fc8beb154e288c1eb8773097612945a38ce1142603f452f80c1049d02ae5eb8bd917c623b411e818701da02ac6dd8bd9086a061c64d8d2907b219ac6de843103fd326e1f3801b031628f44fc8a23147227c45538bd717b210d40c38c490d6207fc1028c9b03861a8c04f83d719a22482055cbe3086a2fb42288ca917ba02ac102866b0d2e19646ddc6eb046134a632c86b1038a07fa668c00f090602fc1ef80ff118616fc6814cab812632aa624cd2919e92b1e6d98bd891db2f5c5ed86fb086a2fa45f1818701da334411882170dd6362c5f68dbb17b2113c0ed8bdd1a1236fc56387290e5619645f381cb11da31243488773169a2d3c5068a0f17062b940a38dc09b8b0a8c1b94dc181da05ec13a83b307820e9c25b850f17be2fac5f083391b5131263fc87fd17d62f943b98b4b169a282c5068b01170615f45fc855517be1a941d9826302f52b1e1ec8bd7042e061c21a86eb1b162fb46dd8bd9089e2f7468486fb17d203b45f78ac70cb2072c6658691028e05ec13a83b3096e2f7c3b984ad19e12b1e2278bdd03ae10e437d83e71a42006c32d872703222f9c51c8a3d0ff227c44fc8beb154e288c42083d7097a24a42528ac71892031407e4dbf8462085c68482190dd60f7c6df8dc111861014179829302f604fe09f800e9b831964684897f0df62fa45f7814702f60e9c6e084fd0d221a5c13a4dc197c605ec1d98bdf095a371434d8dc09b8b2f8c0bd83b3074e2f7c27e84ad04ea1a8c6e04d09812a3422668cbdb086a2f8c0c380ed17e208c410b86eb0432362c5f68dbb19a22f641ef844f09ee23ac5ee8dbd0cb21d840e589b3136e10cc41082bf1b871fcc3ce4dbd8cd61ca46584d8b886a114c2288bd917ba32a405581bf040a34a6335865899a3061c11882190dd6085c37d843517d236ec5ec844f17ba36fc32c8d2919a22f7c1d98d8a9a5308c43758435042e36ec5ec844f17ba230c6de4cd191d21d845f784ad1a5233426e0c9210ff222b45f588431ab936fe33a8dbd880a0bcc17b814702f536ee6d986590cd607fc10281bb195536e63938be69b6f1cbc6514db5936626d43e98c069b671ac40df81fe958f25b42498bbb17962b1a6d8c373112236be54d8bcb16f9)) (q (ReplayFast.packedGroup 6 0x3c09087f701761adc0cb809b1cad0e8e5088a36817727245f889e117c602c41a88029001e016c02c812101da02cc05a8bd70caa01ac5ec8e5f0176190472e875317b613242888ae3141a28cc0af812f17c20e8c43b81fb872a186418c85bc817702cc05a8bd717b2276c5f680b106a200a4007805901da01ac05d87f917c235ec1da839510d621c40fd834e86a318bc1a840a98152027400747fb872a2f821a8ce590166194c60c83b50fde0bdc3f187fb112e1e741a8882b0c32016c6384c19876a306272fc9e113b62f8c2298bec9cbb185c30e88230b79396e0f38cd70a21396605980b501622d6c11d81970342068c05d800f00b61fb43f0829f0f3a361430c882b06a222943c64e5394661314729439b87362f82615cc2b05152d6e32a8c130d6e02ea05ac11516b502ce0588055001e00ac014823a81630424058813d16b502c608480b1016a02ca6b6c25704aa06ac6c3489f9ada001a2a1c8af12e102d60cb82328167003400580b3016902c6084821d01620f7c0d1823a8163042407380b10c7617ba058c3d90212037c5ad800d0016396405880b38ff602ca058c6410caa304c07380df01ca042400587f7032e02c43c6867f0a86161414f8619113e0d4272cc00d00161fdc05a86b7032e395e2a7867e96b7191c1dd81808fef1fdc33e823a93fb27f45ad40bd9a6e095205dc0bd001202ea72ac1b91c7319445228de197662c726afc7951abe001a53dc50d1bc2392a455c72f0f091fde03580ed0052042408a800f17ae38e45ec8a7b068e1fdc5f68e55017a1ebc3f1879d104a0c645f087f90c5e22aa3fcc9e113922f8c5f884530ff139560358641013a2f743d787e108aa1e74412831911562f844f089c917c62fc43fcc4c71c891fde3fc87f7017929ee71c8029022a19bc53d84010f6e0bdc14f4a7b94f602f4320878d114a0d3a729ca0d15c61442728c401053d29ee1da834e940b281453d4e4f87ae06e4726caa917662912725c999133624944938e4991ae23546e74e47862a0e42722cd6302d138e60148109001e04545eb80ed0cfa19bc035809903fe0ff421a8bdd001e00fc4568e4513c2276c4e48be317da11fc5f884071c713916337862f0f19390e26282549c8323fc3e282b49c7f37945d44e3d87ae0c445558b99151138ee1d18bea9c7305a45188a33141628345408ba515c60b7c17088ff0a22144c3e284c7097a0fac71bc2b51c6b0f5c5398bb3155107fe0ff820500ae38ce014800e9c630264052800e9c5f07fc5ec4e2d8ea61e126e7c6510f2a373c5904e2b80e201f40034e298eaa26d2713c9b517e1389648c87af1009358e51a8d630a21388e07680f906af0d5c5ef4e218f8e15f270fc84d095e0d1270ec2a509a60dca70dc303099a0dc270cc30506e1385e292852309ba307a5adcb5b0f2938565ac87949c2711b41ef4e1189ba08641384e0f89ba14825dec7e30fde2ef2706c181030a04e468447138e4a1c4c32c4e0b8e72132412a4e0982f622a40be4e078136029c0074a41832228065008a409c0b210c44a4e038ac2001c57b8bb313e535d63108d74971b18845c64e018112059a6c4c6251b112ac65588651140a2c926ffcaad07ad37f61ef8dfb918625f26fcc0071bef04dc4f98bb3144d37ce29d81911be62bba6fac625180137ce4fe8a3e980317cc2f7802f180137c66a98a30994f329c5f84def936e2fc2611cc2307ad063e5f5818f17c937b66ac81909b9b001c6e681908447088c250413f827204fa6f5c87d17c1299e5088a669407001c5028a0290ff21fc5f849f593ea2bda6f4c5550aed13ce27983de9bcf0f5c3ca8aad1b9f2de45ad4dc19b9e03fa54dcdc1153537965068b0296ef27f45bb4de389f21d8c13a4c23800e308c5564397872e2f826edc431039d375610b82329b93224c47e87bd17e9371e1d38a06936326c45f84db3830e08ea6cbc6271621357e4ff8b4316b9354e5058b010afd326e35e88c10cfd153e3d8854e981330245f34a3d947a2f82239c4c9098a11ca055c0ab0e4d2ef6604879c971b30243f24b11828e05f2503c14502f527e65a589f1974e2c02393c187091b03b411d418f8ff61fdc5ee845117d902ae5f1818f091a02aa15bc39d07320e5c15b831507bd12365f481db1a9a1bec3b98b4d141a2e0c5a58a0b1602113c5ee845317da1cac64d8be681572fa45f180ab031e076c6a686fb0ee62d345068a3302ce2e0c5a48a07177a2c44229843907ce2fbc6ed848d0182006c0c887271aa60402246ca21144627c44fc8aa7171a12326a9c4ad1086357a393c6650cce19344208d5f1122259c2ea84a510260f5c2d58aab17322c2a0fdc2910f39063e5f48be30156063c3938d5317d636cc5f6843b17b21bec1f384351a42006c0c380ed03161ca4395871714722f9c32c89f101e21dcc4f78aa7168e2d2c5a6800707ae284c5058a0d007e297c5808a33170607ec6cb8be501621abc1008de503522f6c095824e9b2f01c46cb88949b672f6437d83e7086a348400d818703161ca4395871714722f9c32c89f101e21ac46d9877313de2f6c5a380071b8e37240958a131ba9354e1f38d5288e711cc5f04d538df6006c0c5872b14722f9c4f880f113de2d546f1800691d323a45f84a3d8fc61fbc3ce83b510d60c641c982e706a11ff622e83d71aa62afa393cbe917de) (ReplayFast.packedGroup 6 0x2224167880690130b3c47c857111122022324c767111215c42df815b0c9116162c28be4813b2f9404e8bdc815f2f945eb80af17b905d60ba8bd682df05bc5eb40a797ca029c5ec41f583ea2f620f8c1f117b102b65f28bd7015a2f62051c0a317ad027e5eb809f17b102965ee80a517b105ce0b98bd685e30bc45ee4c8d9a9e2f92050cbdd01422f5a04acbd7012a2f720bcc17917ad0f261ac888902b60b3c19783c8878f0b3c2828359065e22241e3429f859e0a7a14ec2cf065e0a72402c8f90ae20b3c4024801859e23e44448800981f2fa46078bec8bc317845f345e38bc62f9a2dac5b517cd16f62df85bc8b6716cc5f345b18b622f9a05bc15b0ae20b3c05b41cd83a608f40e64123865e16fc0ad812282b30d6411e815b02b105ee0bd8bd684e709cc5ed427784ee2f6a13ac27517b505f60be8bd68307060c5eb45538b7e154a0d3c1d3034d15462b885508d9b1d9c47c81d30ae21b32356cbe50d5a2fb2354cbe90d522fb20e4c1c917b5072e0e58bda837f2f6c0df8bd8868f0d1c5ef434b86962f7a08dc11b17bd04665f38bd702322f7a1d9cbdf17ba0ecc5eb439d97c22f7c1ce8bdc87732f7c5f183b917d50ede5f18bd7076e2f7a1cfcbdf17c60e7c5f0411f97be047c5f3411197ae04445ef43a197be2f5c1d08be087970d64444850502b60cbc1e543c586b21414167815b065e0f121e6c359059e056c4448505079906060c08bd682ff05fc5eb4185830a2f5a645cbed17b632345f1411d823a2f9a313cbe70c4e2f5a311cbe70c462fa2086cbe7021a2f7a083cbe7020e2f5a089cbe702262f5a31ccbe517ae18e45f3463d97ce2fa431e8bd68c6f2fac5f2863717cd18ee5f38beb0c762fa231fcbeb17ae18fc5f34c6b97da31ac5f445e58bca2f9a2f3c5e717cd1c6e5f4871b17dd1ca63948bee8e472fbc3918be8990f2fbc6438be88ef71dec5f4470d97ce1c345f4472597ce1c945f7471997ce1c645f447758eea2fa23bfc77f17d11c7e5f38be90e3e2fba38bc71717dd1c5638a8be68e432f9c3908be88e5b254c3b385bf0e591d763ae8bf08e971d2c5f4474d97e21d345f4476197e21d845ed474797e21d1c5f447658ece25fc11e87648eb31d645ed475f8ebe2f6a3b1cbf10ec62f6a3adcbf10eb62f6a3aacbe917e21d545ed47538ea62fa23a7cbdb0e9e2fa23a4cbdb0e922fa23c6c78d17d11e163c28be88f071e0c5f4478b8f162fa2605cbe117ae302c5ef49e992a61d9c282888912fe27a24f2c95311f214144bf888913c9279e4a9897f0a0a1d9c47c89e693bf2f6c5f68bef19162fa21d6cbe117c60eb45f543a5874a2f8a1d5cbe317ae0eac5f049c797da2fc44e38be290fb2f8c5f689df17d10efe5f18beb077e2f721e1cbeb17ae0f0c5f1454590fa220c3ce411597ae04545ef41fd832a0f6c32a8729119608d411d867f01b21514703800f044e06ec0fe4edf92520f5a76ec4531db71dcc76cc9051daf2d2c4dacba7174926be4da842b135d26de42188450e572fbc3958be688cf1c8c3a8888518f224ec49c846709ea31ac49089a9136d09c6138820304ea037c70343a597ba0e945f04ed58d6e1aac32c4dc3811202145f286c18d822f624dbc9b5136e24dc4738dc29da7021c0b44ed1926e21e44da4ecf8c521b04766c78b0f1a1d2c6434ecb9d961d5c3ae86589d97187430d89b70d3e16b432c4ec98d7e1b0c5f2808717b13b1e38f86c10f193b1637789509d8711bc23183de9bc319446f08af685e70d4c17983549d8311c40ca82049d7f22c44578e48946b27546438788941f28d416f8a0f15093af60f38da1120d3aee15482a71abd2a962d886169423284455247e98fea1fa275cc5af0c2d3ade2b186169d6b07f45ec4eb391263ac60b28eaf970e3ab65a88a349d5725b44b88929124e3aa645888b3156138ce06b8e32986b1c6461a4ea78f961f344dc4ea58f321e6c4004ea38c6a1e243c5870d182509b6750806304d92ac655883d69d4309b4139869d039d297e383876e94270c5426d839294172d1c5a58a131416297c52782511a42077a74fc0e1001d1fa63f4879c9d3b02146994e9b86820d14181830704f609fc6f34e9988a2144274bc4511c89384e2308e129d2b12dc2628e9384da2f6a748c353093608c2747c28d080935ce5f08d7317e1391e7238be08a47149460f84df0a453a360f38e8b94222952732c1af1cc92e565d88b949d132c843284e8787f20a7a137c26f17b53a160d48e8384e22f6a740c9e10f1539fe13c82e081631c7405847538ea62f6a6a7cd4f17b139f60d781e48a87211c2a1486b8a4e15fa18cc86b063139ee07681689a2b34545ed4e7995ce15fc5088b069cef144c5718a0d941a28cc0b441fb80b2016c0fd4e759a9605a2739c3a302d139c649289271b9d2c165078b04872b352c0b0431986320e52737c62f183139b6262850e9cd7211c734c52b0bbd399e2298e449ccb19445908b79035627ec0034e638a5639862bf85df190b313c57f4399990a2e52134c26904d60e6272fc52508da363c291497792ee2fba72cc4510a2517ce2f98be69caf12dc5adc39917c121c64f780068ff3002c00680b88167002c00680b6816302cc05a80b10c5e30645ad878c8fef12dc72244f397c213b427946418a462f8a1a8c46908ea0f7a05dccdb02c102c605883510052))) (q (q (ReplayFast.packedGroup 6 0x2f820a7c14f17c104e65eb813917b5052e5f0814b17b505465f0815117b5054e0a98bda829b05345ed414597b62f840a28bd68e3b1c745f448c197da23045f746bb97ca1aec5ec46bd97da1af45ec46b797b21adc5f4475197d21d445f845638ac62f922d7c5af17cd17d62fa8be68acf159c5f2414997c205245eb486f90de2faa67cccf917e121de5f5887717c1055e5f0815717b5051e5eb814717b521d65f88be110ea2faa0b8c17117ad0e161c28be085f70bec5ee416d82da2f5a17cc2f917b90e9e5f08bdd074e2f5a1ddcbdf17ae0eec5f543b197be2f8c1d88bdc98df2f7c71d8be0914f229c5f5489b91362faa1d4cbe117d60ea45ee43c197d62f741e08bd6875f2f845f583af17ad0ef65f18bd7077a2f721dacbdf17d60ed45ee451b8a362f8a388c71117d116b62d68be68eaf1d5c5f847458e8a2fa22f7c5ef17cd17a62f48be68bd717ac5f34bfd97ca2f5c5fe8be698db2fc45f68c6d17d131a65f68c6f17e11e1e3c38be88f131e245f441f983f22f620fbc1f717b11b065f286c117d107b60f68bd88b2b16545f245998b322f922c7c58f17c91abe5ec86af17c91ac65ec86b117d91aae5f486ab17b11a9e5f486a717c9304e5f28c1317d116762ce8be48b17162c5f246c397da2fa43618bd88d732fb435c8be48d6b2fa435a8bec8b1316245f245818b022f92359cbe90d662f9235fcbe517d21afc5f646c983a61d9c47c86c88d8f1d9c2b888f90d8d245648a8bec82432f9c0908bde822f2f9c08b8bd686930d245ef410982122f7a082cbdf020a2f5a0bbc17717ad043e0878bd682d705ac5eb410382062f5a085c10b17cd1c3e5f7870f17d1161e2c38be4914322845f545918b222f922cdc59b17c918b65f2862d17ad18a65f4862917c918865f3862117c918d65f38be90c6a2f92321cbe917ca190c5eb4c0597d2367c5f5462b97d618ac5f2462597d618945f3462f97d618bc5f4464797d62fa43238bd68c632fa43188bd68c8b2fac3228bd68c672fac3198bd6915322a45f549a393462fc23bbc77717d126864d08bf09227244c5f6491d923a2fb23bcc77917d11e063c08be89147228c5f5489d913a2faa3bec77d17d1247e48f8bec933f267c5f84897912e2faa4e1cbeb13862fc24e2cbed17d227145f849d197da2fbc4e88be8937f2fc45f489bf17dd27765f68beb13ba2f8a4edcbeb17da276c5f449cf97d62fb44e78bee93772fc45f689bb17dd274e5f68bef13a62f8a4e0cbe317e227045f749bd97d62fc44de8bee921f243c5f649d797d62fbc4eb8be293972fac5f889cb17c527265f58bf113922fa24eacbeb17d227545f749d997c62fbc4ec8be893c32f8c5f489e117d527365f18be9139a2fc2452c8a517d527b647c8c0491e723e44bf88f2919b254c47c88cc8d9723e42b881d30d951ffe47c8953111214143b389ec865f15c447c88890ffd0a6e167832f05350a8619782a091ef2f846348bd6879f0cbc167815b111214141e7488792fe23da401c57111120b3c401456f8ae215ba1acc359111225fc443488197e222045f048d192a62342467c8f9119d32065f78bf119022fa21c9c39317c11f965f687e517c92fee2df8bfa929f254c4a7494992a625fc4a4494b92a625fc4a54bf797ee2f5a4a8c97f12a126e64dc8bf098f72fbc5f88c7b17c131f65f08bef18fa2fc2191c32317c10cae197832a864f0d641978326863b0c745ef49b393662f7a1bec37d17c10de61bc8be0863f0c7c5ef431797be0c5c5f0432186422f82192c32517c10c6e18d8bde86530d641978328865b0d64196497b92f62fba4bac97517dd0e3e1c78be085d70bac5ee438987122f821c5c38b17c10e1e1c38be085db0bb45ee42e585ca2f721bbc37717c10ae65f082b917b90b2e16782ca85c70b8c5ee438187022f82162c2c517c10dfe1bf8be0859b0d6416642c385862f8215fc2bf17b90af615e8bdc85830b045f042c986b20b3c16442e985d22f72281c359047a25fc28142c7859e0d6416348f591f223d20e8c23d03a1073e0e981ce89df2fc42778be0890323e416781d3090111fe47c82cf0a0a11fa18acbe1062a2f7a4a3c94717e125064a08bee89cb2f8c2728bf084cb09945ed45158a2a2f8a27fc50512fe08f427f44df97c6137c5f8438d871a2f821c1c38317c1136e5f084db17c513865f184e117c114061ac823d12fe1414280426b84d62f6a4d2c9a517e1099e1338bda84c309845ed45198a322f8a28bc51717c513f61ac850512fe13f227dc3590a0a08f427d44f997e22f6c27c8be089e32fc42788bda89db2f6c2768be089d72f8c5ed84eb17e113a65f184e917e1139e5f18bdb09ce2f82271cbe309c62f6a26ecbe309ba2f6a644cbe917e22f5c6448be08a9b15345f3453f97ce14fc5f24c0397ce300c5f245498a922f9a29ecbe70a7a2f922a5c54b17cd15065f3854117c9151e2a38be48b07160c5f245938b262f924f1c95311f21d9c4bf888913c527ae47c88890ece25fc28289ea99072f5c6418be0924324845f64205840a2f62100c20117b1080e1018bd88a3b14745f14c7997da2fc45f08bef18f22fa21bdc37b17bd0d3e1a78bde86ab0d545ef497d92fa2fba4bcc97917dd0d4e1a98bde98ef2fb463b8bee8a4b14945f145218a422f8a28fc51f17c502e60e98571059e02e2403c57111f2) (ReplayFast.packedGroup 6 0x202607680f90e5608da403c8090f2e201a5ecc6410a4a136c60f45458a8a2f820fecbe517b207f45f749af935e2fc2233cbf117da2fbc5f48bdd08ce2f82138cbe517b209c45ed4e6f97b23b545f44dc39b862fa272fcbef1da22fc272ecbd917de2f947678be89ca32fbc7668be897cf2f9c7658bf09c8f2fb47648be897c72f9c5f78be917b23b1c5f2497f92fe3b125efcbed1d862f8a179cbdf05e62f725f5cbd91d822f7251acbeb17d228d45f74aa5954a2f9a620cbeb18822f923f4cbe50fd22f72167c2cf1ca138961678e868ae30b3c2b88e2481632fac5ef80b117d135465f58d5117c10d465ec835117d938465f58be31d022fa2054cbe501522f72455c8ab17d12f5e5f18e1117b502d65f48bdf17ae02d45f54e3b9d6e2f926c2cd8517d535e65f58d7917b916fe2df8e5c90db2fc44368bea83ff07fc5ec4e319d222f7a716cea717e1074e0e98ea117b509b60e9826d17b513ce2798bda9c532f747478bde8447088c5ed4a1397c22f8c5098bde9c2f391c5ef452397c62fc42918bdc98332fac5ee8c1917bd384e5f58bdf17ba39bc5f441fb97be2f842df81fa9c1f2f6c5f48e2917e10c665f58bdf06322f82134cbdb04d22f82706cbe317b6385c5ee4e0797ca381c5ec4e0997c6383c5ed4dfd97b2384c5f14dfb97b238c45ee4da797c62fc472f8bd8986b2fa47168bda91f33ae45f3488997ce30d45f447f9911223e41678ea482b70b3c2b881d30ff102ce167857102b602ca6c6cbe717d23a8c5f24c499b1a2f7a11ecbd9047a31224a9cbed17d22f8c4a98da699372fb45ec8c9b17dd0ade5ef8be1056e2f726facbed1bf62fba652cbeb194a2fb251ecbeb17ba28f45ef447388e62faa6f1cbf117c2378c5ed4c0198022f9a6eacbe71bea2faa684cbd71a122f72655cbd719562f626e9cdd317b1327e5f68bf117de327c5ee4d7597ca35d45f34b8d97ce2f945c68bec977b2fac5ee8bbd17cd1d9e6ea8bda8a0b2f5c5ee8e0d17b502ae3b385050155376e5f68dfd17dd36d65f888f917b236d45ed4c718ae231c264bcbeb192e2f9a6ebcbdf17ba375c5eb4d8997d62f846c48be699a32f746688bec9a2b2f6468a8bd69b8f074c6ed4b1197ae2c445ed4dbf97ba2f845eb8dc717b5281e5eb8be1140e2f6a6cbcbe717ae365c5ed4ac797da2b1c5ed4dab97da36fc5f74d9f97c636ac5eb4d8b97ae362c5ed471397ce1c4c5f74d8f97d638245eb454f8b7e15c42a7413f97ae04fc5ed4ca797d6329c5f64c3997e22fac5eb8c3917bd323e6478be899eb2f6411e8cf490e72fac4398bf0982b2f9460a8bea9af72fac5ef8be11af62f726b9cbe31b1e2fc2669cbf112a6334c5f44c4397e2310c5f04d579aae2f62665cbed12a6332a664cbd917c633245f44d1b92a6346a662cbd9198a2fa2648cc9117d9324e5f08c9317ad32ce5eb8cb317b5340e3b385bf12a6340a6b5cd7317d532a65ec8ca917ad220e4418be090f321e45f8487b97c221ec5f84c1b98362faa434c86917d5219e5f8886717d525164a28bf09287250c5f8493d927a2fba49fc93f17dd26ae4d58bf0926f2fbc49b8bf091df23bc5f849a7934e2fc24d4c9a917e1239e5f888e717d926764ce8bf0843308645ed421b84362f6a463c8c717dd242e4858bec921324245f6490d921a2fb2464c8c917dd22fe5f688bf17dd25ce4b98bee84b7096c5ed425f84be2f6a12ec25d17b50e461c88be091e323c45f848eb97da23ac5f841c7838e2f6a461cbed11862fba465c8cb17dd23164628bec929b254c4bf894c844f08f4113419b83362f620c9c19317b1065e0cb8bd8832b06545ec419d833a2f620ccc19917b107160e28bd8980f2f645ed88f9180d06ee5ec81bb17b507a60f48bd8837b2f640de8bda88cb2f742328bd88acb15945f248e991d22fb249ccbf112722fba442cbe1110a2fc227acbed17e22f845f484f517dd26b64d68bf092772fc449d8bee89ef2fc427b8bda9237246c5f6446197c611845ec447797b22f8c23b8bdc88d32fb42348bd888db2f642368be288e32f642388bdc88eb2fb423a8bd888fb2fb45ee847d17b107be0f78bd888df2fb42378be288c72fb42318be283d707ac5ec41f383e62f6223dcbed17b211ec5f14c6198c22f9a488c91117d9245e48b8bec8fe32fb43f88be485fb0bf45ee47f597ca1fd45ee47e797da1f9c5ee491992322fb23f5cbeb0fd62fb23f6cbeb0fda2f9262ccc5917d51f7e5f587df17d91f865f587e117c9226644c8bea8b2f165c5f2458d8b1a2f92362cbe517da1b145ec4d4f9ad62faa14cc29917bd0a465ef829117b90bd617a8bdc85ef0bdc5ee4297852e2f7a173c2e717b90a5614a8bde85df0bbc5ee459f8b3e2f923f9cbdd0fe62fb261bcc3717d90bfe17f8bdc851b2f741468bde851f2f7c1478bdc85270a4c5ee446b97ba11ac5f1445f97c6117c5ee4c1f97ba307c5f14c9997b232645eb447997da2f7423c8be28fdf2fac3f78bdc98b7316c5f54c6397ca318c5f547e397ba1f8c5f54c5f97d62fc45eb8c5f17b917b62f68be68be317c45f341c183822f620e1c1c317b1025e5f2809717ad026e5f2809b17b102665ec809917b9024e5ec809317ad08961128bda842f085c5ed426384c62f6a09dcbe102762f5a2fdc5fb17cd05065f0814117ad050e0a18bd6827b04f45eb415582aa)) (q (ReplayFast.packedGroup 6 0x1c1c0904f5b8df63e5c7ad89d71eee25e27adcf970df61c1c0908f5b06ad3e5e7cb87071f3304841a94f9793ae0d3c17a85249f2b1bb430c4f9189b63e427c9c61d0c321bb42de4f9189c20f7a7c7cc1f0a3d3e363fd8b5b092a0caa7c5c9ed04713e26414849d06593e1e37b82269f0b26cc1a94f839efa003a7c0c1090236003a7bfc3150692307c17f4f7d82123daa6b8c11b1ae13dee46b8ab09c6701547194f79983620a41c94ad995b62b627bbc8291af13dd633c85509ee703b41a94f71983e14927b7cc1f09c2147a4bfc97f12a21bcc30f4f6d821a3dae18b83529ed3047c6b84f678f6e0b3a7b2c29f07fe08ea71cce39036d3d8e6bd83529ec31bcc4dc4f5f8d4a19627aec67b0be53d6e17a8d79105617bc4518524857f0af415f800f063e1e727acc1a91dcd3d5e02b84329eab022404286c504053d4e0448d4e9ea3188c7a7c84111213a5e0448e969e9b1f5c1654f4b810a3d260b48f479d5e224a7a2c9b30fc93d0e49b87e49907216c6414d41889e35027a0c77316a62ba45738e589e7f22b44834ca79386329a79ec5670c313cee42d88929e7333e430e4f37924e25b279ac7630c393cce6948bf89e63019430b4f2f8ec6186a796c4c70a1d3cae06e861a9e53022c170889315022e9c5c04f27969a2e0e5c28b8311253c962b6879c9e472efc5484f218f660a7278fc3051d753c164e78c449deb25ec11c8d3b8dee2542580c7491cdd28360df8e828d73085c11842ed9a763a62149c6b9112e1ae44518b0100d628343f186b9137a27541768c631af2021c14980ed0e562f960ca823a852711c41494b03823a003a149c5af05261dc45a98b4d15d22e1451b8b0302ca04945f786190ad6155438985750a4e17a2149c3d90e5e1ce430a861b02ae01840a682cd001e0a4c17f4b01941a0bb435c89d50c4a318c6bc8be502d228cc5188b85174e2d3458087710afa1cbc2aa8cb78b5e18525f2c0ed0e562ef2590ca33196e1dc2506c7e305da1ae44ea89bd139e0f8478f8c631af22c84506828d1de2388c2638f051c8a10d47904b2187c20f641ed806b010e11c479080f91dea2c845c28a3302ca04945f2829305ce1fec5ad832509fe003c783c1bb1dcd2f9607c83e11dea2e145198165024a2c84043847100d60f641ed82ff05722fbc2dd882b17ca3c1a790c3d9051a0d3c77882ff10560b3402f80670c31343e3b88d0f06d53c7e45186b89ccf01ac7338c8c9e3b28445ea4a0d9dea03e450646b98d72316a78dc4b7098a1d8c6f74f198476036411a4f17842e08d25a7c18703cd07f635d81fc8d733c5c35c8f131af2226449b8f1112ea1bec45688cb0ee62d3c5a88bab11fa234c6108ecd8dca3b3278bc6b90c5e3c4a78ac8bd12053c4e62288671af13c4675289789e1f08d410d8e6e8d731ae47844f0d8e3e3c2e6308c449e131fbc3178d8518893a8e4648e909c5734bc0b24df7990e25f235cc2ed07c2318c3f78d791b0a31143128ea31de21ae477a80f900d6283235cc3e11de23bd407c8b8514662c0c0b288ed024a1ae417384010ff620a44ba46b99de203e41f08ef5170a28cc0b4808708e2059409283d907b60bfc15c86b9072e13fc78380bf1bee38aa783c471001e066420288cb1dd22fac0df86c68d7320a44ba897911961c5c32c86b91dd13bc61468ef09d471f8c3f78d85188a18946bc8c6305da0f842638f051e0e2c862638ef501f22e14519816502d204a471589fb16f22ab45908ea315ca2d445a787710ee61cd439887030ca13c1e1ec828d069e20a44158975115a3bb4166805f00c6019c30f872f17da3ba2782c3e100d60bdc71181691c8a28cc2298b851bf63bd418f834e9e031ca438b86589deb2b8c5a687710ee61cd439887030ca22c8c5a18aaf1d4612f426183d69d471444287843b09460f5a6c5c125072d0bb631982ed17c3311417ec7ef1b090bb644b8be11932273c22982ed137a3b942888ae1174e2e940358e5b030e0bdc17e8907115a10125f0c2ed0c66316c7768c631af23bd44ea89bd112e3a8c37d8ee519da0f64288843508a60bfc1ff871717c208f46c54ee5896e131c264814516b53a8e776897b1052209c75184c71e022d4c5748ae70a22114c7728ee91e07060c02e8ef29e031dc477fc72f0e72051c30d4ef592ea208462242ed85da3bd277ec739028e3bda77dc6570d222fea77ac63307b23bd43f182cd00be060a77cc5af0c313bde397861c9deb0ae431981851de7040c087800e9de326cc1a74eef8b5e186a776c3fd08020bfa775c28d069d3ba62388ee7832a31fa772c43508a60654102823b0cd62f843634ee399ca1dc2770c67104753b5637d823a9da3085c1394ecf935225da766c75d0cb13b2e11387570dea187a764c35718160444684800f05720bfa763c88712413b164d987e89aa31fb46a84ec38ace18725acc79516e22e645ac4ec191aa266a75cc5550af93ade40f8b7f177e2dba58acb8516292f3e4828995174a2e9c5e74ea79a620582752c9371af13a8e1ec83db07261fec27f81449d4303b40bd4e9192ea25f437489509d1f12f426184c91c9d2aa65d98aa907ad3a1e0db8e4d9c9a0f5a740cae517e3338c3b84bef8c32186c34c8c7097db114c3b88be99dae241a5f2c4ff072d2f8665486b98d2e2faa356c6ad0d7219625eec86d135d2f6e201867d034d) (ReplayFast.packedGroup 6 0x1a0432c508f88ee1492846c9391841422e30a87570cb142267248904a10f1e343c490858e8a39ba841c9ed046942062cf8eb5032e154a83fcc130b3d41f63a38c12a0f708d47c38976a0f332142bf50778f161c74388874d0cb141d6349856ea0e714a42bf4a5592da25c449389251d7e24145d68ae914aa39f40f281ad1d5541c675c8618a0df2364482506da0d2044c08388f720d732ac0c15069830a060409d8caaa0cf11044824fe38e723f8a832cfe502d12d3e24e832a94c329445a74a4f949e2e9c53050638f121e343a38e6ea0c33fc482fcff51cdd417604480f920b705a482ccd31184d415e0a7800ea0ab195436350538e0e1dbc6988164a0a319cc2cf4b5d915e09fc1a287ad15262e9c5b149ff80de01ec0778007184e27fc5a48b43177e2d745b08795115e09fc3d64f1d860e249442e89991e3a0dc2827c5b11c0d27d646b8e388abf1e542af89f516ad413615482a51bcd412e3838772a09304942aa861895df2de4577504781b2089a51bcae9146e30b2820c61916b61fec2d890409fcf04ac7f385aaa08b02140b448fb92ce23ec4cb50439c6608c2820c4db06553fe63a48ff8a07f248c4b65039830640e40c2503d812e028c09f800f020a060281dc505205a40e6088813ea05f40dc6558183205e061281bc105027a0602591cb230ca140d63a8861ca067107c24083db0a0540c6082902f8222050c007502d830606040828d08a05706b40f250299d5225c2813c5251bfa13743205025862a0d4a811c1930461408673781f90e2208d2556c525155a37f280fc8b10a713dce1dc85250c8237f426d8495025e3dcc0b2423d8462340c375823ca03b04945ad501b8ea640660a9861ca02f049430c49ef83ca39f40f381ad0356001c4f789f317622ecc51c8b9711ca240445988b10321405660f82bb1425404e3d582e09dbf16ac4928966955b136c32049fb835a06ac0d7800713e627ec5d98b79172e2ab476f8ca0a02302140af500f96322a665748a98a01b017c165500b868240267918a2ea00f190426d900597be1492801c27f1521400615482de95232a441a24f1f9e3e0dc27ffcffb18d61c447fec7490f113fee3c6878b0e3a1c447fcc74f0cb13fde7f88c6b1feb1c447f9c7450f113fc63c6878b0e3a1c447f7c74b0cb13fb63208d7308de14927f5c665004606427f4c4a706060d0270fc27b1c3d2abe55783d69fcf280c5874fe59a621dca7f1c0f91bba30b27f0cddd1fa93d560358f549fbf086c7414fdd8e723f3a7edcd730a413f6637286f104693f5e0ca8e2e9fab03e40b44fd38cae1a447e8cc211bde12644a74fcf825e34ca7e6c6590e2a08847e5c237046a00c40d34fc9844208da7e3c67d19e92a461708a91177e29fa7e2c43d05bd35865d88d6090e32ec44384fc38e6e35fe2d586511afe2c2a7e0ce7316a53efe18385aa9e3f0dcc1838f1e9f7b080c0158e2e9f771b0c3c64fb98e8a19627d2c4dd1f493ede2598d0587ae34145674faf8bb61dac2d0872f0c293e9627183de9f37086c5ed4e858ed6079439787391d093d6e39c84d7025e095277ac91b18d61c3c4a089769d2f0fb40f34bdb846e08d40188bda864f20a424e832697db0b845d2cae115cf2e9c54042cf9f362b9c7ad86fb059e318c6a78c41031e20a44bc897b137a22b42638e9915c22e9c5d28c14859f3e6c5738f5b0df60b3c07680db1f023e244bc897b1146225c4e789bd115a1ebc4f684c71d2e0a4c6bc88cf063a20ac33783df1f4a0494097861b0c32071c397805b17da3ad2167c3570f663ebc7db8d79053e0b3c1ed83ff12fa3bd44de4fb78f6620a44bc897b139e3ed64f6823a9f5f0d5c3d9800b006e35c47c4823912f2126c4e7832d1f571e6c4024f9b95ce1bec3838f771f5e3eac3128c091f3631027d9c67b04753ec63978bf09f5f1e643d885f101d23e5c1964f9b86ae3e6c01d832d0aa2126c33d82388f731ee42a84fad98123102550cb8515413eae31285f29b0303b4170827906992f262d7882c95cf3d6c37d834f06a609e401980ed1eee2b9c7b3897d12f6273c4de892308a2131c2888add15c22b8c5e58ba7170a2f245408a331b02225c17082db0112310441381651f5304941b3861b0e5e26627b2c7b3053d360674b862a95cf0d3c14683531eee1bec6bc8ae707be360449f897a95cf316c63182f705ea35e47ad8f770df63d944be897b137a228c44b8827127a131c7d28125025e2fbc30c861b038e15ac39786590ee22d4c5748ae70a22114c7d3cc7f0ce2080a7d2c0ed02ca28cc5c28b4d184e1dc43978f8102a6186a7b2cf5b1eca22b4148828d01da316c17a82f7119e27b4337816514662e145d4890708a608127b2cf771eb604bc62d8f65096e131c4de87631f47397c6bc4f6585220a3407688cf13da19bc63182f505ee3e7c0de82009b030d3c14883531eee3d6c2418f65139e26f44f684c71b0204bc37d8fa1843208d27cfc453010e39126c0cf7701da05945198b8515c6143c28883e308762a9e1eb8aa7176236027b2c6fb12f224fc6bc4f5b8df63d944eb897d1f3e0d3c1a980331ece3d6a7cfc6fb1eca275c4bc897d1eb63e2400580db1f3b3d9c1ab4f658df61c1c7bb835306ae3d6c7cb8f9b065a1e6441585f100763d927cdc00b01d203942f785f1047218dc3dc867b0aa13e5e24d82369eef)))) (q (q (q (ReplayFast.packedGroup 6 0x22545c48b870746338c88b87730ee21c1437f91198e6e3a2264fc155193d445e0b4816701de03d40958d5aa22b271c8674fc98386070432c8fc907bd444e11d8237032a444610e83dea21f21f4635910aa21b1d142d68616a2171e34877878a805f00bc0075109830206140a1813d220f028c00751058ce61542881c181030a04f46845101825e43fe4498eaf02cd43f63a586090e8a196433685e8a1f7167c3e587b1100142963a58609214943e641187e4a1ef21f4635878a80c343dc030907f0c2a158c44485ef0bd2035c01a800ea0ff01842d686071826300c2cf406180c2017483f50f78e96182c3a288890cb243d629e85e8a0ff18542d685af1826167c3d8853d177f1e745df86588cff41fc2b385650ac6222487a80dd0b5a16bc2f1800f182619643ce80310f5e19fa87ac8890c3642962f48745214941fe30e86190e8a178c83f50f38fe61f9c3ce50f191ae2412877c74b111143b632c854b0be543ae854861d0c36159c2b185b1001e2224874c5410be542a63a58745111219647b7c53d0be53856335859e993f0ae47bf87fa9867186408fc5ad0bc62f2c2cf410d821a047c00747b980761ee25f1c00900ba017c77482ff0f660a825e5c6bb0d5e19625dfc7cd0d492ece2d787e8976314f435d859e974f050c5ccc5670c322de62d787e48b0b05fc0518097001e16c42f685850c31080630e861b00b615ac03285ad0402067432c4b6f82aa2d6c033861c96db05a45b5cead170e22525b4c51d09b613841ef8195046208ec3758227029e2d9e2d88b6096cb16bc5e489ad0c352d8e1cb8b61105616c41954b618bde186c30c86991a0d2d7e22a889517122e1c5abce8b07462d025aac3571bfa38940c98e30858b0b14161800f052a0f7a5a8c45505c22a145a1ca531d5a2d0667181e51866059a0fdc05503f52ce63f98c9e92a70f644a94b358f3642a2599c9d917c52b6e1d28f6e95a72b6c5694ac595b62b12515cadb1455290e56d8a4294df2b6c5374a8f95b62a3a525cadb14952c8e5a18b2296632d0c5a04b2f96862ce2586cb4316192bee5a18afa95e32d0c5784a259686289250dcb43143529265a18a4895f32de457c4a6b96f229aa50ccb7914312a2e5bc8a8a94ef2de453b4b2d9732385255bcb99156d0f5e5cc83d693ef2e644fb4a75973229d258ecbb316392ad65d98ab4800f2ecc0034b0997662cd257acbb316112bb65d98aec94772ecc51d4acb97622b2a574cbb115e929c65d88a7089272ba4249441d95d21072371cb510dc51a3e5a8868e962f2d4458b4b27974e2c9a58fcba7163d287e5d38a1e804f2e9c013481f977e207a3d6cbbf0f592b265df8ac88cd32efc3344ab3977e2aca1fbcbbf07ed03565df80d496572f2c5954abd97962af255ccbcb157128765e58a1c93e72f2c4f9481f96de207a595cb6d103d1f265b487c896532dac3e44b2796ce1f223d6cb610f592c965b287ac963f2d8c3d6479596be1e5258ecb570f292b2e5aa87948dc72ccc3714ac996621b8a55ecb2f0dc51a3e595868e95772cb43474ab996521a3a334cb270cd119465928650956f2c7c3284ab5963a1942249cacb09252ace5648492883b2af420e4aab9576107250fcab90839287655b841c87ef2acc1fb4a09956a0fda1ebcaab07ad035650f80d493e7287406a40279412009a003c9f3000d3dc61da83db0526275c7b850e79a2a041465590388f27135c3c95093a12613aa7d4c3631f5107ee00681fa9cb7114c72d4b5d90922d7264fc9bb193d43964dd897692a7195c4a950a98cae42a27e6c3db1f9913d64dd84f488cf27142334ecf937625e2669c65719a5268e4d18ece9ea33d443174c79937631e2665c3d919953f9e0668fe6a07b40f481c5015873a40527e9c6951fa53f0e36c8fc2a1c7274c2924ef593a23bd278dc4c71e353a8607c8ea097c718d45f14cb38e7232ca778c39d1de13dbe1ee8f6ea1c331bc7be4c398c6630e2649c4c71925390e0978e429953114c6544c678996319a86fc451120d43764ec90aea157188c8554ff58c523fd286dc9c11b4d43664e0852297b30e945ec503b876640ea816c3b32059435e1cf8aaca00f0e7c80350d58756401a869c87d200d3fb64e38feca1a326f47894c478c56311a867c3b10a45277e4e889de9cbb276472e50cd87623832865c1171b2d378e0ab8de2a19318dc6224a13873e284a636c9c518d932064df8c80863331bc18c4c5d8752317262fc9bd18bd302e1d08c0a9b8f1a8c6e350c789ce0e5a862c6190c361d7c2b741b18362079285dc46109c642ea506c7611419430e2a8866d040543060a8800ea17f054c0074b0382162c0a85ec1970cb142ee0de8432a173139c0ab8b5a970b08ec11b8193042e003a540c14d001d28ce22a8169146628c45c28ba714a22d345d48a8103ca1dcc3b8890505be1c1437f873511b2013c72a4db39b66079a85bce330c3142d62d88618a16722cc48050b18dca1962857d0871ca21c3c7375093896e35cc12a8195212542b615282dea157421c44486ab0e961e2a854c74d11de3f42853d0591859429629e8658a11721cc84550a3927625da7facff11fea304a850c303155d427e13d82e0a13b06bc39b8256a1373fac2bf50998352095a84bc57d120a07942aa88d303521a9284ac41f046e08ec24b83fb07bd424e1038234a123) (ReplayFast.packedGroup 6 0x309c5a983a314ce04bc7ee8f5b02ca01f40618489184530c66138b531a4613248fa85110952128c21d91fb1bfd2d962c28c3110ea31144de91fd240e44bc5a68b4b1bca26d49058d79241226cc086914302aa2d92905c08908a2396474c857d120a12ac34487c3231d48266bc8a3d136613bc146834ca25f1dcc3b886fb1eee1cbc2f992010f621e746bc87cf011244bc79c520795c22b944f88ce30ee61dc437d8f770dfe1c1439b85f324022ad429387b10f3a2bdc902c7bb17e547f625691fd0a1e144c25d84c1088e37fc55791fb0ee61dc437f92038e0a1cdc59151fb96a62d341d18de511da47ea900c77323ff1bec60451fd95c22b8c57289f11a5e338c47687730ee21bfc38287371d1247ee88b807d1ab647e609391f781de0592618c12f098a47dc8f682cf0ee634d45a9808900e2284469183a30a1e14440b284ab094a10ec076835315520c0461851f7937a45c28f6c12f095a39b45718ae51a5e338c616816723da1dca8facc27099233c28f9c5b10c3547c634488e4a3df2a5457151ed8ee21bfc38280ef01ea01c439b8c24a37326648dc899aa3d7339c28951e98c3216bc62051e78df617ca8f2c78d0f121d2463551e38e4217ca8f0c1b9056a477e53b8a46a3bb1a2c2be51db89360caa8ecc4dd1d21161608b8584a3af306c6bc45858b0a18fc0a38180a3ab1bfc79b51d3882e06da8e8c929133146e6724881b2371464e0c28181014623da2c2c63f0b0a469c8c951cf98c6115460a51938c7e16148c950c9a19221a462051bf8e3e46fa8e6c7211e15472e7f887890e8a31aa8e4c7af12f9471e04981829e1b275478651c5920e3afc482519d830a060404f91388b0b161431f81170e4246728e1c8bd0a7647065788b90a37f25dc8ab85e88b0b045c2c251bd99e21dc28ddcae519c6309a8dcc80f0681462e6bc87ef0b5e186430d85e90ad6462a782cf0518363292435c86b0be546de1a989b31949161631f8585030146d65b091b38b5e32928c5c5510caa1d922c2c5850c7e462a8d8c44f0a2137566048ca4963700e42f946cd8f6217b22c2c63f0d9a46ac09e91ad227200440a48143024a16146ea8b1aa35727748d4d1ab18892c6e26b87390eda2d4c533825704aa2d2c4da8e8b213a06b40c2910300d6115458d81e69bab18fc37d8dd503091b3631f91a90d9a3c148d5c7eb1b091b360a4863f0b0a135c89c813d0e721b348d64bbf80a215ea366c12508a6144456e8ae51b3a338c12b876d03521bec2f985ef1812152c2a685ad0c16181c3668bbea353052431f85852272004409e8125095a39b456f8add15ca3c8c6ce8d0d19c6382c8d684d70e723c7484e91ab0eda082c18291a90e0a3a241b8884910be27f28d7c44f1dc546b66558184a357095c84e81ab0eda356c38286ff1d1146a618280c306813b0e67c87631d85469e0898107012e469689c8182a34709f41a2517ba2f624128d0c03b06ad467e3aa87888b0b045c31f8585233b17bc2f9818101c600bc0c2519b8ac2466657d8b9ca32f14ec0dc8a4b15e5464e6209193030946561ee82caa327025c0518597001e46462da85eca31f12ec260918d9bb22e7c4725185898a3a622c2c585023218fc8c2918ba27246260c29187805a0d5a8c2c5850c7e04640c04b73828e3cba2c2c58516e546066918512a2ff12b43954b738c7e33e40a38f2f0bca06022c2cb73022e18fc67c8585188244e48b9c541192d2dce08b86fb0c7e33e462289c9137a341c340875d220645cc256863f194e33e42288e5915be2b745708ae5197e343466a8ae7136a338c62b8905120e1db44588733156a2dcc5cb918122fe05240bf861b00d616c42d782df05463e328c1c4ad08a2315c48289071e3e22c48c08b771d1145fe262917b22fe05fc092913900223c7a8c0c7bd10c220dc409896ca2ff32ac049813d22fb16c45f7517b8116079416f84170552239209dc185030204ec6845179988a219c620517784fa0b828bac6ab0f1545ce4e5863f22e333e4622516f939a148a3a3c74d0e8e1962831c9cd20c545b60448f48a2d72c34546516989b6385a8b3cbeb08ee0ae415082fea2cb13a44408b5aa2c7021c2bf51618f1a1e243768c6aa2bf017c02e84329eaf01647ab515d810e02143f4402f80aa00ba8adc06b0afe025a8acc0871e91455e46088bf0aa12d7e38f86230b5a2d7a8aac5631c761a442cf5153983e1472896c85910aa30f25a1c085168604bc89687371a65454649d89789ef7241c47e84411ef5453e310853f0bd1453615c84770132452e3d982fea293055404d86210ace30ca8a3c08520b53c9e7938770a28b050c04a8182820f044c083800ea287055415c8b5aa28324e432c513f926e43ca89ec87f10f21e72576caed15ed44ee0358184a273050c09e800ea26f3c9c3b751358c4617bc2d690a918261e0a5afcc6b0f061d2c32c8b51918225f25a1cb5f08aa2d443d28b43170e2a1444982df101a1f04899c86522632cb45ba512f824a17ec0b385271be144b6097808516be11545a88d3302ce44044068d350f4a1ccc518885919aa30f40f38661164544ae39c876e96a302145a851298cc614ea83fc6230bde16c463090a9015241fc87551278c422ecc30a51258c421c9438991239aea1962392c7251edd4486474875d1841447e419911d90aa224288dc0891086)) (q (ReplayFast.packedGroup 6 0x79c10c81870461492e77483dea4933c8c1a25247842e37ea921c8772171490638286ff0ca148fe2f685ef0ce61ee2900c2a116ca161490080ed248201ac043924316a60e8c0b2812505422d9423b8b03037648fc63f82030ebe491633886c6a4871dc43978b0302a648fa789c9cb1e254906900858501da05a48328a3113e21bec2bf85270bd216bc6bc523f88ee02640dd923da46631fa91cc9d71c19480691c9200a4771c1437f87350ca148e61508b650b0a021c23b806b0fde35e46048c971a0e36e40df8551007231fa900c585240205a451889f116d148d641b881ea4030a8490089cb0a4548062c280f501de48041509221025a356c91a87730ee21bec39a87311e163a2438289d6a46b2d346f28b68a4030a845b2858509ce48045a983a302d203bc07a922ea40348046bc522f96a62d345a583a31bca26d4476857f10e22bac28e8435120e3bbe3d3912885432d942c282a101123bbc0909223244248d4092922f059e1d8c3b98f39169a155491bcde50af948d677782a108a216140448b6524464884092922f09f221d45ad82a30fa20b7c4028a850f62338c6e885f2a45f0304228808906ae09e41708a8515062c147568ce3175215f42bf88ed0ee21a0c868c01f242d40760448ae115c62b9457389f1136a34bc67182e10afa15fc4768771004a1a0c90b4eef854216145b2901d21a203b4777521d95de3a22868c451011205a48328e45146234bc25f84b915ce27c45a682e10afa15fc3b8827b0d0619743688ab09ddf3bbc22880892446488417e8125160e33e43b1857d0aaa1872777c4510112131c77780ed1c89407615084510b0a02245b290c309f221d462289bd095a39645708ae315ce34bc16f816705464072861c45101123bbc0768169245e391451884a90946130c57389f116062aa416f803f14e6388415a4eef88a20224911922101de03d417e8b0716a62eb42be857f0ee21a0c026921685fb2a1c69182e1066a144a150c2a105fa04825f1c3191af10bf62c282a101da2d9490e82fd1af2430c86884ad246a01ac043807100fa48dc5a987710e5e2c0c5f18ae31a5e05940928eee97c706ec2878513096e10d45f18274a46f348c1d1921902ca04a4614523582d241945188d2f0dfe1c144f88ae3169a15f490c87710d062c8a861c2fd1af21fbc622921d0b0a0a845b284c713ce48d42d7829300d6021c91b8f2d0a2245fc21a811d160617a40dd90c2a46f03b45718ae51a5e338c0b28771024a1cbc58181bb04de086411483df08ca31fa91ac0ed02d23914697843508a62d3458181bb01321dc45f18c7f0e5e48ce114826ea43b0a845b28c5d112e1f8c6bc921d09f22c0c918c2b902a22d6a90ecb65112e279c14984f302ae4872917c16920ca39d45188d2f097a130c4f88ae3169a15fc28987710cba111c916c7350e622ac2915c21907bd48a624c8276a44f09d4912c49704dd486e0778c2885430bf41505105886a144a150c2a10fde35e47b48353105617b488285eea3ff08ac63f42a18b0a2d9462287ef1af2486c15091fea43b16bc8a190c4a3ff1cac60442a193ce0a84910812509f20e5c5ad8325064620ac17582e70572366400785ed07be00e42a588cd08090a86043806b095a47fc3b98b531a46144c21a82a1037e341c604521b8b0a48744de8293243645fc2f785f3104e25ec33c88cea437486c796521f99c6374290ec4ad243e488c077922101ea04b490e522182ce488469a522382d24194910ca310df621ae4f8886aa43f12b4038807d243a03bc0948305201605944248a2f1a5e3c8c571833b0a1e144c25f84b9088e37fc5358288a43b30a490c921b95ca338c900500b825203bc182900b02c948662878513081212e42238aaea42f001c4388af715d615843c788d5225223f290ac00714e5484e62b8907187a3be65789128993f06541ef4b699af215fc2938c968b6b155477c42a198fe3b9c0c981970542154417f85ed057216d40074b658b0a2d946188c27169a37945a983a30e722da464f808911da34cc908c169241f15fc8fdc127003e410264fcb690b0a2d946188c2716a60e8c8fd8c5d112e4824076810d193e3b4c04c52099af226cc17951fb96d216145b28c31184e2d4c1d18a67025e3f747ad816500e201f48c5c0c3208327dc511810096d32d946188585225e2da44eb8d8896d316145b28c31225e309c5a68de516a60e8c54387392316022469981690afa21dc09280ed0aaa483482082a305be10d422a8b68a31716145b28c31225e309c5a983a318ba35e444b91fb01da059409285af0c362fbc30c86990012341c8c551fb9016309c8fd8b4d1bca2d4c1d188ed241a059c0b2808708ee482425b851ca413021c5238c27169626d45a98a670e724824903520d824a16bc604861b0c321a64905c6e50ec94826043806b02ba095c0d4840d040631fc0db81970d021b1a903ca47120a241c46c88d711663afc6ff81b7041a094a897cc27168e331c5a98a670e7204bc7ee84d71eb6429c0358087011201c403e8257040e03bc23b89f7000e06a452b8a45040631fc0cb86c70d0206dc1ea88d9042a265c49388089863272c8b84b658b0a2d946188c2716a6348c26491f50a223a641f1843b1ed216146138b4d1bca2d4c1d18d7911da44bc7b689b3001e0d4c15c80ed063247f60928164a25f) (ReplayFast.packedGroup 6 0xb8416f827f1d750cce5a48b53197e28449648ebb1ce20dac199896c9947328c96e42d390be31042d787ed1b0a18dc96686150c324b3c6a7880b18c636dc37d87050dfe30242f48b031c66149c2ca815300ba2d7426b89fd1c923a2434087650dde2f241808ddd02be40441018435120a2e8c5d68f2314220cec169836a9bbb318c5178a2d14623c8c68689b506760dac16892d09b6f217c6db92c913fa377426684d3130e37fc459896a9bbb36dc9648c3d13fa1cbc6ee815f202201ac03d806f176230a48cb83050eda2d245a98b4b1e46299c4da833b05ae481a96ec8b10eda25ac5a5898125ab26d447e4d0b93fa30f4744820b185100be39785af005e03b407a85ed181214f437d919709ae4b549648d0a805f16bc01786fb0e0a30242f48b030a4e054c5ae84d71c962f5450883a31e3e4b5e03d815e805f16bc96b84b709ae054c6ee8b03202200ba966d2cd18814b6e4598de6a5b337740af52d7a5aa4b246ee815f00f6342e78f8d0b15454b565e38bbb14224b4e663837113320c04491882ca5a331044058d4f120a3afc60a52cf988216bc3f68d850c6e049430c92cd8ace160c5818c96a59709f413d8c22a59322bc4248970a58f049409791970c394b161b98aa114c54b0e16b8900a5831d7c71d48999132329a72bc4b90a1d362623c851e8403362472b8201194a26cc7cc52ad89e60ada955c4372553130c288529fa55208ea946c3530a3e0c545ef520d95c62b946978ce302ce1dbc092872f0c3541c63b98d35169a04946f290709caf16149558d89059e02243b98d3516a62d3409681290746379494681689b13080494f8e57139e36228dac8c3121213bc63e50c596062e12806c5130a1e110c21b8f79897a2aba3efc7df194a270c43a8def1c4e23ac4148f79201a0e5a72bd2ad095a161494f92ab011208043128877194e329472b84c90a1e39d457180ed1a5e48340b34e57994a16bc3ef88770c4a16140ab90c5236a186407680671cae39d295ec50f257a144a95fce751cee4af626184bd0886376295dc5b11f194ae64bc92b7926e329295aca45036d428671c8b2321423652959c6d71c714ac66528899126e30844848976a55f2974587529f8b0a4aac044929f255b080431291aaa557080462d52a9958e341a950c4bd25414a9e0ca8230a54b37ec007819304094a8e10b80eaa5431114557529f8b0a08043128ca72352131c4e784ad1e5a39d45718ae501de03d46978ce302ce04b494eca0324771dc491d8772840318941004a3d89e628f294dc28d1af60d3294cca49036d3db60038c29148a2abc0db892911ae265a7b4cf691eda003a94bc43b097e144294ac4f109ee0f7a949c28d05fd4a4627484e11d2210041ef528f8746059a941c1b7087e4a0a946d0412517007c2bf51f1920a47c42be51df8566477c0db5289a42a0ad2943c2e1250b2b9c518528388362412940c4d3099a37fa926d24d0a3949fe21d927d8982144293dc5130a1e111c21d9279897637fa93bc20518fe1a5c0e852759b322d6a939d237169949c6591845522f72e748bd526f8a3a08c410c8dfc8b6b22cc2da526d81de03d4501526797ca3e92769c2571eb20f7a6f9c12502c1310e04484511ced2d965a983a31da5008e04390451462335457389f108aa15fc0f382e120261994011827b1be528ce27381bb188516d6225890685430c1c4fe4201a4ce28cc15085b516ca080443b90b90fa22014935c7b306ad08062c285b514660b3c933808904021154675c35704f20b846758a84840328cc93382a116ca0802785c8af11f9080681383571e16145c7d28297032a0a546c282310476085c13282611a0e003c30e86930401499e51981209f571e647d54f0b9e16499c017c02f037e096c934cd07046d00be0a68153001e064c934802f0a9631fc8cb8bd71bf949a62f6860b17ae2d8a933cb610b5a4984932cd070cb2498e7d985f2a4c306fc3af82749e17361478581530c1a05342f6925d8a9a003a785cf0b0a9215348cb925984e609d410b922f8376003a8cbc7590ebe1962785c5ed0be6182468381bf04e9310e0a88e9304322d8e6fe851c94670a8492e8a331396310a519d19705423c2c2c291970b6a0a840449221024a2d9492e84e724b228cc07780f5245e1dc4397827310ee08645b1525d854230c48cb85b50b0a0a849008f0b93ae1cac7855259a32e16d42c282a101122d9492c9221204e04944e5920124b9497e07a8168a4bb139c43b90b916c61f441ee82190596496e0dd8e92a4030224910812d0252480292cc9d7204d4806044920116a62d345a583a31bca26d40b4857d0afe03d429392170be61a04683520181121dcc3b886fb0dfe1c1439a85f30ca2149c501857f01ea39cc58351978b6a16140448b6501da05a45188cd515ce27c42be857f2402115417082df2026079c0f2827d009e199420b868b232d48065b282a10b0a16d404480ed02d228c44f8857d0aaa34bc5a687710e5e409c581889720312da66248fa48b6b2d941508585240249642da9209059e1dcc5a68de5010e2da22dac585010e03b408685b509ce317444b92308b6b1614167877316a62d341d18de502c2049460c8d79112e16d42be5259854248045b2847724af048492acc4924a73e9428e523f81c2038c91f8354a4a322cc927c929124a379a926c435183e))) (q (q (ReplayFast.packedGroup 6 0x1f46ad5229843248a28dcc7351d113f0626384ad1e5a39d45718ae500e201f46978ce302ca04a494e4f0d895a0f148f687631e1a18740a98b029e1b1d8c0768f0d02ca34bc571850f096e2c0c0a9806504e93c3607681251606019402d8f0d010e09d477492949e1b39d425b82749ce30c1c41b834096bb217478649f584fa0b724accfc10ee106d626b8f1d145e28b47918d9d198e095c0da895d132e23644fa41b589ae2d748dc8e4910be265c7388959036a3a6a334c8b10cd14c4642f8d5ea61f09fc1a253098112419296ac305185146868d08f1f131626144b592d51781468654e8a9f197e26d44b58fad930623f22c2c71f12f900be2c2802f0c763eb46228d850f6604841ab42ed81120bb27d6d309005e18ec7d687210be6468400487b11f66154291acd61055621c28d0d3090b0a00bc31d87210be617bc2d891a1001d3eb698492351f594c360978e78a61316140904db39d1636ca33fc0870cfd4c1e15c8be2a577086c1194fad805e18ec7d6524f800e0c345545235805e1dd4444863b112e32da8e6c7d1059545f68be8c34996f158c65b8c40a2fb16b47374ffd9ffa39ba411c7530f1116160178585139218ec8b845858b0a208c017863b17c142664828907131622c445792069cf3352c0b2467f88a639e42894585a61200bc4ea84ad1046161433f863b112e35e43f785af260e45f40358087213247340aa814f001e1c8498685eea39b2fbc30c861b0d3201943bb8745217a3ad284cc4c71e5a2b746ce90170e4217bc2f480350aa21adc33d8c350f0a3ad43979098a3931a8475a517da2fa4724092815702be13246a551c997de186430d91430aaa1dd425b85e90a1e149c57089f10af545f67968ae31a5e057c80bc125025e1d4c30d4f0d860e20dc492881e904719fc017863b202e275438f8f0d188a1f2c8e48822a02f405c8be802f0c7646a28bed01722f946fe2f586150a963ee28bec67f0b0a4c240448451095a473473b50178cfe00bc4ed85852612022422884ad1cb22b8457382df05462b8c6978add198e343456f863b112e405c8df8fab0e4245f4092815f01da17bc3058784a2fb3e34006917ca37f0b8413f827b05be0aa4152924f237d405e984867f005e276c22884ad0b0a396456f8add1a1a2b84573889701120b7c15182e104fe2b8c69789b5198e18ec3bb877d120a241c46a88d7116239c48df8fab246a04940aa814f02be003c0769017007208ea91ad2bb0c3546fe170827f04fa131c8df815f1e3e03bc42e8db6a37f0b8413e82df02520d6c1b38fa91b6e168491a48238e3e18ec6528821104646fc986c0350bd147268e48804a61724944b65309a61200bc4f0863b22154c2601789e10c76311439090fda1fa1e22981c09b1c0e2c0c3b3521598261b3c96850c9a42a0aca80bc0ed23c519fe981802f2192275425689db0b0a18ec6318c41112e39642d78ae31a5e4c1c030806b0b1a405c0af406180c219fc875530781da4c163908c089f731d2c7dc5303805e278486453018d821e328e6c02f0c7603b48e647499b1a1d3c3a4888918261e3297fc2a305b536066c08e76941f283c0b352e182ae3cd2100c1571e5d00be01782010c6e45e44e589bd194e225c97052fb90560d4a970cc4121164b8463184ad1cb22b9467192faa11731042d786370a7a160c84552fb988216bc31b85e90df64bea97ec125025e3cba97dcc410b5e18dc3b6872f259a185297cc743156e2cfa97bd14902190c96006832501ae1fec1cb92f5884e0b2a979c6fb22fe47aa02fc39700be0e4a978c54120af055482b5181889e4602977c44f010a39da976c46d032a1012975c1a904054ba64938992805f00bc1009173988216bc43b8637259a18640aa814f160645cc00752e78e5e1ce40ab861aa5cb10d44824dd392522aca017c201188216bc31b802f2192225c97085830c2a1cbc2cb85411a9e161463187ed059e04841ab8c0904f20a7c1ff8e251a0e374c04284550eda0b84971ca8716a54b860908c96a5bf112c16b8dff06760c146ad52d9860a0dba969c4350a394ace26b899a805f08046a78c410fda318c2c28637219236142d7802f13ae131c0c78e9915ba2b845718ae51b3a26d46978ce325a6393430a872f0eda305448286fb0cbe236446b8c090bd203b429e815f2022465c0378e432566095a726c5631c994b4e092812f0c324b04726c5830e2617a2017c201188216bc3f68d850c6e353c2c292cf259a186430a872f005e12bc2538ddd09ae27fc37d895d181203b46e58cc7132e236446b8dd92481372e516816493ff31042d787ed1b0a18dc96686190c2a377426b84a7095e1cbc9678d4f1016318c6e5885f1c9a03b419c83350bda149c96980f501de22c43b689ff16922d4c3d68a871d760b72726c85f09ae353c620880b18c64b6403780851c9a4b4a96eca1106d54b4e3b68b4916a62d1c5a58cbf14ce331c4da8257250622bc42488fd1302259a941c9fd240e06d46ff4e4d9a9e318c325864d0eda2d4c5a58a67136a095c9689283087e3932903c9fd1ce237fc46c89969b970ccc6e54ddd82a6465c1318b031b7208da199cd0d25a500be1008c410b5e1fb46c286370b0a353c86489e7259a18543978619259e202c631802f10be0b4c07680ef01ea17b4604853d0df6341c8cb868109ae328c199876e9b6f) (ReplayFast.packedGroup 6 0x2d4c0928d230a1e12dc26492608ad71cbc39c8ef702ae19642b586a10d264984137800f092e0d447de520d8df617b4973920d0ce6377c287812509924d668cb861aa5e317b49788b60a6af05540075355832604fa9a9cce71e594d460c98eb496cf04f45b34ef78e72055c77b534f829e42d29a6d197028e2fda9a5c06b1b2d407622882ed1d3204a480e525d8ad215ac92e879ca69300bc37d877316a6348c2878e9922fe0ed29a3c13f037609ba99ed19702a64cee0e482749ba7133418184a71ba52ac649489271561474626691d0a57f0b8416f82a725954a264608658a36b0e0c6f7459d91d237ba011c02f0b3a226c011863b264246d259acb350e9a20143c587991fa546d63a8910b257e1e226c6d1b51b1a1d34444459d8b3a045a78ec4c91f3d1676011863b2642167478e507591aa236415a4ff38f9e41d278ec71f22161e243a587450cb219bc4be459d805e226c011863b264216748858c6b257e3fca2cec02f1136008c31d932101da442c2ce92bf0f121d4c3a587451e3a13247378659010e114c3368e5b0a2217a45708ae30b5e335457389b51a5e35e40f282e105be24140af8049035a008446a812f024e4a2278ec0230c764c84017889b22164afc3c4874b0ea61cbc2ce80ed07720efc1d690ab08aa370c26b812f0d96057c78e865b145a28c46ce8cd515ce26d412a825703ce39f417082df18ae06ac01082a91a154afe44485e50e961a4c30a459d8b3a0182914cc6d11121d34354878aa3d301f461451b59b1a41f43c650fd8e3e43f4728512f84f6112c17050f5825a429e0948d5a8047008c08b4fc1926e46d44bb4023a14e1cac7e08b03005e008c1d480ed1a9e02240b48a3113e2226c4538ca502aa16bc87a50a79f822c0c0178023075a31bc1d4932101da12b48538875114e32946a78089263e05a425b8a3113e205545f385af1b7243d62f486190a4e37a2853c02f00460eb463784ad1f820ea40768d4f011205a495f8d2f169a48ea61fcc3f07353f060178023075a0ea499080ed08a2429c3958fc1011205a4861ca31215b25f44da8f3e9f8342b499090a70e563f0462050ad805e008c1d483ad18de18948619172a14f00bc01183ad18de0ea407684ad188645ca80cc22918fd3c4635e86589e1b23a44758659118a0f7a463c9470dde0f7c4758dee8047231c67c8625005e008c09083c520324c84786872b1e213f0649b8978918f00bc07681212032008c7e0872b0c4a0f145819321214e054c4be8979118e35e42d7861b0bd219e48cb48c782a61cac31288691b0a1ed446385e9232e16b432c8951039248a280cc023005e40640905083927225e231bc63723d200ba80cc3c518c50b4e4618fa505a6148449f8bde8b2b1d846f742d39f362f6c10c8950804700bc1df8595010a0b4c1dc80ed0c4a420c8569045146227c42bf85270e56008c80c4aed95da1582856c62519f2310484585af0e5617a2841c02f077e165404282d307724c840769083225e41145188cd50e56008c4be88c311823e948cb933aa1071654169802f077e4c84076872b12fa22b4841812f202228c44da8d4f08aa241a841c625005e226c620933d0b5e43d2751c43f2159165616993210b2a3a8c897872b021625e44be893b126e24e43d78227210632929a2cd170ab221c2897c62505a600bc1dc9321225e1cac08e897d22ae4062751c2d326423a8c67c84eb0ec64cde713933592764cae6fe85209d470b4c2ca8625005e0efc1dc93210e562c0c08581bb02a625f499b8521266a38247d281ff11863a8c9955343811225629a0c5550c2916563129321267e4cf462087ed1a9e16bc72690b721ea18645d880d702b20174395859512fa080c1fe88cea1eb1d7c8cb871321e94cfe44d802ea67b189462085af1c9a1852751c8691d46361299dc521267310d45ef91b383ca06a45eb5019a36617a24fad0930a410b4e01783bf05a60ee480c80ed185a28c44f88ae7011241947e7857f0afa2c0c38286ff0e6e00fc7448aef15f215843c782a913ea14ea99bcdfd0a2a08647495335832e08a4999d19704dd4cae5818153023a4ccc30e8619232e1794338866f26563e846fe532ba66a0a7499553358f664cae976932aa6671f3c2b58067100a341c47986c721761ecc3d7867125da48ac11a5019805e03b41df808902d234bc5a68a3113e2226c31287710afa2c0c397855520314cae7d28520a6271af435891970cb2086c13751cf8ec219622d9d2d11dae1da22cacbcb0b661652169c2d31a9d372e3ad821b1fbe01741394849915e212498942d3a65604bc01783bf077203b4169808508aa40445188cd515ce26d40f38c571882473c16f82e1101622cc45882a904fa03f2169cb030ace00fc995863701da00bc04d889b188216bc2ca859f211606d631b8c410b5e16542cf8527005e226c30a872f025e0efc1dc84d71b960b4c4ff87050dfe06d40b24dcb98820ccc6e545958b2a2f2c38a85e8a16f163485b53319d6a355c0e8532f8eb63f7a996cbcb1d694cae5818637005e054c2b391e9913647a2994c9b512094c9e0ca8234817712b405d8e58a64b22c4483429b85360f6c4a8897a97332e64581532389e63a4a990c8a5005d4c7e0448e74a5ab4b54557531d98ae422298dce4b2633217c61e53178352093a98ac1bb1d694c4e13f87aca53b)) (q (ReplayFast.packedGroup 6 0x1acc7fc51b580ba003a842c21b18253de661484c31ef12ef634381b88cdb1e24842910a8c7f15ac31f81b50c76008c5de463f8ad619b443b93210c4a022431f9221005e31bc0da863b004617bc2f98c090b6216b429387b10a924bf440287bb0f9a46d42bdc451095a39645708cd515ce27c44da8e7d03ca079c170857b264a06ac01083f1269306442b08af9147d46d68838751236a3ce2312c1b50c494bf673787850e963ecc32c52218cda21dc2b581b50c76008c3a981570c3a186c2d785b10b5a15242f9466d8c7e11442b5802f078a488426293210cda3a6289acf8906a919b601181b5226a0224097863b0bde16b42f98c090b62152456e8ae115c636746868ae71a5e0b7c170815f054e007482080c501860dc412a88510e5e18743c187b102b219b40048550a4471f344025221836a18ec2b5875326421e2244dc1b511121d2c44d517582be3fbe0438c6299971d3c8ba42778d4609da64bcc97051532de30b8a8182a62a0244dc1b50c7600bc44d8cb687073a0c1c1826e992f29245364be78ea21e2231fc56b036a278431d80230bde17cc2d68ff10f1219b47f74625804644d22b5c721036b18942b58625036a341c474872b005e18fc1d78be7194a229c44d88a50b5e44843ae8b7310e625146f7869309f6107c665463f8c4a15ac37d862518b6325c0448ca5005e229c44d85af20e1165627585948c4b00bc45380230c4a1cac2f987b1192e18fc1e088050f9a2f9c1d788a511363c6c2288e99215a2b828f6c90710d722b44be469f82fa064c89c463f8c4a1cac01788a700462ef45f38c97005e229c01186250e5617cc293808908a2488c910857f160e2a1c69182fd05be3a641b18c6e8c4b00bc44d863f17ce325c01788a7113622940da80230c4a0ea41da8d7923da1d8c60485af1a0e4d2430a869f1e3518965f38c97005e229c44d802310d618925f3c02f114e226c4528c97036a008c1df83c3075a02249108125025e4bf427587630b5a16bc2d88be70c3a36e42a485f4a6e70b7c17082a904fe30f29b8c8e70f394dbe2788350a6db12a46ff52db97ca35cc8c1d33512f120de3b092db26c518fe01783c30782114464b83bb095a0ebc0da8e5915c2335457389b5120e4c9448288b30c7e022c0f381e505be0b8420d868d055209f44728b971476064231fc02f07860f041dd863f075e06d4011883716ce32ac0be8125227200440c9823b036a11442568e5915c226d42628add1a1a2b7c65f86fb1a0e4bcc3408733230520de41b8b72a6d74a546f7536986a238ba9b3c21917bd4d960778a028c4b325c31281b5004600bc1da8c6f01124884092812f25fa1d8c2d685af0b623ce42aa85490afa17cc4f886fb1e832d2c3b9486b895a02247a08e590df621ac57053639a5605f29b0c1bf04dd3d062568f40a6bf06ec741535d8d6223a4648535b91622fd296dc1bf24b91bb637692daa67f02b40be531d88a634fc3b852db8de63082967ce071d694b360df8e83254e4a52941c94f137149b6713869b1361422e0428d34992f06d467c80232116325c6205173a55637fa0dac1b526421cac88341b5a4da06d42b54dd584320d422b5c625004637520dac1b510ee18940178c6f075a0ea41d7917324da12b4011856aa4db00bc0da83ad18de12b41d783a91cb22b845718ae513e234bc6719173188623b4936923aa2e706d48b9525d82da4d4409f522584fe0b6a53dc451095a142c57089b518ae4c9453d520d89462aba900c2190941365e10c8236982b310440585b30ed2249c5a98b471696284466389b51c3a264c60a8c5711aa4b6a111c22307bd20de6cb85b1195506d60da86250046302465281b5004618942f785a12642441c41b802f07860eec25684c7078211442858adf15c22b945ae89b519c6471439886ff0ed9441e31280230be617bc60485ad12fa1ed433c9107119e3292883c3db12a225e241bc1b50c4a008c6ea81b50c4a008c0178c09188235e441b9201077140760388eff825a059a41bc4c7203906d6312802f0df606d41e183bb22fe20dc7968ae519c6226c65285af1dfe1db287cc75f028e0d440df922524c134ae0df8cab1947085c1374837836a00bc1e184c70e5600bc1e083c308a20eec8bf850b15c226d448288d921e22b7c65f86fb264a3aac41b931d0e624bca4ffc097220d06d639581b51a9e1bec3128023267e316c65287eb0112325c2d785270ce61544004800b17de05648cb89fe94ab09d4137849709f927fe3b98d35169a04946f28de90c2d18de87c85ec836b06d42639348836b06d43128023005e0ee490083be836b1bec3128023036a131c6318e9915ca338c99f8c41192e16bc2c18d2b0c290cce14f8354836b1bec3128023005e0ee41df933f259e27fc62092cd1a0e1c5464b85af0c2a1504397875f0c6e003c01f81b508aa02143b68b4916a632fc54383a314aa0b8419b9010836b135c312802f07724b3462085af0c2a1cbc0118c970b2e202c4ff92cf036a03bc07a876f18522d245a38cbf198e0ccc9648ca3263518de312802f07724b3431b8c410b5e185439789ff259e03845e48923129a120c3b784d710162d245a98b47197e299c6638333259225ac12b885f194622cc9414f2581ea357a2a4d25d0cb2152c2a48f25001d15ae04486fb241a1b9c2d88d411a0e36e42b5876f1bbe) (ReplayFast.packedGroup 6 0x16cc53d8739025e135c6138b5314ce095c0d48fad08ee38bc101822f05ee0d5a7d6c0891fb929ee3128a7b0a2e180c8cb867704623cae7c0815324b5180e741935f03d618fa0dac1fb00461bec07c81b5010e41920dac02313ae1bec7f181fb1a0616cc44b86030a360efc28c81b5045638bc12d825f037618747d6879b0add180e0fd88970046275c37d8fe31a0616cc31281b508ee14747d2819517d6468430182311e5637ea0dac0f9109a0224730852b0a5206d442f885d187a27f429a876916922d4c7918a871fd2387c7518dfe8a6b1cc439a8b22836b03e442680891cc214b40da876916922d4c7918c4f150e0e8c7f48e1f0bb63a8c0b18dff019a04b46ad41b581f23f8c3978731036a14d40b145b38cd61b1a0fdc6fb0b6607ec828926f112e31bc3b98b531a46318c620908b1d3226cc0929287896e0e5a937c0230ee62d4c1d19286a0a307ec4f385b320a231bc937516180f6308a828c0230df621dc63187ed0e2e1ca45e586590ac63bdc3b78fe116a601ac691859f1d32154c26481bf26a107ee2d986fb075a275c8b0877316a62d2c1d189b52586008c6818a1f10ee318c620845513664b441a986cf1f021cb42b381fb20a14b0e011928781f24a068228c62a2c316cc1d691611efa381c44b8c6318821fb44d98353069e3e0408d822f1c4a31fc031805d0ff549be7be8e0718c631043f689b306a60d3c7c0811b045e05547128c7f00c60c628b0c9d70b664582860c14b2181484e0928272a2c3008c07c884d1a060eb437d887718c6310440591610e721dbc7f09053169201ec0928c4f0bb616847f3861b0d9e1d928b0c15709ce431c5aac32316c516ce2d986fb098e33b45aa4ca3829a328a5aace9918c51f862298d668c0708c406b81fe8b67008c4eb86fb0c0616cc39c812f1fc6135c3b783b916a6299c63187ed04aa081c82980ed1c4608c40c98195053d180e01186fb0ee62d4c5a58a87136a318c6208455010a315c405908b20ca0b7c09480f71d7516ce44b85b30772318c3f087ed0c06189453d8b5508c23e04163856702a6026c0dd806894f714747d28195046204240ff46038cd6465c5dd45b38046275c44b86fb01f22294631860314f61cbc3ac91971796196c33b91a10a3a10d46fe84831542363c2d9501f95062ea2550c07b04fa4a1c0b145b39882202c6318023109a2a840358eb5035216ca53dcc411016008c4eb8c63114a1bec5dd8625203e054c0a68e07001e00440c99351040a06a421a8dfd090616cc53d8d8ea20f01bc6144fa9854a236426982db15062aaa504c4af1c3e2a545044d8f8ed23b5c62b4a7b8e621cd413f88af109a471462a8ba3175a12bc65f8849150e259c29982db054a2ac22d9cc411016318c01180f9109a29ec2d94c159532387a550c0f902c628bc5188c4f15ce177c90993728b6731044058c63004630542d9876910be19345a48c3d189e2bc429c85de94f729ec037873101f2213455091c5060a2e8c5018c4f161e16ac2ed4a7b8e6203e453d816297772f2c2c486e70c29180e620880b18c6229401189d7109a225c37d81251b1e189480f872f232e196c33986772342147474984351bfa07bc241859f0c0649bc88388af04fe259c5e38bbb150e331c7d482daa20f04b409480f9109a458403d8a030ede1e5442f9106a4df249c2d951a18a2e09ac717501f84e6187428b8fa50b1a06541024d8f8cd616249634c4d9d464afa4c1c98312cd2a8607c884d14f6058c0378aa110be30f45788c4d0ed22d247918c4f1c3e177c80f8a9c989b1cd46c788b116452a8662687351b1e3afc754843f054a38742698aa11555363e54e8d8f095e468253dc84d145e14d453d8c4f10be22c42ef8c3d24272bc429c5161a426217c61e8c2904fa4582909c84d0ed2441e5a39107198e4b2c46c8992a2c321348b0836706c20cfc5498ae705b945864268769220f2d245a38f23198e0cfc1af8e4a9f5b09cc30d86eb042e16f254eca9d10be21744fe9281153a217c42e89fd1f5a1da45a48b4b1e4618ec7f48dfe9f5b217c42e89fd2342262c4c284a712ce37fc5e3843f054a107254eca9d099a134c5578c29060a363c626c76916922d4c7918a111899363e4c7898912ce2f1c5e08a99136a4b0c19f4a9d9e3e2a7454f8aa3197e26d467189671f5a1da253dc84d145e34bc29a8cbf169a259c4c28768943f19ac364489b83da18fe7c082308c7710fc15288d9143d14d64268a2f145a34bc7918c4f197e34345a68e1f1fd2177c70e8769155e1cd45918ea90a6a259c4c48f1e8c4b08b4115821924de37f412e8e2e836b1cd4398812d0252049407c826f04e606a425b8fa507c206d421f82a511b215ae5558a831d4506d642681b5094e2abc9658c29164614d42ef8b1915322a1c19f835b05b906d67558bc715320d147f492ca805f113c17040238ad606d401789db0c76008c8b085ee8af731ac3c1402f8ad6226c0da863b17ce1894017863f078206d431d889b0ad6421c04583c308a20ebc1dd9107098e12b42858ae115ce26d448288d505c209f43c4872f0ea629ec2bd885d2425226e017863f075e06d44ea89c907860eec25683c108a2131c285863b004615ac2f9852715c227c4312889b011615fa44dc1b50c76008c2f785ad0b6232ac73787850c16363a312d32111361892910cffb0f12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48069bf87949317236421f8904858301ac101429b84d2146c4e0822307560e941bb85851316139c14d87290e2e26dc32c8895037e2e241d182c1045638bc63f869100d60e0e6f98274858306fc1c18e930d2205440a58fbd001d0a6e27382c10536480411a8031032e048c0a5919704e5480610c8217043608a40918029006631fc0df81bd0cb206941ef429b8582139c0858b03023a05440dd82751d261bc410c822918fe07fc98180590d221b1c337920121760f7c202829d0f320a6a900c8f30fa61e6c8ed839a8583139c16082369317139c07680f910121cac160c21904362e1411d8be502a206ec0cb83df04ea1964160869b217516160428455240203b407c85850e56270411d818703ce294466a8a5319fe2d2c5d588930ee2262c482520188aa0214822905120ca47fc9618a310d0e1b4420b804f1caa3354435c66103cd161607680f90e5608ec0c3886b1d790e060ab827486ef09a427389d30b0a0e041bb93810a422f7c231849f04d90dde134858506ee139c4e99200a6ff20fc44a52018a4248045ef537b8ea609ca742c7530f0d16169bd84e713a64e0413483ab074a088c9bf9385086a2f7c48c893b093a127c9c58809011241145188ead15ce2e1c16f8e85111e21142c2538b90a2055c1cd538990a620cc4474e4f882e013c7274e3783ca388420b804f1c6d3a168228d2f169a28c44f88cd501123a140f2857f12b21b4432e8417009e4e1e3438e54a70b139c9c1c9d30a414e0623d8520a6ff139c4e9897526fb2464290537b93a6139c3f2852117be246449f8974a6f33ab45c3888ea6ef061c0ef53758d361a8c13a53738eb6473a9a1c6fb12f14c860b28169008204dc03c92fd93ee28a213bc27711e94bee22a92c29d1b159c0074e298cea233a0d2c8cb034a10123ebc7f50a8917f60368079185109a611187d709ce147421a826902ae38a42fe82750352108c74692c31bfa06ec24d83911e9a431a961c08502d2079466a8a309d1b03b407c82190e560f7c1fd823a8bfb38a40ab826909ce19044e9851d086a1f5c8b3822304be17f407680f904321cac5b192c3047602145a981871d1917f6378872f09ce47fc6fe846109360e448638f4d268601640338bcb0bfa43ea714c15704d2139c8b387d7044609cc404872f1c522d8c8ffc08512b138a6273815704e63a4c28e842304d219044e983db090207ac441d1970e5208d2134c15709ce459c28e847708be220c714827304da1cbc13491cd90a23c9a714cc1f09ce38a2441cc1f09ce47323ebc4e7028a14743eb8c1f110647367148e929107117c23b8c1f028a139c4418e2989360bac1c84883828a09cc0e9826d04d2015c71447d789ce19044e9851d028a088c3eb888316b620948ed82731d26108c8e6832b16c600340e951cd8846139c0a28b5b07b60c8424085fd20d5220e3eb84e7044614740a28421110647328edc0e523b5220e210800d00c60164749817b09360cac1ef882911051f5e273851d028a0e4486384210fae0b2c031805904ea38a62fe818291070ff4714422382ae0e7c44190c710a2139c111839111262e2454382a30a3a10d416d8279069d368e573827905b1220e0ab84e71b460e7c44187d116b5368e273839f062a26cc11181570f3a368c5ad82a323fe0d5c0768115214e41445b152c38c8209d44ec872f0ee1414622a808520a20b7a937c08520c947fe18b8315052e0a641ef82c1001d368e4d9879d062e0c541118157073e139c42891ff07be49bc1ab82790532003c0e392c311262e24543851d086a368c6fe52c3830217f413a526f81da14746fe8f4b022947fe3ce829706ae14746fe91ff01160214316903ca3ff21448ff525b9d1607928ffc0ed1e920452714c22d12f5088e0ab839f09ce088c18a9152844738a41cf84e70722431c6cc82bb0572003c7bf879d10423bc41114f7f85220d3a714c39f051e0d3c273828f24b600a47bf8d9923fe00c418a89b307160f7c3ce88c91c513dfe1cf8f7f0721496e1cf8356a3ff0aec1cf82ff0f9640528d0c08502cd459e4ec8640a14f2f7c4e9851e9c534ab460f8e28a0a32a14756816894f7132474c4625835a06ac71b41b5836a07ec01186fb13ae340c31280870ee62d4c5a683a31bca0eb401188770afa155453d920b0c3a04940a7816120a203b407c920894f7139c0ab83970c3220ac07487ee8c4b008c4eb81fb1a0616cc0da83ad0c4a3df453d8c27169a3794905905108ee482411781fea0a321dc01180891f5615f49a087ef8dce16f2312c8770046340c2d983ad0df6213407c862508ee1fbc8288c2716922d4c5a68c4f074637942ed85a1209201ac10182050326459c28e84e103a141260b090490af9414623b83ad1d0f139c28e4625875a008c82e924309ce18940ab87d11d2606ec0de82ca836b07ec01186fb036a279c26387730fc22d4c6918a6707463a6428892970a1e407421a844719d60ed438b87291ae219643408e8720a201ac8384e878e7204bc7ad825709123a1a838d197037e328c63f800f0456054c13750518df63f7469a9197037e0494651826f1b3737ec8ff4ceba03a03e47ea84a302ca01f48538dfe85ef366c2bf41b58df607ec0da83b905ee33ac44b8d79010e419483880ed25f533ae043845520ca03b46754fe3811215fa17bc02313ae06d41dc81fb1a06) (ReplayFast.packedGroup 6 0x2e24508836d09ae3f7a9f9c08900d644ec0c180312271421e04580891e070edc81741c18116022423982d500d607043618e6f03da10fc225908713c21df43c089d9139a3c0c1db913b0306044408291b49e07022403b808310864fcc78183ab1b3e2d8442d84d7171228441b64f03811201ac781913aa7e7086c11a50878116421c73753f187562ab2843c08b011218c484353ef811201dc0418345067a03b45b083ab2275421e3889086a7db0edc29250b18c621e34858878aa7d710a41ef41c1811601ac21a8205032607029e6c7cd110d0706045808908e601ac21a8205279a0704225887d0c621e343c5867721631a7485853cd811211cc21f887d0c623fc20e0c08b00d610d4102819503814ef629285210a060eaa0e0c08b011211cc0358435040a01dc0418197279a19643888c750382276411b878d02ee14920e0c08b00d6020c03b808905ae11cc21a8205032e4f3432c8c750e224fac9de81c11de608da9ded3bd07be08dc031805d090603b408b8115155e2104614889516fe3c8c19f8301060a0eac26d8390a7d7022432383c313c244ec117878ca7cf03b40be53bb837a06ec9dd53e3837e19628f7d1ef06894efe58b8b8688e7022c044843508e601ac22886c3040608140ca8193010601dc21b8443279e454432c8c750e224fac9f182d7277e4f9a63ac21f044231d29dfc1a901da045c7798115277e07044228b7f17120f7c7918a6709060d1419f8aaf0a0e305c61480cb049d4fae32389db0f194f9e388823691a324843d788d088e7110c2288437011201dc041808b00d610d423993cf22a2196410d93e718fe06ec9f4cef304614f9e035808b010601dc044819327c604fc9f2d31304054f8e0de81bb27794f861d08a06a7bf06ec12d800f022205ea9eec145140e3a4c0828111245d4f4e63f82030ce21ac432c539d84361d6c96ac2371a1f3bcc087934696c30c0c96a447388e61bec21a806b0116020c03b84370886022422893cf22a2196436782d505ae4e745b080230e064f4c0768ef3022a18cc0a18183075e13146878aaf0606128c28791ef0675343e6148b2302620c1439b8d0ea7a718cc0be91392797064c11d539d8df61b3c5c48b8714ce348c67187710e6e349c3818e39164619445578a0309760824287824f094604940988115074205ea693c1170b5a4e725b0c6fb22a2196444993bf10a2349c9e58233032644e42d6862716c14f2e9df86f5273b189c2f74d2790a24efc37d91510cb21c1c5fc89a304764e7411086f1032a064c7b383df1a4e0d5c42d83a088e710d4035808b010601dc21b8451088602249e791510cb20b5416b8473279606540c9877316a62d346918cff112622549df8851273e4f4c9ee850f046e1bd437893df227205f40bd86270742210442d8d26a7bf211425685f122ae4e729eec4c511ee05f40bd83a127b7211431353d387be08849df8236a7971dcc5a68cff112a4e7c11d93bf822e2fe408a539f9a0e210438b5151832e1af41024fa7937645446ed4d27937623ac4d78def127210a47d3865898eb003c0e083de982f123c0678c229347045411b4473804601ac21a847312b6268c3998737048a305c55784891a4d305e6148b2301860344294877318a2175a4d1c76f16a628446918c170a1e13144d14c178a0e12245578c290192033c1b589a3875e18cc653495b89921ce43b78b4916a62d1c6278a671a46331c2878489155e37645248c291772030c064820b01a2095c2ed81b70d1a266c4cb880d12b624ca239d3cf08e631fc1018197032619643b98b5314ce348c4d184c91c16143c092863302fa060c08a83af09464efa4d1cd23138618cc67c8757227205f40c1861b022a08bc1d786f30dda39b4713890b095a268a239d3cf03524f2c60b93d3040a1af43b9865916a6299c63a927700120194031805d27b2094c25b84c508e64e7a9ecc72f0c663ce263ac3dd085223ac0e08ef318ea1ba43728cb498eb08cc63a8f870de232d29e9c1a9182e4f2c9e78197032a07b49ec88eb27a63c0495c53d9a79e065c32c86cf032a06a460b93cb277a0f7c02e8483128e37645dc93d100463294405893527b205f4453817aa7b303b408a84ad109a0d149ebc96d27ab2a545e153d392421fac46853d19e0225e29e7c6b1040608149e6c1c3038a4ef29e5cc17138524c64078930a7932d4c3b953c78e6e1dc29e2c0c118494f0e39c8cf8a78330844138872a77f04c461153bd832a064c9ddc3df001e120c05f8c22a7731bec4db8cbca76f1b4432e8650a6771d8499d53b5903a16ac8b58312a7671bf432853b1937a45429d7cf1703fd4eb63178a34a7570e8c691816902ca49ec038807d2753049c6ad53a7960209ba9d2c4c91ce94e8e4de8c7ca743310c8fa86c0a73f23dc1d78b5aa73b08dc11d897b0dee42f29cdc9b124da23d22a5c7570bfe1d7468386590a9617aa758ceb111294e661a69397936643ca9cac4e927270e9428f539190b6055a9c2c4e70756147a2c2c15704e50dde45688fe84d31bdc4bb42238446139c4ec852106ee09a41d287230b0a4e14211938f89020ff44be538d8ea609d29c2c22309ce0e063a983808b0b139c6fe829b84324e32111c22304d20e941d583770b0a139c14d85211bfa08649c2938d846a4b0e0f592c2a70b086439487170cb206fc961c1571d25)) (q (ReplayFast.packedGroup 6 0x32fc5a589b50c66213466392d30f2a24944b388b1280a135ca03c85d1c9550160a48877030606045ad80591de54ff61e193fb8c6646b2969d2d318ad46b68d6906b8302040c83551ad827a44e408791aca4a3150c4b6925112e14b961e18641096e30c42b983c30a4a4ff4972885127f54b961e18525086a008c2b992e51862264ca00c7691b1e2d1c5a58cc7136a4c9472553fd883e0f0c9fe83db08d60ff42818e910f321e6c60d8c45100a19129fec3df093225d44bc86750f5e233a972c6fb0e0e25e4292897d0c8212641fe841f1bfa120460f4c318c660f0c6184ab98df625f24c9c3c30e724f0c4e593fa8813264c2b983c3157223542044ab993260f0c204857300462ae45a38ba114be0f0c4eb92e50a492ae64c98cc71572275c9f88bcf90be4aca55cc0230e0e1da4663899307862d346f286331572266c42f87bf0292060c035857d01592ae631983c3096e135c0a4887720d20e5c06d906a932715cc1e18023179e275c4e587070e721db45a38b4b136a331c46a899310a24acc43b49938c66331c46a88fd120a22cc4588455088235e46318ab91562264c4cb885f096e05248a1839710562fba55cc1af0aae2ae25e7c3c3179e4f0c9fdc63318892f3e2b98bcf00461c1c1e193fd27f61dcc5a68de5280a1f0c2be808b280150162b98bcf07864ff476c8455280318cc78953fd80461c1c39c88d50eda2d2c4da89050c6611545f053fb8c8a45e25e7c57307862f3a76cced90ee12f3e3198be1188a11544288cf910ee361426b88d50f5e2f3c4918974a7f314ac2bf53ef908e20d43ca4573878615ca9f6c0f102c14f6e0978166a277340c2d94d69899e2aba2b9c633235511ce1dc84099396369a0e0c06b0116020c03b808905ae11cc0e085730812008c4eb83c313962774383843f089635a43b48b491e464f6c319808900d644ec0c1810f11ed4f6e0118dc120f718cc8174dc1909a4fe26b4c7390c6628ce0a38182881315cc0e0847305aa0b5c044807701063704519907b076e4f6c5bf8b8916fa3c8c65f8a11198e10244e089c7108610fc22593f90c4d102642d84091ad2112c5b0836d06de13346ff8d5b01824fbc3134d6990b610244e993ed108635a419e836d06de0f8c24280c1184535a65b0830527ee21c43838d68a0f710d4035808b01120b542398a3327f605ec28e8125096e421c42d8d7309ca41ea9fdc089022a03b45198dc10ae6070423982d505ae022403b808327b62dfc5c48b7d1e46284466393ed087e112c5b0811727df211419f53ed93a6271c421885b08120cfc1a283e316c1417e0a4817a946710d4035808b011211cc16b81c10ae6370451992de828323dc0a0905ea5bf0eac08a851d02f6281c27088f702824fb2519c3ab00d610d43138845029222540bd8b7f16fa2e1c0768ef31e46331c671833f14660c0428e84b709d2138426d873907be3b9c03187fb10a215143b4899913361e7c38387030dfa206c72489d29b830224239806b1b820eac0a481829b83022c04484731e0615cc0e0808b011211cc16b8077010601ac21a8dc11382271c421843f089622545bf8f2327f2045c0be91390326081463f823b0d2e16ca6e0c5730382022423982d500ee020c035885b11262dfc5c48b7d1e46284466384091b82274c2258b6106da0dbc266812507ae05f456780ed09664b7a6e0c08300ee022416a81c10ae6216c4498b8914222df4663840916fe32fc79182d71086278c9f783e327ee0cf41a287071b814fbe23982d70116116c9f78ac1094e2aa2204c409081e4fea83dc1472272050c82fc19924ed1b5689e860d0a9a17b22b9c089086a1b54045806b0ae6045c0be81172272064c1028c7f0d2e2c9e683823a8ae7022423984350a4a0edc1d5905f03820b5416b807701062114290907b0e0e22545bf8b811e46313c65f93f727f2101c20793fd01da0cfc2ef8305060e14ac2b98c29187a44b45934f079e0e3bca83dc473086a022c044905f0daa14941db83ab0a4212dc42281c105ae01dc041806b20f631fc77381931ae63e9489c885b0e7205f444a80ed16fe2df47918cc7068a0cfc4cd83e3081e2d8283dc4292802040c77981bb03863c04a028205046a125c11383df20f6195436388c2a80b3c040ca83df280712644bc540182fa2c4402e913927db064c93b46d5811211cc21a86d50756149236ac435011211cc04586d527da417c0e0806b0c4e1484292842902ee4ff49ff8d731f4a0f7c39c8497277208da9ffc19517ca081434b8f00a7fb12dc42281c10116022423982d505ae01dc04184350e0e22545bf8b8916fa3c8c65f8a11198e4fdc9fc840f047a216c9fdce1d13360db4065873927e508f62758d73032a08f45f253f996c20cf419f84a701e6308a9fbc3e907c625c26e0c3051b814fd62908be51ae51b5682f81c10116022423982d500ee020c035843518fe14941d583b70a4212dc9ed8b8916fa2e1c5088cc719c606546b98fa510b61ce41b9836d0ed226640658303060e1b546148627176e1c1c49953f3800e289c09a53dba7b62252660ccc11129421e1b98daf9b5e224a82fc08908e610d41e185248383022c23982d500d610d40e082030d8610fc225808b00d6022463f82030c62022c82f808b1cde022403b808313c21e043bb89d9139a421c42193f3075614646cf8b6110b6) (ReplayFast.packedGroup 6 0x2ab4299872f0e724f0c6f785ff11a61c1c3ef84551db517fe1d68875188a2ab47c8851f1c52120421284211bde17fc6b54e29994a4ea49d14533875a008c71185329be3075c01189d713961ce46f842f781c20eb40eb802300d6021455689d713961c1c39c876f16a6299c71441b381c20eb40eb802303660bdc4eb8a5f16a6299c6f8806b010a38a682980ed01f20d4c18a8dfd0a3a12dc2708ed29be31c1c6ef42f781c20eb455681d7010a34cc0d9c3ad0e5e1ce49e189cb09d231146f787df0f66488c31540e183ae008c0d980ed01e203e41dc92d306ae09e40708df1010e0bdc9ed8a311a5e2b9c4f88b4d1aee1dac399857f05ba0a9c63942f7836603b40eb802301f20ee41ab92d3189238a439c876b16a6075c01181b301f24b4c0708df1077203b41ab8c491c521ce43b58b47198e2d346f280871b06135c1a980f101ee3a2c5338f5b04ae427469081ab03ce30a47b989dd089a0bdc5574f738046316c6bc857f101620a4294852b26360fda714c9cb1ae60bd428f4df183ae008c0d980f9077237c44e58c469be303840eb8c2716a60e8c6318b77810a4f6a555c6410a4a107c71440e183ae008c0d980f908e6135c39c80ed07720d4c969876b16a60e8c5338f731eb6095c4eb89dd040e06a411b81b5113a18ac07687390ed62d4c5338f5b040e08dc11881970e5a1b9c681920b169a37947d6913b08ee080c0358dfb01c23ae430f4a379be205820d9ca370366008c38181d715433f946164a37a36a1cdc550876b03ae28dc5a94aa18d02272c0eb80230df61c1c823897912fa059449c89371462196466a88c1119635cc62080871cfa10d422a830d877e147a0d9c1d70366319418681d70a672c840b0430d8366075c01187331d1219445918aa118b614cc0438d7902c2202c5168a311a5e34344f889b50afa15fc295852d187a38843df855b0f86356c18683751bb211344824375835a13442208aaa861b132c18683749543290c57c8023010a4f6c5168a311a1a335457389f110c22a846ec8b7708aa353c2be857f1fd614b40ef81ab1ab615843df8c6696ef079c0c8802105c12a8622481e707e20b82430c43d205506ce8da89cb03ae008c2398523185a28bc5168d2f1e4636746868b4d2142424c399865110c2376426881b290c3148c23989cb00460f8470f8d73266a33ea0d9d1b5208e008c0eb89cb08e630b45168d9d1a5e2d3484987331d122ddc5778d0d145e313c29182a506e60dac18283071ade3f0c430824f0bae1e3c0d9840d18e62a8429c50479396008c37d870712f24ec496d9183127235cc0ca90470469424e3b586fb0e0e424c8c150a187aa0f4c26593fb04aa095c10690a0a7f7132c181836b06e21f041e983d500461ccc74490a116ee093c430848910720d02291c9cb077e148a9dac521032a35ca9d4c8eb11d23c047d34d6f819e123c6b752e584fe212c19f52d387720b3a8dac1d7235b41640b25099859e1dba6b4c4d51ad1419e09593a89ef73f8c4fc876e9e271fac14e84049c5312542814c318926310258fc52d0afd2b0618b834e932704ac4c0c07102c123ee1fb834e902b034c9da45dd8ac214ac2bc4533877e1ce43158f12892726cc1cb441d87f20ff41a7835712ea036c7c44409905225421fbc97512f210043db8e2887cf081410180d7006246d20edd0f10ca1075e2b98c311326008c97289d70e0e1da45a38b4b198e26d41fb84b7102a26644938925238a107497289d71862008c1e189930ae61c1c3b48b47198e0fdc25b8815133224a424988d7124e3aa44928b4b136a2d346f28b5314ce2d2465f8c4f0812076c8d6844d1ef60f5c6ec8a57159e4fbc3ca92510a662c7c2588669066a075c2ee825304ae033410a41db9332008c32283e71562115c294857f03b619a21f3ccbf07ce0f8c2a1940b1c95115e4948ab1155214a4560857f0382115a40ac49307ee12dc0118573132630c497289d70e0e0f0c3b48b49197e2d1c6638981102a23ec42681151e170d5c1a986331d3d20562498c3107ee12dc01185731326102497289d70e0e0f0c3b48b49169626d45a38cc7169a37945a98a67189e3c2c4838633280a46b4833883510ba20542ed814901da0602833c8af1302235c84c8ebf187a083457d8ac904a609545f980cd035614b46144f0b9166241a249c41d07ee12dc01189930ae630c497289d70e0e1da45a589b5168e331c204899b132e204c4948f0b0f2a3764859841d18624b944eb899300460f0c2b987070ed22d1c66383f7096e265c49484091336204c5a589b51e161e546ec844d27f5107697280230786264c2b98c3113ae1c1c3b48b4b136a236483388a323590fde0118573132630c497289d70e0e0f0c3b48b47198e2d4c533851d086a4ff41fb81ad11b2135420e825713360a8c092836710a22d6a1fbd3fd0786008c2b98993081230c497289d70e0e1da45a48cbf0a3a10d45a589b5168e331c5a992d30a864944426883527de04541ab835304f20c042498929124e25546ec890107ee0624724449392d622cc6ec84cf0926265c1068ebea5a70f0c97292d3022a0d5c1a988a31d3d502e29486689d3f06140c08055005a3a7a969d2e513ae129c2578dd925a550260c18181012e3bcaa02d1091de6025c0a18182a5a715cc4c9840918624b944eb80230e0e0f0c3b48b471692))) (q (q (ReplayFast.packedGroup 6 0x3e0417b431d8046038474c82ed15c204ac09389f118e63f8a17bc23f1da61cbc17b8ca50fd6002c1a98357236e3e2418e829517ba0f7a769c01101c21dc45a98a671a463d64288850f1d3210d421b84431be23b4c833812f1bfe128c08d8f5b98de46da7acc77116a6348c8d880e09da703840118ed304a90bde17b8d9d168e309a76dc7b71f15204e409893285ef008c07080110e720bdc7058ed32376144421a844f1be13b4e3b88b530746348c75385110a1e10dc22184891bfd3a9e0b2816701e201bc6ad42f79d020bda752c7030edd3a0639c80e11c533a0474c42f785ee1ce40708c2700222d4c5a38d23198e14442878435086e110c6f89067173637fc244848b04a6265c3468ca09be3064c005800919563bcc93b823b04620f746b5c6eb044d339e779817c85ef038422782f698bb04541a9469f815a159c2b193311de61a7a51bd13902f908fe0708a37047e26f45f4c4c916ab46ec74c423f8046218c11f8be90c664f0c39780e116aa12b41dd8a3713ce008c8c28e99029212dc9ec8b5b072e186c5b787dd059603a44d9842f1ec216f25f4c23f01c22d5425683bb022a12ac51b89e700461c1c2288be90c9e1dbc5a98b4b150e348c4da8e9906ae241413c918f0f8a0b6a5f4c23f01c22d5425683bb022a129425580230e0e28dc228876f16a62d2c5438d23136a461474c84c1155e2aa4992835714e62414591827911b60b6c170804505692d5601180e1146e11444318512946f008c4e789c30e0e1ce467389c301c213244e7823f0a22143c22784ad12ff0eec83d495b9efa32aa11fc0e1004608fc4e789c30e0e132439c876f16a60e8c5338d230366144428784370886113c2528dff20ce382c6ef806f12b508fe0708451047e26f44aac4c905ef46ec288423f81c21144011823f05ee0934288886395ca211e671904a85ef008c17b85ff96a6412a192c4ab155d0bde01180e10746348c0d9816502ce3a6472c80f100de130425d84ab184508fe011870701c21dbc5a983a31a463a6472c84c1097612ac5578dff0366419c6ef816500de075e0788c28836701ec07b816881c3008c0eb80e1025e0eb443b81b3047e12dc2748f910e720bdc3158c412356311440589d70a2e06d452f8b5314ce17fc3cd819517ca08d419287df840e381c7ac82528bff008c383845528023b646c787bd2262218a17bc1d701c204bc11f84db03660eb417b87990f3617fc40290048bff0bdc40581d701c204bc11f84e90e7206cc01189d70fbe1c1c2958f7a85ef075c070812f047e13a439c84b70366049c095802305ee1c1c52f8b47198e17fc4ee905d1ef614ac29687df1852249453c8a3720ea265a2ffc02303ae0384097823f09d21ce417b8a5f169a37945a98e8b036602247c883e1075a2ab46528fe308aa17fa2e1ca3f1fd50bde0eb80e1025e08fc7c884db09d206cc1d689d71d222ab445688c3184e11545f4423f8366075c070812f10ee0eb4092802316b60e5c11f89d7188a147c31587d1084215c4165897d12ea003403387171e021274414897f0b7a1d7430f423f83ae038409783ad10ee04941cb81b3024e04ac011870705ee20d4423884d1366310404487df155a147c652843520962d4c5a68b4716963a2c6f289b503ca39f47f18907047e092463985c312aa2af23efc1b303ae0224011870701c2049c09589cb13ba1ce43b78b4d168e2d2c6f28cc7136a3dec2be85b50a5214b46148c3d1ad21efc72542f783ae03840978877075a04945ad82a3072e06cc01182f713661f7c4e589dd188228de38387390ede2d2c4da8b53150e049c09580891ef614ac2968c2914da16d414582dc8fbf075c070812f075a21dc092839705ee26cc011870716b606cc5568c470a3e02143e88ca5086a108440284810ee61ecc1f08b531c463a2c73085ff83ce14b47f59067147d0bde0eb80e1025e0eb443b8125072e0c040d981270256008c07c82f7155a02148228a2f14623c8c66a8861067e0d0425392ca85ef06cc0eb802301f2038409783ad10ee04941cb89cb20ba451c5aa8c408367075c070812f10ee049401181b30e720bdc4eb8a5f16922d4c5a68c4f0746379401189d70e0e14cc43b83ad18c635e445185ff17de412430c914300ca01ac0438ee91f2117fe2d0882b0bb60e5c4268ef11f210bde070812503ae04bc43b81b30e720eb4093812b00462ab462e8c5b0c5635e4613808710162d345a38b4b1bca331c4da857d0afe14ac2968c29187a23543df899b120a11346b441b3875a272c2748b5b05d6147a070c0e103660bdc4eb8c5b15b617fc27488750fc63a949cd45ff81c20eb40d982f713ae2ab40eb85330bfe309a17bc0e103660eb417b8f910fbe11dc28e47df80461c1c0eb80e1036614cc63180871d4e1dca2ffcb53074645d2299c3ad004603b407c8f6285ef06cc23580e1075a17fc28f89cb0e72008c0eb82f70e0e14ca2ffc02303ae03840d982f70e0e13a439c85339fde377a17bc0e1075a06cc62d846b00460654291851d0e72297c25b8b5314ce095412b8207035208d47748e2f227632320d9c2f701c20eb46f8852503ae008c07083ad036614cc71181611a5e2d345188cd51be22ab41f0843507fa309c73e81e7209625f44ba86fb126e1dac6208733146e14a46ac8fea8a6706cc07083ad03ae008c7c882f71be2) (ReplayFast.packedGroup 6 0x3b411b45f585861cac076867b0f6a17c47d98f8912fa25ec41386f312a2267c2fd85f50b623b2c11b4fb381da1cac3da85f10cf60d5407487b9046d3e2620087b7119e27b432a823901ce089a3dcc6f5044d1ed6161872b01da1ee43da8fb48f731cac0768f8906aa3ecc3dc4f898e5625ec33d80ed046e244e0728f868cf703b4395823705861cac076849f093625ec1aa85518f6e3ed2161c72b01da528416185510cf6244c4bd47658016039ca4d467b81da5284161855113a21cac8ab928d0f36209c49e88211f1217c4329867b0eca08e47c3800d01be15bc30f528d81da34ec11b515781da17de395849f046d15463958df518ee25e44be88c11f1215442fb90f29f13209c41485f10f720d522fbc49d093e0d54a4e82388aa31cac4be89791a76254411c86f30be200e48ab42c38aa21cac0768fa7275226ec1ec8c7712f225f449b893911821e7432c913f0bee13bc44082c31bde24642fcc69d086517de1e6835706a60a7c0058f888aa3528439580ed0076274c6fa897912464a34097855125b64ea46b9808702ce28c44f8857f0a4e17cc2f885f70bf237ba2a8c7390aa2216ca51528d873e3e4494654a393322e0c5e854a18e56527e0768b8c8aa312dc26b85508b2317bc2c885f0a93b00dc14f549ba2ae17c2a4cc6232453271491454978f321e6c4014b5f8e3e27445af85eea92b1114289549399ba224250ac871142a0242a48c4ef0725523e31a8060a15318d48548d7518261e12a46c4bb098237faa45c893112a20ec89654898882113455754878356095aa42cbc3290733fc448548191624874894547f86e20dcc1888a89165a0ac44fb547d80da356aa3dc6811d5551e64758cb51bde20846484f7585460bfa01dc71f13b23dd401d54778a8217aa6c6c6351b1951d65ce88e4a8e718d401190fb00c151c64178853111951be57389b505be41d447f546d8f2a51ae42b8892a8d31504053859ea8cf0a2c5378794a8cb0a54007546395963aec534943ca8c320bc6af545f90fa401aa23cea911fd00eea23803a8aa30e7c946403b8aa200ea962d2c5049d51763fa913ca8b72dac0b3545980e24402a2bc49506a551561cf8477051a514e7c8851ca8a30ec41a9544f86d60dcc40b8310a89b0e7c1a9544b8f520a2aa24c02310b6273485545518e3e27644be8979093a0f7c20088cb11920d5c1cf8f89001603a42f785f10aa218d27bac97d12f200ec7c4800b01d217bc2f886350f6a3dd201dc9d90e3e25f41a9835500760ec2a23c39f0e3e27641ab897d15b600ee7b3803b0c4617caa22c5ed0a7e44f2985c82f2615510e417888aa8830e7415c8f6884a309542098250a87f0a3c17f838987120d32a1ec2df05ba0f94145543ba25a441c9ed543990762252a1bc4430a2550d630c934f26ad50ce6f587e4a86304ac0378ddea85f143ca16cb8315c550ae0978884a85301bc0b354278fe244f28a0c71312fa25e44609140a84b2044188542390a250867938022a83f1f1c0298e02a83b24ec1ef541b9d122c8c5778d5b173a14ec2ad87a717e9300e518819b93e215f20acc7390e5e50642d685b10b5e506c5e58e070fd2056460185670ac61594007865903361e72601c6210c3a167c0aa8c02a8371cbca0c85af0e72008ca0d912716862de2a0dc739004615943ce87f516861f92a0cc6210c2a505e2b18d070bdd056601185ad0b6216bc70387e502b2159c2b18565001e1964400819b83360a620acc5b11c0e16b45e585af0c4218745d8859f02b2196429f81c30f3a23bc35252b587623122927c37306e20a941538c17249e4ad4127541589d2504e1cf8640a82321d46378c44a81f114422786c2a61f20fc987540d8eaa1e1a874c7d1100518e6089863921d1502e34287bd1b9d5006035857d13fd4ff639c8884a7c709cc13a821b27c54fee12e93d99e0208d24c1cba91786260c47e53d79252129c9eb8fe89d1b186c30e85bb1d194f0e8cb861b0c3a16dc9d8c5630cb13e4e00685671f254e8e0f493aea63f1c1c42685dea61b02b451952d39de60602761c1531d854aee0a68ed0a55f07a411851318e8a1c443c2454791ae1a1c4cd42998a8e0a6401e4613876a35c2307c60f0c2644c2911c44f0a2506860048f811e0208dc11d821b03421962906c453010a47fc97d92ef1c8a14d420991b5895248328d5c0851c8945d62298510a26309bc2148272a1430efc91c50938012028c7798b10a0f733b474c505384b608c2824cfdf03e61482823c35f0a1d14161e08504a00b13149864fef9f5a1e1438886589f5b1c743c24f95a55e16aa7c5c71125753dee37986ed135e23d205dc0f901753dce37a82389ec73e5430e4f6181e2308a7acc5650c392f764da8ae085ef3b4c39b87330022038401182f701f23d642888ae315ca34bc671816520ce2f727acc02305ee03e476987370e66038421b845108863d6498f8d4e9eb3008c07c801101c2128c6ff8aaf20ce2c8c0b287031fc90bde76980e105ee113c042851115c22b8c66a8d2f063b0794124816685ef008c76987370e66004407082f718de04bc18e851115c62b946978ce31d4e2f7674487030ee50c76097802301c210dc22884431a9e02249ed8a2d1a5e36746868ae30a1e0c7432887031a690c765258dd90912121c1278d95036d0bde76987370e66002411f8c47063a)) (q (ReplayFast.packedGroup 6 0x2ee07c884d095a02ec1a0834500de01ec182827f26223c7a8e9c04518c545ae2b38563039944065bb8d63889e358a1cac0f9095a0e526d7c9e11fe92f3e37d87211082176a599c203040a065c0c986590386003a532c477254a080c10281c32179288646b873d1335267646c840b1209011626b812f10b601146d745f78e4218d43608bb10a8f3ee43c2449193b23fd2157c83f111907368988101a17a4cc2022c491039a267442d812f0a8e0c0c0229459112621c45c48a21074604040b240458a8e121c24783d3055e12440e6899d11e6216c26b812f008a17dc5be8add111a143c69b8b328bef135c6ce8d0d04aa1cf492740458d8204bc646804527b628b46978d9d15c6093c28781a908ee080a022ca15008a010c962454790b6135c0979087055e124416a899d10b6135c0979101008a27dc0038a57148a224c5c48b7d14ce331c7cb854723a5112e0cb820485630a9c1528ebb1852356c6ff8a8d08960ac418842af89220b544ce885b14ca0c1c2fb82af010a115475d82b19b6e20fc5738b8111190abe2fb8a65060e0c0c24882d510b6135c09782af00da013c1588bcf14b645ac5c48a671f2f093c7cb8256a2d70abc42d9459007e29940e688f3111a210c38f8b0320fd2f3ea448c3d107e22345c483a31d16299c8b5815e855f17dc53283070606216c16a8491133a30a4a4482af1852432461e88d9107e22349948b80855f17dc532830706060b5442d878f0f8a2f3c42182af111a33fc5d44bcfa9122edc42d84d7279e331c5e789950e7624ca9e7cba1120929965328d0d16fa3cea532c491133a23cc0e6812f09ae216c1b994511d5a29949e78164a8a32e1c79d53cf81da1c848208237009e4f36103824ea77f2b8c67f8f3aa2d7093c69081dca1672a8c7568164855f522461e82af0f8a42cc5574eb38e3e27644be4491825e031442d8eb2839b216c0978eb305aa2674479885b09ae04bc07880f922d607344488b8916fa0e8c5338a11198e4f6c1b98045185227dc0038a8d14ae29141b893bf07aa124424789951332093c34281b6a77f0c4440d899513321a1420c873b036e0854127528d8a1e144493f848707c62aba0e6c0f910821c8c0e6516b85aa216c26b812f1b5e45aca1691749b5f36bc1b8516b860203e4076885b1e8e2ddca2842d585aa3cec5c483a316ee4f6c0438c36a153021461b4fbb8c461e22664ce210afa2c7457b856092a716bc2f4479391823ee2177c3d9033a33d216ac99d11e6216c26b812f1f7645ac17787210e22210432c889117120e8c5088d2306e60b540b3850f0a2201ac02284ab086a102c9e742d585aa065426b812f10b623cc17787211f7621044488b8914220dc45be8cc707462dfc627916b0e22196437d86c3133a21f423d895311a2148428188d30d46120c4cd899504061cec40d806b1fea058c07c80f1134251fc29585d485ab23cc17787211f76216c420889117120e8c097816510b604bc26b88f305de1c847dd884111222e24508837316fa331c6918a67074645ac388865901da03e40788231040e33240b3850f0a22093c02284ab094a0b542058792999321f423d8cc90a42125c28142ef91e61b0c26b812f05de08ec07690a885df135c4798fbb22d61b0c4ce885b032a0bbc43e847b0f0e2344290869b08564f32177d28d05de4bae42184ad292639b2946c193032a04bc56e8a2d0a2205949ed843501da01ac101823718ea19641be81c307be087400742ef825e3674686837106e60c04177889117120e8c691816527b6144428780c5008a0f8c20584a518450bbe0978841024208dc1a98355040e0f34177824f05e24baa8b5c71d032e12340cb871d0d8604bc854515787920bea854c23b046a081c06c81ff086a11ec2888add15c63674697824f02be06a40358eb49f7723cc7dac6c30e4627443c387450e9619640cb8c9b0a9e00d411d454f8e463eec7fa86230e8a1d2c32c81970a9e326a7d9c891277e177a7cbc73b042938d671a82b291571e147dc865b0d6622ac7254d3ba9062f4269bc721108604848544b438816105c0ee49a1903a0c448b585aa933b216c4ce499f8d1a06da4cecf4712a304bc0b2801327b502f606280cf017a0592479c85b118f1ce479345f790b6135c09790868beb34dc12b450193a2231c27a43798936039411342e3912a20f489641cd86f209e416180ed046e08ec1ff867b006e25f44bd849f12263e1c37b83df06a6037c28081cd034e19640e282e3053e1e6469d89c1133e268422883cd07360a8c16d8a8515ce338c5c085f4839b127c7c3800d07fe0f7c01b8653032e0734171829f0f3234ec5a142e387620bbc17189eb133a26842194501893e3e1c00683ff07be1bdc01b89d9137e34ec3cc879b053e0bbc1ce82f105c614041be8653032e0734479843286fb069c32c8e6f12a10de616180ed1c460d542fd849b122603944bc897b044e22b4378823b13da1e64196839f073a0df41bc84510bee26fc2648e9915c23e264da90de8bef27ac4dc88d30bee23fa765ce07040517de5d48bab19fe338c2fac8950ba61dca2a8c453010e3af2161c0ed0e560b0c2fa85511f2e0d522a8c72b0bee15444bd47b591ea26e233dc7b713d917d62fa872b01da19ec3da822701ce16424a8c1c50405100620088ce8f6b17d439580ed0dea164233dc72b0bf7) (ReplayFast.packedGroup 6 0x3e4044802702d234bc57188770c5e02ec4b59175089e14242568723017b18bc4be88c1122e3ee43c140bb875a3112013c12f09ae011401180bb000202240b38fdd145e28b45188f231a1a335457389f1019e02f407c81d5004e0a9416f843d036d075601184d707a60c0c70d8d9506d6217442f92e5187a28044b5857f19923fac0d781de804f011405d800101123f74011812f09ae033c05e80f902ce28c45738a2f1e46009c1828da510ba217c97289fd03aa427c6ff4027808a02ec00080891fba18bc011812f09ae033c05e80f902ce28b46868a2f189e009c397873d0e7608241ba82830bae1bec3c44209804e1cec39e872f008a02ec00080891fba18bc011812f09ae033c05e8167146227c45168d0d0b4208242bf82838a5a14a478f8b230dc10826011879f0a5636149a08578804f011405d800101123f74011812f09ae033c05e80f902ce28c45738a2d1b3a28bc6278f2304aa009c42e885f257e075413f884b06ea3e5419f41d593fa37fc224896a804f135c09780bb00020224022802302ce28b46ce825704aa3f7406780bd01f228c46868a2f189e36941b9830705523e541ba8f1f004e06de09784d7008a02ec00080891fba25ac067c9db05da278205ec0bb000202240228fdd12d602ec0008089008a008c0978167146227c405e873d0e76082c0db80bd0e761cf402280bb00020224011812f02ce28c44f88a2d1a1a135c0678373054e29d20dbc0bd0e761cf405d800101120114011812f02ce28c44f88ae7145a343426b820b019e36941b98c67061e0aa461e81b71c3a2aba067c045017600040448023025e059c51889f110ba217c9fc8c3c817b02ec0008089008a008c0978167146227c45738a2d1b3a28bc62784d704aa095c0d681ab035e02f442e885f004e062c0788209019e2abc61e81b788920a041704027835e06ac4f8808901ee14b40678c3d05060754013418b9852280c61e8afd0bb902f626b812f0176000404480450046059c5168d9d04ae06bc0d581ad04aa28c44f88cd5145e313c6d289f3091e02f40c586d7036e033c2ed8a8d284906de04480f71a42305c22481e68317095405e848f04ae06bc0d5820b18e62a3418888110bb203dc6b640bd891e1b7c4d0400181760004038807d008a008c26b812f017a038439c818b036e2d4c1d18a671a46059412a82570a2203c424483e3081a308a0dbcc270179062e011850f1cf22b9407c8ce3076a426205ec0bb000201c4043807d008a008c26b812f036e227c05e873d0e7625ac4ed89d5095a12942558b25031605940788d5b153629647cb418b945e34bc5719297155e2804591818b0a521c2433440bd808a02ec0008087036e227c038807d0046135c097896b13b6275425684a509562c9412b8a9b017a03c44f9816510be28b46978d0d15c60dac94b8e34953730a45468aaf082e4a5c54d944e964b298c6ce8d2f15ba059494b8f6093e704bc05e80f121660dc20dbc0bb0002021c02281b712d718bc83041b7817601c4043807d008a008c26b812f13b627544f08e790a1e03c407c8adf15ba356c65f8d9d1a1a331c0db873d0e763a2438488b10a8625c44b58835130a24a4a3f41b79ab629645238c29151a135c12a825713e6513c10a84170c9e06da4f9c3d507a63db244fc9e1077e423a370c85d26310e561b9885d0b550dd6295884b0bb10d761df8f08800301140008c5a850f11142548508819f033c105d0731645033e10586d70dbe30a429685d6800304bc00087391a65000606780010dc2217c42e8045017604bc0b38d2f15c6135c31789f30046059c6978ae3074627544f085110a1e49fc1ca8447094a37646ff879527de29ac29588af050e2c92067c045025e059c6978ae3145a34346ce84d706ba0dac1ba889f017a0c1406787390e7a384c127921513c1227e1ae812f008a008c05d8167146227c444f873d0e7629d6639857e913f0dd409784d7008a059c5168d0d06d61b8442e8d2f15c6367412a8d33091e18bc44f89f3a0c245d45f0489f804627544f08511072a111c71e4375808a04bc0b38d2f15c623641ba889f1a6618bc830929713c1227e39c862f252e493a1aec6e110be011401180bb025e059c51889f1145a367426b835d13e60f5420b928d1f2e03dc44f49f3963e43221aec35d10be21740228023017604bc0b38a3113e228b46ce84d701e227cc9468a7505661cf45398257163a1a2c2958574a51b01140978167145a367426b84170816095c39c862f1c8a493e4f08be1877e2f824f9c5a5041627ca370c045004602ec09781671a5e2b8c51889f1145a331c6868d9d09ae36941b986e1000a02f418280cf0e721cf4709824f13c2105c90ad28d22ea4a62370c6e10e7a1cec90a824f20e635ba90ac04f18e6420420b8a74a3a7093c2478f9694eb0acc539907315691b8612a8257091e29d452b82150dc2266253ac04f082e29d44fb82b30a5a42063e385789f2b123c36f881d1f2a085247dc3b9188a209441088fa9d03198c47e4e258772311a05dd1d30176011426b8e811a9d02ee0228c050046135c0978daf1fea276c4ea91d31d32114456f8add15c22b8c7918d9d1a1a26d4697921518821fb4452880b01764f6c0358085226242041a9835706f20c7c1188b3303263892840cf810212046c2b390810352017412b872f0b7d)))) (q (q (q (ReplayFast.packedGroup 6 0x45aa5fc47b0a494676313919ca01f0d1480785dea97b065c0ca929527c5463615282a9231952ee45e94b996462e42a5bcf6506a947ae256870723d552d66918b18a96710dca58c4bf0a113f0e40e8fc2a95f351c28754ad810e300c7ea54ab887237fa8eec08b0a222b84a518cd513e247740f254a99702224aa53c9bb294d3476152843d1a3a2182a53c72b12f9529649d84df1361528e0458ae115c6335457389f119fe079417082df1126225402787a5101a332290fd21f15c9528665c8770a6d71d549b5549b90ea13bc640522b8fa20bfa810d021010e01ac9159477a892086c225522ba042021c044846524554efe9df8510a0431d4c043806b2936123ca3b949d20425152a4ec1ed046951de035808729361d4ca41942503d651daa4dc753037e1aaca41c26f28ff4d445404b1596322c546918bc30a1610ec92854778ea6021c0359449091e112ca2a8193037a06ec007945907bd1f563ea856ea8db1f2c1ac5459829a16e413984990df1515663f90bf994609bc0c990be889739bc2258658a8a3064c540544f8c0209d2a24c1bf0d56080aa12c48f04694fbe44993cf99ba14429d0c7af119948be1028203033248ba787c723262e4d047878beaa68313cc13a8273037a48aa998c43b25514c6694e80f51ab54a760b2816900824a7298bc195032e13cc988d19727c50bae39c802716a62d341d18cff271251ac9bf8c3d05d604ac8a38167096e1324037806d25af11dc5f042eb85d603d490d514794ce0e8c09581670086095a175c2eb228e05940b480010082049c962c07b1851451e01384c920b6309c5a48b53169a3c8c1d18d2319fe059493f850f2712049c25184a91bfe376454590670626005c19f883f28d90bae39c8027228e1dc41758b5309924a666919174a29b449c30d856716064b120dbc0e1036d4266095806d02c124be46a88d911ae158457b8afb000e2aa42988c3d10a624bc4cc4291851a0a447c8909885d7453461382ea969f05940b4807920cd0bae17583a509d22d3c927c9c70a3d2d3e2748001229a493c42183a50ee21cbc9fe87732096450c37d8b03251a449c31085650ac64a6447a89b9258a186c1cb85b10b5e2d3a962c621029e181ca3b800ea533188427483a51b322d6c30392f0a51b021c5b642eba29a493c1d28c1f184e1dc426f93fd0ee6412c8a186fb160608dc24d82eb0725493e6139215874a43628a6cb53074605940958127000205a403c8a03169a33fc44a8843106620fc3ca83a51126215c86c50b3867e0d041f582888f6b195c3ab87b4a133151415b508f8f2a23646ec505d9272389c37289789e231ac47884fc79f8e1962798c89501c1305e6d58d7293eb019402e861e8003305c0008523182e04bc0008f31185a3ab45c389f511262fe4a244fdd8c521e2a4facc17025e0004798847701c230b45168d2f1d5a36745a68b87278e3e5c7b687331a261dbc4e086fb13e93e5e3b98f9588ee1bec38289c10a4212dc6b981951e3208d46fd8207262e3b9a7b6cb23112a20fc7b0d12d1125344e37f8d129e6305946978b4d219e27344e083b108ee14746b9904b02424ad2775c2ff00c61f441664c179dd6305c23b83a50a3a51541c382fe9ddb3bc43f44387870e0d3a775c477182e0e9428e8dfb062e0e947758f909d7f2c7c6144e5d81c2278260bc3a5182e03844f08f08982f11dc60b8e3d89d22f8260bc3a508ee305c28e4e359bd643ca60bc3a508ee13847c88c17108a210c55689d90e7235b471a800d0572453417f8eed07fe081463f869700ba1c4c2a2897b0ff620a47c64e358e7235b40ca92769adb01ac4ac4c17874a305c55689d91aa31ce4670c89517e32fc45c34c17982e308e0358b6c982f3e445ec8beb123a278c3be878117b211dc5f084db09c23e440ca8beb1dce3c6411a92770eee01743dc8f3097c30e9428e4b259f722b0631187849537214c61e4a89873e11dca2a851d1f222fac5608dfa93e70e7c4f94a75873e1c8409089f3846e2f947c8851d1bfa126c1a949a19082420a44fc1231c0a008a40bc52109be35cc113819503fe08c2370c0f725ad17de1d2847717d6514a0e6c6c10c5207348b585f6839b1b042ee8629036e1b845328817039a05542b390fb0ff23e4a40bc6290e96158c87d87f917f51b8631486c1001600340e686530ac6167c3d88552836f27840db421d843a08c2334c39f0a39151e31485468bbb18a4898448f8e22323a104ce3b0cb1033e0678209108a03e45b581651faa41140928089112a2dfc5c38c4f19c6123c188808900d603e46e186290bba177c2ed85270b42167c8aa85670399177637d87850e963ee40e6819700120034091823a891f309c72e43118e72297a187c5d90bb6197429c4209908a03e426481d5041212a425184ad13a246ec28884371bfe22545c483a302ca06cc8334209899233820eacd471d31033e07c8027019e08fc4ed89d513c218bc22884ad109a13242848e451cf24bbc9d08adf15ba01ec03781271e4632fc66389f706820d1454481d525960c4c46c8817124a26520eac84d12520c244b689690df61c0475f87850e5e265a0dbcc051aa202ea067c02710ee033c31580bb099206dc8dd81d4836f009c43b80cf0c5602ec26480f9036e05a46978ae303ab3a646a741b7810a25aa067d05d004e21dc31780bb0992) (ReplayFast.packedGroup 6 0x33fc4da89070e5626dc62b89571162351444688551a162af49ad44d19dfa1ccc8bf86810f9a008c22a86fb0e5626dc7e984a70a3238b4491894f093e08c40c38ba71d5222bc4588241835a0a9459184d1225a09025d3c90718a6259a50fc627186605f2400c2450c4e20023e8c2450c4e1f44400cb79174e041c2f685410b0644e430c47d1848a189c8aa8a1f00c21f442f188010fd20ef42d78453234e041c0b58f3ca34f16bc3138c090bda4bcc2a0872f22723a32400c2450c4e455450f8061234e05ac40051a78c4e287c5e0c11702f9287e0b68c329003178c011824522aa20042b284550ff21f44313850302fa150431c8147029217b42cf86fb078e182c50f872b136e31546a288b1115e3f4c28c8e2d124625b45e18bc5178233fc67189b5111a1db448288550e66502a68fc1ab1a3d385629e8e150be5455631391a70c4e44223e8c62702321f4488450eb8e561ffc7e84d459dfa216c65d47d1823209142f1862707660edc22790eb22aa144c5708ae5136a338c6a287d116f2505c30c47d19866091431380231002241c2b287d10c3218742d8872f0eda1bec4af8639224a003c34e80689a8b178c31391390a8218e42f686fb1a8a2de2875c62700c205b48755155876e178c1d9844f1a92008a85ac27f067930ce122862713fe163485a4a538ac6167a526cb232259134622a81e114a2293466a8a5319fe36745708bab111a093c8c2890710b612dc26584d11bde3aa44e042458c4e091489c860d02262a8e2a085ec848b189c8e487b10fe230cc1228aa30bda16c44ff817c98c34b8c3b64aa38bc6189c08385e5012e45542cf8a1f11110916313811718c10906121824504820dcc0f08a531545472608b87cb0f3a16bc31385ed0a82165c2814c338c4e16342b385830b12041c9ae45e3a97e178c08b8d748bc752fc8e480ad0c4e008c5e594c10a7e14f432c8563267e178c61992c11c7642945d2913ca98352fc05686270b3e159c08385f2a97f02b4313871517964cfc08385e7279b159c2cf533fa392189c99f535d8bda18142cf42098a7a178410451c98c4e44e4089854126ba51a48e48bcaa6bb44e42a081130c4e181c2f6535b987a27f45918b9b26b549de5d8861d0c323d8c5e586590d3a008c5bc85b1001e159c034859f0fa214fc40051c98b5a17b2858cc7f24ee10b417f505f8742417a7b3c7071082346222dc51108b6143a366ccab0206326404f8ba5136e1b344b9c9bb27523c043588fc91ece25cc1aa831b063e0d449ae9120a0db1cbc89e8c209f9326ec4ba89211f8f24ec1a846d586a22482366c8410a97045c5d281d10c4e2fc426286cd02fa140c092813d0326152c2d68f1116663ad421a81a90a222b746ce93cd0461152e36a81930bde152c68386150d624722366c627022e32ac5b385b10d9a44f25f8c627022e0524442817d16ce32aa5d2c8f31aa20524562cac50c4e045c836817d0742024c4db8c00958b21141d0811512b605ea4cfc3a711a332640bd48879a0244aa3f3c47d22a22fac10188d10d4610c43f3888688b71294255845a8cfb10dc1528511174a0b6a22dc4371bb1096639c8bf083a311ec65e83b7077a0f0c1d581d110fa274c4e387391086135c42d8df10cfa224c5bf8b8916fa2e045c38f2314ce2a1c5088cc713e2338c8e8899b1332249c693825908b61a243b4857d0e0e01ac08b850288b749043b44259958a09640988a0304fa020c16e82e1054a0d6c22d84af0679096652e8a4b09ae38741b88305042a267c12c4d2782660a9c843467d88f637c436280ad22a218b489c817d19ce045c2b3859f0fe2154a31eccb914bd0bbe076812502f9074665e83c3076e074442188450cfa18f4177467d997a0f0c33e88f307551a6e42d8f268cfb32f41e183b703a2210c422847b294e230c7ed41d188f6074434d8f110cfa305e49c8c170a4119f665e83c30cfa28dc1d54c91884e0b1a34dccbd078611ec33e81d107560edc29084b70d361ce442d889116fa331c4cc8923277225e234dcd7311861a6a51bc73910b6528234dc921135225d233ec1d10c620bbe3618e5083a332f41e181d1112a2e1c67182ef297e3c42281c627146d0bbe65e83c303a222545be8cc705de0eac23d869b1922195428189210cfa3f1c71784290a41140e23d8502992311ec46885038a061ce47ed450391a6140c7ed469b8ca6234446988e90e72140e26b885b133507461778cbd08f61b0c0e8865311a21a8c34d820302f21e2a0e8c6c3197a11ec247878d02f205dc101915111a23f2421881d085df11ec29083d907b632f41d583c3077a11ec2818d2702f205cc0568cab05de08f48898db90e2a3c441ed8659292e23a4648894f12423084201869d1c5d0bbe23d86c30f1a1e2c3a686e505de1962693c47b1a4e1b0c1018205033a42c2693ccbd07560f641ed8503078611ec0ca8ee724ee08140e1806500ba3c447ec889516fe313ca608d27047a03b40bb85db2987168430b4d279a0e349aa60c6fb0e0e045c5f254bf8ee61bec3838d26a47f210c6704cbda97e39744e98cbd1086210408c94c1015a32ac91f8627030148fe08c816f247d53063138184a33b1c147444cbda97e21f44e3873913a639748ce906d0e0e32f2836c62720d94676a5f887d138e274c72e885b11262e1c67194c106224672a60c73914be)) (q (ReplayFast.packedGroup 6 0x45c619469b97362fcc5fa86631d110cbe3cc879b065d0abe939877082331a6c3b140ff81fe046431381171c2a05f42818a5d00460abc4db8ea8855f008c44a8b891a46143c8bf823b0072254c87940ff8232041c31380ff22fe045c11d8d0b022e008c313817d0a0629740c9803922ea2d7c6a340ff8c4e03fc287851314ba114c64c8bc081ff03fc01181190c4e2b845718ae513e233fc6718893112a4dfc3b8872f21fa34247f98859225a2bec0308627022e2d7c8658527278e2fca07fc1190c4e008c1578751245243f468486111fe612b442181172196140c262801121de440c28590c915be2b8457188af1e4626d467f8905111a1ef442a80ff0f2a0c145378289067903fe011885510b244b43ca8a2514de03fc1448344a20710d42298df0a1df111c45990c98a162f7448341198c4e04641d991029fe705241d381829a8b06ac0f24a5d828e13140a44611937e1c7c3c442af822e0aba305c85b14450abe3138d4502fa051c3139103020e05f42818011055e18447f942af824a0e9c263802310b60ecc31385ad0c1643bc3c28e6f18d6114c8ba8add15c22b8c6ce8d0d136a33fc1b98371120a0abc4ce8305060e1f143ca90c914ba013c8e950ef874e131c011885b22aa0eca7f9d1bf21de1852308c62702fa050c88183a7098e008c42d83b300c218447f9915594461c7a7f9cff30f0944a62d687450c35443e19187faa1fb041c313813d23e51b6e36d896ca1d7008c44a88930f4221648968af115f644a45f94f3da5f226d477ec68512093aa660490f29c5b2304a534e15822e351608386271a172d9c6844ccf95f630f2083c7cb020d314e29a8c3c98670ef48814b5f804626dc2f94a23908612b466f888c943f443c43e87450e1a1e22408c7b10ac2203e341868913351ec6029804d06e5183623d93d2820f045c083460985520b6a150c37306e20aa415041078c12008c08388510c4e05f43068893143e17ba3cfc149074205fa304c1070c4e045c390817d0bcb18342f74107820e30cc3a98b5e820f20443138107012a015461987b10126333c030802300b600fc03588510c12288c47c879d0f3e314c4078359098a14445708ae319aa2b9c67f888d0bca01ac0f380230c4e342c66b882f137e43f2685c3c70301203e42888850992144456e8ae115c6331c66a8ae719fe266c4cc886105be22343e2880f0e330ad450287948c13189c61986091f721c6408b85ee90231cbc4088b5f8c4e041c02d805511f230cc02b802304ea045c3908181070a1e241ac89a49023189c083805b00aa1cbc47c879d1446025461987b1012601ac629879f0e5e189c6678061004621442f2818116be0e84262851115ba2b845718d0d19aa33fc0f281e7111a09241b8881115ce335e16f82e105520fc4010946696bf008c42883c7110a1cec264851115c22b8c66a89b519fe079c446884310662d7c68890888bcb008c2f28785100e31aa629c627020e025461987b100c2314c0114ccf8c4e113c22a910e9867008c0838095007e003403588511866508c39b87390e664ff489e88930f3e2e245c08b87150e27c4671915b28021dcc32e8e8915de2be429d8561004a0aa416e4c338046018442881071866016c02b80550c4e333c3979420999f008c47c827509d60d642734c338126025401f800d00d6113c793889323ba2e245c08b871d1627c467181e503ce456ca0087730d16092c20986650da23952083c1070c4e300461986fb195b008c4288dac98a7201c8874c33820e189c3908c0097fb255c89e4abd8e5e185a511c05500b6185a50fc6fb1a51255e45f94a68f63045c3d84801912615d43e8cb05170d1ec62d6865710a2189c01185ef0df636b4444420984121bac2a0853f001e1e7441280ea8c7306a40f04607889e488c2f1ccd703cd13467458b88848b1154667888c8483206c49a411394ce094a051c3b706360d32030c627048a044c03080a3227230ca089c4d10fea1fc43d987b10f3209143138023022604645fe85ed0fa21bec2d685b1001e27fc01e86770cb2158c2cf934d0d2218740a48357076e46145728ce30eda1ce44ab411389a21ecc3d88799048a189c30381130bda16b42d889ff0fa2003c01e86770cb2158c9a6862709a21ec41228607022617b42d687b30b6227fc3e8800f007a19dc32c85630b3e1a4430e8149024a1a54340818700221bec3fa80230bc61fc422a879f0c72347c61489f7225a288c39589b701fe22345bf8b81170e3c8c4da8ce31fd2241c120876c8fa313443d886270bda16c44ff85ad048a050c2b38e150b3e32b430e41138c4e044c08385e522723cf231cc24509a21e643f885e30fea115401186070c7202fc4ff86fb0f661ec43cf8627022e341c38a872b136e17b434085632212140c0be860b0b3e0eac01e81250d2a35140c3819f1ae626e4491894f174e120c45982410eda2d4c5a68e8b19fe078444681ad0d93215442c8de6848322c422a873304823aa231cc02322fe4bcc289872f0e722b844da890511a61c54875460789a2045c5fe44d1822e20043e882450bc6189c50f81472272052400880a30a8218e403085ed0b4216b42d7860b0c0e1fa43ce8e150b3e1b2488480230df6049426883b7230a2b94671876d1dfa255e39587ff1fa51346340802308aa347c3dd86fb09a21db45a68b471696) (ReplayFast.packedGroup 6 0x2c428aac923093e1264659899899830d241a88cc108f610d482f915511262e246919111043243e47808236a2ab214442d89bb127644847808bf1212a24344d8511d90624472660ccc106920d4423d8b891a46045421a806120be444410c8231046e07e40f586770e5a1b94a415111898a1442877ccff198343bc44a4c69998225c24d6c75718411f3e49b893912761f943ce865907be43a43e781c518d226b42195103877618cc8d450ef90820182876c3bb0c8e06123d7c7af1241432e7888659211b06741025079898e216ca174f3593ba409a786c19918fd0df667f948a869304541a48193040a3c446f8821b04610d2608a913902fa0df41a48f0d170a08dc0dd8f3384364f4a786d1511df23c4465786eb28aa07b41184ef9840a080c0ca822b037606fc0de800f0cb20f7c373831b01d50df68a886c3040608140ca837d046e1c8c247877f0d46346a1bec205032a31d4599837d22210d261a4811507760b345d280611df23c347b38ec69e1b1bec68c4ef990823b1c780871712e61ac45994ec7937608dc63b8df512f20a7c49d891306a90d2608a817b227204540bd8193069231fa217cf6700c10d260c98df120a50b3662d8115059a32641d9913902f50b361a4847d19320ecc0048111051e48ac17f82a3059a10bc213842d1d8e216c7de817b123a049428f84c7210d3b1e64c847d07660a3c87981111f7a4f4c48e8943069a20944d8434988fa32641d9834902f650fc47b434988fa32641d981050222003c47b82b905fe43cc1a48deb0ff53a3e4bc897d127a4a22734c83d1cd13816173834e9baf34240828dd69a17273c4bb493fa39639443878c6a8d5b018442289d31a161ab444a8b8719c638148ec46ad9a16274c4ba8d0b0d5a138c47984e08d5b24fc5ef8827127a274c9de879b028e322c1de94970c5a4b043568ec69c0b274c55c912a9a17230c4e9854b00c2211468584b71f223e9442d873911222df45c38cc719c6266489589232685342e4e9937c98f71ce4600c85b1a764aca5f8cf0112ed2dc689e89bb1bde397c9b849a78cee101248bc52b0a5229322a5c54b1376269c46188bf118244f49d48def1ae64a5448b8569a27a37bc6108c7b126e24e449d84fb0f3a19642148568921726ec485908d1e21269e4dd8ab91e660182313d0790ba9152e030872f0a07211467041079376269c4bb4061822e018207fc44f24463364a51406180c2008c68580ff020e189c28180090a96051c9a58bf116e206040be83ab00463814397861d0aaa15f44f88b4b0ee61bec6004e05855e3c9c2aa885b1e692fc604f8b1096e3113c8ee8b7117e20abc3b8855516a64b847458a871a46079c0f282df24460fb4345804f1d1d2fc6227872f0c3a15542be8b071d162a1c69181e703ca0b7c91183ed0d0e12147274b71889e131c25c87630c3a15547ae857d160e3a2c5438d2303ce079416f922307da28963438e4e8a9b44b43828b228a9703fc5128b7117e21534228854a8a9b140c512862700c2342c004802316e22fc404f87371c0a3be45708ae315ca26d467f8ce3112a224c3b9880d0df6152c2a68905120e2bdc3de87a116393be62888a5d19cd38165b8872f0c4e041c6858503144a002c58389f11a462d2c288877314ba1bec30d861d0be630242d6854897e3342c39b872f004603fc03081070c4e022c22794a30a222974125861d03ca155491b8a5096e301846858a25004603fc6708f270ee220345a98b4d1d162a1c6f28b710116113c7ae857f03ca0b7c3d1868b035633225b8c0231a16289407f8b1b0ee22d4c691854b230a2fc22a5c0230a96342a2b4c5690d492c6e26487391dc6113c5d24a258046342c3138a2516362dc470288f302920eac0c04e0580c2189c0838503001227047028ef90eba1c4c8764ef98c4e018408380091382381407f80231a161dac5a589b5169a37940088ce1226e432c46990ef1c4e24ec77c8f0d294d3be6011890511fa11540e087a10afe4fc477c912ca1df234c4e08d7313522fd44ba88ad11f9432e4e080231bde35cc4038bf59186529a2cec75d0b392dc668580610a06289458d80230ee62d2c4da8b4d1bca33fc00880ff0c4e3464449880d17ea022c2bf857d0a4e1e8c3df8b2d16e22d7c4274bf580c2008c68588930e72270439b86271e0607449f8937f21d621644fe8b9b17e915362f98c090a4e1534902879ca19313440f34e058eae195c2d689390c2a30843ec856e96371bec58d8502944b01846858503002203fc70286fb0e0a1bfc5128b8917022e1c74589f119c64f2c045857f0afa1dc43418e8904762bbc57c81870a76077c3c781ab0ac138165128b8719c61dcc6854a258046381431383b7144a06027d8c75d0eae4a24a534f5d81160aba5b3c2a300ce0b7c30e8fb11509140e083862716ce140c86486272272060403080231a1603fc083800f1956016c7b190cb21de1d7c8cb8d071eba08ea87ec5270be53d763138f5ca1df23cc1d5844f09924772865c75d24c9432689c81070c4e43f4007805b0c392c6e3138b1a9a17189c3908d0b2272045c58dcb1b0475342e3908117020e189c0be8d0b21fa187411d805b1c2b00ac0074d0b8c4e045c39092631f713366227808b244606bc66c4bc190aa510a386c5ad0e1a17ba512d1390c4e0edc8c446118ea2184207fc0ff0c4e))) (q (q (ReplayFast.packedGroup 6 0x12841a3831b043a146c11b82310326003c0dd935f1d261b9465780551665508e0448d34843b086426e84a1068e087437d8236843b13741dc8521073e0874a11484d90a2216c7134843909a210c0115467816e015413a54438792088aa17ce0717960812a11cdfd0432180a407c75310b6276429084b7284639bc3608dc30d9e224c5c48b7d17020e8c66389f102c615fc2be8129025a42ac4078c72a8472764a10c7230f0d501635b871b0f0d4f3e4be93cf0a414ffe9d7823a861b2784186508d8cb239bc84653e7837643126e2c4b70a323e9427383ff10b6371417f53cf91963e92845c773169a33fc5a98a87010a1154845889306ce0b7a9e5d22d0ed54efe3148782a77b08d478c8348a73f3084872939d8eae4a2299ec1e103ce010c0dc51cf860612e41b84609964652ec5ce827b0c12239282ec1bf03763c047798b849ea70eec322903c9a7f12ac69f4bed99aa079a44cc62f1ffd21b61dc8c8a85030a044b548639aae0f7a140d33d18b622641dc8bed088603947a98281286e144425584b7098e4ea47e488c1117e21b46f7905d239d0a060728c5b1a9e022499e88990772110c7a9802310c64e2c652880b05014e2e25b84c70ec64ea467c8dee9ea744445718d2f1ea64f6a5f6c44301ca1b140448bed2222336c9ed4bed8046039436186b117da04945408d350e0e06825f6cf110eb21b0c35e938b16a61dcc37d821b293a4c4a44cc0e5267a316c5f6844311323c4436286c30d7a02241678d350ee604940978b530eb24e2e6918511096e4f8a5f6d027004e03846d3489981ca4cf462d844327160b3c44c84c71acd226644c8beca7172fb467c933d01ca009c9bec62f1ff52fb6072933d18b6008c6528d4f101602249be8027204e131c140c443050214441f58beca6fb4df46d380e1204d4df66528d4f01ca316c044880b267a008c14084ab257224dc8908f008503110c2898e7715c203dc0788ae705be0b841408ebaa6b708640cb8eb504624d360dd8f80a69736641ef53478f0e09cc10d8c6aa67f18bc622533d98de0f8462d8ca5267326cc7c2834f00663d92141c52b05050826104861aa49b0ec49264ceb895233aa931c14d24c54536310914c8a03230c280454f93a2153a98bd33908f50b4e4e982d28ecb03643b24ea78dc23a9a986c46d27fd460e4e09182906f20dc68a41b5836a2772838c65320e14a4626d929091f7275c47d49a1922626825e7cbcf0e4541764dd905ca20313148804f7b8cae3dea96dc7a7290134de4208d36a59b270496d4bbb995e2eea726c7612599161e2c38e4ca573270c95c52f3912a2782852c623214941b639c906c9df71a4c77d52e181f24f9a8a0c9d3228118ee269863aa4e71c5c9ce466d8c4619b2935c85b271542de2cd90b69ed30e747b4517d8c4645f28c7c4c9231d3cd62568e588c230ee479a41058c461842051c105014549960ab9316a4872704a5251298c4644a205dce5d01750f9e71983e6a40b18b4a0250938c5a424a8cfc62d26190b0e1618022a2d327348cf510d80124d1a885c6532679369e4e68da6840322141005109910a4b827cec3ad24851d2631a87489f0f188c8854f4d873e45a2761c62b1d8533de311910c943f188c50f413b874e04ea65ec62d2211244e32b939e8f73039c3dc47b7893a244a200c7b708010d2624f8f86863f12ac67b40e5869203941dd8cab020a0c7a423c217255e3a4a18fc353063e3292366c317072d10c65088a8705ba0db413c842f86020d32166c895108e2e1a10ec72f226e216c3b140e5997a10bc07283490d9a05e4655810506a5039665e83490d9a05e410e90e319560c5c18d80e5086226ec42d8893170e338c7a684fd07b20b327a6ccb30ee10b361a486cd02f20b346558105013e200e7b2835688630d2465580e506360c5c366821d197a05bc40183df1e9a3e7449088eb085610c44798e929f3b0d2465586cd02f2041404f8f9d05993d361a481f719560394082823090070d2465580e50d9a05e410e82cd015a041440181f70461200e46189210f9a49ac4014de984ea0e5c1c881bd1e9932f631886cd8692087465586cd0d8632f410f80e701be37a47178f19091e1a7435086169bd31b0c0cb822b0cb21d2c3c24cbd997a0d246558105059a481410e86cd0d86499426280ad013e08c489c86c3017e01ac0cb81e91f721e2c3c289c513a21bec247872110b61a0442088931a4e2dfc5be8b81189e331c4f88de90e7631cc2bc85d50aaa530a6f4c8410d02216c600899911a6249c3528c731bd149966558105013e04fc10b92af1c5e09bc763c1971ff11b3610e83491956041404f86cd027e085c95793131c5e09bc4b9c197232d1b361a48cbd059a2c6c6558105013e018489c8f670d9a22545c38ce324ca1cbc4b989bb18ee08dc89e80e70c351b361668cbd06922c6c6558105013e1b34763526593760d2404f91391956041404980ad0ede1bec63b8237227a039c5f75263a4c21d8c13980e71e5e1f5430b5237924e24942d54cbd876e32f48735205874241a210ec349195604141a881f5043947ce09f8e92a3933d341cb4349869247228ecc4c71ac9474e48c8974a3930eec16686332206439c8dfc23f13b533064e28ffa869333043188349123e41828d4c4c7285a142a8d3d3cf1129330608a8cc0a313131c9df515b8c5a) (ReplayFast.packedGroup 6 0x31fc3488693195605b413780e70c2d066601a8dfd270a3e941db8659033209a4655816d02e60894504826b0dde29f47174269840a100c4be41998cb200d46fe84eb0e363e943e480ad064e417463f8269033204fa193c26b0dde2a72075c4eb006a37f438d8179064e03ac13582030d22203a193c179006a37f4275871b1f4a05c432b86e9101e0814201897482e319640df8ee681d705e47d280351bfa03ac32c897d037e100c63f40eb82f205dc0b88fa509d60edc01a8dfd270a1c6c32b826904ba203c9178205080625dc379832701d5203e31687c987860edc36386ac8e3727643e4871b1ff218c44a2426998fe09bc20182688e37276401a8dfd0e364f3a3e4c75313b2251440780351bfa14847d287c9129239bc3bd8973143a097437b8a9d98fe29f62018976943b1aac3a7826e941316e407583270df125ce6fd81f1044a09ba4a4c7c913b200d46fe8e0d0f0e321c17d9448901f1f244ec80351bfa14840a6880e928b332c6438788901f099c7d280351bfa37ec63f819915011f264ec80351bfa1f243ecc4eb0a411f263ec89d9006a37f42908fa509ce1f241308945101e252420181991bee51246658055016e30124a4ccc5275906360ca818c928b03b495347d993b200d46fe86e11f4a1f2413794050fb2229e0ca8cc48fb3321c32c86f712f11f264ec81bf04ba321c3c3874f83da5092370c035265507ae13c8356806b00d426e82190c062f5c13981bf091e509411b81eb03da0f9a301cff90e9e180a32dc599027e47cc13981bf1ff2180e0cb9424806b137401a82190b3204fc8f982730376417477986e527cd1666087902289a71f3447a432989ba216c4e0893b0ec621320fdc76304e907ce4e39380831b08c47198c7e806b00d410c84dd02334f9c7418ddd1d2500d608c821909ba120c30187070dc209cc741935f035206fc0ab92bb150200440c982350b3222a421a847b006a409c0c689cb09a6022431581fa831b049442180f9090622545bf8b891e4632fc1d18a111c3e058c03780890ff20ca4250892312ce22c4457949715d62bc46b08871225a0a9496c40358c06137408c82190dc209cc0ab8a81032608d49af8e83037e4aec1188e330b3222a423d81f3086a00d428d83c9114e055c1e48a81037e06a40c68cf91b6a37bc4a38945180e1f645fd418d87920044092848309a6063432d89490cb106361e48011024a1c1c42180f900de022458988830e621cd429a8c410aaa3a240c6880b060a28745d087c9155e09fc7d4494980221c1c42180f909061b3c37486e709420c04194880b0f321e6c4348615100a1554269806f12921cd44b98a1d0ca22e845048dd892e71c1c42188b113062e8454a92e51539252603780110e0e210c07c8b1311622e846c78a9c89a7134c5d18ba69153147429083c9115206d44e5459988ee147429092a5077e19ac32c86e909420ca4412891d065e16645dd4883914e167a370c11912e6137410c86030ebe1b944418fd90cb2196c11a872f0e0e120c3b18c611e5642f421a8949204e278c53e80890dc21da49718ea294fb409c3b1862b03691b8642180f9174e29fc53e8a8517463c8c6278cc71d5a09f437085df067e0d841af85371c952e9e07c8ba69293137408c86030e5e0864372875f110608d465789730ec63f646308f2b217a10d432c86730cb603e424183c91292048c00880291d6a06a458984d317462e9e16f912f257e0b84094827f02c6413451785a716b92e8e07c8a7f150a3c8c7568e1f02c615ae87a8dfe89a70a9446c84d30ad52c4e0088707108603e403780890c56167c6208555101606341828129143a2e845898a09854a28225d0c843095e387c9ea897096271c1c4218dff1b1e1f26577904d0f91287645988af209a28246ff8aef0f9327f429c88d510be177c58b87c89413134c31d8a9f06d506364218d5b140628fc579818d141222cc4578dff0a7218ec58985de9413282415288d909a623fc50e8ba0941337fc9658a0892931c1c42180f909060f6c00580bf01ae036c74984a1124625244059157174e01bc03d8a0318522bcca4b8ba3179a527447f896711b22f1c60a93baa93b22cc45793bb09a64c6aa4bcc4f197e177c4b388af0a712e9e42187691b1e2e9c5a988b3150e520e82682dea2af03e404487691cc22d4c2968a871b6d42f628e852107922292795c4770a3a14844f183be98c3196426e847b22a24e0428e915713b925ce08c872f0c0625cc26e82190ebe1b9444193b9046925ce26e86030e0e0eb47ce81a10a3a0a8c191843508ee31040448c6105bd220e0cb81930cb2048c37780db0941180e26e821902320874301888290071d7c780460392e608761398e83037e3c0411a82370326035c09141a182ae21dc86341198432068401184dd023219044eb851d0c060874372c23704621b9468190bc843b137410c8f2a8343137408c86410a3a11ec10c81a113c61d8c30141a1843213741ee821d1d2606fc0dd8f010342520c007421d89ba046428e821908ee0f6c10e82310326200a10ec1531f01046610c84dd02323a0c9af81bf043a3e047808d969e8f3d1c700421d8432087426e81191d064d7c9f38f810462365c0cb86e90e594f9e0df8d0727cd18f6420863ca9073e0488954819f02408a18dc10d22490466397839f02320ee210ec21909ba)) (q (ReplayFast.packedGroup 6 0x2f2a156c36f077e0ab44f090268baf04b44c042ad8046039c1b78611055a175c0fb8dfb191a085c89d82348baf0ab41b783bf006a37f42eb8ee724a5175e1df8611006a37f40de83df0a3a08943708c62872b07c46518dfa855b0dbc1df80d90046039c30880f910861c1c9eb80351bfa262c0358dfb191a02fc2eb84b71f4a0f8450482ad0a523982156c7350e6214d455b8aaf16162d8c09682ad02c628bc5168c4f1a1a0e542ed4b6398e63982504c70701f2210c3b48b4916a62d1c62783a3198e177c73581630a5a14a40968c2912e7501c98d49458b7618621b7c0e701b2008c308894506de03e442193d720962d245a983a31e4606cc70f8972931708141018195115306f41ef436f86de22a24a2c36f0046039c38388a993c24df21b7c02301ce0dbc37d8707160239bc4f0821b20924c9c7d2436f81b2039c308836f13c225aa1b7c02301f2210c9eb836f0d7622a41d18a991c3e251403d8973a09605945a590f5136a262c6ff49458746058c092862b232e2514620801110d23a32454c02306de03e44218b1916a6176c3b485a10e5e18ac620858910d218521b7c0f910864f5c0448e610a5a0dbc5178a7f02c63a8c897856a86df03e442180891cc214b429593d71e46313c70f85db06de25145a987690e6222a24a2c3a3150e058c751856a915314a404487350a6a31cc557812d1d464a140b1436f81f204a418285a702c641345168d2f1a1a2d341b5836f13221da2370c65720a9184601180d901ce184407c86e10d861c1c4548c5a8dc31b847d2819513ba00d46fe86e119160efc06c8e2f040a097411881ff0166353a370c9dd0dc122a636193090d891836207899a81b300d46fe80d91f4a06543068ee71956040c35c460d837609749f440d981b200d46fe860d037e06f40dd83df1de60654118821b042e32ac865460d81b200d46fe88a918fe25cc306471b8d064be206cc0d90e3601847b380e68cb7086c5e5417198fe4cbc0cb81930cb204fc3b093e281b303640b880351bfa51dc32d40d9812625140df80d902e625262478b8481b318c404f813f195605c468a80d926f5251604f813f02e24e32454c09f129232aa0b8c8a902e205dc0bc89451f4a00d46fe819517ca36ec11249458c6205c2454c1710c6213ac073871b13c6409a0b8c8a9141200d46fe8fa502e2139c38d84eb076e01844a28f0702f928264548519125f332c24788cb9ffa1e32454c0351bfa3e948358171827232ac0b8471b8786051c319906a8baf00d45b140e7806a37f438d80e713ae274c4e082230bae232c4978945115228247738fa4962720642d54a9d819a386253ec7310dba2662504c71b01ce275c4e989c10446175c465892f128a00d46fe8c7f040619c44b986590d224d5413a49738326086c8f94949842e47ca4a2c85b108a22445c38ce3170227c45c48a11150e01ac0568cab193244bc75180bf0afe15f49fc852d0a5225142668aaf1bb230a429a855927661da24a2c7b127e63c7a497c8cb0bae039c4eb822313821c6c01a8dfd076e439c28e84b71f4a417408a81951dce3b5442d806b015a32ac64c8175017e224c5c48b81170e10c44f88ce30afe15f43b4852d0e6a507a465c0610baf175c454c1bd006a0f7c0dd81bf032a09ac78086591e2e2e14465800f114300cc97645d78bae3e941f080e7096e275c11189c110b6274c38d80351bfa06541358ee71c5e01ac5e5889317122df45c083a3150e284466389f1136a15f42bf87b10f92203c13282171bf609a4395926701da04840b18129114224bc4cd48a18f621cc439a921704fa14bc16e8ab505522bdc40842698aaa09a2407c26f195e08d23e4c2610319175e07389d704461c6c01a8dfd0bae09d474180df1fbe2a040c98fbd18fe50bc7198dfb005a08ec4548f010e560dec1aa86930c9220ac41286148de72a040a9811d17091bbe71782031f7a065c0ca800f0cb20f7c9ba8f568baf1cbc07389d70446270442d8f270e35039e01a8dfd01ce1482201c85b1b79039e7d2826b01cd0a0e6fa8fa484d7086c0ca87170469039e7d280351bfa06540cc8e2f01ce2f2a0ccc1bf27f5039e01a8dfd0e363e94813822500d6065427384eb096e039c788819904d61bec780872b0d021a4c141885b11262e245c08b87074628444f88ce30afe15f43b4852d0a521ec43988e8918e643d49f642839e021a0439586fb09d601ac7d283e109ce12dc1dc83bf01f202cc14e823104c2100c0968163145a28c46978d0d13e22d347f187690e620a0a201c0f90df6175c1d18a99150e100c0b1885d10be0d9c1b0812905ba4b9413e8d5e8baf2c1c5a98bad1fc615f49fc87690a521cc474494bb15f223f446a8560880703e437d83a3150e28440b18ea3025216fc450861f0b421fbc40583270a5a14ac5b08ebb06d90c9e7f18c850bad0a76014812284d71c6c01a8dfd204e06647d28225032a039c9e7823b1e2e196471980291bf61a4c135802302460ee2135d443024209a632485be844b06547738205037e09747888bcb0b6608d20ccc691195e4f3c32c40e7806a37f429083b7077a00d46fe84eb1f4a039c0ce88cb279e10143358205013e0a74075c7991d21039e01a8dfd1f4a039c0758f0082e3099c786813e81d7195c0df817119561d7c65140e781d600d46fe8fa5033206fc4be84031c5e) (ReplayFast.packedGroup 6 0x435c44280f902d23ab45c38bf9017509a64e69060817718bc05d426783f6224a132d2b51f4907ee0038c29144e44b409b41198fa215f2073c6831d11036603e80250afd035e6148b6114da236414487a911f900d615680d901ce00d46fe8265108609a4133811903f60e0c38386111e22086c33a81bd03da0f7c7ec823101ae14840918915114119d610d8e931fbe4e443978cba8c23278c290438384ce11cc13441fb8232099c1348265055a036407380351bfa07ec0de81ed07be07cc1c18bcb0d76086c3ad823101ae048c01993a125d90e0e13380351bfa039c06c82ad04ca09a408c81fb037a07cc0f682f107be06ec0df913b0d8e2e1478b866f1142048a0fdc0f9108609c49978707179622545bf8b89170e313c1d18ce30bb6177c30887690a521cbc36c874f0705046613380d904d20ab413280e7108600d46fe93e704e2046444a8b8719c614740fd86ff0ed21cbc13a8e832576378c37983c91b3507ee1388843265e3c4444a8b89074618445c38ce3170226d45bf8cbf03f6192c38288b1264a1da44b888fd07c6129c2078aaf16621d0a0fdd32f1e222f2c44a8b81136a27c45c483a30e9e15fc0fd86750af907ee07a8163024a07ea3a7cbcb00d601f40388c7f140619c484886508c234cbc5e580bf01de1d3c0b1806b01123ba463f83df032619c400786110cb11d3e0948de28593009416446ef916225c236dc6ff0db61da233ad41b268a1a245758eef11f918fe3978ce0864f202c3f442c981ea0d12138cb011fbe39ba08cc03504ce09a415680e71bfa148423989e31e22086c08c426784ca0ab406c80351bfa13ac7d284e7032a099c164827127ce3b9c1938dfb0792409a138c2691f4a065413882f19cde1aac10d942484e3099406c80f904d2039c42182ad09d6139c42d8891170e338c5c48a1116fe32fc6278f2319fe3e9425b87070ed2176c2ef87310e6a2a7413842c984d2039c1328843055a13ac273885b11222e1c6718b7d198e2dfc65f8c4f1e4633fc01a8dfd1f4a099c0ca84b7001a02fc10b8f1904621bec65780ed1606176c13785df037e50943b48a7d0e6a09c613888ad0cc64bb455b827916163efc19f427192ce24942d58b0b156e14a44c186c484d30364156826501ce210c01a8dfd131601ac13484b709d63e94273885b032a38bc0df93e704ba03e411a8231284a224437d829d16fe2e245be80bf1e46313c65f83a3150e331c2ef85db02c629f4096827104f200949768a03115a2c3c76f427180d60cfc183835b0b562c2c4fb852d05ba3232134c0351bfa262c13280d904d206fc0de81bb27ce07a41ef851d04e20b240058f190cea4bb479082f08593099406c829d001e2e14016863e81af085c11880d704e509c632c821b1fb208c49f180d7053909a601a8dfd131638bc0cb919700ab38bc13a8e8307ce01541158b8484cb036401a8dfd04ca14741d8826908e6262c16486e51c5e3ef40cb8ff928ce09c2372c1bf03762522239cb011cde1aac7ef821b0e9d09a601a8dfd04ca14741d8866901b20ab413481f310b611cc3628f110112224c10d8b8907461b940dd889a8dcb086c7498fdf024a32bc2fd816288e7099401a8dfd131611cc00681bb00aa1bbc10d8e9288e700d46fe82650592262c407800f1502211a134c0351bfa099429082ad01ce278c134898b059211cc5c2880f001e085c50692af1d061b94683480f806a37f413282c9170a262ca408fbd005a086c0df81bd0cb20f7c31fc67525d911ce4c5800d0376372c02a86ee859304247c083e703fe06ec1148e9284d30ab401a8dfd04ca148407389e304d20f7c0de932f059204847c08f771082184444a8659170e19c46718c7f0ed238cc39784728593099415680351bfa148407389e304d20f7c0de932f17960b2430885b31dc21962308c8f122be4cea164c265055a00d46fe852101ce278c13483df037a4cbc5e5851d076219a45c28caf0b6623c485d82c90f3621fc9414269855a00d46fe82650a42039c4f1819504d22f2c6e5821b0c7d09a613282ad006a37f429080e713c609a423981950a3a0ec406c86111dce38cc02a80b30476003c335829525da23343cc837a8c2306fc0dd85b3069509a63ad826888e709d49f181bb0cd60d2e7c08b8484d300d46fe82650a3a1d84657865917ca19bc1a592ec84cb00d46fe8fa5032a099c3e48e2f101e086c7888e6f055a139c275885b01ce03647d281950f9200d46fe8e2f18fe224c5c38ce3170226d44f88b8914222a1c67f8267064e433403584b70436085c1328bcb1fc615f43d8826902422f9437d8d070ed21a043988473242e4b6c0948983210e20ec4178cc888e7009429782dd1d120aa422bcaf90ac10c9e01a8dfd1c5e0ab4073880f043639bc4f18f10855b00d46fe82ad077214747d2819504ce1f247738e2f101e085c6fd82ad0772008c01a8dfd0a3a3e940ca87c904ce1494717880f042e086c1328ee713c2039c3088bcb2276499c7c0805b01b2139c03584730e0e03b42df889d0c3e16f4415834f04f2202c2d083e1096e0c9c295852d0a5226045838b53175a2f543b487310e6a14d472491c5187a10fc22b885f132926061d18a8702c60b740948eba8f9306ec12e863e84cf099c3e442ad855a0eb401a8dfd1d0d0ab601a8dfd055a13ac4e585208b2b23c42ca436fa65e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x380482580ed0de909462c780350176038409781c5031a00c441d8841024217ac12893c71a26153437ac6f50ede1d6c3cbc6fb17c91bd609786f502b115367a3854d28451d6e090876f0df608dc11d8379032652da37ac851227a3d1c29f8bcb0c424d7482785ec8bd711dc1d892b51ae61472128cb53074625449ed8c2d169626d45a68cff14ce2104090882f107604bc700806f112641044288859018605644fe825504a2132c2da8dfe8b1f00d405d80e1038a063486d83b10b1e2d4c5a683a319fe30b44a8889511260b0c078883d2875163e05d818d0ee61bec2c0c9c1006a460c4bc897d1ae64ef446489ec8a07234c92141c5806a02ec07081c5031a11b42818ce11086436c8c183c909d1140e0e2818d006a02ec070872f0e661d6c86d89c1079213a49fe9336838b00d405d80e1031a00c400080ed01de03d42c081c5179611b42818d1919c22254399873717122e041d18a6713e223b45018651276e15fc0ae8f948b0300d400080ed017603840c68dfb08da2f948898d730a0617ac092812f28560e9493a450390864b320e2c035000203b423b80bb01c200c41028a650406065c32c81c5222611b637d89b71a31063605d803501c20d1c0c641f58c424d3c703800f02aa49da0c6c18d006a009c05d80e10cd20e7c6fe831504b2224c428835300be3e020c6c035004e02ec07080311f22136c23681cd05d6435c1cf818c839b02ec6138034831b278c0ca80271efa089ca17823504623c0439581ff0d2e1a443498649031a16fa018c0bb006a038432b81cd0062009c39c81f5096e3e44270846d032a33d43708c2716a60bac53390d713c61c5c78c87df046907d601a8031004e02ec07081cd03ea37f41a3866883eb00d405d80310e72009c0e680e10442140c4f190d705d644ac52f86fb046e08d4795852122362c0c0fa81f90ace452431090fa8a070884013894109420c541a3c2eb184d08f655b8b368063073401a823d1bfa118426f894700620494097942b0eae26e43da8e270f2e1f6c28d9164806308f46fe894709be08842508035017603842818237046a03b4018834701b605947568b87113e460a1a3c0ed006a02ec18a834721b63ddc55045038df6244c68c423d817600d428189c10b0217c4097858f00020ec4076851d09ca35cc11e871517c917c627486688b1f00d405d80e1101e2104489812117ca08dc11d821f0dea064c2f885ef18ea149c2c78e0107462c1c7f1458f9c0e163c101480f912a2e245c383a319c638040b280ed1a32412c37d8d748b03140c4e080bb006a0384367875b1c7a00d405d80e10d9e140c4e0875b000203e438a80f501de03b4421812f112a2e245c383a314ce338c9ed8f97278e3a246ad803f00e21604952821f046d17de03793648a07140c38b90828a07195c281880e8bd701aca2d4503817600d407081cd0d9e1b8428187150bee210c3ad800101da160643f94a110a216b43ab8621224e16042f5487f8e5e16b431085eb0b0214fc89e91268eb7210c44a8ce11a322e2439b870507461944744911700f601bc83391f71405140e05d803501c2268416641cd806a02ec07081cd0a06271c4d0887f0eb6000407c90ce9137271c60b475b8d8a022423d80350eb62e241d193db087d21fe4e3847b0cae203e3e884e50a411f4601a93b519e91d6e05d8f310069140e0e680bb006a1ce42818a5f169a33fc64a80e08a0700d405d873901c2009c4e9850321ad073623d8657006a1c540e689d30a420ab40138f91032a230c308d3bd17e10ab65fa8d72839b1c5423d8035017603840e682ad138e3fb42fb83c9087d17de09093f4887f271c2748520855b00d405d80e10e2a009c39c82ad1f222f9491f8120855b00d405d8739004e038423d923f0cd1073601a871508f600040768be5039a009c1d29452839b1c545f2847b138e3f6a05dc035017600040e68027139a433c07c90aa839b00d405d800101da11dc1d28bd9039a1df45f29452839b00d405d800101da17dc6fd81cd09c2444c39080f91511073696b80bb81761b040e689cd0ea23f720e6c0350176009c156887d0d82073404d8e07087e033c1cf8f811ed510fe3148721160616c42a383838a7a17aa156cff5017700d405d8027055a39741c142ad806a02ec0138089055a1f4421f90d701f22db221fc0350176009c15687d10c22049404480cf25e62db41cf8b8901da2a1c4f9877d087e10d428b8dfd05be0a8c70b443f806a02ec01389f30e2219a47c884db032a08c410280b3044d0ab601a8611024e04ac05d8027011229d48558a1f13b2210c5b6889501ea2dfc5c48b8110e230a465f8a8713e226d4575912f055a10fc55784a7125225a4777857e855b43c416f82e1264a507c13f82ac8c2300d405d8027011238045188ead15ce2e1c3ad80ed101e29d43908be51f2221fc421833713b21844170487fa5e642aa407c0351c0202ec01387d116d51d6e01a8e011d5a2e1c05d802701121d6c5b687d1908221144ec90d68eb700d405d802714ea42ac4ec884325e51d3e4228b6c8ceb413416e4611886a14821c1c3ad15590ab629d85788177273404480350ea242ac05d93db1d5a2e1c156878b0c5e32544e6875128420ab64e68e6f0d560ab449c8c8712f10ab64e690ab011200d405d93db1d5a2e1c64a896a817727348558089006a) (ReplayFast.packedGroup 6 0x159c0e742b18002271c2908bdf08de086411b823103a619dc00481a6839718241e894ba827f04fc0e981cb23e50a8679380e084d327346c6422f899630ea110c4cb1bb10746224909e8147069c118403584fe4132000c03500023974070896a810711ec18940018106074405188430002018416686308107074405188430106000413482cd00c107460008061010600041db8da71ece028a047c01f1405020e0518035000207440418c99011e3fcc318817993c62f62047c001010632641de847701460184420803509ae216c4488b89170e284467182211866060c092913906e600cc7ba4083814600040418f03044243bc5a64083806a00040e880a300c2210444a8b7f17122df45c08b871422331c4f88ce3044205e426b885b1442349c047822f0e121c0474480df054204c46398d5b010615fa06fc52b1091023e0308841112a2df4663885b09ae28845c38ce3171228445bf8f23015a023c06f92e10e723a9463d8e1f13322364558422f89ae216c6938841112a2df46638a21171228445bf8c4f19fe08bc39d8983115e22c474482a1026231cc6ad80fb0bbd08be26b885b1a4e210444a8b7d198e28845c089f116fe32fc95991d11332235446c8eab095e05b46ff8ab102622be46ad852f17e508860008061014600d4188863082f300040a483ab20d5023e0308841015a135c42d888d16fe2e245be8f23150e284466380df02fa4b8470f8fe902da04cc098808f06da0cfc15292ca811f01847918e1f015a0d6c0bc800716c2285c0478ea282f31b0413e82dd05b6006421a8849040a08bc455416d9082216c4468b8914222dfc1b883731c3a0734153904d16c214dc42440df90b6049489c837106e6073470d8011060a0a9c1588007142e023a051c0a301be00d40bc814191e60382051c03500020eac051851d1f2213840b680ad028218b40c1416d82da028c00083ab12b64b7a0b6c00127e2276401a80a3075614747c88e5d02da037c39c8001006a07449dc819517ca08d478c82270dc207fa0b6c4db0a39028e0008dfd08ee11840b6809f1956024c05183ab09b623dc19091c90721028e000816d195602fc01a81d108ee01ac6fe8483086a037c110885b11262e245438c4d05c209e40514221844200d223dca8f177108860708179800218c486e416d81be00d40b6872301c21ce49dc800102da1c5c1db811502f605e42cc913882f300041db803506f20d4a0b6c035044239740b6817906f2000406f8dfd092e146c64181d1093e10d44498b81136a3cfc4bd443f82624b2c16d835b067d08866fe8179093e25e20bccdfd02f2145ca014179800237f411b8117046a07e44d180df006a05e4110864127e20f0c0bb84d710b621143c68d3b22a9088623b80350002074472e851b100e48120bcc0011bfa08dc08b80ed1346120c23b843501be00d40e88979094239741808845112a2dfc5c08f23136a0cfc1a0827b09662b3c83783d682db37f4241847701be00d400081d10d9e25041108237134603b408b89791cba276428b88450e72128444a830116fe2df47918cc7067e0d0413d84b3159e2b341eb8baf09aa23644cb88131335037e06f8717087d037e00090db07860edc4e0843f1e0226dc44a8b81136a037c0ca8d730a4210d46fe893b02da1d7465a416d806a00040e888d31209037e00090db078600d40e883bd076e10fc4db889517122a1c0b683ab01be3ad4717806b195610d46fe80bf0906313206fc43f1e022704000869d0d46070c779823101be4cd465a40df800210fc78081c31de61a8434e90db006a137c6b982270f724c3406f81790c2d05b60b68caf087f00d4000858103a105b600090db006a27040b68937127624e46fe85211ae626ac0ca93bd1e021cac34b869318fe05e45fd416d887e11ec00090db0a2a35cc26f803503a227040ca816d0e46418c0bb823a82db153434b869318fe05b40b9817904621ee430b454d97e219bc363447b93821abc9e8443f800200d40e889c1196a389c34a87d311ea1184290431b8c42043497841f3904e18520e6c30710aa0dc20e2d1410cb2009c4a0839f1f22429a0c6d3c71d11044e0b2816900f6419a05dc5630ace0c6a05bc12b024e30a2018d46b1535000601a80bb01c200c40c6847b1e22000401389c71fda044c2728d730fa2065440b88e9040a002c0068f1912420bec05b88c307921f942cd85971a0604248c84113831a11ec01a8001004e0942000c18d08f607141d2851d006a02ec0c6847b038a2f644e38739000203b40188f11096e044c7c841c5838a03b4018818d1e2211ec05d803503e612dc2748f910e72044e0ca81cd1c5e08c45a981a9040e044a0f9c1c5031a11ec018803501760384334938301de03d421f86590d0207cc42188870e0a490437f8a031d1222540378eaf222d10fe0e2818d08f619a407c80ed032e36e411d41f3831a07ca128c9c70a4107160c6847b087e07146978b4d0399071601a81c500620634788847b02d205940358f55011204948a88b33040a19640ca85630d3a3e4429080cf0c422a920e2c031031a3c4423d85f10cd23e440ca81cd040a2d4c0358e72831b06340e2825109d217c41cf8dfd062a15347c0888500bd153618a944c84a307140c68031006a02ec070858f04a2153400080ed0bd51536097889517122e1c1d18ce3185a)) (q (ReplayFast.packedGroup 6 0x171431e85fa8a0b14148a28ef2828303f40a0845314eb038485041418e621dc45a68de5004603f4631820d1af2202c4a98b4b136a2d4c7458905120e235446c814100ea0794028857c841b020458f414180462d4c7458b490e62193c0a0820f163a0fd41f78a45263a038499e4141969a37945a48c4f0c9e14ac3d085750baa169470140fd92a61cc43b88b4b136a2d3467f8b49189e193422a8905120e235446c820d00fe01cc07e814107ea083c3d087a7112a008c2ea85a51b991ea651f819082831cc43b88953169626d422a8905120e083404585a901fa01cc03f88d9169a33fc5a98d23150e3a2c5a48c4f0c9e05043d087a70f52225416d80230baa16946ad8007148e29cc99e9075106b461407041418e620834039807f11b2235422a8b53150e3a2c5a4864f041e0fbc1f9931d05b62c745228a73267a050483a45a9901631044298f26841f193445e8b8b159621c46b0892d0b52083c56440fd8e621dc44a98b4b136a11544828907041a022c039807f11b223545a68cff1b1e249c2da80fd106a202ca388c40906b2d4c5338e8b1692193c58e8c3d0f2a29146148dd9267a083c2678255019a2b2207ec64d106a03f2106c8d911aa11545a98a871d162d24326864f03ce079416f82e107ea013c3d4802114ea22f441a8b1d0f2a29145398a6f1bb206e483a828b041a374a53ac64d148329045c84835925a2d3467f8b49189e51c401185a3106a2b2469085da92a71cc43b88b53150e3a2c1d1864f0df61bf40118ce11e4e214442d885310ae018453a8a7d12a6021422a8e9d02d2079c0f282e10182006c0248337208129f60308771169626d45a68de516a60e8c043857d1a6623b48b18169018243424a9c061004618843f485af12a630248a6853d02420bac8cb4a7580c229d404390a894eb01845a68de516a60e8c0b480ed171a15f4476857f0ac21e8c6674a65970629424d8cf0112f90e4e49b89b31b5613bc4d8805f0726239c47582ca92f721fc8da897a8c8b19141d7940883af03dc0eb4a27888a10e46ec4a17941252546ec4a09887249f24f9caa915aa13624d5d18117110ade27782b6934312942558dd88027004c00e82d8930721fc4bd8981894a0c924bdc87f0a1e4a84289495b873a35c47c14949873a2ffc2a24947889e35924a2c3d905963bc24a0d13d13764482495c317254524664208855223a24ac2d18eb68b1f160407b80f10b1d0b9618b87fb05ca0d3a3f7c5bd0fde3dca48ac72f0e7232da489c5450ff52436a358c3c91eb0b7c3e0889291e3216444948cd9e764be2464c83d11291f761cb87fb0c3a1f7497a48ab918622fc94a8b7091431fc45b8489f87423daa43fc439255121263f887e50a8a251240bc0fb2345204e56f8ae3189e34bc2ef85d902ca1bf40668c24901f12b43838513296a177a3efcd4724451f6e263885b292614423e9c0cd0db230923adc5630eb51f460308023227a0b542a24761a32e185a0e9c6210fe21f9489e85af0bda043485b93cc8273003409c81d28e9f24ec780874f0ec232d23dac6fb1fc21caa3adcd0717191d3e48688e917e11bd618a8a13072e017c15181251f02059c1a68da314611abe4e390068d5b03e43a746a391d224245f8463d840e2b22304c7390e0e297ca18863d1bbe2d4c5a6885710a6182234ec4e70cd1182609383a319fe06cca1c8d5e8be304241d88317029e0a441a645eb938e4e522cdc7990a8a053c2dd861e8b2f160407780f50b1f43d46ad806d02cd16060b4816500f243d22a6cc2d222e2544077947c85a725f41698978806b0744170803505bd152e5a6904a8a6f0ee4320452f9ff64884353848e8a37410c137451580e247a20b6d29d1bfd025e23d8061240a0f0c422816d04860b3404b44a181f603cc614443f90b61ce431e409782da090c04b843f240a0f0c030847b108a0eac2a586ad0a42216c4488b8719c644ac37d891912f9025e21f9205078605b4121847b028e025c2a586ad0a422f7c10c8273232e1ca45a84097a126051c90283c302da090c030847b108a18b438384a1012e159c0be80ed112a2dfc5c38c4f19c6176c3b485a11579128600784a109c313ac26fc7632575128610b8ef300c21c1c1e188450756000442d8891170e338c3b7872f1966328c27181cf1a0608da21fd205078605b4121806108f621141d589c70a32274c42d870711222e1c671912b0ed2424c0a3862d00c21cbc26f8cb2848721f47fa416d80c211ec90283c3108a0eac24f800108aa12847fa8491139a216c6cf8b7f17122df45c08f23150e284466389b509c2135c121843f024a386c2da816c887f135c03088450c5a05f40768ef31c3e3fa401f816d120a236421f424389ae216c03589ff05c20b7c7519177017e09fc15392cb1e3e47441218dd289c348147fa85190c5a01840a3875321264dec26fd2bb0436003c2b385be894311ec24f9205075612841e144b3899a122c4cc44a180c212840008455108a22545c089b5120a241c5c38ce317123a2c5bf8f2319c211b468c904b0da21a143818d171646194497c8b8b1496236499e818707ea08ec6068aaf01da0c0c97244a1800211544228895170226d448388ad170e338c479846d209627044be449f877a481223dc3b7064111de4918c2088c3234c4b388ad12410c8665e862d206e04444ff91a48623) (ReplayFast.packedGroup 6 0x113c8ee429790b61d8c275884d12720ca44288def11562dc42ce8bdf11d619641ef851f079231dc14b89a6802750e4449912d10b600040428b91174613ac3b18baf024a0d9c5b18275035209440f28a511a5e2a0c00987ae84a3000421a845504a12ebe8968ba300022cc442d808502ce34cc69a8a310e0e1b444f880110e862e9e341857c97470004042812f27b634c4270cd131a66480c69a40118c4244b4598885b00020214275826909c200440b38d331a6a28c43688cd50e861a1c0f2843508aa2e864e387d88023216c3b18851024a2d8c13a861d00220194007474990fa1d225c8c85b0ea2273444a88410e423eea5b1d12d016e04a409681fa905b50e447887950f67215444944959a4650dc24a47af82ca05a4094812d258912561d18d2302ca05a4a598759025204b48b0419d88a2113c21a89bb092a24e449d87cd0f5e22fc3d988e911d619641ef819d0809125622889bb086a44843e788e711d62d8c45f88c111861e7432c83df0eae16dc713849510592d8e22889bb22422fc259bcc87277d1f3e4dd912112424e7461047cd926e1e743e689bb12421ebc46088c30f9d2c7e4dd91210d471a8c780939e962f1ac47888f010eae24e448590e4959f141c26184bd05c20fac6ff4ac9969a37945a98d23150e3a2c22791dd0116079c91182df07da12141b28e36957b113c8ee808b294615f49118b07090a3a2c54381e703ca0b7c1f68e4e81cf210c5b688951a3233840778b8917021c141d189f111da15f498c80e68c9f113c9118abd0c9e528a55ec08b089e181c9118ae119aa2b9c4f881e5005e15fc2be80210cca14ec345921c919727546658c8711952ab601180f902d22ab4011818f0ee62d4c6918c5b01f205a40b281290a2a10ec67592189537008c07c88430e0e12b47f2816515361dca556c089031d2a6e5a48b531e46348c8238340951f206407c88430e0e0c340008a8f13ba272c3b9844127ae2d4c6ff83a30b2d2a3e000881901f21c1c547926f077d2a5e34194ac951f10d429248199032319438388190ee62d4c1d18a8f152a05a41dc843501da149428e89dd1f4a115495a4a958e0e0c3421c877316a60e8c6918759155e37fc2c080f703ae43d40368d34951f20646a680e09033000440c843b061a412c5a983a31a461d6455788f7031d2066383881927912a26015899f950252f240cc001061a0e8c6918759103225be6ff87fd036643d47534759894a395a35ecf110d7a4c4c3ac93e303da1f2247bd01d03ae05940b481290a29206621b8c5a861b206418643d391ee267a186c30d07a62104223844506960f8c1f0843512de25344e2496f90821b0c49a894d899252ba49ac7510f0e123c4748d1a86970c34221844718b60c344208435088a110c22388190d86254c1f0834b01da4a944b78217129a08c449a889116fe32fc9fb86fb170924d642d814d29790d2e18688411032111c22283e507d20f8c1f0834b068a3c8c5bf88910ea624d21a5c34b12df20643a9434b861a210421a84450886111c40c86c312a60fa41f183e1126a22445bf8cbf27ee1bec1a54953813206ec101494da6821eb60a887ac926b210463486c30df61e1c4e2885b0c7920661f483e30e0e0f4c4208c688f5b052c95243d3861a110c2238c5a861b0f941f483e307a60f8421a8001089a11243d6830d18b61c1c4208d5c861b3e9443e851f219a0c341d283bd108603e41a28a971e462a547568b1716fe2f0c6d480f91f4a21f43aa88190df61e1c9a38e471be5206607c88430002176c4b788190dba24d42cb8bb48f5b0004224844d07c210d44a9887d0f5a3e449c947ad800211242268c5b086a0004226895310fa11244a683bd0a3e0f846b983e307ca1eb4420885b290a4fda4a9c3e307ca000422684490f5a254c070494d87c60f94000844d089225324a9c8410ee630749fb494d804e271c09790cf108603e41a2900902c91eb637d870710fa2f643d680270a4630dc0008087108201149ed90cf145e03e492447ad90fa18c48e5463d82ae1d4c9a045ff8a561eb22c3c50f0a2612f4282c4471bb1035618280d4853713cc14d42f393e22b9c84082dc85d726643de8996836b403425284ab22e5050621b85108223210c25680f902ca17fc07ec0411532348c1a283410a26143c1f2801701963de202fc7310ee22d346f28cff16a6348c1d1864f0d9e03f40a08ce11e4e51ac428885b10a6017c0da832f14fa20f44228b1d187a2bdc5f985d105d60c5c18a85bd05e6044418dc12502ca0522088c39d06360ae46cc8bef001e0f7c624864902210c6e1ce8b5b096e45d460f829105fd0bce6b68d0885d7216c1ce88511a460e8c17982eb029238143fd42f390b621441119391250e45d20dac85310b621445a68cff28d62d4c69187e9036a20f44228c3d13660bcc111939122ea12dc1ce839685e7348c1d182eb093e13248ba42eb85d605940b48079016d0bae07682f2836b2d4c1d180610c4216bc2c38619024a055c0b282eb0585017e0a087311e4e216c4288ce101fa193c3678841108629f41ce87e90b5e26cc18d8bc900be12644a6414181fa254c3988771169626d45a98d231af2202c0a081b510fe114c98e8edd18ae268446a8794836b249c631802312a61cc43b88b4d1bca2d4c1d18b4901c20efc70688a30a0a021c0da857f02d2))) (q (q (ReplayFast.packedGroup 6 0x50e400e80c103f52e0e006803b004612b40908b830e4208dc10d8bab98d607e25c1c4ab094a022c2278ac90ee6259444a8b8917023a2c54389f11c6e0b7a564cb4d15922e0a006c00d00c119d6965867483ef2e1411b8093043608641a893d2801b008c01d8bab03ee003483c8c6797ea4a545c8400d83ee2eac011803b079a003439584a909462d443798197232e4f8ca5e84b710b64fbc4498f47086e2e2409681291bfe0e8c98c400d8e5604841ab8b51170a08dc1a981950326003410c832d0f320a7a5e1c9d117852eae0fb8b578e5649945a8c23b046a2c0c10d821903763c449b44af196a23fe20cdc089007634f4287804d03362b8253ec4f9172107de0fb80608ecb4f8c9a0847522a1034e06580c10681031e06380d3068115ae361845a83ef07dc361872103f1116e4e2940c83f3188c61a41f78112008c01d876503ee210c44a8b6d17120bf407a83a31a4610dc22181670eb215aa0fbc03b0046048422d876314fa1ac47888d07043608cc0fb81ed03f2515222dc85b098e224c5c48b871a46338c22d923a94fb048453e835104322bb6726926894fb048448d8a811f7a064c0df825b1a0e08ca48dc1210ec652f494f47658112008c07380628ccb2b9c4f8943d05ba00942bc42ad84363c42031c063038b055c6dc92651a0e465c56384752681018e0909265047500ee030803b0002071422a808b0046018c68f8b771a3a28b45188d0d19aa2b9c4f881e705c2458c06c83f12026199429d8aeb15e221c46b0912d18cd018e156800100c607144ec871f0c4625f47c387890d2219bc36542ad8076008c00081c508aa018c0458a7d110a13a44e082ad084a24144698def0e5e0abc7938ce10f7e20cc41f8aec884b2eb45ab8baa855b018c000803b038a115453e89c101160b0c98481690df6430a01dc06100c6008c11182ad13b21094275803b0792190201dc121007510960118001038a1154031808b10b63ca44498b8917022a1c4f889b522c60364483901307e6198c8e142d5a38222f2156c0630046088c00081c521161bec5ba885110b61d8c27589c10a4237bc212938e838b0184011876500c6274c0e283c91976322a0e2c76500c6274c0118c970e3e3acc6fa89791182246c16a81c5055a24ec354874d17be51e41ef491b9f4a3fe43c3891b0a41325e011876500c6325c65dc2d51745325e000876500c6274c011829716eb022c79388931e8e45b45c08b87025a04a44f88ce30afe15f43b9801f0d06280c9db476580c6008c11189d30eca0002576cc3d165a2dd443287391a662564574c0f5016d1d96395897d12f22f6c3b283488f53274c1cf812106ae40947c29291214d018e03080230f52000403186af96ee3ab45c3801280c70004357845500461ea4045801300c62e245c08a8713e226d480091770e7e458c2be8c57120a4c9429d868915d929c6574856080c7018c00086af08aa008c3d4808b0e420484009823b17122e040c38e8b150e27c44da81e3190a1cfc170857d0b6a315c34581b901b2325a2adc55b0af91ea603080010d5e11540118a7100c6022c65d8843112a4a345c48b8101ea0e8c7458a87136a445c0f381d1264a1ea265dc00108aa022c39081210476061c0f38a511a5e37940b48e0111da47ec8b14baf830e5092538c0010d5e1154011808b175e210c44a8b8917022a1c4f889b505be45dc2bf857d18ae24149928e210a76014c20c8aeb14e20ad25d7c6af00c600042738721024219a411d83fb0902108c1c046af943e018e000802300c632ec357806100022ddc5d78ead170e50e265dc06108aa008c04580e7196e1dcc3b8831d17122eb444a895f120d0c761d18e8b063932de5a98b4d074637940b3816911da483a53ec73914fa235c76c46af80c2000403180230116039c65b86ae8a3f147c21a86f517bd32de011808b01ce309c39c8b53169a3d7469983a31bca01349084c85854a3f12641c4e70756190263dc4e7000219a45ef846318eb08641368e1680c701840008c7508aa008c04580e70242018c009908b18d32e2437d8db280c7008c000808b01ce31d46348c7b09d61154428839f0dea0e7c27580010ec6055c6f190b904e6431c031821b1366371c9414c7b8046278c42d806109ce039ca094c75804631d403089c709d6000404580e7200e1484009876317123a2c98b4c7598d22144000808b0046216c9c8806101ce0e7c63a90c681cf210c07386ff1a3131d618a8bdf0d3931a601180010116224c7938b8917022e1c1d189f119c615fc3b986d100c245b40b388ed01ce007c060904098c311542da88eb03cd2ebe0978baf1e8d31360768f4898774eac60ecb891129305e42893910c3507ee02581fa982b0e749cc4c0788a635222c1c62100c230dc3f285af0bda15042c181f50c320b545404bf1a71251ac9004bef82d2059c0ef80ef009204da5f2c8931e922e245c080ef074627c44769318928b214c42b89fc8387070c04c806885970164165456f91ce23a42b742e5910a0e744a282e51bf5251644282b708fa0e745e6894521e52f567c08356928b0e74146922b128a0bfa5e6c2b9272e1fea5e4c83d1a312f0e3618f869777274c6c44bb9809207925d1c2ad17233ec44ab8b70934f0fc40108dec91d73fac3328d58909b13146b3473f854e01cc16f425584aa093c0d7873e8f5f) (ReplayFast.packedGroup 6 0x215c4298b09112a338468c8b8917021cc439a83a313e223b42be857f0ac219746f04b0980462b54251812115af0e7462492ac95ab10e41f18a271ac21e54566883f09691f9e39587e6909f00746338023001a10d45ab885b11262e1c67187730df61f9e3e68b510de607b498947cd8e56254c862401d87c6008c00684ad094a00740438439144e1e9606c8aae8cff1a1c0ef464f905e48ec4298cb881b300ec3b9877112ca49043418119112900ee5a98b4d074637940b3816911da15fc060801f18510076090843500461ff494f8407032e06540c983df232e2a0410c92270d7a52f495789e90fcd0036030864f01b2007401d800d08a2008c0448c430a260b0c5708ae315ce33fc17083371129193e03080d9003a00ec0068451004602245928b891126225440682f302d2391451884c109762b9c17088f507d61e946f340d981b20182325c19726e50d9e42d91a8866b02241b3851281b3008c01d80d9011200740068451066a0d941b39175098e041219ac0d9011200ec006845100460cd41b3cae115c62b9c6978cff05be38041b38892866b036400e803b001a3a6425b84c705571d8c39586f304ea52f40dd8b030475036601d8023001a0aac06c867f180e1e8c32742ab855600ec06c8089001a11443a98157066a3914076864a866b055c155801d0e3e00ec06c800d0112114425b83348c97188c00e871f00461c342f785f3181216c4293854922c618744f8885129510cd63a981f904e609d410d81a90d2e19640f2867114a208ec69780ed20890aae01d8023001a036456487710ee61b44228808923ba087c242801d066a136456a8ad716122cc4385864b0e850366044801d01b20aaa332c9bf28190aae38f802322fa1d4c0828623182e3d2407685ee81b30034044803b08a20aac5708ae315ca2b9c4f88d2f19c60b8416f857d1c0205a43b880d90d060304a0f42ab801a022401d80231d321f340768b031e9225640dd89911bc5087e208841505be407c482401d80c200ec0068451004602245bd82ab003a199425684a50956213c0908dff1ac2283c51c8851043e2dd47f59163160e0e8c7458d231c02079412391b0843f1c8411d8237032e064c39086231f721e14737821f26ae44a25bdc03b001a008c5bd801c992f239447f4b83a5d2511a00ec08908a2310c72c8ae115c62b9c6978cff05c20b7c7008895287223d400e804b018251825bdc03b004600342568121109e1c8411b823b0436061c5ba8e6f03f12dd6044845116b315444b090c91129242e11d8b85032e06540a88ff92681213e42788951a322e044b18f88909f25844b290df1dae1dca3e6c15724ca08ec37d8d0720f619b625b926083f72d64427400d801a01820cdcfc70f9900360068089007619b40fd8b89033604bc2628d3c83f719b40fd800d0076348c28784b709922e420cdc66d03f600342bd80230076224c44a880d011213249d288571a7a0b0c0cd812726fe3c92336c1fb001a0224011803b164a2e24449889510a20bcc0b48d2f15c619b442d84c52202529c7d8851112160672336c0230076003404481fb164a2e2444a82f302d234bc571889310a219b438f89d112fa25e44608501099214443118fb9281e1e0a280c8c3127613bc2804b258746348c0b48141058612a425191171bfd19b60fd800d0112008c44a82f302d234bc5a68c270af72fd42778b90828313040a042f386720b0a0fdc0230076003404482ab0cca0bcc0fd92ef24462b845718ae71a5e33fc0178e01112a0074093812b108641020fdc0230076003404482ab0cca07ec39082f3095a129425581211bfe283c2bd8b8907462a1c7008169005e0074833457b804650e44a286230ea22714386857a8ccb4f6c09784c51d5a34f45c389a110590bce01d800d03f61b0c33282f31712348c28784c9138a3e1a179c66503f61c8401d800d05e613244e2866c8ccb07ec39086c3007612b4090823b032e2c920fdc023007600340fd8b750cca224a5bacb89170e0e8c6918ce31c02143c55ec24d0ee11996011803b0556022444a9439108620bc17984bb0cca110ca1b8e7715c22b8c5738d2f05c223d4700801d10cb02dc61e4665811237fc53589fd0f821efc3328a311c02093415742f3804600ec44a882f108650e415580891a7a143c73a812702562b848208ae7003a007c16e82f30e3107ee15584a5095607ec6ff8865141f29dc044889322da2e245c083a3150e283c70042ab8112130421b85111c8a2b845718ae71a5e33fc17082df1c022254a1c88f5003a0aac093946090cb12ac25284ad011226846ff8b7b14ee29ac4328b8917020e8c5438e0102d2283e0959067003a007c16e82f3056921960448895287220bc4b288650f821efc3328f4083f7132439c87af086e07ec79347af8a2235945718965198507ee429885713421e5441d8ce0801b01840fd800d0076113c01183650c46462491443658116113c3d78b7506d20d9450741fb801a00ec045844f004607ec977922315c22b8c5738d2f19fe00bc16f8e011126225447a801d0096030440687a51abd07ee0fd8a7d0e56003419a89d10c46479219ac03b0046022c2278ac923ba1dc439a8991157a224c8b68f2917124a3c00e83350182013482041fb801a00ec045844f00462e0c977922315c22b8c5738d2f19fe00bc16f8e011126)) (q (ReplayFast.packedGroup 6 0x1bce3b186f329791bfe5708ae315ca26d467f8ce3112622545e087730ee220ec4af86ff0e0a27a6a0588fc8f4b008c00e80870f4a27a425f84b9193e12e425f8087004604b4094836914ca32e473b8acd03cd32e60438445155e30a400fc8931e922e0400f8d52993f021c0b38d331a6a28c469786ff0e0a33544f88ae325f2144c3438683088a077c2bb8d6114723faa4f4cd3d025a04a42878e7515c22b948208cd519c6006c3b9877103be079c37f8705081a4e1a3d2c08713d21e9426384390a1e34f473a8ae115ca04b40558cd519c6077c3b8923b0d0e292c0dc44d1801a11f4268866d0046007483c466d8242008c006839d0cda021c1ab8157080203041468851255919b6090800d0cda499421a82310476085c6838dfb037e31fa5d7c50f0a2612f4513401d803a01823ddc3bd08f2495209cc00109ce2bb46df8c1f08be342410c81388a6344fc767401d803a00345d785310e4213ac4e687550f7614825a2c9d911f3188c41147bb9812307a298c01d168a2dd40118baf0002021c42d8893170227c42be855522c6149c3a986230a6204745818a81203623e4a364531975e327a1acc6230ea61554293802310b6000404384b70f62327c076811d1606058c540901b0252185c47c83590b421eec5ae881115ee001c2988b1c993f188c8f14c0989ba08645eb823704e601745814be18e42003401183b1024208dc10b8219183e14747d2828d065e0cb41a64baf804600745a28b750002021c0068b6901ce0ce45288b4d0ee61dc4397865d09d6270429084352366307a32ec6d1010e216c39a8be511263a245c0865d13e2458a5b4c00d076204845b48b7b8762000428e924d183e335410c8b4b1ba208da5bac023001a2f645768c1f04322d66273822302ae4dec13989e30ec52d1600e8b4496af210c6ed4b45801a11e45d08aed0046000450f8b271676274c39593831c12138c6ed4b3b9086216c44894a117122e1c39887350746338c2cb8b2fa33a1dca593c00d08f20ec492b4aed89ce2f8256bc21b175d1f9e10d8236803b1f9c043801d0e42008c00687530c461e2456b845315da04843e6823b2312061c5ac89be95db008c4278453010e12b419c810515c62ea499884a322ea24146ff898d17c92b5e39081f90c46277c63584ad0436048411b47e7803a0362385c2370f2e1194a3b44098376242c279891b08e608a475a41b188fa1b0c4a940d98e4207e43798e6f05e207b4047c21b274d018e34292f8803b008c03180d9109e021c00e81b10812023c251833915c629445a6929703ca1dcc3b88dd90d0e1b445a28742811f1024047806301b2213c043801d0e161f9c435c485154d213e1f683ef0aa11f9e04385111dc6359c5708ae30da2335469781e510d640749c3470b87a20f5494b84bf0fce12d45708d6715a23354368886b165e1c2a204c1b101b2021c011801d001a1f3425484a306722b8c528851103ca104c4f943399a5e33fc0b48339112906c604780d900c6007400684090f4a1f3425484a3109d023e06c80870046007400684ad094a12ac0d884ab094a023a06cc063003a03624b1c3ef120d1e5e11b823b0432327a1cac46508e20f7a06cc00d01b21e5c155839508e24a523cbc0d90e56008c00691890f9a499433684a909463c5c11a8b03109e37ec10c81bb080e492a06cc023095a0484336918901b208643cb89a114562c244498b81170e26d4671890712c61dca3cbc407097e0f7c3cb8d668cdb055c932823b0df6341c3368d66959b006c820491b89e6054474947e79dc61dc42098cfc89a3036410b821b1bf63c4459940d982422bb2031c01d001a018c63380d908121e943e684a9094637646ff8aaf1676021c01180c1007625143b98771107e1b44385889509a221aa3e6c1210dc11e962048087098e14447718d6715c22b8c398873519aa34bc0f2886b203a3952370c15712922b5a204c087098621fc7228ee31ace2b8457187310e6a335469781e503ce21ac0b3804900364f1206cc47d0fcd018e00e8023001a12b425284ab00c6036404381b1880206c44d087a4836312fc2888ee31ace2b8437f870519aa06c497c440182ae221427c839d24622d6c1738bd481b3048423e929f28a2246a031c4ab094a12b400e802300c6023e04380d91342023c6ff40d9898621fc7228ee31ace2b8439a870519aa49040f38a4300360642031c0232312018a00ec01d0876114c1f1843501b210041cac763001a1f3415586e1072a089494a4401804627ac006872b0f9a1b844278483094625f4090866f080225e42048354909f008c6ec8d6115fa2cec56684b517e22e045c389f1136a338c3b987710da21c2c39a865d0cbe2fcc46a88fc81b3007421d84530046141c1f184ad094a26840908dff155e036403e8515011e213c87a8a2b1612224c5c483a31422059406283709613215442c8794945720ec4578ce1112a34645c09241136a1a1447e484f82ae13e49329261164d023e91d8b4d19fe224c44a883b1289007600e8c67011e213a09bc43907c6358456a8acd271212d2047c087004604dc42d88931e923c9c5c48b81170e1cd41d189f119c640740b3857f0ee604a404793b6826f008c0438b090183224c7a48f2717122e045c38735074627c467188ed02ce15fc3b980c1276e28ac09b4b0982ae021c011800d10a2) (ReplayFast.packedGroup 6 0x2b8c35a837c818700740418023008a00340618e2d12ae2fd44dd8fb1172204dc59c8568826f26ec47489a90e2625e2061c01d0106131409780230186021c69e8167094a34bc7568ae3170e1444513882c8187007404184c5025e008c022800d026e40142878d3d0dae2b74038807d1b3a343482080c501860dc41b58e43049e216439b841723bd04de00e8083098a04bc0118045001a129425586d7026e059c5168d2f1b3a34345718b4d2222344c3fe840b081a0dac12b824f0e6e09046b746d78c4609664e29060826f12ac2528083004609645c481371129096603e8071003a020c262812f001a0e8c5088d2302ca444482087fd081603141b5413792ca0074550896500fa01c400e802320820314262812f105a26843b9884d16a6102c96e4083803a020c2bd84c901ce008c12c80870dae2e249c48137129a4e9469e883f01ea1be236bc3a31a46059c0b48ae912f504de2518087003a1324011889511260bcc42b81371c8917d605b816684b3039c011801d0992096419cc50f129a2b8c41f883319fe1bbc486425981062f0c00e82590bea039c0418023003a003419c8ead02d20bcc44a4339a7121ce425184a909922f4c57285110ffa103c206899b132e225439c883f128a0ce45da8a63169a24cc12986d7225517d600e82590046225401180e7271201f400e8739094612a4041800d05e620fc2fa8ead02ca1be605b890c8beb13245e98ae50a221ff4207840d1336215c61e80b70bea0592379c39d07cb05545e640838106008c00e83e5095a210c4a694988ddf1ad49d28ae91a791ad603e8515016e03bc73c4699942e12ec28743e9810e22545b68b8917020e8c69189f102ce260c94580b687cb020c0068699001a1fcc00e87d10c460e745e6810d0e423aa2041c02301ce1e9404142418e0a1dca041c023003a039c35a8843001a225442184ad16fe2e245c38f23197e348c67185130a1e344c26084bb0ffa0f941f4833d068a25a412080ef1036020a35ac843095a2532073c00d0d32039a358c087003a32dc6134699824205540a7800f051e305232ed2410dde1942325c47915d9007600e806085df210c8e782ef1fd114c64598447120d119621d94b0811b010400c808c86b33bbc47e88d7242d068e0d1889086534be44f88ba685ab1c6c3b842bb960e2eb42ba890511fa14ec22382d484ef055c442876309f22d6c1cb82bb1b320f7c49d849b04ee26e2164c88502ae0ada0d1c0c11711039e3f98545073a2f3408680d79f0a43ca060c3a301fa059200ec0c101ce1c845a280e70e42030400e89cd11f1007601183290182039c2328be11086216c4498b7f1e4600740008b8113e2458c16480870afa26d45be8cc7171228441d18721001a1d4c1ac8c092576035c1ef81a3023a2c0c54081c704e9068e01180c10002039c390832910b6224c5c089f122c6188c87e40d787c2068c07685d702c60d141a0812901ad068e11b823b0436068a232c0e70182287a204cc6b0f0d0ca607380c1001a0e945ba90d281cf03040008087001a008c0738223081227043ec90cd183e0ca410c88091e91102601180c101ce088c000808710b62da479388930cba34a2073c0c10002021c0068023081213ac073812116f510260118409018200040068b3b219a278c5934409818200340118b750002021c23c80e70d390aae3aa8465037a13dc741827100aa51da133c1bd09ee4cbc9e98f111c5e192c02a40d98eaa52f2060c023003a0364060826720f20412133c0c101b21cac00e800d0812021c37984530bc61c9c73b40c181b21cac00e800d0046030413382ab20f214c2155c087263a114c2f185131cee006c5708ae319aa27c44da8cff03ca241c34390ea84cf030401180d90e56007400690c5013206ec7749079252a0aaa060c02301b21cac00e800d09a21a6413380c114f9099e0438c0708a620fc2898e7715c22b8c07a80ef13e234bc67f88ed04ce059a060c023003a1ac46a380870a1e03044c88ce08d63021c011801d0d621ad45708ae315ca33546978ce302d21dcc3b880f501de1b4439a86f90cc208f237cc1df17de012497e46b5906620fc043850f0a2621fc5d784bd088a1e546ff885717c91ac60438d331a7a26440604699801a1f32268d0c50572054404c81bb00d23ba448d93410436086434c8395131619643388c7e81b3008c00e84d110861ac438580d9010e301c39087530c4607e49148c6b0d521ad426385ad04361be47e68d3d202e20844a540d98d620362385c6b109a2210c011801d001a102460386f38e42055c3a981f918d61aa410d912919ee09bc03287d488131c84862809903763ba420446b189a2008c00e870b0de628ac35846f39086402c37f80e70a2a4862358c023003a1344421870b14ca003423e87630de6341c3588ac715122b32379c6f316a12b364a9820316062e140df8d0694cb3cb442d94928e1713444218023003a00343858c0701ce3384236806b0e5e43140a881bb1dd24d02385c4d100461e943854a2b80461e9604380e68347068c0cf86592216003a327c64f0f291c2e93281c516a1134600e800d0242134439082370476086c0c3866d010e2eac2f1c4530bc6144a336c237042e37ec38544d18242008c00e866d0f4a134483c86ff0a261d6494b84471bb228ac5848893170e338c3b986fb0476)))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c04286f4838b003461b4105a6a2064c82940c5818a1d4c0ab800d0c4213845bc861a818b003431084e1020a008c0628223038a210c00686210a060d64a5045038046031411181c51086000427381570c7e00343108023182e187413982750b5e158c2b391db039e10b493541c5838a13860069432838b03141cf84e702ae00347a28396818b03140e2444d895a210c4488b89170e348c6718baf24750f4e00686210c6d07160068621020b2de410040c58046031403081c511262e1c67187730df60034082949f1e910716011815710a207141e9800d0c421cac5cc8b8c87a712b44218ce1112a264466f435996f24b9a0e2c85103470034310812116f24bc2082c061001a42a2062c02300c204140e28f49038a0314030802302ae00343108b792582068c389914f0bd2151429e9358834712b442181a2838b003407681c517190416011800d10a2160c073d149160503160069433001a008c97b858281073764472844d03ce00761fa8902801b0034073808302090036006801d004e0182041c02307a60d640418001003a03140068061010e04bca2d90ff1f9e4f6c41f883310b21ccc39b8a31225a27f44f889b515f61a6a1e9c0e706b2020c5d14359803a008c479800d80c20034041835901ce0df64ec8bd886b3008c0418001018a021c073801d001a0d641a389c1110a4e5421a8c1f084a140c482435981ce1cac0418023018a007400683a513a615ec5dd8adb0e72136c5ab8ce081cf018406288430106000400e8023010e039c15dc12f28b5039e15d8023018a020c00683a501ce45ba15dc023018a020c0008087003a210c01380e705764a34a2d889501ea03bc0958b8110e227c44da8aeb22c60d642be42bb801a020c1d290d281cf1e9400040c580c2020c00683b1003a008c062804521b2008c00e80c5008a020c00680e703f7273486740e7804600740418001010e4f6c7568b871a5e2d3409784e12915031600680832882000400e81210be2039c06286230e4205b411b82271e9a1794509416d8cae19543659130826f450c4ad40c5801a04841be80830d620002041c08300c1030e1d9843508a632641e98009051e064c8584083803a008c04180c3018a04dc0b68d2305e639b20b6c023003a01145838b5317122eb49bf911f112644b4082885915f64f1c3b889fd0e661a6a062c01d018613140118083018a021c22985c305863912062c01d01861314011804501060314802850f02da0b0a062c023003a030c0228083018a0b0c6168a311a5e3ab44f889b5169a2e1c449889510aa21640fd87a30f420aec38f89bf0c461d443c1853b92f224e473742bba78e2fcc8cc8dc8818b007406184c5025e008c041800d094a12ac15d8b8907462844691901d185a254493f90411bfe031453b837106d6216415942bb804600740618045010620b44d0929702db1bfc36b40c38046020c00e80c30dde05b404384530ad22c1c5c48bad22c615f49bf8893112a241c3df880d0cc62b2c5758b8b0a7622f407a84a91ced05b63778083003a05b415d8b890746348c9d5927b01ea03bc35a42bb8046020c44a8893101a1bbc9bf801d02da0ce406191330f7e1ef438d8ae115c62b9469189f1136a34bc671872702d201f42ba8e8105751c9e011801d01061bbc0b68339018603d408282bb0ee6197c47e471b8046020c44986ef26fe2254406801d02da0ce489987bd0f7e2144061927f24f6143c28984b70976111c6ec8aaf17261c9c9d58b53175a1c6c38f89bf0c461d446408e6f0f051c9e00e80ef0a2a300c88b433989920ce20b6c6ef0186008c041801d09520bcc5838b5317122eb49bf8893112a20340b6801d22661efc3de8105278e1dc42ba871b0e663a04a5c471b8ee6303447e42f3894612a41d18d2324fe37fc557911723f214520b6c6ef094612a4061802301060074179883f10661c6c5c483a31a46059493f812702d91c6e26484a309522fc44868dd924fe10ec5718e451a5e01f4386c0b702c91bbe06180230106007416186ef0e17021c229915902d215a473b8e4514622c1c5d6884f19aa15f44828e7d0f7e463a377c083001a008c1978f688adb11c4949432f85720e740aa832f072a0c547bf8912865f055404c82b9073a452c17f832f0a8a1e7414691430ff615b418a93eb00d1030e0118083003a170c06184ad108630ec44a80f501de2e241d18d2324f61ad66ad8071222d170e04384530ad22c1c5c48bad22c615f44498895120e315c3df882f12c214c44fe85c30bc515a622983a31d16348c0b381e5048e45d2061c0c30ad21ad436bc7510e42188c090870d1cde1e1235ac0c30ad22214006839d0046020c00e86b50a1e12dc8a1810d06f91ad65708ae315ca26d467f8ce3112622543b98d130ee220ec417870512be27a22b4c023010600744f291f52155030e090800d01860df6442839d1ed20d5c0aa828d056d030e0418023003a279485584c90e721ebc7938ce10876215c41d89a10c9d020e00e8083098a04bc01180c306fa40142878d3d01ea03bc5718071140633fc44a8893107e2c221bec023003a020c0618137098a04bc251837d010e059c5168d2f1d5a34345718b87039a144444a889310b22b521bec023003a020c02280c3026e26ec5fa89571c5a3ec45fe8b1704834ea42b44137898a04bc256850f1a7a) (ReplayFast.packedGroup 6 0x3400080c50b06099a120c4d101da2c0c120914f2279160e05d8023095a39b45718ae519fe338c9e38d130ee61c147b6426789a203b41338b02892b008c26a80bb00360d1c0628885001a1254086857b81da09045814495a29a1254893410d801a1884086454d8176008c1a3801a8a93003431085af1bd6186a26ac4d51606003401186210ace054c06286170c321cbc8e6453f938225e226ac0c5001a188405d802308da17ba268c72b079300342c84383a662161a161c25f1d690a661f78aa683eb291c6ff83ed26790716223851282b30e74a4840bb824202ea08fc00d0c42047a05dc0bb001a18840ac81a3227a14fc8f38cac8347008c00d806110a2224c5c38ce317122a1c745800d0c4207142d685b10c0a068c87d8bcb1e4e1dcc04284550e621cd40f382e10cc2269a0d1c0230036224c5c38ce3170226d45c48a871d1600340358e0708aa3c9c3b981e705c2241c87887310cbe269a0acc0bb001a068c2d6829905862f2c1c180bb003600340d185ad05862f2c22a8061010a07d40118159084a34cc7938ce11db2241c097880d0f7a1e8489942c383460a642d885ad0b5e07d4161800d0c4214f42a0853f0cb2003c3ce875d11de187402e86a48587068c14c85b103ea006c01180bb00c2003431085f30b3e1bec0358e0720ca422c22a91091a3210940ac82c3120a315c89b882f05631ef489941a3834607d605d82b10b5a16c414c801b0046018400681f51796021422a83830e720114268438380c20034310801b00460e0c2f986fb195e422c0ab861c83eb006c011806107921ce402281f5010a1154268c8c70ee23a7467084251db2214c42b8b530256241c46c8a870f420f4e38c82de8793006c0118061001a18841c185f30b3e1bec70384552116017c3b981571dee2d2c30e85a9136a465c8e2872487070034310853d0a82465c540861c853316c42d685af001a18842b185650ace152432c879d001e17cc33b858d05310ac60118061001a1884a0c85ed0a7a15048cb8045286a465c00685632416448a133d45d048300342b380610c42449c30c872f0ec605545908c2c841305540138152838b003431080610b2217b429e85410a7e151401391971502185c2b28567041102ee00680bb28ba02ec0628121034700343109419021b1d5c3ae8d070706196205dc061004602ec02280c502420714006862125e102ee090800d01761d8c5d9800d0c42068a05dc7cd021a048403080bb04820ec495a8f991f4a20948ae8b7a81771f340868121003600340118241076238344f1912501761d7c89342418046006c0ecc4532311071600687d6821b048400680c5038a2f2c086876328ba50620e2c121001a1c542c8410d821a003464680010046462421a8acc821b0314006862102ae4b0468384d0818b00345d9401b80c204340628ba3003607120e9c843112252845c48b870e661cdc1d18ce30a9a2cba00dc0c5021a006c00680231fda0f2461b41c583a6008c062800100361abc0e241d3818a043427580230036271c00087d902424454231808500260ac45c48125251d0316062806081eb11a413340c58036003406284d5018a043400686c501ea26ec716895717ea3ec412040f583b2074c011801b018a04bc26284ad108639b48028d3d20162b8c07a8cff038a20b40378a0283b30034310810d2451074e00d80c5025e13141e986fb03a6359c3b98d3516a601e403681d90746299c127918b1859074e1e9810d001a1b143f281d310f216bc29e85e71d9a506226ad101186d031608680c50ec6003431087e510f216bc30a84958ac6341a062c10d18ce0f4c42184ad038a008c00d80c501da125460e43d3824203120d1d44528310436030810d03461bec00d802310b6009c6d685e4821b018400d8027098e008c0d1885b001a18841e988890e3e1d4c5bc8e3b02a62a04511810d15450f4e00d80270046068c1e9917f20f10f4e00d84c703461bec0e283d3089e359a1e9c00d0c42068c01184d5021a160c1e9853d0a8217848cb8a81001e2a942b28208834701840d18001038a021400d802310b6313406241a38036131c0d18027001a07142bd8b8d1606135600684d48af70034042844f293e391226ac1530136159c5bc8bb10ec1068e006862081cf13546ff40c5801a2e3200dc00d003618d43f285af1bd6523c85b93048037018406280e7000200340e28085003615ec3958739293e256200dc0c501ce0004011801b038a021442181a31a261dc43b987370e0a3a245b591168be312bc2538aae83473404011401b818a0034090801b184e1dc444281588037039c00081c5010a008c3d4839f018a2d4c5a68b4707463a2c67f8cc702d2059c43081270256410400d81e703be10d422481af0492091c0d184e9249d068ea1c946b0c9e37644948999194225145cd40e780c2039c06281a30c4615ec25685f12446113c0428ae115c62b9466a8d2f1681188e264873923ea309c4aa84a909462d4c21c8dff155e0e8c8a38b4f0a06486a2f8c1a3018a0034256884323ea22142f8872f224e158c6838b79229917c667080228347039c06281c5089e25540d145e98282143ca1b927881cf0034a19800d01ce003436281c50eb607d6006862128d207d20d1c8850345179600687488a0701e492f44e198961dca1acc39f09ce000434e843508f2)) (q (ReplayFast.packedGroup 6 0x2b8c6638cd513e234bc0f281e711ee40746ad8a47147e384c83989c9032225cc1e88bbc8837114c04380c11c8a0b3626382259392384a060c6e1018200340268845000203e4946404d874a48e400688430002021c07c82250e0e412c5a48b53169a313c1d18de5263e058429682cd009a15f2166c00d0bb603346fc4225874a052e4f08e0c823b09ac11240c1801a047406086e117f22e241d181a308da15ea08ec00d01821b841208495059a04743838cd0823b1b0c0d8811d09e6052a166c00d01821b8442282cd001a1b840608bf91712348c5bf8cbf048212b4422841b096e13e42a4850a88371b840608241092a146433640c1875235e460d80c1052613cc0ab826886470ea44ea8f0884d30e5c5ad8323269503060068d7918360ea437080f9108612b41348707209641945a48b531e460e8c060834102ca13e41808d8a84d3003462d83a90dc235e4405841b04d212b460d80f90b2212dc2798e75032a01ac7c5944921191646918814b1cde09c42c3c1ed1f15106e00680870346114c51894ad19aa27c44da81e50afe0144345852b0a52161420d87c31209106e61e8acb14922e2c0dc83d108363c522c2c00d08a603e425681d285831cbc7808caf0f6a06fc1604583970a1e5c11b81c701323cca236c00d108a03e45fc8b8908da33841d1872f02ca04949a083d90f2d15ee391866c8a9b09cc9238764823b06c43618195254a2b1c08e45498cda10ec37d947b091d15063a9858482971464952814b042e1d9c76382728a7b308c0b294772425146638e87111ff24f8c73787ac89ab003442280f901821ab2268cac71e0112561ca84ed079308641e441c5895207121e4d2c304610e6e4e8831d0e46086c6358e84866f2fe4006431d8e4608da134c00d0dc212b442180f9072a13b48828adf15c63c8c6978341060209a443b839684d3003437080f923f9090642181f996d6068a0e9c0871ced068e00680871fa904863bf823a823b123c3b34117801a14ac62b8e3f0afd042e51e839d2535031648088d726790276a44898f1209026e151839a80c32354847402390a651c44928eb6803727f47248e89035e1cf473e8e8b157500464b488b30511003604d8b03022e0044390800d0c6a159c0628269041233dc6098785214a0274011801b001a004431a809b1606159c08b80c504d2082467b8c130e421fe40fc878500c21cbca398059092234dc7fa8001010a1154085812101da3e3428c839b06020de419582350906061c0d1888d048a2e245be8b811d16331c4da811d1cfa2d0c3e28b82834702144298857023a2a4c518833f02be09fc13e8864823b335457381dd05be074431240c5801a026c5818567023a045c076809d0022006c06286c1182633dc0928a8102aa404466d9184818b008c04e809b0242045c1e7801b001a2c0c2b3810b00221c84a398e3300b2074c3a980610ff242947c6409b81360044390800d0c6a3dbc7dc40bb802a064204dc0110e42003431a8785001a004404d409d801a02ec0d18b03013a003400886350e8a3ee42b38c130a7a167a030c01100c2009c3a840bb817600340d181171606159c0629127004e517211ed0831825031600680110c6a159c0aa80c50c2d074e00887211581068e00887210022003483f410d8a2e371411a40ef99aa061c0f040bb80221c84006863503f21d4c60985ad01762c0c2b381530c2d02ee00680110e4207e404dcd751825004600880230176043400d806101361154077808507462a1c18e904505c20cdc67040ef8036008c086809b08aa004405d8061010a10944838b5317121dc49e38773112a1ccc32f88430479026e0308011004602ec086801b0002114404d8b89175a4dfc4498895106603bc2a691330f7a241208fc1131d1103be011801b0176043404d8b8911264dfc008918516122b8c6978c2d12a217dc9ed409b80360434228801101760e8c69181411d32144c79a84bb09522c945578dff00f601bc61480ef02250046086801b0136115401180bb00c2021408f908b00222e241d18e8b150e140c2cb81e703a228fc33081908023026c030811f0346008c05d810d001a4dfc00888928347006c011810d2116115405d81a30da2074c5c48bad26fe447c44990df120a197ca0541d3810a0e8c17e90448347043400d845500463c9c74e83691dc5047e086809b00c2021401180bb0036055c0d183cf023e03b48ff92ef25f6414425484a31449068e086801b0136115401180bb0446139c421889519c22e243978e8b1a8609d208fc157001a188404d810d0176047c27c8763040244244428b5b072e15245b785b10aca4654195411f821a0184042800d0c42008c05d801b08da11540d183c90b5e16c47c682a316ce0b7c0078ae70a822e045af88948137008c000801b021a11441209189001a18843b181d31606159c0a9809b023e185a0e9c00d0c42000401180bb021a006c0e98a810a82064c5af823b112a1cac1c7cb891a463cd20e9c0230002006c0868451048246243b181d304cf52f411d424182ae0034310926503a64c0c11d8b03037645242b38069071e2ec498841d38002008c05d810d0036341c4db9261096e0752086c061092a099c26a8027021a0314395800d0481043626a80bb0046074c42880c509aa009c2bd800d0c42009c0869417224d099e26a8495004e) (ReplayFast.packedGroup 6 0x48c41cb80db053a4a94a3b8b0104e50af60e3858508e218f20e3c0510297046c7c090c1260d0306447800d152e245a028c00d00aa000404380c1038e052c3278a51169a1dcc3b886fd0e063b540c3826103be10343438e5500a2300c80e414b80aa000404381c7001a42848258b5307463a2c7ea814b00010aae43e87870fce31aa109cd050961071e00680c100aa018c3278a510002021c356814b84ca4932031c3bf0295015600680c100aa084c3278ba9169a0aac03181c70652211425484a3057a10d42f185830e2e3c041608f11037e254c65192a4857b084c19480c100aa193c5718b4d17520aac0318511097e18d415e432981820154109864f169a1dcc00682ab0a96141c1f18435038e030402a82130c9e2d345d4806314a21bec37e87030b06021c21c8771154e121c00f89bb0c7e0ca451840ab801a193c52886fd0e06021c5a687710c7e28c44f885d30b9e02ac2f0857703be1a2c744463f801a163c0b48e89015619fa00fc64f169a1dc442d87351b4a3a2400f90f48a97071c06080550426193c5718b4d17520aac0318a510a2212fc25c8aa707da098415ec47d1ba2160a130c08703cd071e00680c100aa084c327854a80c700343b987710df61bf438181c7120a462403141c7886a114c5c28797046e08ec0e38953057a4914349869503860984219429985c6241c25c82988557030402a82130c9e2d343b9800d01820154109864f15c6144c21a850f097218fc37d8583010e111451385e3107a174c155464f801a34bc67f8cc311ee20f47b045e5801a21042f294ae8c7f00342f6863720f22c1c5a98b890dfa1c0c3b8889525f2173434185748c6f17b49e442138426316a31ac00d010e128c2548ceb1ac22aa45188a39148a33544f8862383ce07943108feb177e06e2310c1e703ca3fac34585768aaf003425184a919d635845578a311a5e28e466a89f115c62d3428887fd010e1dcc3b886fd0e062c8c341868704cf15dc7f581de8427003410980550182099c26384bf0972141c2ab84a919d62abc5188d2f136a2d343b987710dfa1c0c2c8cefd1645155e00683b50af61dcc5a983a311ee2abc25589bd057f1f8c2c8426780aa084c06082671f3e0afc25484a30aae01c403e85c7080e4a5c90f87968b8f003425184a919d62aa46ff8b61145a29cc87a8d0d185d155e00680551f3e3914832843508761bec37e8703155e2e1411d8b2312a61a0492242bf801a030402a82671f3e084c1da857b20ca1dcc035807100fa2d4c1d18d2311ee0594288929715a2049421a8819088e3dc45ff84b50c260d4c24193bb07be262c63f82bf248a1a4c83881c31709099e00680550426030407c857b0ee62d4c1d18a111a4623dc80e8511252e29e45688819088e12d4243826702ba30ba133c00d01f20ed41a98bff00aa03042bd8773169a37945a983a302ce04946c287e31af215f42c8882b0aaa228c30c421380aa03041338c5b01ab003425c84bf0bda2c1c5a987730ee21bf4381857b01f2188431188391096171c2ab8a2f1a5e2b8c90c8a5b0a2a084c09480d48aaf00345a987730e061bf43b884c711ee059461e92f906c60da42ab88db1651188e006807d00e203e42f68bad201614545019219155e194456f84470d0a3c8c48083f30689188600680f91cee111c5578605974e2c8a2fbc45303a5099e1338c5a8b533c043cb4267801a16a402a80c10bda17bc5a9807d0ee61dc437d86fd0e061cbc2bd80f91cf2049487a8e890e6a099a2d4c055018216a462d45f3801a37fc53583450afe083429582888bdf003473a850f01f22b941da8ce3059e1dca2d4c7e10b5215ee1da82ce8aa300340438e45144e178c41e82ab96123d2202ac00d0aa20154060857b096e131c25f84b9073621042f784ab055617846ff45ef80aa1544060857b0bcb12e425f800d1082330c57185130696178c3fe457b801a01542a8857b0736129425588410182330c5718511086a17942f1d4ab0bc300345b5858e8af715441cd800d00aa2104a574551801a03042f084b9097e01542f787230af6021c356823b030e154414c85e28bdf003406085e1097212fc02a8841112a2e241d185ef095623dc55745ef80aa03042f084c7096e301c155c41b072a0aaa2f6c00d1a460e8c47b921885c7003428893ef15c634bc67f88f705c5178602a85e10e4619b42f3c08708a63e7c8ba848d15c2061c5f645e1801a1d4c42088951712348c8ba866d0dca17841388ca30ef60e546fd947f244d179637282708bc319b42478ccb13ca0aac726846d84320e52155c2ab0dca11b43369295114e123a2e5cdd91bfe27f458785ab06e9015602a85b193aa16be3a985ad8c5e165a2d4c1a308a636422cbc7230f1116465ff835306ae1e7441483f680ab015462d42cd93b61b0c9be405580aa16141668587939225aa166c00d00aa161425680f90182131c3178753059a09c421a839508e2142c913902115c634bc6f942cd837e3fbc2c38e6e80ab0b3402a4549801a14ac2948dce8a33142c5ee91c4892b312494a4473801a17242e58eaa80ab1b9402a847304e31d4c6518dfb28ee515202ac41b072a11b40de8271131601540588ff888e70ed4a2b839488db106c1ef86e508e63f5a20dc2190dca180c74142cd801a030420d80f101ee0b34006808708a6045c8ba8add15c2))) (q (q (ReplayFast.packedGroup 6 0x1e1a235c8310abe20ec070800113ae11ac41f84eb0a6e03e493791ff25f6178431f868725f120fe41889d7107e03e4712483f9062157c41d800108d6021422a926f02d2178431f8a311a5e33545738b4d03ce1dc439a883d934e0b8241dc9d70e46301429787890f1a009c83e48318abe11ac000808508aa1244845881d01da174c6348894903b021435684550cef3d2c0b48b6d10aa28c42ec8cd515ce20ba235c55f092229d424e846b13821f648678c1f01f224ec9a1881c88d7157c2488a75093a00042c080ed01f20ec4132851d183e11ac10c82310bf619dc6b881a68b03216c000881d0bc218fc41885811d121cd4793483190b634bc7568b4d170e1dc43d9946b112214d42ec8c3c893b01144e0883101da03e424e48398c7e3a22418c045138204bc0b2881d1a5e3ab42f0863f169a2e1c9e38f6d219d1f8e50183052165157e3f1849107a6109607089d7075a139c32043d38002021422a8223084a241c48288ad11a60f4c4e084e9110a37bc3ae89b087a7000422a8085084a24146138739118e235446c898d16a633844299147150e17641e9401b810a115497d8f4b20ca2db441881ab035e215c42985e10c7e17642af801a8fc70df453a834701da03e43f147d593821f523f1c949074a1f8c09b4347a42a00041be8223074a0d1c6138b53074605a418d8291069e26cc8ae48339cbe3102418c16916da3d245188ead0bb2172c5738b8711ea44ca417ccd703cd12c644284b0905b23ec620482985d630f2412cc6f188d206e314881a9043114426481d51d3239149f785d90b962b8c03d88571a5e1c3461e481d800241943b9807900da2d4c5a683a319fe059409488179406203a2b2c56510a2131c733942d102d15963148753103a26fc2588819096e45d45718d2f02ca049480b85650c3920763a9862910b6131c733881715c634bc67f816902ca1ecca358891024a04a409685d90c3a30f42b18c29190e01e440dc6c11869206631486c11ff5205e31491750a221b0461a84352892321a258c9bf09610e2e1ce838a90273764407c893112a1764584480d873a12dc2778e6722ea0e1e14683870ad90e2e1c58f7e870f0e741c345658ac615947bd8c13166d12c63a886291cbe3204258470f93b218a43a988230f161c3c6094809903a0c4a3f7c5630d491f8e7768f908fab2b6c1d284e9272a307c18a893b1efe220480a939a8963304c2588563166d12761d88c4906ae0d4c6b983f7093a3e3a006c91900191f46409800c8f9b3ecc00647c597920032186c30d00190d2e1a5800c8f6b2a5400647af903200323d6c8c90019163e2c7800c82230444006443f887e00323d4ca8f0019075e0eb800c8943128400647a592de00323d1d31f00191e8647b800c8ecf1fbc00645ff8bfe00323b0c80f00191d6e752800c81bf037c006420d841a0032356c6ad00191d2640b800c8c13182400646278c4e00323a2d3f900191cb6734800c853b0a74006472b922e0032393d49700191c9664a800c8e433d3c006421d843a003238fd2e50019082e105800c86eb0dd4006418b83160032187c30f00191c6e807800c8e2b3afc0064713a3d60032067c0cf00191c26a56800c8e0f3e4c00647059df600320d9c1b300191c0e825800c8e034b8400646ff9cd6003237ecea700191bd652f800c8ddf370400646e199d6003236bce1f00191b467ea800c8d6b3ebc00646b19fc20032357ce61001916f62de800c8d373a8400646498c92003233fc72d0019198e681800c8247048c00645bf8b7e0032330ce230019150e2a1800c8caf398c00645c58b8a00322e8c5d1001903e607c800c8b9b173400645c18b8200322e9c5d3001917262e4800c8b9f173c00646558e120032294c529001918fe381800c8c6b1c0400645e18dfa0032079c0f3001916962d2800c81e303c4006452b8a5600322d1c5a30019169e2d3800c81f703ec00640f781ee0032296c52d0019177e383800c8bb7212c00645d9907a00322eac8390019172e418800c8b07211400645778baa00322a9c5d90019152e2ef800c89632fec00643bf8bb600321c0cc7300190ca62a9800c857b210400640db81b6275415e87550b590af606d872313aa014407682bd098e3e7c0f687871cde25e449e8d78857b036c1d4829309e6055c43b83810ea618bc9d686a10c3907b63918ff91602065c301846d275d036e06d89c912d6161470940db81b6014407684c71f3e07b40359021032a0bc45f541ed80a203b406d84c71f3e0b0425688430ea618bc15e81ed065204941b98e6f043628721b9c753186a3fbc1169360865300342638163145e28b45188d2f197e34344f88ae306e61194710925083db003407684c71f3e1bec3808c351cde086c1948125274e07b41784329895a058c5178a2d14623c8c68689f11ce20dcc7108328857b00341608843095a131c02880ed10a2217442f83bf057a176c2d0901702c628bc1948cbf1e6d0efe006805101da3e7c37d8701186a1aac73786b704360ca40b18125258e4e9c0dd8c708653003442184ad145e34bc7918c4f15c63fa41a0850b08ca0c141a585ca8583014407684c71f3e046c7c081bb0ea609c454081c7a44e0e5206dc1c70b0a036c279847102ae21dc3a9862f04e218740dd81bf18e10af658a800c81b7071c2c283a900a20af40ab8877001a) (ReplayFast.packedGroup 6 0x1c7a062caa707da0fbc062883117022e1c4da8ce31202263c3b840c59492140c5a98b4b1d1626d4062418d8006006c11e846b146234bc4da8ae3169a1e9c0c683d188a645d43b885130ee6178431f83d11dfa19421e8c48515a62b6425a83d109b11e9e7568b871a5e2d3411e871f8a0620c2301c7c918fd04de3eb81368a071dc43b9863f0a69000e00180fd95c633fc19b40038b0603e400d846b01fa45d40ea85110a1e10ec22384a31bfe376450c850317120e8c0b281690082000c048450397e2063627c841481fb03e400d846b096e0634077816502d2049403580fd07061aec39481fd032e3ad49a0825f04690e0e9b993e281fb01042c19331097a0e0c5bf8b891e46313c07e84a91bfe2abc50c8aef0006024461480cb019a1c7c18740038006202220ac76302ae4f8c0fe934087074cc425e8bf107060e1e2548dd8831b03e400d823d08d6114c28984a9094606340b28503070e27cc20a84130c060334990460388a6160c31c863f066e2dfc5c08c4f136a154c48087a70a722bbc30146398ee631441df4603971e28fc31f8c0d03220e364808da103c10e1e28180f9208a05942298513094612a42c19331264237646b080cb019a2fc45348b7f1e46313c19f90b30f56154a0c6c583146234bc7568cd5136a2d345c387710ee64dfc44889910c7e27cc20a8413120207840f288bd002a290200dc23d031a03dc1c3906700362b94671806fa78e20e200dc387024a01bc0c680f901da006c2358e99102e32344a48483114d0e1e037818d01f203dc078801b047a11ac1c381670c722b94671838d0c06075231cc06f031a03e407b80f1003611ac74c838d942a00fc4ad438780de063407c80ed003608f42358d2f15c62d3474c8c8d073a2ffc61388810fa213bc1c3838d0ad901be0378ae519c62b8c67f823d031a2254301c5d30ee501be23584bb0982132425b818d01f203dc037812b20ce02dc3e8948d24f629e4228886507de0fac31c406f88d6063407c86030976130426484b702ce1f4422886fd00de144ca4681d707de0fac53c883f0c732e245c08a87136a390416d46038976130426484b7146234bc75689b515c62e1c301418d803608f4235863902ca05a4092806b031a203445185111d32205c21a84830716229e453838687170e742a2838b2295229e1ce813709fe109c76287fa914711ac11e801b0c7205940b4818d101a01ac0928ae519c64f1c451942b070e044c41cc7730bc220e21c3c39d0fa20e1c15b48a395ca338c9e38ae319fe1ce4895883111131d6c2f08b22902f49fc288850f088e2a9a406c1270256160c0ea8a150032005c40684a323de143a406c583102e1f0456f8f23189e0cfc2a9854b0bc220523e0d27f26da49ea0c6c46b047a18e40b28169096e132426084bb2856203409b8451022606cca4680b7031a2254449855f0f821ef44328ae115ce26d416d83f311fd219693d83eb107d06365c38d2919c6178431f818c907f1144301889511262eb42af8a870f820b6a406c24d0976205c4068ae519c64f1c3b7875b0bc23a2240bc12720ce202600c801710112036a4684a924f520262c18a8b066e2dfc7918c4f067e20242a94639847a11ac6978ead15c62d345c386391d320cdc613880d0fa3221409b463988d634bc571927f1d5a2e1c51889b5096e132425d80ef0c07221409b84510f5a144c4498895154e0fbc2e582b111fd03be7568b87066d006e11e846b08a6006c07880f70c06359c8ba86fb0bc218fc570848d1cca03ba301c0f901da180c0ae824d0ad22d4c3b84603896e114c4aa8639073a2ffc4408137873a04da00dc56508a6255400d8885169e0c6c30182b707c252346b38ee30bc218fc88c46038aca0594093816900f242645018b4f08a6160c3018d671dc645d431f8737276e1f42301c4c1097609346ff84a9263915962298a311a5e33545718b4d22ea28242898771278e1dcc25d8733049618fc59181e107da2aba2a3c4a916c108f639186031036180c2a3872308d608f407680f1063a086c6098665098e45d45718d2f19fe20c40eb85fd1dfd08f6301854708d608f45718d2f02d23fd40428565137d08f623586030a8e1c8c8ba84c7137e08f2301c5470e4611ac02289bf00da1b043c38747032e20fa036c4c522ea2b8c6978cff185a4f6c4a880f100da205a161cff90c06065c16145478a8e19b241fd3bd12f118e6228808502ce516c6968a311a5e3ab42ec85cb15ce2b8c5c388f5005e3a6450489fd07d649e22a3c54708d61c8c410881b08d6151c31c882188a213244108e9903aa4fbc07b8ae30bb2172c42b8d2f187a075c05b94288a8f151c336c9bf1fe9151e391846b0a8e03b441f866d0c73055c31c483f81ee03c4391846b108a1b0441f848c908b13248ba8ae31a5e33fc41885f58bfa17d2418d46b1061151e39185471036151c391846b108a05940928638909751ac2af88908c73114c39186290ea621043c284b7182645d410d8ae1046a09bc66a81870c7121166978ae322ea12dc420c6290ea6150484287848a8f1c8c23584c91cce20ec360884102ca04942ee85470ca6040422582b9072a1fa417c8deb221d210636084c91a5e2b8c2888435040a20fe0cb85469077132422991751c8a2b8c03c8d2f19fe0594a3580b7106322542afc5d90b9630f211ec755047a)) (q (ReplayFast.packedGroup 6 0x177c27585230a6e03e49374019800600644e48c050a5e01bc2298209095a144c5718d2f18c603e4822806e841330144e49411139231942298003025e13148ba8e1315c22b8c66a8ae7136a34bc6208e7d20021cfc642815f05be202c07880f703ae3aec5ce88af192d01be36090772601006600180190412318c07c81f502ca1144037824d0e25082600c80f90006210c0fa8165024a2a6c43a85df0c561d8c30d85a10c7107d669780428033006441281f5047e318a0fac4f903e907f6255948c81c7029c70390c1108d006600185df0f5e213400c8c631d863e0400187af0bbe2294071907a826f1f2471740e3800612dc0218d2f1506038c042816706c60b7a071c763071a024471880a701c60f7c14a835681c706f41b78d5680872d34381401d8bbe17f43b98d3f155d006600185df18c63104433862b1d863e0483d8763096e3c6c71388d31286209c76e8bcb1e5e02440828e071c66085c9578e828007000c00c89bd08d618ac67c8c410fda24dc4bc89750df61ca439187171e02233c1fe85630eba49b44398f39184212dc07186950fc2381c59940198086000c00c8027003a11ac263862b06c2114474c8ae115ca310466a8ae7136a338c434811f026e021402f90f1047a269c0174137823a4f0c0a682091502381c7c094810cb6041208ec729032e04da021c0030032009c00e846b098e03e4315836108a23a641e280431c8a2b8c0358d2f02ca04946238c41112e4f0c0cb81fd0d76355c08e418f8e6a1cc407c84c70a6a3a248da8aaf1e5a17bc73c830315be43d479180170675047e31f877281232a0492c401d8e462754602922080330244001801d003211ac1b084511d322b845738c6f104a310411f89b302ae0d3c18c827925fd024600e800308d6024420a84f9031e14445718d2f023d105600180f9003a00642358c6300df3a645718ae51a5e338c089806e86c3000c6314091812203e400e8019000611ac315887718c611440218e4524ca01ac20a86bb0e5207f41b0829b040910560ab91972682187413593b086c31aec0fe886281230064001846b17d2318a00ec003096e007404881f4847b02140f341f598de21dc0ab8c30823f03e49408414823b11fc1024091803a12dc0018091137a1d8c4194091803a055c25b8019000611ac631804324ca49847808f19046a381c10d8bcb285e19646ab81fd08fd010e07c920d0c7e49ba00ec019000611ac26489bd104a11ac25d84c1000603e400e8ae315ca34bc6718165278e09343ad876f18c6178408f401d81f2000c23587c1038a2abc3468b530746044c63140198006318c602872313aa4c04042846b08a2006472280f9104900660018c050e4627542359221096e1324258400388d608f4001811d003a2dfc5c48f23189e0e8c5338d23252e02448ba85111d32143c21a8447191a006455384890c0604bc1278c2d27b6254402180f114290246235823d000600745c48d23252e2e1c6718e8b07462dfc6278f23023a12dc2628091098612e4262929708a6163c3b8851303ea37fc34383ed03c1024607c858302ca0d7c1a084a90031007608e8003047a11ac200801d0a0a1b2456f8ae315ca3c8c6978ce30d1a1d8c1c68091098604dc3e4871719462f2c96740918802286c07c85830da2059444881d5008202441b08017067d1b26235823d0006100400e8505023a4a5c2888e990a1e10d42238c8d05622a9c24486c90c070e3430184c28d9304bc3468b530746299c61693db049e010c0eb468da78e06363b887730e660632158c58309464dfc15845059402114c8ba87e11dc62b842f0863f19aa26d459186870d0a07840f2890100f20da61fa8190803b0474001823d08d612dc262801d098603e42c1850511222b8c1b48e2a8a0b12e425f858326fe0f4444885130a0a2c22261c4df1c0e0e3409b87171e022f2c25ac1bf1d690e363b18193133d007625c84bf098a10045988453071a4c742898ae115c62b9466a89b51a5e338c2c787731bfe17843a186870d0a00740f0438d88a612e425f84c508020f4455383ed07de0e32200c8950bb23d821c6ca4916620e345a98b4b1d1626d40f0933d0d1a24021c6c7710ee617843a186870d0a0e321e8c4b9097e160c9bf84a905631b24448411d8006216ca168003004e11ac11e84c70036216c94b85111d32143c21a8447191a3cec5bf8b8916fa3c8c62783a31422331c00c8aa70906121c245898b06e2266435d8bcb024a1cbc10d826b27c64faca2a401981f2160c25186d102ca2abc6ff8129161a43d400c80170a96154c19f85e11f7d006e26c91748007006c08e84f9000610520c6c63f1645000e08e8003003608f423582b103190dde4b184b485632e245c08b871a4626d467183d0831b04740c6823d08d60ddc04287ad112a224c0b485cb0ba60ac476e4377823a000c00d840084bf055c9a0411d84be11ac11e801b00061c7c08e8e9924ca2b946718dd1026f3c5c11a823b1c0e086c7c08bcb26290476646813709e611c408e425f803611ac11e80030e3e27ac25b825f15c22b8c4da8cff026e11440ab926111263c044c6837712f9097e23584c3097a12dc00d823d00061c7c4f5813708a2144c0ab926524c22a9c78083e112f23c5c11a93410dee381c12f932c8e3f114c26c933122ea144c25e80c489b32b8c5728cff19c6) (ReplayFast.packedGroup 6 0x243c59941fb8c7a499423a8ac68017000c31482bd00f2033c83086bf2262056403583c50b3e247c3f88b3322a2002c194419f938a1d442ce848f0f05057e0af807882b30af45b6410d8bbe4192073c3a31a46044c2f440a99176259a03cc003186d01b68548168805f215c4a280e7240d00765018af3161e05642d54019829e1b32001c0a9005e006400e806d008a0e9400180ed01f23e143f4400380da02a41b0800300320af423f9099169e05940b4812700f217f400389f710e220c457b8b0b15d62dfc5c38c4f021a1e3c3c8855d02b216ac1df86551d12399446b873d0d1d05663268635124e1c9a086c02f064e02a400c836108fe42640b4807902ca049c4388aeb00da17f44188b7f189e000c15e830f170226d461e8fe706de18d442b87cc80db00740018019057a06dc22f401d81520d8400c801d107603c407b8844803b000c00c836101520434078801d00da00bc07c839d01da22140fd819f024a053c0aa8167001e0a3c0fe915d136631240ac41fd873a0e220cfc7510c520e74442861b0c3a0adc2b1856707b60a3424787b9069a08e418b819f001d07ee07b80f108a628c46978cd515c649fc8ba8513097612ac55785fd0675007622985df0fc21c0c26084bb16a600742b4410d86c200640548003057a0c4c5a78d4708a6144c0fe91748153043407c80f101da0d84017801900060b241d890cd05ea07ec4f182650c521d4c95d851d0152307c10c85fb04e608c43be848f150200e452941fb89d607ec3818b7b169a17f424dccff08010b260018019057a0b244f281b71fe90b2608680f901da00bc164847f003212d40b3810d025a075c24d8cdd080112d61b0810d01e2000c00c82bd0bfa351c24dc10d06c2114c07c80ed005e000c28984a509562abc94b82c9873a3124164447f80060c4c00c446b8dd6304a086c00308d6177c3a986fb0c521e1460986a70d663fd41b0802f00320af424d89e508fe22445c483a3142204340928209096316dc3f4410d84361d4c0b1806b021a4dec7ef8153039e0f647e5449b800611ac2ef87530df618a43c28c1304361a9c3598ff506c2006415e849b024a3ac224dc27304de13dc4d281cf27861c1a23fc8512722216c1d284e717b2431c5ac849b22a511ae1b0800300320af444a8b7f17122e1c62783a319c60efc0b287030b420494104445f939a3fd217ac69d08be054417a8bd488bf139c1d2869d183e117c63a436f987a14e446a8e8086c30064001800106de1bec2ef86c10c520d847fa436f88d60064017800306de18a43608c8d00020af41e28ff50fd2167c4f2889510f2149c3a88b7f0c2a313c2d0857688d7000c23586fb0bbe206a235c019000200bc646800306de1b04314881913ca1d4c1c684b51fdd10567c086e486df006400182bd1a310d863c289e50ea10c4e15e8b6a805f000c00c82bd112a2e245c08e8b150e26d40178455010a0b8416f85b518ae241c4588b6d062303c407b80f9051629a453688711402013c0c881e284131d4c31492c11fde4214104402f8032000c15e8895170226d40008451005e03b407b8311120a234c0db86290d821d4c37287ef1fdd0c4615e88951712348c1d181d51cb212aca4690670df900be00084510032000c15e8895170226d45c48a8716fe32fc62783090626206c37d854b077e00bc86f8c57120a22c429c8aeb15e62bbc1b083111d110d8636e85a312da2b2c46e89a086270af444a8b891a460e8c08981d503fa3962188c681091d0c2615e81b78bbe34620afc2bd0002033e0428b6c80bf075c25284ab08222aba017c07b004a0b8200ccc63003200bc0af800100061154067805e82bf009c0db40cf8002033c4f0862b01f202143a988231c22304c35386cf0dce1bac104812502be28c44da92d08413186c13786170c1e0c42067c0f90002177c937405f805e000422a801900060ee462389e10e062d2c4da805f25a100be0178c62802302dc5368a8d06261e444928010805f00bc07c8003095a210c228820906c20dbc2898adf1e460d041a2827f0e921b5c5718d2f15c2335456e8cc70032132418480cf12d50f16360916a86df310443b8c050ea6055c30d861d1056159c2c487dd114a3fea184c0f9010a404483380b703ca09240d68dff12520c24414436188a2000c0178843095a03e41048c050032009c263850b15be2b847918ae71ce21d241a083051b6e01ac0428dc3063100be631801906c2009c017820908a239645708ae7078a02146378c41136636021b0cc63003208241b784c7180a14bc01784510a163104452889715c22b9c1b080851b0234b44159016805f318c00c802f0992009c00184ab094a08242288e9915c22b8c66a8d2f03660f140428e4501e240ac19d43c598de30143609131188226cc99c8f7d069e06541fc942e805f08241b7802f18c50dbe3a98c0510ee055c30e85630b123fba017c451041230142978019098e3104452889706c202148ba8e4515c219845738279005d0d863a986c106323eb40538a8127850cee6ff8d451ab50c661618fef0f0a06fca248eb5032a08ac23f841f1d05082600c8003041207d4088c1110da1082600c800313ce209400c800313ce177c3d784c70a2235945718ae50e621cd46978ce30c56306408f81b31d1243d437e405d80ba371a00cc003003236bc4e5800101c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2c4f889b503ca079c1069325120e06b44598bd90322283c51f42c38992469a02ec27300ba3a0a123ccf9135908f67cd897c823b1c8c4bc40138a0225f2005c341102a0efa001c0031a9e004c001800b1e861fc4071c9bb128244f435140a7937613ac5d08bdf0e9e365a042cb771a5e3ab45a68b870f5a0d1203dc3c9044501e604280f701e222141b0844f048e18fc2f08e6503ca294466a8d2f15c22d2c8d08abd2361002e03c800b01f203c407680e310b6029c0898001079a131c1a98301023a2e2442581d700f604b46d2411d801603e4009807901c6029c089800301da009c1e28193032a00041e683530602131c08e86c510b603dc5088d2306e20db42889197025a0a9421a84432776328c765411390b603dc04282d70746059c09690f503ae212c5c38ce30ee61dc431f85e12371029e00980030d7e029a071c00b01f2004c0768003047a1b14089811d00820f140c98195218213cc07182031df206ec5c241138226000403c801300160b0c21b844301f203dc078838705ae47d40ae8a67154e122470542c380022554089c0030d8a01e400580f9002603b44e88723022631dc3c3848d046e064c0ca86f106f20cca11ec0790026002c07c80f701e2021416183870446113c16b8e8b1a4608f443f91b124460fb425e8aa685af2d4c5c482d70ee61dc4a3587ad10a618fc62943c9889e02141d18e8b234201260f280491bf10e1e39c8c271a662d3409580b719fe280ca3587ad1096214c3ca42c380260b0a16bcb5317121dcc2e98890814f1c8c4e8802700732bc43c340138026000c6a740138072002c0768003014e01e41c3801306b20b5c1c683c58462086c10b821906a250ba16bc0a7070e002c03c80130bbe03c409782d727910d662ef8ced06b1004e2ef8d2900250e1e01c8003138a3fd21acc7590bbe1ed43b985110a262d4c25f84ab0746163c6ff42d78746348c1e240a780f200e400580f701e2000c44283590bbe0d841c380a7089e02143b982d71a690e1e001800b007201e44428361057a03dc078838707122dac1e2c1410dfa059c2f4807b13010e260a080b720ce26042f44387857a351a123c44f010a359c69a8773048e33f21b0c0f90002271c1cf84e9010a147a1acc6bf138a1d443148783091e1c442b188e9224207cc7e8428f873a271c2748d888073000c01c8d4e808311d41a884f3079100e600182bd008200e4013885b098e22445c483a31a4601e409bd1b10a221d641a584370f4900e601c804100f2033c00580f901ee03c4076800305ea1b14932828f09da0d4409b428fa4ca1b140ab80e3040a1d94147835085eb177c22780851a6a1c0c16bcdf9009233f201cc07900061afc31482d700721d4c0fd8fee8073002c314906100061afc02080f7036a01ac1e2891f0fe2167c102915100720ca20dac2bd183a0e8c6918167016e419c0da42d78c52000c35f804100160b5c0ab87530bba3fbc2b188490b7d0b5e15e8243983a03dc07883a31a4617d44c14041857a010442d8891170e338c38180030485010600082bd001603e4001839f21a61c0c5a68cff00f20214448860910a20d62005c0031a9e01e41b082d70082002c001824b0d8a0e2422f847f0ec60e3417a8d2f1d5a2b8c5c385110a261eb447887b3096e121425f8795070e130a23fce531859117ea13819c8713221422f8f010711041e78089bb0eae196446090a3020e1b5222fc6c5137644843f8819a871326ec7e087e48497113c042926f02d2391431f85e1146234bc66a8b4d03ca1dc4343824b25f10dbe5ef893b0e9e14fa1b0c0410016000c00082d700f202140b48d2f1d5a2d345c387710f5a1cbc45084e909d60d163b88737031a3d82020c0030082353a03dc07b220d0a6e23a829b06a1039e80692ab236901b6281897a808301e416b80e700da002c00180411d5a2e1c1878f3b06771b140ab9265064e381c10b833b158e4f6219dc47503de4c8a193d265040a3ad423a8351037e3c0414d430f9a5e2d345718a3119aa021422792ef10fe49bc72281e70ee218fc25e83ed2459010603c80e700da002c001816502d206cc020806b010a1b14187885b098e04a4614884b1712348c2888435086e110c4c584830f490c3e035830f24ca0812187c12508ea0d449a0880305350bae32c8f0128b10b5e00582c3800627447fa411393a21afc39187871ff23ffc0cb8c9b0b260b0a073c06d0016000411180e700f249bc042863f0bc205a46978ead169a2e1c3b887351199039e036800b0e1d01b616b905905ae01b403c84c90e72044c1878955086e110c6ff8d510abe51ac5c48b7d01ce331c24582ea8627113c4aa406d85ae000c0008c2716a60e8c03642d78016000c4e882d7099218a403c9061089e46aa187c1b30e190b5e248800b8006002c6a742c9895a210c2ef854b0e361d8458c82d71ce509964ed8ffe82bf12b41a2400b82be000c03c800b0bbe49bc362826505921d8c1c68fe505eb05940b4812500d6081423a8351252a086413940a78ec6055c27c8091014e1d92164c5df24de0af45b5840324ca055c088816900d6081423a835126820a3e9ad919684cb057c03c800b0473177c9e483a31a46039c089814103fb12942558dfe819f177c15e8886801701e415e80030d7e18a406790612262002c3a98fef0ac606fc65186a51c0e) (ReplayFast.packedGroup 6 0x20c0478003010e01ac3278ae3252e2ea45a68051008a05943d08125243246d47c081bb1dd240843b882990e5e10d491e41ed811e020c0019005185a04bc262864f145a3ab41718a631a1a2e1c21d84471126203c42c8a051bb21224243824f06d6013c159408f83da000c047805101063d243568851073a3e0491884b71f3e0cba0f6c003011e0144022806b010e07b419b8893073a3e0442882b902a215b495641ed8006021c035805117122e1c1d18ce302ca04940f687710ee61cbc37d9341032a11c4774826b1e3206ec0df800f0cb200cc0d241ed83da3c3a047c003011e089c183858303f90c1e68c8ce1112a18fc2f0873717123a241d1845e844f023c00182270d5a07f2146c7bf0af9089e0478003044e05947568b87066e07f2113c0450e46023c11389bf28561d443c386ab1cde24e461089af09a5089e001807d016e023c041883117124eac17981fd865e256a047c0830e16000a041c0450002020c111881d011d0336001808702d228c47568cd515ce27c45c381e70e8a223c42a8cd6811f020c022822300060004043808f0b021ab44e090ce811f0114041800113b21c8c866808f03fa1f645ed90a3183d023e2c180450106088c0018001010e216c44a8b7f17122df45c08f23189e0e8c66389f102c6175c8b1820d0afa04a429585291852280c0478a6d21660c1c1af8ec11879020e00080cd103a011406680271382000c000808702d228c44f891630a5615f41068ead170e26d466a8a2f1e46433c2c1888f10b221548968b0913fa29bc5cd90b3060a0c0c38a81ab0ab207942208082819b01140018001010e05a451889f122c614a45738cd5068e0f4c22a90510e4639f40f381e505c238840c383f1134e189411a8f190d9e120c113404580060af402280cd051a22545c48b81150e27c44da832501da0154044845105be0c448008ea3054e075c5ce91f086230c2419280ed019a0c4437280451bc50c4600182bd051a22545c089b5019a0c94076805508a24c945c48a8701120b8416f8e8b022e14c4188432580060af414688951712348c1d183330bda1e843ac929706490cce00182bd112a2e241d18165024a2db404480cb019a0114184875509f24d04238853c851b033415e80030002021c14680ed00a2115444a811717122e047458a87136a0b7c17085b5264a0c42146c003066600020fec219183e1f62066c2bd019a000444a8b891a4649fc0fe80f101ee0b04a2d80b720ce0a32160d27f000601c428a8d5b051b260493d41fd819a000400182bd112a2e24691927f074630ec22f81fc819b011415e8003010e170c06580f90612516c4e6812f2829032e1998002811f1a0c3e993b7077d011604789e50002032c00183610006023c4f28001010e1ab4066808f13ca00040658045074a19a47c8828d0cc20f8425b82c1011e27940008003010e0af45188ead19aa27c45c39163041a15f4445852b0a52214c42b8945163a28fc57b81910923077c0d581af0ac10b06001808f13ca000404382bd1326058409382c110a6215c248852b115e195c2bf86350caa2bfc6f28c4f1752154c47e88d71afd12460938003010e0af45968c3d161602dc38a852d15fe1abc62783c98c6a16ac2a942c1811e279400082bd0006222c5be8b81198e27c451091630a5614a41c0873b1c9507c6001808719aa27c44da81e7041a4c940c8408f857a000c1608001112a2e245c083a3150e27c4261808908a20b7c1e482c10002130c22883090922033425a926502ae023c7428e2f037e123a047ce6f03e2023a261c2c100021244001805106120af444a8b89019a09c40dd8f81095a135225ac2bd0582000444a8b81136a4c94878849106122df466380cd289251dc22586cf238a2adc2a08853124a2cfc25b87411331124600182bd112a2e2469183a309920b0c93f850f061a12946ff8aaf08be03c407b851520ce516a22fc00302ca049c94e42c18196000c160836180a203b4199c2bd2519032e22a80ca8583000c2e1804517b1033615e8003086a0ccc06689e513c6145c00080870196307c028821901da4bcc5c483a302c604949bd40cd866610d415e800306c2000444a8b8917020e8c54389f1136a43c418482c101120b7c06683c986ce3a8c15384a509562abc38a81d70252058a066c001057a000c44a8b89150e022421a82e105be2e044f88d2307462dfc627863d07c206541788e85091e055c93084b70a16129425680cd01e203dca0f92350af229a41e2c52b0515033637d800302c62f3c2a5804b019a14b46fc42c18666000c1b08471086a0af400088951712348c31e84c70a1612b41604361866610d415e800301960144076928c8197000c0438117057a22545c48b7d17020e8c7458a8713e226d416f82e1041a15f487893250b6a26740298e2106222ac40b180cb16c6214c38c40cb8006021c2be820d057a0b7c17080530622058c664941f019603345954333886a0af416180010666278c1e288950006021c5c48b8106c23a2c4f889b5091e1dd484b43c5857a10d4161833313c600043be889506c3000c0438b8917020e8c74589f1136a079c1069325120e061c459823b032203b451f906702c10cce00182bd086a0b0c0008087022e0114199885310ae30f40018087057a4a34a2d812b03ad0cce0018001010e0af44458b891702)) (q (ReplayFast.packedGroup 6 0x31bc0f6408380c60024022800313c20ee429280830c823e9426e83f906ae0d3c0848fab0659020e02283b913c207b2031c009008a000c06d8009008a018a004c04500060024041808927b634bc57188350012009c02281010b0e000c041808900124f6c5188ae7225e27c466a8455041a1cfc3848e7d03ce15fc8008529269104060048003010602249ed8d2f15c646140048083000602249ed8a3115ce27c466a800108aa083439f87450afa400473e81e705c20fc41458a7114d1020e00480450006040404180e10c6e401407c857a81070404004808301f230b46978ae31cda0024013804513920d72080c009025e009c022810101da03c407b80f9044a03842bd87731a6a2d4c69182c1025726f40954225820203e4041412b876a0afa080c009025e011408080e102ca34bc5718b4d252e1a343b991b50af50406004812f004e01144e48101000205945168d9d010612b4391816102561e1a0b0c001004e1cbc3a687471c86065c103942482571c8c4e4853a820300240978027008a000c0438161146233544f880830a46114c26281e5035a06ac10685c6810700240138045044900de67187730b9e3f8a004c101006e0004041845100060224022800901f231bc2c3866104f20b845428ae71d5a338c57081670ee2093474c4101806e000404184510006022400480f901ee132453d82ed15c204ac05b8ae714f229b4170946f07e6512a047c0f100060e042bf4083808a002407c8082801300dc0008003001202242288169146234bc57389f1136a2b8c5a682df14f6023c34693c7120a388493f9474811f00dc0008009000602240b48d2f15c629ec022808f137a25aa047c045006e00040048003011205a46978ae314f611445a68e5924fe07f42558aaf0d1a161a008c52d0515002601b8001008a000c1d4801105260a644de84ef011e00249d58b530ee21cbc7d1408f808a00dc00083a9052613bc43a89bd000600248a1895b05e62d4c3468771236a33ec203941c801301144de803700020ea414987232936023c73787870e9a1d1c0cb823b1e3237ec091800902010a6601b8001053e47d414c429f806e000402280030532309c5a9829f024a21dc17983a912b60ae46bd87fa853f46b414cc011008a0c8a047c72313aa0ea44be8979277a35ec7bf89ec802300443818b530746348c01b800102ca05a4093800300fa0b02008c037008a161c01b80010992023c02283a9000621dc04188432756143c73a8e79178e2b7c03e8125024e3c8c0af8341060200441cb87fb0906366427f408f806e011400084ad0107256c15c815517c500de022808301da03e46378299011e48243308353047e0fdc3db823107fe00dc7b24299808a020c07c8c6f01da0a644ea872321c225f44bc866106923b6a14cc29f0106011407c8c6f056a0a644e481ec856b011472e86610a4a19041fc841f09010a7e04180f901da011490442998532132457091748533114c07b80f10006021c66a89f103ce39f40f28d210356356c51f857f0ba2173c2e283811fd61cec493831f0dc62f12041c08308aa000c043816920a228c466a8ae713e221840f381e505c23f8c71081ab07e20ad47f58a3b14e507c61d684e90c8107b643b933e8107011400183a901060384047829303da21d4277914312b615940d1408f808a0384229870316a62d2c69181fd011d020e0228323008a020c0f689c903e107f625d84a50a1907c602280031c2612b42fb41ed808a020c78e8002811f000c0438cd5136a079448381ad1166358451c81f0810739745ec4045808a020c07680f903da07f404782bb0e460c7414c823b1216085c10c8193032a0f341a9832d0f320a7c1ab42bb83fa020c00182bb112a34645c085cf13e23f8a14cc1ed000607f42288089010603e402287230bce123410f81870c0e213c435408f83da07f40418045011e208414c800303fa02240f682bb03aa516c1268ce08577000c0fe80830ba617443b989f91fc50a66391848d032e1d1c14c41fd83da020c07c80ed008a000c02a808f03fa009c09784c50c9e0b8c5718a63169a10ec28788170912390c127872f0d0e0a6408f87730e6638e42e9807105750a6639189bf0a761e1a0fec003010603b40f68055011e03e40fe408f83da020c00180870ad22c1c5c4808f22c507b604180ed0006000404381ed05321154188908b0c9e298476a43118106011418889c1064a1f642758299000203b4391831d0eaa12348b4866504360fec33884810cb2108ca278594864b000414c845503da000c043808301ee03c49ed8d1f1462356c66a8ae713e228fc0f382e10afe0fc47f5431180020a6422a81ed0106011479d81131702276439190ac853307b4041804501f203b400180510762009c24e916e83db020c02280f901da0e7c0f683d3044f27643918525212a19020f6c0450446000c0008087010603e41be87d5184e2d3467f8de50afe023e2e888948107020c0478451000602246218b6d02d239142ec85cb14623ab42428ae7170e23d416f82e10f2a10441f58dd88237071c138408f811e000c0f68051044e3d24356885b1f02046c3b18299013206ec18842998106000c3278ae3252e2ea402284530532074a113c003011e07b4028806b010e089c7568b87066e224c7c0811b10b606ec3b183119dd24a54048422783da) (ReplayFast.packedGroup 6 0x41942f086fb02d234bc5a6811f0ee22b8c0e292970e060114028818f01aa17bc8da8b23071a1a0478c8235275e0a7409182190d8e31fc01981a5115103560dc814b006e004400480450006141c06a41b98022000c01d80f9010600dc0a590650bc205a46978b4d023e1dc45719297146227c473b86052369052e0018083006e00ec07c816914622b9c00480010296115480092fb190a1c2439f868b0372115c523414b8022020c01d80f902d234bc5a6870300120114850403b810600dc00181f50422114401d814b0b9e3f8c58383a3150e348c0b382df06c63a620a5c1f50422114401b801101061dcc69a907b16a60d8c666403b83ea084401d8451000600dc04181691c8a310c51884b9097e052a108c0370022020c0048045000601442bd80ed20c907d601b8011008a00041dc82cf03ea115404180110ee641945a98661150e39fa0fac009000601440768045006e00441dc82cf20ca020e01b8011001201140018087011200040fa8d2f15c6020c06a850e8107000c043800104be10ec041807d00e2022401b85070b8d07d601b8003010e000412f843b00fa020c038844716c207d4004808900a203b40088045155a1e840b286e10c7e17845db8aaf025243d406a85ed243229647448b5315be08443b88f2315661cd4498834084bf020c01b8003010e0004008825f146234bc4da8ae3169a4a5c28987730ee2047c8da85e10b21097e0048003010e022402880ed006e0004008807d008a059487a826901aa17b431b8ee3175a18fc12f4269800601f401b8009011201440768011010e00040b290f501061b8494b84bf15c22b9477189b519c61dcc08f825f8bc23bf474441f5810600440018087000200dc2ef84ad0c6d020e0048003011201440768037010e0004008806b008a15ec3b98b530746348c0b281251f0206ec0268435072a144410c8e94809b06ec4a98c7f045219c4999403780060044004804d006e03e40418089188605a42288959094612a45188e45136a087c482898f13e5020e041804d006e03e40088009008a0ea414981f504be05a46978ae3169a01b4085877084bf0114001808723ae00dc07c8011009a002402283a901060a4c085877116a60e8c0b2812509e609a46bc41f5808a01341d480830526002413b410b8e5e097a041c04d006e03e400880030012177c3818843095a41945a481f50c7201c403e8f2302ca031c6fc4037802201340018009008a31bc04180ed02160224228866104f20b845428b05006d00ee2288003011200442ef870320f62d4c01d821f1a46260472c40838022013400180830112310c228816920ca391451885df090a087c0a5cae7154e0fac17040838012000c02880450295013e27c9230809b000c00480450002021c04180f9009a4114518870925f641444f8868b009e388420b91e08107000402283ad0012020c076853306ae1a741fc848108423e72041c0450022020c21242258e62083a041c00100060044031c087021900460228011139200243aa85ad0022002402281048023018c00880f9000602240228083044a11442638f9f053227544b54299908612b454890030a1609ec56f8ae11e462b9c7388fe929050896004804513c216bc0048011108601144f0808301f21d4c31782250f121bec9eb422580c6000422a8009008a278400880f9000602243a9862f104638440b686fb091e1a4c34b8ca30b7e04940b18a2f1462313c57383bf03433a8c95f85a70069020e022808313aa00242d7408380120044421806301f2000c044804510ee055c3a9862f0c3a186c2aa85a1010611442c284ad034230d47d686fb05320efc25b8d391631068600186b70afa27c414f408390ee18bc3a981570c360eb427381a126f620ac8ed40118012011411280111392020c07682bb0e4612344be823712f219ec10b9134857700240228011020909363bd87e71cdd04164e487550c5e33e47fd8789091e1a5434993c11fa502c63bd853a810700440228cf90c5e27240048755044a020c00185871ff61e247cf848f0d2a3c6a008c0090006018c044808308a2089426380450ea618bc12680ed01e203dc15f82b51196328c05882bb024a2a040c98f8b1cde30d408286fb005a146c10c837b06aa202c18080110a162b7c5708cbf15ce150c80094628023131c25584a500222a7c6ca836b03ae0a9455742bf898e11440018089001245d408082ed15c204b487a8cd5136a291c0f290f103710936022862f0012000c03180890106114411284c71f3e0ad446580b1057604940b18a311a5e004412642bb8ea609d4913826f09fa086c20f8e6f0cb233141158c348023129425584510006022457389f1136a0b8416f8ea3200243c415389a11bfe2bf453585610af214ac00840b18d6e065c0588eb4856b06ec20a429f95c228c42858163096e049414ccff927c50936571850a844b0894004808300c60114001887702ae1d4c932862f0c360bc418c8373016609343b3422580c6020c22880030112002411292ef244634b407880f715c237e466a8bb8844b020c0018009008a31bc0318451053227544e4884f094a04041128aaf10ee055c3a9862f01da075c30d816d049a00fc2de83170fb90a6602280da849b31bc7c2422580061144044905102d23e7c51884bd19aa27c471b410190fe23649948ae081b7))) (q (q (ReplayFast.packedGroup 6 0x9c035800908fa0e2c379895a8063004400480030062022405480f7036a1c8c4e880c10d861e1c24681971f71030600884c92362113c57182c31a5e33fc2ec85cb0df24682054c00301120044264800902b239144e8940f0e4625f43c9878681071b0c23e87230f0e3ee42a780a522a100c6004803113a2009c1ce872318ee15141f2895a80e317645b64031804e0e7400884c900120af401880ed01060b0c44a830d1712299c691850f094a1ff4206807128b6049487989b31bd60d5c17387fa80e303dc07880110992000c038815d04ae093c39d8d8681070af4121801080630af400884c9001200c404186550c6a0b0c44a830d17122df41d18d23198e117c2878ac31d12257422e873d11c2265a041c2bd16da0af40088009000601c403e82c3112a0c345bf8b89189e32fc1d1854b077e117c0b28529171e049c5018b0f246e1bfc0544031857a00441f480028023002401889d301a20044275836f0a41004606880010106002401889d3002203e4001808701c2160c32486d1145e28c46978ead189e335457389f1169a2e1c06088610e8a223c0e8870910a203342aa84e90d6a1bec29f893b12722f7c9d48fa712fa37bc45f88c121d217e432c40c1821a1bec060410d801200c4068913f0a7d0306004847901a217ac00880030106000404380e10da23ab45c38d2f169a28bc627858301f21dac2a58733018103460008083001200c400880f901a2043485081130df649ba089c9d305a60002086c0d1006200440018001010e160c11186d110b64de2068c0010106004400180870e722c843684083801200c406880830c5e277a068c0090062034439180d59f4e1394231938281a30024041803113a6009c1d681ec8107000c008800100a3021c3564031802203e40018001010e00244218051138e00c404185df03e2148c3d48169145e28c46978f23189e33545a686d70f460efc0f282610ed61a1c36c88ea814f37bc474805d091e086c635845a8107002402880310c5e018e3a88c6d0e2243da028c01101f2000c0008087021a002401889dd00a2009c44c4051875a434a018c0110002210c0fc8002802300040048011006201444e9886d219a401c14b808309d6029c12880ed00c5020e001808702263d22028c031001201444ee886c80a30af40db8010806300040088003010e0024070803100a2020c06880d516ee28c46978ead13e22d345c3857f0ba2173c447876b1aee1ccc39540d581a203b4004803100a20e7c2749025214d0346001801101c200240188051010600040438169146234bc66a8ae713e22d3443087450afe083429480d100c6112406685cb0b9a1dac6bb87331d12152453582a9287903360978003010e05a451889f10afa15542bf8ead170e34bc5a68a2d1b3a28bc627888f019a2c24110909c819b000c324888f10a21cac2f086b480c7000c0438169146227c43a28ae719aa018c06640d193a6401a041c9d3219d014600880e10002000c043805101e203dc1c340518022000401bc00316ca309a018c01101c2177c15e8773169a33fc068805101ee00dc05b87c50062224201bc0f701e2020c186873901c2000c00080870c12177c3b98b47198e00245058d8313f6133c01b40d18006000404380110bbe1dcc5a983a327b60024147807924dd020e0008003010e177c070877316a63a2c0f281af035609845a38cc7169232fc15e80090e72014407880f703ae356c0418d6913f5020e0c483ed23aa3a22031c2610b96335a028c00100c6000a008c001001221f4028801128be322c1dc808301aa034421a834b087a148425b80cb01da000c42d82bd111e2df46638b8907462dfc65f800910fa3ffc3a987a1155e0aac49486fb0ef611844ca40d58022002443e875307361c8c7c0828302a64d1a041c75310fa3ffc00084eb0fb2020c2378bdf02a618045eb8dc726d50346004887d0022322c1dc82bd00060144a2f8001010e216c4478f2916fe2e245be8b81197e2a1c5088cc713e23214800873f05be034407880f703ae001c5368af701aa12dc7d2881107c20f142bc40d581e203dc6ad8003001221f43a98001010e1484041846317be054c241821917ae073c6ff85fb0d020fac37d930b031503460018051001221f40088c8b0772517c15e885b111e2e044f88b89150e0e8c5bf8c4f0002021c0b1812502520d6c0418fa507c203442bf820d0e8a1704011946281a3000c396854b0a5a30aa041c87d0a424d9c9bd40458b961764417401180a2002443e80010022009c7f683b901aa10d412884b71ae6020c391889b11863b3c63580448107000c5bb8ead170e28c44f88ae7145a367404382bd111e216442a814b010603420a5c12f0006021c31a857f0afa1cac0d7868304ad03460018b771d5a2e1c447885510b228c45738a2d1b3a28bc627812f004e021c39683bf0a962c742968b3d28c603442d2825481ab000c0288011004e00247f683b900022ddc5188ae719aa021c16f82a301aa176415e85cb2752335c39181dd1f4e06a42728463086503560018b7714622b9c04390011d5a2e1c4f8888f10aa0334041c0f101ee1d14a314051801221f400890cd004e433a022c9a9124100ee0048c5a8023002443e8010806f358455f84588023401c004c14b03721144004814b0372114c21a8011000600ec07c8083006e) (ReplayFast.packedGroup 6 0x276c3aa887509f2029a065d3711bdd02f632a86350ca1017e0098011089e002463586a915ae303a027c0bd0012017c3618013009e0ad406080d1019603b406b80f5252a106c1ef40d78e4a2e2469183a30022004c00484c7026d034600486c3002627443918e848197000c0448158818311d47eb40bd80be004c15a80ab80121b0c00992650c7a11d4717405f8022013c001844f01560cd40558011009e113c00180890026002402f839b01da19da055c04f0026002405580bd13a21c8c1cd80ed0ea6055c01884f9268d02f600889ab0e4902ae0098011089e000c044800900be2744391839b01da1d4c0ab87f7268d017e008844f0006022415e872528b62db45c48a871a460b7c8d8804b00bd013e00880030026015402780090155013e0048c5b0022000c043804f00260154076800902d23ab45c38031138a3e047ff80c11ea239d42f28851096e0e7491840318022000c04381691d5a2e1c6978ae31cea074c03884bd088a00c2027c0110006004c02a8009009e02ae0d88f80809f002462d80130022000c02a80ed009e002405589d10e461d4c3c3823d18d502ae0088003010e05a46978ae30eb212ac0088003010e05a47568b870aa202a625f8812809f0044001801300aa00241ce8f8102a200ec02789d10e4631dc2a28df52559013e008800300260154076808702d23ab45c38d2f15c60af425584a5112201c44288031009d02160388031802221fc6ff89451125009e9d492b71841004e0088013010a02ac05480bd01f200c46168d2f15c6009c0049111086a031e9d48cf9162e4adc3e740ab8062004c00880a90006022407c8c2d1a5e2b8c51889f119aa1314227828710c2098428491b51402426a018c0a9018e02f40558085006208fc00980092752032c25b84ef05ee11d446181951e25032e63e8ca4818f02ac0188011002603e412540bd802603e4001808902d228bc6278f230062004442184ad0bbe0b241a086b1077e14a40638fc28157004c07c8003011205a46978b4d184e00c2054c03b010b00c4009858301f20c1a028c58319c100c600980f9001200c44e88051185a28b46ce80850d861c8c0b08786810b01440098011010a000c04480f9185a34bc5718a3115ce28b468684c5025e009c0188009089e142425187232572073401a40858062002462d80850022004c00180f900a230b46978ae3098a0a1c7568b87145a34345178c4f1e4604bc2c181cd015214241a0900b08720c0c1eb8a271616223c584872d06ea1b4c2d540a98022004c00180f900a230b46978ae3098a0a1c251855080a3002401889d100a225ac00980a901f2000c04480ef02d102a60188051010b0024041c9d10105014602880310e4600244e880bc80a300c4009872300a200244e880f90152047449d893909ea25f2028c00918b6000c0288012806f14a42bf4031810a004c07c8003011205a47568b870e4a002401889c5006e25aa042c009006e1b0c0088013095a000c23e8c5b06721ab44e2806b17d624d201bc011002612b442180f90006021c0d18a2f146234bc79189f115c600dc09784c51fd2364c1438439089e17ca01bc003002609040048c5b002603e40018011034628bc79186d71a5e2b8c256844f0a12130425d8d6114722abc25b8241010e00c443a8a3113e23354004862f033e31ac31086cf041500c60088013095a03e49d24013806200dc0098009194a24dc3f580e2808731bc43a8393194900c605580f7010a00442ef8031000602243b980431a6902ae018808504720042042c009002600c48df803701b6161c0018011006202242628d6327b501e623a9338806f004c0138c6f001200dc07691b68087010c5a940378012004c01891bf004e036c39c8c6f000602240b48d2f169a1bd43b786fb194a37d499c40318076004e00980f7006e00c400180cb00f20214428942b1e8d02160558009162e4ea47e488bf0336038a03cc009010a01e2065c01301ee00dc0558031001202de4dd872301ae31dc89e879d13761d4439188e7184224e420440ab8006022400882bd0e4a516c5c480439a460e2201bc0b7002603b40188009006e02ac06680030c9e010a055c47d073a0b940aa814f001e37eca1f4037800602dc00880130062002404380371376032c097864f1a6a2b8c05591108197002444280d0816f002401889c5002603b4060803708fa1b0c49a8beb05f6312201bc003010e004415e8037025e13143278d3d15c6129425585e30a2100de0088003010e004c07b8031110a1c945c483a31a46059c5048125016e419c4c082b70a1e0f84a464013806e000c008916d10a202240b48ead170e1c9400980310012032c23f8b170339032e001808916da172c8b6807102d228c44f8828d2265004e01b80310022092c0088037220200c400480cb13762214391801318f100de0188009006e0336879887901a100de01b8031057a03345b58c2c819b00241728b6b063500de06680310012000c04380cb02d226ec6978b4d0ee61bec01b410da27a03468798937163d033601880d10199035e49b89c510f244846438e8e81a30024068847d0d8600c44e282bd126a308c5f540d18062032c066c00901831c8c4e28037a27e25e2018c003006200dc07880f7018202241c340c1806e03b40138009073a035a01bc0310006416c0448031006e)) (q (ReplayFast.packedGroup 6 0x1040188583080501e6004801f08fa0044001801300aa499404280790df6021e11a82ad275d02160098157003e00243b184f90a9901e6009801f001211f49328ac702ae0044001805500f21cbc2a684b700f63c040cc9313275d01ee0088041006212b46a5811080f3004c0ab801f24ca0044020803100121ac43b7806b16a6454463f83a3232e4f8c08881988083004c00480410ec602ac03c88ab003e00249d48fc880f3010400f8013001203d4055838d006201e407682310476086c10b82190cfe0d441ef88c51c5e10140dd946480f300c42ef807b2612000a020c01f0026021405580b301da01043978087011e0f7403c40878026007c004835108d201e610c85a9046206fc85f4041816603dc07680790012007c04289cf050201ec02080110006022405b80cb086e02640b38d2f169a021a04cc0ab003e004c09290f5013237fc0cb8483232e023a065c011098e3b8c01840b7803e00c40098011001210d423491d90df61e5a059c07b010a02ac03c8009003e273c14080410022131c001808902d239d47228d2f086a10dc5a68aa70906023c39780868157004c00f80091e221af410d8a8102a65202047c013003e01ec001898b0166023c0538a8102a63ef412d9480814f004c00f898b0132064c0cb819503d2003c04883df04de016c215821b1ebd0266009801f001201c456385a8811f004c00f8f8103fe0f9c0dd9232810f1dc4018408580f2010400884c700621ebc2888ae519c6010a03cc07b008200442638003011200c400483cd0c9e021442d90791e7646245e88f4722da2e242218437025204b407680f7154e30a4218848b173a0aa44cc89950e6a238a020c01f002600240ab9265008213e43b18de301220e0c3b2934103de00b446284048083007c00981570012499435e807b008231bc8708ca500f207fc7c240718026007c00481bd08d24c4c7174041803e004c9328157002201ec00180890062002432480850d7a0c9c020816922da01c4697885110a6215c5718795011e021c95e408f8026007c018800902163bdc23a805b158e029a020c013003e0024076848d00821342043c0030026007c0088089006205a48b68071146234bc4a28ae715c62d34567876f0a221bec21a93fe810b0c24018407b8012007c23e80110006004c02a8f810132054c0264049880e3e9a01cc8ab12f9007e00f800900f626ec0088049089e00e4018801300060d949c587631156144490f897c80f7004401c835900610126008801f0062000c04380130012015407681691a5e2d3402189bb0ee61bec63b801f0012000c04380110026015407681691a5e2d3408680438e0600c201cc031002200e402180f9003e092a021c0030072021c00486ad18b500e600f801309f200c40088009000600e402489bb00862b24027c7730ee21bec3978c771d9e220449b80ca809300e4008844f0062000c04380130bbe34d43b9926f16a603c407b8e8b009100e600f801309f200c400180870022002402a839d01da05a46978b4d0ee61bec2ef8f81137648c463b8880803f00c400180870022013c01c84c7003e113c04291b11dc62b8457187310e6a27c4697901d011d007e03d80310022013c01c84c70006021c009805501da05a473a8e451a5e10e42228b4d154e1dcc243863f0bc2007c2bd407b8022013c01c84c700621ed46728702809f00c40088003034634bc5718b4d00d900e60048039010a03b47ad804f0072021407b80f10062004c03d82d6810b00c40088003010e0c3c0b440398062004400180870026015401c8f81146234bc01f8cd513e22b8c5a6887f0ee61dc431f85e10e6a39540f281df0afe1114475404f8062004400180870026177c3818b53074600e493781b301e20bd201cc0130022000c73d8054806b210c0af4031802600c400482cd000602140278583011200c400880f9112a2dfc5c480d11e460e8c5438d23095a1b5c0b1930f01a600d47f48e710bae52cc33a40358062004c00480350022000c042804f007200c406884ad0b0622545bf8f2301f202245c483a302c604941a08301079e00243618013016e1de49a0926501560f6c23a81bb131637a4059825d053a08ca05bc00900621b0c0098c34810b002401886c300260044001805508fa0f9c04287550ad652f4563848e810b002462d8011010a004c018800908fa1b0c027800300aa03e42c183cb01a2216c4488b7f04e23c8c0df81bd02be123c13c93a31dd502160098031001211f436181b1254a00e4042877903f6029c2cd90f2814f31c400140858022004c01880090d86000c02a847d07ce0dca02fc0fd0a1500e600480310d86004c742803583f6123a018c04f0026002401c8031010a27143aa8fff00be00d439192b0806b00442278003034628c45738a2f1e46021c07c8843095a3fa401a405f810a00c40098003009e068c5188cd504821c8c02f8664810b00c401c8003009e068c6978ae301ad00c60048c5b001200c40278003048202da01cc013001200440278003034634bc5718085014e1c8c4e88a3119aa017c01c40a7895a488a042c04f0012000c01880a70482119a018c04f01f20024042803118b50216027800918b6004425484a30006068c7568b871a5e2b8c04380f9010900d67388034809f002402780130c5e099206bc011098e46c2053c0130012) (ReplayFast.packedGroup 6 0x29720f7c003186507ae0018ba483d3000c96941dd800650220ebc0032409074e00189fe8373000c67341b7800637c20dac003233d06ce0018a328363000ca0041a58006268a0d1c00324e5067e00190f88337000c96a4199800634aa0c7c00326c5062e00188368313000c9ef4185800644320c1c00327c10606001925c82ff000c9ee417d8006343a0bdc00312fd05e6001857282ef000c89c413b800604ea0bac00316e505ce00191c682df000c81b416b800640ba0b4c00320d1059e00190d482cb000c81c41638006439a0b0c0032075050e001814282bf000c58841478006051a0aec0031965024e0018092821f000c0874159800632aa08ac0030229055600183b282a7000c1d0415180060ef204ac003012902b600180ac815f000c057414f800605ca0a5c0031de505260018630828b000c316413d800605ba09cc00302e904de0018c88826b000c5fb412f80063b92096c003193104a60018d08824f000c1d3412380060f0208ec00302f9044e00181808223000c1db410d800604f2085c003075d040e0018632816b000c05a40f9800630e207bc003077503c600183c281df000c62f40e380060eaa06dc0030291035e0018a0681a3000c64940cb800632a2061c003026902de00181768167000c0b540ab8006040a04fc003013d028600180a0814f000c0bd40a58006060a04cc00302fd025e00181848103020403a8c28811f16ac2bb852b010b14a445d40419c6a2f32017c00300220104042802f12fe131c2ef87e0805f000c0178085077604540a286330301022600180ad22b50216184804080e3000c7a94041800600bc0208147016900be001802f12fe01c42ef8085002100be00180710bbe00443b98b4b136a2d1c6638b4d19fe2d4c69181150e720af421f8b1b0a62030c99290f1111607f462b8853005d021626487e080fb114c674407b80063172038c0030082045487680b50776000c89c802b005a000c08a834d046208ec3888378808300444f280410087000c3189060808300442298031a312007e0018115074200ea008c00300020edc00880310bbe0454020801f010e277415e804310b60224047889301162dfc5c48b81170e32fc4f88ce3261647544b6857d0afe1da434189890a920aa4218404380060edc0a28c7a803f000c02080010062177c00880e122560af45a98b4d09c23a2c67f8de5124a249c494888b10b6215c23d801f011621843a2857f128a15246ff81af061a0792020c003022a00c41db8041010e278c78540418062177c00880e122561ce415e89e316922d1c0218cbf198e135c42d854312e222c4725403180060edc000811500fa0104018807b010e01c44f0845510b6021203ec003076e01f44f08c5d1556010a03ec003022a0edc03e803a8023000c1db811500223c2a047c003022a1eea044c003076e32f2043c003022a0edc29286411f4a0fe41ab4011857a004442d80870bbe36f2043c003076e0454043864718ba3a7c1ab4087800600440388115076e000442d807d006201ec22a808583d63ca203ec00310b604541db84d70c62224c0c281811712049489c8a1106e200b4217407b80060edc43e8c8a80f311048374071800618c481690311865015600180968023000c1db8001022a00440a284e70d3a04e40c08c7b02f6190402089e30c8a22740ad835306ae2d6c18a82c508420b2a008c003000200440218e5d057a01042ef912b13c62d245a98b4d197e3a2c6f2847b011636f4430857f0e8a25142948b8f00aa0c3474b4055842622ec49489668087000c08a83b70a4a19047c884db212a0fec1fc8231181635aa020c003076e045401dc003029218c40c040338006190c8c940318006190c81e40118022007e0018479076e05241488ec8802300440bc80e080273974320401180060524318902c801332fc81f40038082007c0098011001201543b1838d000612b4038936f0085000e01d801f0012015401880030082004401980890da23ab45c380f91cee0cdc21a8a9b018d01c6009801f0082004400484ad043a375402140558006010400880330112004c00f80f9001200ec263807b1c8a10d40218193032e2a048cb809100aa13f40de93131946048c05340558026465c540801f0432489c0dd81bf05d6003a021c013003e00245638f01010e08ea01dc00300660224009801f0022010407c800902ae499403880431c8a39d421a8ac70075010e0098157003e49940388011008200cc00180890da203e400484b724c200ec73b8435008616a47808086808734bc5a680428077004c00f80410022002425685a91e020a6c04340338012007c23e80130022010407c803b071a00cc02a8e750a1e39e40358ae5024a454463f8ce30706010c0cc40558026007c004847d071a2b1c3b18041002212b44dd88ab136100ce00f801300760e3400480f50ec601e423e80110006015402084b7012202940198c7f1dd60f2c62d403b80f2004402080f90062000c26380850c7e178404787351d1200ec73a8e7900fa43d201dc031010a18fc2f0808f0e6a3a2403c8011098e002402080030aae00ec00884c7008203e4001858310b61f6c448840b171236c41d181292539023e01880790022131c8de80790022131c00480410062000c2ab8c5b0022131c02080030b06193c42d87db17a21832042c0790076)))) (q (q (q (ReplayFast.packedGroup 6 0x12b42ef844f0146359a011c025002200342ef88430002015444a808b16fe2e245c08b87197e2a1c4f88ce303a215fc3b485290e6a14d40118c85156217c44b64023801a177c0088843112a2e1c67187690026139c071815d048608644f18bdf0a39004e067800d804a0044009800d0076053c01184ad098e11442858adf15ba2b8465f8cc7136a02f499290f101be08f431a8ab516462cf43a08972817b052405e852e811f158c2c58fee8047053c3a981470292000402a80f102da050c0f4815b00b616fa006c0130ea6051c0a4800d004624bc4f286c31fde0dcc0c74023802200342568025089e0d9c012800d089e004425680130ea6051c0a48843004622540458b891702348c4f8850b096e4aec2a0821b1d7216fa011c753028e052429781d713ca1afc8988fef0ac618742df838525750036012801100260524421800100aa008c44a808b10b62dfc5c48b81150e27c44da81d1190a023c22a824501be43c48bb873f199215fc5b08b5d001a169c1c0408f90fa3ffa009c0250022004c25684c9011e00ec0a7813b08a2142c56f8ae11e4632fc4da81b101be43c411e8635120a471446c8e7108e62d7211ec9b5264a0044421896d124a249c84441b1817a25aa09dc08f029e004c00884ad004a488c5708cd513e226d40d886350276022c66c8c610afd07be0998d948363004c00884ad004a488c56f8cbf011e08f40a7c14913b63fda09dcff5017b22940eb401d8022210c65f896d124a00947918749189e03b40a58341077e00fc182801c8077052408580db10ee050c01d80ab0296016402d87fb1f1a20ac30c408f80261324008860b0026132400884ad004a052405e804313ca1b0c19b8b7f17123c8c6278cbf1a46142c21a8443086e04ec00586fb0f0a3ee40cb91511e320562005c011095a210c4b689712616249c4948aaf1ac22c345c5800b01e6023a09dc1490d8644c406d80ad0482212459940bd80260044256802510861f7a009c025017a03c44f0817903da27840788001002640cc29240bd8002009402a808b0022210c44a8b7f17122df47918c4f197e2a1c5088cc703a2008c26b885b190a349c05e874916c21bbc1a0836d04fe03cc75d8b5d0b924c2a05ec85b09ae004442184a70be23764064895d017a1cf44cc40c989420efc3e68a9d0a5a30a2011c0250022210c44a8b81136a27c45c48a8716fe0004045814901c600ec86981430156052c22a917701be43c40d8803f05be3324a0f830b0b4e008a012c0c9004a04e608181230415009600880250bbe32c2026c04d0295032601280c903de132439c8cf10de9043609c813a814700442ef8843089a261c2704025819207bc0088843029204343a981ad098e082c01a81231b52216c5bf8b891e46313c5088d23004a142a01ac14f025a025409480a1042e4aec651842909fa073c1ed8653014500961868435028e210c08e825b01da052c01a8e71068200fc02683050872289c5b08b0f004a0f243e6420b828e050c04a81e8821b0524105812302860254094814b021a044a0a1c097014a050c0a5423d88a61324008884312da249449385188417004406481ad0992182a0d6c149024e00ec09cc235012a052a064c1ef0022210c000824f02a201040a481030bbe03240a38e0d13c6192c42d889116fe2e245c38c4f197e284467186db12da1da43978735131208f409c80950252085c95d8ca309c6095a064c0410292177c0818011108644ac5a68cff1b52004442180410292177c0f78001020644ac5a484e11252249c5a68de516a6299c7458c4f1e461ce40a8824f17b2036c4f1847904ca09a403581ad04e23e441f080c904162aba138c1510a3906b600081ad019109a606d80a701da052c31c82b9102a0bfc13c834284cb177c0088843130e36f20f7c011095a000402081490bbe040c0a88055108607bc0a38e0d13c611e4325851d10b612dc271889116fe2e245c38c4f1422338c3b4872f0e6a1cc411e8139012a04a410b8ca304af08dc33181ce847b029c34d814b0a960efc01f8a9d070107be00884ad0082040c0a4873903de081e42d82a083df004425680010082040c0a485df22562d1c6638b5314ce3a2c5a48c4f0e72054402a84af094e210c5ec80db13c611e428e84b7019206b40d581af0be237642508b9f0a9632842948ab08193094c12b8207019207bc053823100d64dda0f7c0ed029618e42a5803f0dbe14b46c3404182a207bc055814b0252050c0524011802201040b7c0f70206051c017c1150225004601780e502de0044189802f0082316a105c1af0415010600882bd02de00bc0728703169a33fc6d48153022a036c020823d014e2b24094892b0b7643ca020c16f005e0394008831302de10fc06d8155005e01044ad416f805e05bc4ed8220827f069c1ed83d909fa04fa130c629015e025a0b7c011005e039408a81490132007c42d82bd098e524c8d8409982aa05bc0948096811b05dc04c40038006023212fc0031b7d096e00182ee84ab000c4684251800611ea127c003093d04fe001813e8497000c44f42438006320a120c0030d3d07de00181f6847b000c19042398006191211ac0031fe50886001910281cb000c072421d8006375a109c0030b3105c600181708423000c58d41ff800641720fdc00320bd07e6001879e83eb000c56241f18006) (ReplayFast.packedGroup 6 0x1e448288d500aa022c2be820d0e8a074416f857f00a601ea028c001000600144ec805101e21c8c2929167083e4e3a028c03f0b06000c00289d9000211543918895215a2e0201fc005022200fc4eb805101c2149432084e7083a3e92028c005007e275c0888001000618bc8b38525105a311420f87cb090220142b883db01d500fe001800108aa001401f80510446216c4498b7f17122e0454389f1136a1cfc878890700f2241446a8251011608343a28f290afe0fcc03dc5292976178411240518002001401f81150006115439c87711db22d245a98b4d1696236446a88d71d1637944da890704a2022c106874503ca079c0d5818707ea199c11d94bb0df6083a01fc1150222089a001c00300f604e201ac8890ed100463158010803b18a4008400380f600140a38003003a04b423e81ff27c90076002807b0006003c028885b003a160c448806d02a211e4871401d800601ec0a38051000a055400e8115014e025409480a1042e06941188f010e5204fa00ec9d32199003e0a489de800701ec0a38051000a0074000812d007e07fc0308003040631fc0cb8193248a465c9f18693244e328c27e800f084e070a001c07b003a000402884c710b600d42c188911712348c00281ff00c22e044da8435072a142c8788905090612a446a800280c304b40a381b5011201340a582e90ace01a201fc07b003a051c0028753029200fc6438c35009739bc10d819a807f04b40df81c7289100d60a38155022a095200ec0510096131c00d80c30096114c02884c70b0601ec0a3885b000a1d4c0a4820b0e4600d43c2811d029602ac01f809d02da0cdc2df8b7f17122e042aa8d2313e226d42be850b041a43c448280790952128c8da854700c2007404085a7103d02760a382090962304a025c05110b6030c127800500f6054470689d90b0622445c089b500f227c41068b8719c62e245088e8b16fe3c8c7938503023e1cd43988a7914da19445258a43013a0324a4483031c360db4025800b056603cc3c790b28193241c1b4933c813b133404e40c382aa01ec0a38005022a029c09480a1042e069411887291892069a03dc07b18b6030c096807b0246040c0a140c38186014403d84d7000a45d45728ce3184e27540918f088107273c11040618a162414254806080072364028885b0b0622445c089f116fa331c5c48a11155e018450d8afb039a20445f980030af9007646c8dd913e20184496801c80f7014442d807b0b06030c069814d027622445c089b513e22e246918a1116fe313c002812d09ae1f6c7968435094606dc0ae873d0e76020c0a48177252e1f040dc91b515f200fc59180c90a52197c4008bf30f8623f20aec0c300f6014442d858301a6053409d88911712348c79684a30fb60f8c5c089f116fa331c26b8c011332103c8da87fd15f628847608bf300c214a44968b22829b160c51b413b81a6001439186c10c521e1431486c1025a075c898874b05f2112a03dc0d3025a014442d84d702aa0454053812511262e245088371060201ea069c0c300a2216c46381d9000a1c8c4e880d2821f04540aa8260821b05240b540df8ace3e02061c00502a2037c06189d71e11037e028804102921ce410340d78266521a069c149239502ee0f280bb03c1030e070923880a30144081810c80a300cc0028051044606b406180cf866e01b65c48b871a46338c03640c382ae049c09680d703fe052c0268ee908da246a051c1ab03c1025e6ec81da80a306b439c80510065021619e80fb0511018646a8aaf00c22bec2958bf28067049c08a8d7112b6415c04a80a6804b14ac606401d93e226d42ba852903b5004e0798305068100460ee814d1502074c0878096801b18a401981dd021e415a005c9f71452030a002c00b004a033c22184370022210c00685df095a004c0028d41003a008c0e080df197e25b44948dd917262c3c55789711e461d2462780a3098e021458389f114222d2c3b48535130a14a445c8f1f0aee034c91b40858e8a02142bf40df802212b456f8f2c819f002c0028025001a177c00884ad1a82007401184c7028e004c08188430a162b7c5728f23189e32fc67191d512da249406f80cf0e6a1daa06fc4ad1086142c56f8f230e922b84573829901e636da067c06b00ee1c041a0854b060a0e02051c4c7002212b42ef884308a2142c62a8adf15c222bc65f823c8047040c0858169036602ac0ac401d8e7213246794013800a353c0088025001a177c002800b095a004c6a08089028e08e42638451003a3272009c73926a6036c11c400b800a040c00685df004a0044421800101c201540788179028e022c089814303d203b4087805900b61abc7ce852927ae004c1df8b19189e2a6436b800a802711542d089150ed22d4c54381a0801729fc5a48ea32795001600685df004a00444218013004612b405180bd112a2dfc5c48c4f197e2a1c5088d2323aa25b498589290016216c1b394b3098e110c0e08dd9155e03245878005054e16ac16e836d06620efa005c00d004600444218895095a2dfc65f85df12da2e1c6718b891a46002c28589890ed1002e012800d0046004400980a3017a210c44a8b81136a12b45bf8cbf23aa177c98580cf189e3c8c22184370015033e22891c4817b051c0a281d7078e499405681b90ace06ec75a80690d760dfc98840a38022)) (q (ReplayFast.packedGroup 6 0x3a8c145839923e1018e314852e80bb000c3aa84f902ae09cc40380030eaa18a43c5846b0f11012e00680418292082a006c003001a0104025862f0b0e1d4467c8ff10f122cd433586ca8097004402082bd11162e24691804b003e13148d880428097004415e838f111501067848011035a131415e88911712348c8ba8042801b000c3148041001a45e40018011098a18a43908b891a4646c403740418082043c63192eb0021010631480af046900460a480030022018a01fc0030eaa27342cb403b800613a407186408063000c0a890d88037000c2758755139a00048b4878b0cd6006c32c86970d2a2f5c669401b80061bac374805d1969004600189cd0ea205243c48723000605244e687510f121e2c020866b0002015436586810d2604dc00880f122e10046001808b08aa0af4449824517020a9c15482a513e226d48f8919b0af9002e0ff826b1e220302003ca491402188a002c11113a619042928bdf0932474a001c00700360014001800a801f1bec0ff803a801707fc01f8f010075000e00791bb0062012c42f885d001e1ce4001800b000e006c07280111cda44440a084a9094607046ff89fd0ee227e43a2404b801e46ec00580070036039400787390062000c008911101ce070457d800b0062131c00780110ee20abc5a98b471422331c40887c3133500fe0a39313033e1d7c0cc82028077051c98981f700a2052c1148197232e0612018c0030016001c00d80e5001e001401a8337042200ec5c48d230a2210d49328ac7006100ee0058005000e006c26484b701b64984018c0db03fe4994780931300a1006e00780110016000c227808b0036131c2888ee315c22b9439a873119aa2b9c67181e70ee618fc41e401b800e0014018801b006b040c0858f048063036c007800b0006113c0088007000a054c04191dd159204543b88773014e1cbc37d815b01a208ec02b8e14802300440038d4e802300c4008800f0016000c00d83c7029a06d2018c007000a003c6a78011003607ac19d401b801e160c005806d112900460a2800f0016001c00180e5089e25540a3811503ba04740a981d3098e085c6b386fb0349003e00580070006001400784c900223ed48d88ae319fe0cdc0a740118016001400389d100060884072844f0061002e0038003000a00040bc89d300aa022c0088583112a2dfc5c48b7d17022e1c7918e8b150e284466389f119c6074400d820d0e8a15fc2be81670a52216c4798c85006a10d429084b71e3e1ec40058b6101e60cfc168836c806b000c0008007000a274c0b38c8511e6216c0e8858320021cfc01a87350e6223ac72a81e2806b001c00289d302ce000c3b485cf1d3612cc7db401b93a6052449f4011800e05e40028011000a001c4e98111191623cc0b340118222274c0a485251ca23bd45ef40078096006c008803f000a051c0818007007607fc01a872f194609d4913826f02b213f40af841f203100ee001803b007e0044263845101161f8472d8e991dc618fc2f08ae10e6a2b9c41e40078036040c02581470022000c0028007015a02240ff81b90ace01a40388c91058e3a4c210901880e3040c3cd886f0e0d001e025801b00e2051c01f8011098e000c01d84511d322b7c5708f2319aa26d401a872f0e6a01dc04a8097120e24141fa88b711aa001a04bc003007e012c00881470076131c74c8ae1006a1cbc03b80950e621cd44da8cd515be3c8c2288907120a235404b8667116a001a04bc03f000600442288005012e52ec18185db2169001e99e81e7148a01fc0398b1d000e17540094095807600d43988735007e000c00884c71d322b844da8cd50096114404a91b51492344499e4077880e18ec0d48a54806b00fc01d80030022131c714401b807e000c22891890023012c01d803f0022042c0ab800308a2040c43b80a503d2016402d812f1dee3b8a008c003002200ec0258157007e114400d81f5112a2e245c08b871a4627c44da8ce3120a43c446c88d5013a01dc28591b515f600d429a852917e501de01d804b0022006c04e8003007e11440ab81f5112a2e044da890511b243c45c38ce317122a1c25e898f006a29e4557827b225e0b6c03b9074813b045404e815924ca1ae2008c04b0142042c00840a1809600fc001801b015a02f404ec1150305006e01d8003007e012c228800509b2006c0809223097a033c0624095800600fc22884a90946025a025c03b007e13245aa80028077001401d85b1000600fc22891890095014675a8f1702b1012e01d815700a2000c01f80050e46114400f875302920cdc3c28b8917022a1c4f889b521e2012c0a4808b02da08342be82df0aaa507c05f85be80a300ec0028723007e000c314801d00a20f1c08a81a50436085c60981d30f0a098c08e405180060014391803b00a101ee6098777043609ca028c157003a18a43a9881b108208243c283851826014c2dc81d280770014391803b0c5e27543c687890d223ee4338866f0c2100ee01d885b00a100ee00f803b007e007c00184c90b06075203cc52921be197c2a540538c5204740a587f90e0d0146001803f099211449f7403f800600140008051007e03c44eb80e10a4a19047d283fd12fa1c5c7808011028e040c0a181e902b6016c3af85be807f0004028803f000611540028583112a2dfc5c48b81150e27c44da90f1120e) (ReplayFast.packedGroup 6 0x4431789c9001a21440788c44803f000c008862f13920034428801b8216311200bc003002218bc4e4800d10a203dc62240118036000400b80110292051c00f802d078e05cc0f4402d8006005c0a381490eaa006c096811b037606e200fc003003600340a48851002e051c81a8755003e020c94a819505e204540c58fee803f037c04440178036000400884c50292007c00b84ad005a00fc228805e807f006c09680970096006c0068011005a052400f8001002e12b415e84c5066e2dfc5c48b811e4632fc69189f1136a004c2858465088e00fc29592c9115e18d432a85ff050a23f42bf8575008e1a24612403f857a2c245378dd9060602147f4402d8006052412c401f800626fc8574017857a006c072800d002204340aa800108a2131444a8b8917022a1c69189b50a1612942558c5710aa2c248268a6f05be0b6c00b828a8023000c00d8011137e010a008c003002206b400d800108a2007c2568583001a214419b8b7f17123c8c5438d230a1612dc3a8814901b6019c09b401f8036054c086401b803e00b40a4801b007d00b6001801f001a21440208149028e40d42aa802d00a6075c2b383c7029602bc08e40538b060cdc5bf8b811e4627c42ba857d041a14ac0458075161244b42508a6f0fc500b6001800d10a2007c0a38149206a1d5408a811d011e000c0068851003e051c0a49035022a047402d805302c205d40b6815b017216f4016882b06a90116045857d160e27c47458a871702011444a405380060034428814902ea330463686e718d50106001801f0eaa003442884f902ae09cc0298453043608640208337170226d448288d30f7a37bc4dc89bf129e315c40591328083000c3aa815709f209cc10c8217008209d40068851022a054c01780a700da015c05c8dc7005604846f7405380061d5427c815704e6003442889c51c1e37bc37b88e918d6196438e845a803f000c0068851003e27343a881491fe21e2424786950d261c140f98c20803f004402e801f230a2b8c67f833700060174008801f230a2b844f88ae719aa003442a845300a63fd44df8003230a2b844da8ae719aa131442a885908a6315c2da8907120a2c2458e88b114de290c5cb882f00fe064414581e10cfa06bc472405381161d14417401f8006004402e801f026e1554029808b02320cda029c003026e036c0a48751001a2144047805281332a9c1f683ef1d7901760d681490132160c00884c500b9007600e82888137280407d84a10322028a04cc1150131017602e8894812b26ac19b407b800643cc4888943184101c6001807080ef000c07b8ca68023000c0084071938a3fda034c129027a3b42031c4f902ae43cc010c00310f6124a006c003001a00464e281491fed00360018011137e01c4001800d002226fc03190af016e000c4df90af0e4608ec0cb874701621e1a008c00300420414001809500421d54008807b001a01dc03483c70142045415a8f8b1cde3ad40c080510332123a04ac021002201ec0068123024e055415e84ad111a2dfc5c48b811e46348c4f889b5002602540969105000602843aa944928ee123c0be8232812b000c2328453041a142c29884b91bb237fc5578b9f1ab602042ad91f08107000c3aa8149018a056404992628043000c008807b001a0084228808301ee042c42184ad098a142c56f8ae11e46335457389b50e92004c2c3808b200227ba041c0210022020c00640678c36019c035815905be03a404d406783721c040338c3e80f7000c3368629002201ec05586c1015a025418c40c5828e057c9a6827481071c845c48d23010502ae0018629012a14bc4e4800d002201ec02083c7022a02aa061c4b70183000c0a384df016b074c08e40ab800618a42978755028e082408e81d309be085c65185b9134a08dc64786a120690106001875509f2055c0208273042e074a04ac00300f60044006808315c633fc39089c91fe9020e8c28f3502a501ee006807b00970be400186c1015e18a41018205032e064c3a38785091e1a84025407b801a048c15e949300420044229800d02aa12b4057850b096e051c020c0030c5214bc3aa811d04ea01ec0a581c91fdd0086008800d02aa048c9758126803b005c01081e6801b000c008800d137e272415e8095003a222c5c48d230082020c0348f3501420ad40b1877f0f020142050c00328a20362034c451057a222c5c48d23150e2dfc7918069011612b40098c8518224afa020c095008102760848188803b007404ac003002200344e48083098a26fc5118094812f05240a140958006004400689c9010613144df82bd11162e2469191750219020e001800d137e272403bc2bd0022222c5c48d23035a3cd400f406d8006055c27c812904be052c08a82b924620e4443d832a801b000c006806d00e318bc037c72317cd01b6006804300c700443918893170226d422991ec80bb4a645c4404b8fea0ca42cf400d8006004400687550096114402e862f0f161e240f6852f125e123c04586970d2a045c03184ad00da12dc285829915ba03b407d8d0d0226049478f406d80061d54741821919a5018e31780b5022a05948c38a8080bb00443908b891a463cd4001801100c6017408a8069125e0ad4126940d091e393410b822b02b23ad2034c0030e422e044da89f117122a1c228808b1e5208343a285312002))) (q (q (ReplayFast.packedGroup 6 0x113c0174027800626ec01893a9004d00c600180110116113c002833723ba2e244f98e8b1af900be3b98b53169a3a2c6918de503ca001c2098510805b00340088ac90ee5001e008808b089e00140038aae804f000c00284f902ae21d4085839716b631f48ed8e93085a09b200ec5df0029006e00189bd01f1005e0818076802b00346a08011800600140088151002a272c7064015801a004418480308023000c002801108a6005c00a8763028e04e400d8b53169a348c67f8511096e0f4495d8155022a04a4053401b8006003400b80050022005409c81470ee21dcc08f86fb0bc24be4343801b003a03f494b401d8952114c8da82b114022e2474580ba8037055408a81a50036029a00ac003001a005c0088453000a04e498e851315c22b8c5728cd5136a33fc67184010ee6047c5008b310bc21d0c343868503ca0784480801506d1006e10b8128802f000c0028763002d0046001800500221d8c00e8c5b003612b425184a9137622ac55c8026803730dc00e8c5b003603f4a4a401b800600340028011003a316c2c1802d0c7e178419b8ce117124be469186870d06144c28784b90872160c00d8d61155e2dfc5c48b8114723c8c74589f100260204133402d801a1dcc0138b5309723492013c00d0ee62d3467f801b0152359a00ec00302aa00140a38763022a00bc053849500d1006e513880e80230014008872f002f000c093815709f209cc10b821900d9004600680110ee22d3467f833718b50046001812700c6001600680050022038400b8453003a08fc00d918515be2b847918cbf19aa26d401f80270e661cdc0168033095a0034421865d0e92004c50140338006003462087ed120a24dc469906c805b003400180270e6e005c00880e1003a006c8c28ae519c62b844da8ae719aa114c346917a804f003400e801101c2006c26291ae80370034001801119f2040c00e823f00350076001800d003a1cdc39980050022038408180ef095a210c2ef80170ee633bc5a484bb098232fc814401d80060034002801101c2040c07784ad1086177c67c8123002e114c3b6807d16922d4c25b84bb098213140f88f23197e3a2c1cb854312e20c0445988b1291a2abc5358027003a0d0a013c00d0022038400b84530136001200bc00d0006004400289c3002e210c65287eb126e009c836890912e9009e0018011138633e400280171086329449b9121008e1bec9d48d0b048e4a2200bc00300661cbc0088cf9002e270c0168026806700440208c59001a06bc02385e10022038400b844f000a00d4262803b03ca00cc098813314a233545418ae1050e142425182151b0e295c13e83d7054a0b62020c00d0006004402385df0bc218fc37d80e1000a3a245918041009246d2020c00d0022038400b844f000a00d42628040808f003400b801101c200d42628946808314240208add1b3a035a020c50915be3c8c00987491ab500ee006801101c2005c2278035098a06bc84e8a4f03c900d60088017005a00d2019c1e5149e094a016c00d002203840168004802f316c008c00d000600142c18011002e00cc02a8d19112a33842ef863f0bc22e245c0873700623a2c54389b524e100ce0068003002200142c18d190bbe270401d40178022015400280170022160c0458033008e01045a98b4d1d162a1c67f8de503a2223c3a2857d0afe21648968a0115f63fac2484047801a000c37d85df01a90106006808b000a34742c1876b1aee1ccc02086af0a521cac328888f17123a2c5438a1103a223ac6ec81df049208ba020c08b000a34742c180f301f6010444788550e5615fc3138b070b562a1c5088b0b03a20f5c4fb84cb060607ba020c00501f603cc0458b8917023a2c54389f103a200dc2bf88eb1cca077a019c0030022271c0b340178022054400b402d801a177c2568d40802300340028583066e34646708b89170e18fc2f087371a46338c0c68651141246d434c4005800600340198005047e03e2002c011000a000c4e08111022a14943208d73212a0fe41fd8717069a0de411840058066001422a8115005a0104021c00d098a21340ea8ee327de18fc2f085d90e6e2932020c14503f2092c0e9402d800a00cc22a801123ba022c07f84bb09820262002c003002226ec1108011000a000c019844f022a00b40a2804116a6348c2889111096e054c44281f90032074a020c003001a00b40a28011022a00cc4dd87730ee21bec3978c77227a2dc425b91b115c633fc3d6834502a63e1406d8f590f3900b60068003002200cc22789bb23ba2b2425b84c5009d00460068011005900fe0398d4480230034019844f002203dc01f823f0e062d4c69181fd188e00343818b4b136a2d346f28b531d16022c43081e7264a08342da8d54807f000c00880f70206329a019c03f0062003401f8033098a0104229811500861f848ba8ee30c7e178457187371646126a021c0030255010600180cd007f0044081801102aa04546bc821d0c260232016c01101c1005e0018fec80230c24006c003002218bc00b89c90eaa1e2c0068851005a28d434a8c21126e1c12016c0030022041400bc017000600442c340178006004431789c9002e01ba00fc07f22ed005e001801f002e00b426280110c5e27240068851108612b403884530a122b7c65f87511fe21e2437d848f12da1a5423b402d8006) (ReplayFast.packedGroup 6 0x16413a823b13fa241425b8f01173600d4340837707aa00e200ac015020600c40a38b49169a2d2c6278de5136a010c03880bb0371010e0058031027201040478147013a040c30d85a100da155406589070afa22b4035815f0e0203341df822d108601ec4be40318062010c00a8065969a33fc06d80f11129010e01880338216040c06d80a5008602b2018c00b006200545a98b4d1a4633fc058805d00be05540198435022a03540bb80a680bf02c408e80b70192009c083805b8206016a010c0711882015c3f681d7024603640a28031021a220c01080df06521ca433c897c80430274397808100da01a402f849701ee05da007c00d08022e2469180b90192047a005c01516a6348c5a68cff001e0394010800b017a353a005c0e5066e002a007c0e5001e036c19b81030216044c052804380fe052a007c0e5016e03e40138435066e031a005c147011e040c04e809f0016186c036800f00fa01fc2dc85bb022e02aa007c147011e03a40dc8065018601d2000c04300010016002800e80f301e40004061800a0182011c005004502f600080050179041e1588000800700140018106809b00140264089800a0222063c003000a031a08fd1b5000104760e2800081230014048400d8d1a003208dc005072904660028796822f000c2b74111800a000c58b410f8002000c0ce410d800a0902084c1410001041600193a88203001495740e5800a039207fc6db001903ee00181ca81f3444400040f7800a084a07ac0050f9103ce00281fe81e300140fa40efa78e0032076c003231903ae00192f881d3000c00294bc81cf338400640e383aa0002070c0051e21037e769800c81bb49fc00040d9847e003206bc00527c5035600281b681a716cc00640d1800a000c0d140cf800a066a066c00502f9032e002817a81934a5c00040c580064a52061c005262503060028bca8177000c76140b9a432000205bce6d000102d6001913c8163461400040af85fa0002056c00502d102ae0018fd08153000c3ae40a380061d5a050c0031375027e00189c2813b000c67c409b8006221204cc005000636d204bc00518fd025600281ba81270014774408f80061d8a046c0031bc5022e00184f8810f000c2784085800613da041c0031c4d020667d800c80ff0014049407d800a056203dc003137901de1e3800080eb001475a4073800a0812038c005015901be0018c2080db000c79c4069800626ba033c0010ffe0032031c00310f1017e27d800080bb0014096405b800603ba02cc0cb0001015e001893680ab18fc00640538bc20032028c4a30001013e39b800c80971304000404989760002023c0050325011600281bc80831144000403f8bbe003201dc513000100e600188e4806f143c00040358a1a0002019c511000100c62628000805f001404f402da1be0002015c771001900a63b7800c804f12b4000400b800626ec0054021800a000c23e812d0ec6001c1028f110fe6247489e807a8027000c2c192f90e8614a459e8af5066e2dfc7918c4f197e004c2bb8b1312d9007e0018005025a005c0ff92951e0205c42368a0c80170014001800701ea002c0d181ff252a0f7c78880510e9e38ba00ec003000a13e40ab818302a605fc04e8274802f00140038f1702b207fc63f8fa10729001e0028197000d00563b9800c802300140ff8011000e3ad2008c005032e194c0ff8f0100a1001e002800303264dcc4cf40018002001600180050022001c2758763028e09d400a80f102063ce408980a500ca163401480b8802b000c008801508aa00143b1800709d6051c13a81a9002e160c44a805517122e040458e8b150e27c44da81e3003e074416f80370afa24140c884190f8e1a2451c8b9511c9005e001800d000a1d8c00384eb028e09d400882510222045404380a71382147402b80b9084600ac0e786630475005600180050ec6001c275814704e6271c10c8bdf0a41001e0018005028e1d8c0038145002a3b0c79c814b0b1a047200ac00d000600742f0863f0022005c00a844f000a160c19b8ce11e7a2e02003c00d000600742f0863f000a051c3b18011089e022c00381031e7215547ae857d25f22c1c343925a800f0054008808b002e113c19b802723ba2e245c084a30952087c003401d801a000c0088017002a00140a387630fc2350425b84850952137c139802f0436051406085bf0ace052a00bc005028e04540b780310df6069410b8017028a02d200bc00d00060454002816f0062178431f80110042113c0228ac905a9005600e8011002e113c00a802d0b060f1c0eb8895004e47745c48b81094612a425f80079d1627c4003402d801a000c2ef89bb0df600143b18cf9275237bc27b8fa6804f02540084015803a005c008801503ae0f1c6a740158006005c00a84ad137600140a38763002200b40818cf902ea4ea43768c21126e16f40ad80dd02390076001800d000a051c3b184f9110a378c26f82730436009c00e8003000a1d8c4dd8e5f1bde16f44fa8dc6804f000c0028763028e13e4139821b09be005c25684a3095226ec72f80270b7a05141004017801a000c0028763022a005c01886fb0bbe26ec01c4031801a0044002844f005a359c0a280c28043000c08a8005028e1d8c27c888502a607ec6f18021003209cc5ad8059085a086c0e786a1026900be00680110116)) (q (ReplayFast.packedGroup 5 0xec08f8b23009e039a001c00f0012000c00087f300c60054000805721e5003e00a8001020900360058583000d002e00180150002002404e8105001601ba001c001002a028c05480e1000500260008015014100160008009002a0012003c0e50003004c003807d0002023c10b80ce8003001c02e8041005e05dc035800f000203c403280e3112a0034025804917122e045578a87136a241c1f982e0801f0054004800700ba01c4020802f02ee01ac00d801f0b9e02bc583857e800f005400c801d0026003c0a3808f019e001c07980d1002e085c02c8275011a025c25b80c5007a0ff41f08021066e2e245c08a871a4626d401a802d120a014400894bb01da4892008c013002a002400780f3011a00f4047814704ea12dc0038059002e034400880c1019e085c04b80c507fa008419b8b891a4600d40288b81136a241401689f107c2237c3448dd90aea2e4c012402180260054081809d00f6186c4bb80570b79003e00980210052003c0138115004605da014c01d00320084032800d01de194401480fd01ba047408f8dd9009200da014c11503f5009e0108027001f003c5a98b4d1a4633fc02f402780420454053815500820002010c0130206050c01081770166008e023823a8043005400d8033013a040c38081b9003e00842b38f630181007e00c8015003a00cc02d80b115ca338c57089b515ce2b7c62780410206006c04e80ef0056241c482872f01f6186c2d08374803b0154004401980a6002200ac03f0011004e37d80088017015c6524009801600c40a3808f0026026c045808d002a008c07880f3112a009c0338b7f0012020a00ac08b0136023c0a9801d003201f2009c031028e002c00a803d0086002c018803d002a00e419b802917122e0454389f1002601ac02e807d0afe15f402080bf0a5a1a0ca0f82de802700540058031007a0cdc5c089b516fe313c01c80290b06051c009804100ee241434d868500f20efc36c80ea8027002c018803d011e051c00f80270026033402682190235007e0798093003d004e00a800b006200f419b8b81136a2dfc65f80390052160c003808f00ce25b407f892300261a043428905086a0164039809901a60974119403d800e04540448061007a021404380c5023208c407a8217012e01d41fc80d30d2601141aa4063816a01ba022c08f028e0cb4031882b0c3d00f60308115000e023c0a3827301ae024413a8219008a0f7c08c82950ce600f2030c115011e01f410b8101194500e65a68cff066e00e2021c14500e202f40dc809500c100e65a68cff0f662d2c4da8b531a46001c0478147022a1c9444a8893101e03cc2ec885915a6) (ReplayFast.packedGroup 1 0x98001001200544be40018006005400088be800702d4001800b001a001400c801d000e00540008111066e043c5c48d230212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700641 : (runProg 6 (evenMask 217) (s700641,get4 s700641 0) p700641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  intro h14 h16 h24 h39 h40 h44 h64 h80 h94 h116 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u116 Z2676 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z615,Z3326,Z615,Z615⟩,(R u89 Z1323 89),(R u103 Z2013 103)⟩,⟨⟨Z156,Z2831,Z156,Z156⟩,⟨Z898,Z3510,Z898,Z898⟩,Z1444,Z2170⟩,⟨⟨(R Z272 u14 14),(R (R Z3075 u44 44) u64 64),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1042,Z3654,Z1042,Z1042⟩,Z1603,Z2337⟩,⟨⟨(R Z403 u80 80),Z3222,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1180,Z3828,Z1180,Z1180⟩,Z1846,Z2478⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2718 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u78 Z654 78),Z3372,(R u78 Z654 78),(R u78 Z654 78)⟩,(R u89 Z1369 89),(R u103 Z2057 103)⟩,⟨⟨Z179,Z2876,Z179,Z179⟩,⟨(R Z934 u81 81),Z3540,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1497 u94 94),(R u105 Z2211 105)⟩,⟨⟨(R u78 Z293 78),Z3101,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1082,Z3703,Z1082,Z1082⟩,(R (R Z1655 u80 80) u94 94),(R u78 Z2370 78)⟩,⟨⟨(R u78 Z503 78),Z3241,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1230,Z3858,Z1230,Z1230⟩,Z1871,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2748,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z737,Z3418,Z737,Z737⟩,Z1404,Z2073⟩,⟨⟨(R u1 Z195 1),Z2984,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z979,Z3582,Z979,Z979⟩,Z1559,Z2267⟩,⟨⟨Z332,Z3141,Z332,Z332⟩,⟨(R Z1119 u24 24),Z3755,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1751,(R Z2404 u39 39)⟩,⟨⟨Z546,Z3294,Z546,Z546⟩,⟨Z1246,Z3876,Z1246,Z1246⟩,Z1929,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2808 u39 39),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z764,Z3463,Z764,Z764⟩,Z1426,(R u41 Z2124 41)⟩,⟨⟨(R u65 Z232 65),Z3018,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3616,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1584,(R u41 Z2295 41)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3176,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1164,Z3776,Z1164,Z1164⟩,(R (R Z1791 u33 33) u39 39),Z2427⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3310,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1288,Z3903,Z1288,Z1288⟩,Z1955,(R u116 Z2660 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u116 Z2680 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z632,Z3332,Z632,Z632⟩,(R u25 Z1342 25),(R u103 Z2017 103)⟩,⟨⟨Z160,Z2840,Z160,Z160⟩,⟨(R Z907 u17 17),Z3521,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1453 25),(R u41 Z2184 41)⟩,⟨⟨(R u78 Z281 78),(R u116 Z3080 116),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1051,Z3663,Z1051,Z1051⟩,(R (R Z1627 u16 16) u24 24),Z2346⟩,⟨⟨Z475,Z3227,Z475,Z475⟩,⟨Z1186,Z3832,Z1186,Z1186⟩,(R u116 Z1852 116),(R Z2485 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2725 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u78 Z702 78),Z3385,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u89 Z1379 89),(R u103 Z2061 103)⟩,⟨⟨Z183,Z2886,Z183,Z183⟩,⟨Z943,Z3555,Z943,Z943⟩,Z1511,Z2255⟩,⟨⟨Z303,Z3109,Z303,Z303⟩,⟨(R Z1091 u81 81),Z3716,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1723,(R u78 Z2374 78)⟩,⟨⟨Z512,Z3250,Z512,Z512⟩,⟨Z1234,Z3862,Z1234,Z1234⟩,Z1891,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2752,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z742,Z3428,Z742,Z742⟩,Z1408,Z2082⟩,⟨⟨(R u1 Z205 1),Z2990,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z985 u81 81),Z3591,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1563,Z2272⟩,⟨⟨(R u103 Z336 103),(R Z3152 u121 121),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1127,Z3759,Z1127,Z1127⟩,Z1755,Z2412⟩,⟨⟨Z556,Z3298,Z556,Z556⟩,⟨Z1250,Z3880,Z1250,Z1250⟩,Z1933,(R Z2600 u52 52)⟩⟩,⟨⟨⟨Z139,(R u103 Z2816 103),Z139,Z139⟩,⟨Z768,Z3488,Z768,Z768⟩,Z1430,(R Z2143 u44 44)⟩,⟨⟨(R u65 Z239 65),Z3031,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1020,Z3620,Z1020,Z1020⟩,Z1588,(R u105 Z2308 105)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z3180 u64 64),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1168,Z3791,Z1168,Z1168⟩,(R u103 Z1808 103),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z593,Z3314,Z593,Z593⟩,⟨(R u25 Z1292 25),Z3910,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1971 u118 118),(R u116 Z2664 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2688 49),Z35,Z35⟩,⟨(R (R Z640 u9 9) u14 14),Z3339,(R (R Z640 u9 9) u14 14),(R (R Z640 u9 9) u14 14)⟩,(R u25 Z1352 25),(R u103 Z2021 103)⟩,⟨⟨Z165,(R (R (R Z2864 u24 24) u40 40) u64 64),Z165,Z165⟩,⟨Z922,Z3528,Z922,Z922⟩,(R u25 Z1465 25),(R u105 Z2197 105)⟩,⟨⟨Z285,(R u116 Z3086 116),Z285,Z285⟩,⟨(R Z1067 u17 17),Z3672,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u78 Z2359 78)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3231,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1195,Z3848,Z1195,Z1195⟩,(R u116 Z1856 116),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z3394,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,(R u89 Z1383 89),(R u103 Z2065 103)⟩,⟨⟨Z187,Z2958,Z187,Z187⟩,⟨Z955,Z3561,Z955,Z955⟩,(R Z1521 u14 14),Z2259⟩,⟨⟨Z314,(R Z3126 u57 57),Z314,Z314⟩,⟨Z1101,Z3735,Z1101,Z1101⟩,Z1728,Z2385⟩,⟨⟨Z522,Z3259,Z522,Z522⟩,⟨Z1238,Z3866,Z1238,Z1238⟩,(R u103 Z1901 103),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2787,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z746 u16 16),Z3436,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1412,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u1 Z212 1),(R Z2997 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z991,Z3603,Z991,Z991⟩,Z1570,(R u41 Z2277 41)⟩,⟨⟨Z343,(R Z3157 u121 121),Z343,Z343⟩,⟨(R Z1144 u118 118),Z3763,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z1762 u97 97),(R u103 Z2416 103)⟩,⟨⟨(R Z564 u73 73),Z3302,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1256 25),Z3884,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1943,(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨⟨Z148,Z2820,Z148,Z148⟩,⟨(R Z773 u80 80),Z3498,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1434,(R u105 Z2147 105)⟩,⟨⟨Z251,Z3044,Z251,Z251⟩,⟨Z1027,Z3639,Z1027,Z1027⟩,Z1595,(R u105 Z2315 105)⟩,⟨⟨Z389,(R Z3184 u64 64),Z389,Z389⟩,⟨(R Z1172 u24 24),Z3813,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1818,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z600,Z3318,Z600,Z600⟩,⟨(R u25 Z1296 25),Z3916,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1975 u118 118),(R u116 Z2668 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2698 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u78 Z647 78),Z3355,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u25 Z1356 25),(R u103 Z2026 103)⟩,⟨⟨Z175,(R u116 Z2872 116),Z175,Z175⟩,⟨Z928,Z3534,Z928,Z928⟩,(R u89 Z1486 89),(R u105 Z2207 105)⟩,⟨⟨Z289,(R u116 Z3093 116),Z289,Z289⟩,⟨Z1072,Z3679,Z1072,Z1072⟩,Z1641,Z2366⟩,⟨⟨Z499,(R Z3235 u64 64),Z499,Z499⟩,⟨Z1199,Z3854,Z1199,Z1199⟩,(R u116 Z1861 116),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u78 Z722 78) u94 94),Z3412,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,Z1400,Z2069⟩,⟨⟨Z191,Z2963,Z191,Z191⟩,⟨Z968,Z3575,Z968,Z968⟩,Z1555,Z2263⟩,⟨⟨Z328,Z3134,Z328,Z328⟩,⟨Z1115,Z3747,Z1115,Z1115⟩,(R Z1736 u33 33),Z2392⟩,⟨⟨(R Z538 u9 9),Z3263,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1242,Z3872,Z1242,Z1242⟩,(R u103 Z1912 103),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z750,Z3446,Z750,Z750⟩,Z1416,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u65 Z225 65),Z3006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1010 u24 24),Z3612,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1579,(R u41 Z2287 41)⟩,⟨⟨Z347,Z3166,Z347,Z347⟩,⟨Z1148,Z3769,Z1148,Z1148⟩,Z1774,(R u103 Z2423 103)⟩,⟨⟨Z573,Z3306,Z573,Z573⟩,⟨(R u89 Z1272 89),Z3896,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1947 u40 40),(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z152,(R u103 Z2827 103),Z152,Z152⟩,⟨Z883,Z3505,Z883,Z883⟩,Z1438,(R u105 Z2151 105)⟩,⟨⟨Z263,Z3052,Z263,Z263⟩,⟨(R u116 Z1033 116),Z3647,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1599,Z2326⟩,⟨⟨Z398,(R (R Z3208 u94 94) u118 118),Z398,Z398⟩,⟨Z1176,Z3823,Z1176,Z1176⟩,(R (R Z1841 u40 40) u52 52),Z2469⟩,⟨⟨Z607,Z3322,Z607,Z607⟩,(R u89 Z1316 89),(R u103 Z2006 103),(R u116 Z2672 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u116 Z2677 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z616 u80 80),Z3327,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u89 Z1324 89),(R u103 Z2014 103)⟩,⟨⟨Z157,(R u103 Z2832 103),Z157,Z157⟩,⟨Z899,Z3512,Z899,Z899⟩,Z1447,(R u41 Z2181 41)⟩,⟨⟨(R u78 Z275 78),(R (R Z3076 u44 44) u52 52),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1044,Z3656,Z1044,Z1044⟩,Z1605,Z2340⟩,⟨⟨(R Z404 u80 80),Z3223,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1182,Z3829,Z1182,Z1182⟩,(R u116 Z1847 116),Z2482⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2719 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z658,Z3375,Z658,Z658⟩,(R u89 Z1370 89),(R u103 Z2058 103)⟩,⟨⟨Z180,(R u116 Z2883 116),Z180,Z180⟩,⟨Z936,Z3542,Z936,Z936⟩,Z1502,(R u105 Z2212 105)⟩,⟨⟨Z296,Z3105,Z296,Z296⟩,⟨Z1083,Z3704,Z1083,Z1083⟩,(R (R Z1656 u80 80) u94 94),(R u78 Z2371 78)⟩,⟨⟨(R u78 Z504 78),Z3244,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1231,Z3859,Z1231,Z1231⟩,Z1879,(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2749,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z739,Z3420,Z739,Z739⟩,Z1405,Z2074⟩,⟨⟨(R u1 Z199 1),Z2985,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z980,Z3585,Z980,Z980⟩,Z1560,Z2268⟩,⟨⟨(R u103 Z333 103),Z3145,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1120,Z3756,Z1120,Z1120⟩,Z1752,(R Z2408 u39 39)⟩,⟨⟨Z547,Z3295,Z547,Z547⟩,⟨Z1247,Z3877,Z1247,Z1247⟩,Z1930,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2810 u39 39),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z765,Z3464,Z765,Z765⟩,Z1427,(R u41 Z2125 41)⟩,⟨⟨(R u65 Z233 65),(R Z3023 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1016,Z3617,Z1016,Z1016⟩,Z1585,Z2300⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3177,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1165,Z3778,Z1165,Z1165⟩,(R u103 Z1796 103),(R u103 Z2428 103)⟩,⟨⟨(R Z589 u44 44),Z3311,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u25 Z1289 25),Z3904,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1957,(R u116 Z2661 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2681,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z633,Z3333,Z633,Z633⟩,(R u25 Z1343 25),(R u103 Z2018 103)⟩,⟨⟨Z161,(R (R (R Z2861 u40 40) u52 52) u64 64),Z161,Z161⟩,⟨(R Z908 u17 17),Z3522,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1454 25),(R u41 Z2185 41)⟩,⟨⟨(R u78 Z282 78),Z3081,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1052,Z3665,Z1052,Z1052⟩,(R (R Z1628 u24 24) u64 64),(R Z2354 u14 14)⟩,⟨⟨(R (R Z480 u9 9) u14 14),Z3228,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,⟨Z1187,Z3842,Z1187,Z1187⟩,Z1853,(R Z2486 u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2726 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u78 Z704 78),Z3390,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u89 Z1380 89),(R u103 Z2062 103)⟩,⟨⟨Z184,(R Z2890 u118 118),Z184,Z184⟩,⟨Z944,Z3557,Z944,Z944⟩,Z1513,Z2256⟩,⟨⟨Z305,Z3113,Z305,Z305⟩,⟨(R Z1093 u81 81),Z3722,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1724,(R u78 Z2375 78)⟩,⟨⟨Z517,Z3252,Z517,Z517⟩,⟨Z1235,Z3863,Z1235,Z1235⟩,(R (R Z1897 u33 33) u39 39),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2753,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z743,Z3430,Z743,Z743⟩,Z1409,(R u41 Z2085 41)⟩,⟨⟨(R u1 Z206 1),Z2991,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z986 u81 81),Z3596,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1567,Z2273⟩,⟨⟨Z340,(R Z3153 u121 121),Z340,Z340⟩,⟨Z1133,Z3760,Z1133,Z1133⟩,Z1756,(R u103 Z2413 103)⟩,⟨⟨Z557,Z3299,Z557,Z557⟩,⟨Z1251,Z3881,Z1251,Z1251⟩,Z1934,(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨⟨Z141,Z2817,Z141,Z141⟩,⟨Z769,Z3493,Z769,Z769⟩,Z1431,(R u105 Z2144 105)⟩,⟨⟨Z244,Z3032,Z244,Z244⟩,⟨(R u116 Z1024 116),Z3632,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1589,(R u105 Z2309 105)⟩,⟨⟨Z382,(R Z3181 u64 64),Z382,Z382⟩,⟨(R Z1169 u24 24),Z3792,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u103 Z1809 103),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z594,Z3315,Z594,Z594⟩,⟨(R u25 Z1293 25),Z3911,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1972,(R u116 Z2665 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2692 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z641 u9 9) u14 14),Z3341,(R (R Z641 u9 9) u14 14),(R (R Z641 u9 9) u14 14)⟩,(R u25 Z1353 25),(R u103 Z2022 103)⟩,⟨⟨Z172,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z172,Z172⟩,⟨Z923,Z3530,Z923,Z923⟩,Z1471,(R u105 Z2198 105)⟩,⟨⟨Z286,(R u116 Z3089 116),Z286,Z286⟩,⟨(R Z1068 u17 17),Z3674,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2363⟩,⟨⟨(R u78 Z496 78),(R Z3232 u64 64),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1196,Z3849,Z1196,Z1196⟩,Z1857,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u78 Z719 78) u80 80),Z3395,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1392,(R u103 Z2066 103)⟩,⟨⟨Z188,Z2959,Z188,Z188⟩,⟨(R Z960 u17 17),Z3564,(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1523 u14 14),Z2260⟩,⟨⟨Z317,(R Z3130 u57 57),Z317,Z317⟩,⟨Z1105,Z3739,Z1105,Z1105⟩,Z1729,Z2386⟩,⟨⟨Z529,Z3260,Z529,Z529⟩,⟨Z1239,Z3868,Z1239,Z1239⟩,Z1905,(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2789,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z747 u16 16),Z3437,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1413,(R u105 Z2101 105)⟩,⟨⟨(R u1 Z213 1),Z2999,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z992,Z3604,Z992,Z992⟩,Z1571,(R u41 Z2281 41)⟩,⟨⟨(R u103 Z344 103),Z3158,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3764,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R Z1763 u97 97),(R u103 Z2417 103)⟩,⟨⟨Z565,Z3303,Z565,Z565⟩,⟨(R u25 Z1257 25),Z3885,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1944,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z149,(R u103 Z2821 103),Z149,Z149⟩,⟨(R Z774 u80 80),Z3500,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1435,(R u105 Z2148 105)⟩,⟨⟨Z257,(R Z3046 u121 121),Z257,Z257⟩,⟨(R u116 Z1028 116),Z3641,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1596,(R u105 Z2319 105)⟩,⟨⟨Z391,Z3190,Z391,Z391⟩,⟨(R Z1173 u24 24),Z3820,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1822,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z601,Z3319,Z601,Z601⟩,(R u25 Z1297 25),(R Z1976 u118 118),(R u116 Z2669 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2699 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u78 Z648 78),Z3357,(R u78 Z648 78),(R u78 Z648 78)⟩,(R u25 Z1357 25),(R u103 Z2027 103)⟩,⟨⟨Z176,(R u116 Z2873 116),Z176,Z176⟩,⟨(R Z930 u81 81),Z3536,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u89 Z1490 89),(R u105 Z2208 105)⟩,⟨⟨(R u78 Z290 78),Z3094,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,Z3697,Z1076,Z1076⟩,Z1650,Z2367⟩,⟨⟨Z500,(R Z3236 u64 64),Z500,Z500⟩,⟨Z1200,Z3855,Z1200,Z1200⟩,(R u116 Z1863 116),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z3413,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,Z1401,Z2070⟩,⟨⟨Z192,(R Z2970 u57 57),Z192,Z192⟩,⟨Z969,Z3577,Z969,Z969⟩,Z1556,Z2264⟩,⟨⟨Z329,Z3135,Z329,Z329⟩,⟨(R Z1116 u24 24),Z3749,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1737 u33 33),Z2398⟩,⟨⟨Z543,Z3291,Z543,Z543⟩,⟨Z1243,Z3873,Z1243,Z1243⟩,(R u103 Z1913 103),Z2575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2796,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z761,Z3447,Z761,Z761⟩,Z1417,Z2117⟩,⟨⟨(R u65 Z226 65),Z3007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3613,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1581,(R u41 Z2288 41)⟩,⟨⟨Z353,Z3167,Z353,Z353⟩,⟨Z1160,Z3771,Z1160,Z1160⟩,Z1775,Z2424⟩,⟨⟨Z579,Z3307,Z579,Z579⟩,⟨(R u89 Z1273 89),Z3898,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R Z1948 u40 40),(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z153,Z2828,Z153,Z153⟩,⟨Z894,Z3506,Z894,Z894⟩,Z1439,(R u105 Z2152 105)⟩,⟨⟨Z266,Z3056,Z266,Z266⟩,⟨(R u116 Z1034 116),Z3649,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1600,Z2329⟩,⟨⟨(R Z400 u80 80),(R (R Z3209 u94 94) u118 118),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1177,Z3825,Z1177,Z1177⟩,(R (R Z1842 u44 44) u52 52),Z2472⟩,⟨⟨(R Z612 u80 80),Z3323,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1317 89),(R u103 Z2007 103),(R u116 Z2673 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u116 Z2678 116),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z617 u80 80),Z3328,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1340 u94 94),(R u103 Z2015 103)⟩,⟨⟨Z158,(R u103 Z2833 103),Z158,Z158⟩,⟨Z902,Z3514,Z902,Z902⟩,(R u25 Z1448 25),(R u41 Z2182 41)⟩,⟨⟨Z276,(R (R (R Z3077 u44 44) u52 52) u64 64),Z276,Z276⟩,⟨Z1045,Z3658,Z1045,Z1045⟩,Z1606,Z2341⟩,⟨⟨(R Z405 u80 80),Z3225,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1183,Z3830,Z1183,Z1183⟩,Z1848,(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2720 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z659,Z3378,Z659,Z659⟩,(R u89 Z1371 89),(R u103 Z2059 103)⟩,⟨⟨Z181,(R u116 Z2884 116),Z181,Z181⟩,⟨Z941,Z3543,Z941,Z941⟩,Z1504,Z2221⟩,⟨⟨Z300,Z3107,Z300,Z300⟩,⟨Z1084,Z3706,Z1084,Z1084⟩,(R (R Z1658 u80 80) u94 94),Z2372⟩,⟨⟨Z505,Z3246,Z505,Z505⟩,⟨Z1232,Z3860,Z1232,Z1232⟩,Z1880,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2750,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z740,Z3424,Z740,Z740⟩,Z1406,Z2075⟩,⟨⟨(R u1 Z200 1),Z2988,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z981,Z3587,Z981,Z981⟩,Z1561,Z2269⟩,⟨⟨Z334,Z3146,Z334,Z334⟩,⟨(R Z1121 u24 24),Z3757,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1753,(R u103 Z2410 103)⟩,⟨⟨Z548,Z3296,Z548,Z548⟩,⟨Z1248,Z3878,Z1248,Z1248⟩,Z1931,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2813 u39 39),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z766,Z3465,Z766,Z766⟩,Z1428,(R u41 Z2126 41)⟩,⟨⟨(R u65 Z237 65),(R Z3025 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1018,Z3618,Z1018,Z1018⟩,Z1586,(R u105 Z2303 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3178,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1166,Z3783,Z1166,Z1166⟩,(R u103 Z1797 103),Z2431⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3312,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u25 Z1290 25),Z3907,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1959,(R u116 Z2662 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2682 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z634,Z3335,Z634,Z634⟩,(R u25 Z1344 25),(R u103 Z2019 103)⟩,⟨⟨Z162,(R (R (R Z2862 u24 24) u52 52) u64 64),Z162,Z162⟩,⟨Z920,Z3524,Z920,Z920⟩,(R u25 Z1460 25),(R u41 Z2186 41)⟩,⟨⟨Z283,Z3082,Z283,Z283⟩,⟨Z1056,Z3668,Z1056,Z1056⟩,(R (R Z1629 u16 16) u64 64),Z2357⟩,⟨⟨(R (R Z481 u9 9) u14 14),Z3229,(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,⟨Z1191,Z3845,Z1191,Z1191⟩,(R u116 Z1854 116),(R Z2487 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2731 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u78 Z706 78),Z3392,(R u78 Z706 78),(R u78 Z706 78)⟩,(R u89 Z1381 89),(R u103 Z2063 103)⟩,⟨⟨Z185,Z2946,Z185,Z185⟩,⟨Z953,Z3559,Z953,Z953⟩,Z1515,Z2257⟩,⟨⟨Z306,Z3119,Z306,Z306⟩,⟨(R Z1094 u81 81),Z3724,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1725,Z2376⟩,⟨⟨Z518,Z3253,Z518,Z518⟩,⟨Z1236,Z3864,Z1236,Z1236⟩,(R u103 Z1899 103),(R Z2548 u52 52)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z744,Z3432,Z744,Z744⟩,Z1410,(R u41 Z2086 41)⟩,⟨⟨(R u1 Z207 1),(R Z2993 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z988 u81 81),Z3598,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1568,Z2275⟩,⟨⟨(R u103 Z341 103),(R Z3154 u121 121),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1142 u94 94),Z3761,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1757,Z2414⟩,⟨⟨(R Z560 u73 73),Z3300,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1252,Z3882,Z1252,Z1252⟩,Z1941,(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨⟨Z146,Z2818,Z146,Z146⟩,⟨(R Z771 u80 80),Z3495,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1432,(R u105 Z2145 105)⟩,⟨⟨Z247,Z3035,Z247,Z247⟩,⟨(R u116 Z1025 116),Z3633,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1593,(R u105 Z2313 105)⟩,⟨⟨Z385,(R Z3182 u64 64),Z385,Z385⟩,⟨(R Z1170 u24 24),Z3801,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u103 Z1810 103),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z595,Z3316,Z595,Z595⟩,⟨(R u25 Z1294 25),Z3914,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R Z1973 u118 118),(R u116 Z2666 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2693 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z643 u9 9) u14 14),Z3351,(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,(R u25 Z1354 25),(R u103 Z2024 103)⟩,⟨⟨Z173,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z173,Z173⟩,⟨Z926,Z3531,Z926,Z926⟩,(R u89 Z1484 89),(R u105 Z2199 105)⟩,⟨⟨(R u78 Z287 78),Z3090,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1070,Z3675,Z1070,Z1070⟩,Z1637,(R u78 Z2364 78)⟩,⟨⟨(R u78 Z497 78),(R Z3233 u64 64),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1197,Z3850,Z1197,Z1197⟩,(R u116 Z1858 116),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3397,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,Z1394,Z2067⟩,⟨⟨Z189,Z2960,Z189,Z189⟩,⟨(R Z962 u17 17),Z3568,(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1525 u14 14),Z2261⟩,⟨⟨(R Z322 u39 39),(R Z3131 u57 57),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1112,Z3743,Z1112,Z1112⟩,Z1730,Z2388⟩,⟨⟨Z531,Z3261,Z531,Z531⟩,⟨Z1240,Z3870,Z1240,Z1240⟩,Z1907,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2791,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z748 u16 16),Z3439,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1414,(R u105 Z2102 105)⟩,⟨⟨Z218,Z3004,Z218,Z218⟩,⟨Z997,Z3608,Z997,Z997⟩,Z1572,(R u41 Z2282 41)⟩,⟨⟨(R u103 Z345 103),Z3163,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3765,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1765,Z2418⟩,⟨⟨Z567,Z3304,Z567,Z567⟩,⟨(R u25 Z1261 25),Z3886,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1945 u40 40),(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z150,Z2822,Z150,Z150⟩,⟨(R Z775 u80 80),Z3501,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1436,(R u105 Z2149 105)⟩,⟨⟨Z259,(R Z3049 u121 121),Z259,Z259⟩,⟨(R u116 Z1030 116),Z3642,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1597,(R u105 Z2320 105)⟩,⟨⟨Z392,(R (R Z3206 u94 94) u118 118),Z392,Z392⟩,⟨Z1174,Z3821,Z1174,Z1174⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),Z2464⟩,⟨⟨Z605,Z3320,Z605,Z605⟩,(R u25 Z1298 25),(R u103 Z2004 103),(R u116 Z2670 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2700 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u78 Z652 78),Z3361,(R u78 Z652 78),(R u78 Z652 78)⟩,Z1366,(R u103 Z2028 103)⟩,⟨⟨Z177,Z2874,Z177,Z177⟩,⟨(R Z932 u81 81),Z3538,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1491 89),(R u105 Z2209 105)⟩,⟨⟨(R u78 Z291 78),(R u116 Z3095 116),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1077,Z3699,Z1077,Z1077⟩,(R (R Z1653 u80 80) u94 94),(R u78 Z2368 78)⟩,⟨⟨Z501,Z3238,Z501,Z501⟩,⟨Z1228,Z3856,Z1228,Z1228⟩,(R u116 Z1864 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z87,Z2746,Z87,Z87⟩,⟨Z724,Z3415,Z724,Z724⟩,Z1402,Z2071⟩,⟨⟨Z193,(R Z2971 u57 57),Z193,Z193⟩,⟨Z970,Z3579,Z970,Z970⟩,Z1557,Z2265⟩,⟨⟨(R u103 Z330 103),Z3139,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1117 u24 24),Z3752,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1749,Z2401⟩,⟨⟨Z544,Z3292,Z544,Z544⟩,⟨Z1244,Z3874,Z1244,Z1244⟩,(R Z1922 u97 97),(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2802,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z762,Z3449,Z762,Z762⟩,Z1418,(R u41 Z2122 41)⟩,⟨⟨(R u65 Z227 65),Z3008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3614,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1582,(R u41 Z2293 41)⟩,⟨⟨Z354,Z3168,Z354,Z354⟩,⟨Z1161,Z3773,Z1161,Z1161⟩,(R (R Z1788 u33 33) u39 39),(R u103 Z2425 103)⟩,⟨⟨(R Z586 u16 16),Z3308,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u89 Z1277 89),Z3901,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1949,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z154,(R u103 Z2829 103),Z154,Z154⟩,⟨Z895,Z3508,Z895,Z895⟩,Z1440,(R u105 Z2153 105)⟩,⟨⟨(R Z268 u14 14),(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u116 Z1035 116),Z3651,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1601,Z2331⟩,⟨⟨(R Z401 u80 80),(R (R Z3210 u94 94) u118 118),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1178,Z3826,Z1178,Z1178⟩,(R (R (R Z1843 u40 40) u44 44) u52 52),Z2473⟩,⟨⟨(R Z613 u80 80),Z3324,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1318 89),(R u103 Z2011 103),(R u116 Z2674 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u116 Z2679 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z618,Z3331,Z618,Z618⟩,Z1341,(R u103 Z2016 103)⟩,⟨⟨Z159,Z2835,Z159,Z159⟩,⟨(R Z904 u17 17),Z3515,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u25 Z1452 25),(R u41 Z2183 41)⟩,⟨⟨Z277,(R (R (R Z3078 u44 44) u52 52) u64 64),Z277,Z277⟩,⟨Z1046,Z3660,Z1046,Z1046⟩,Z1607,Z2343⟩,⟨⟨Z459,Z3226,Z459,Z459⟩,⟨Z1185,Z3831,Z1185,Z1185⟩,(R u116 Z1850 116),(R Z2484 u80 80)⟩⟩,⟨⟨⟨Z61,(R u113 Z2724 113),Z61,Z61⟩,⟨(R Z670 u73 73),Z3384,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1378 89),(R u103 Z2060 103)⟩,⟨⟨Z182,(R u116 Z2885 116),Z182,Z182⟩,⟨Z942,Z3553,Z942,Z942⟩,Z1509,Z2254⟩,⟨⟨Z302,Z3108,Z302,Z302⟩,⟨(R Z1090 u81 81),Z3708,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1712,(R u78 Z2373 78)⟩,⟨⟨(R Z509 u73 73),Z3249,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1233,Z3861,Z1233,Z1233⟩,Z1881,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2751,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z741,Z3427,Z741,Z741⟩,Z1407,Z2076⟩,⟨⟨(R u1 Z201 1),Z2989,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z984 u81 81),Z3589,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1562,Z2270⟩,⟨⟨(R u103 Z335 103),Z3147,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1124,Z3758,Z1124,Z1124⟩,Z1754,Z2411⟩,⟨⟨Z555,Z3297,Z555,Z555⟩,⟨Z1249,Z3879,Z1249,Z1249⟩,Z1932,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2815,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z767,Z3467,Z767,Z767⟩,Z1429,(R u41 Z2127 41)⟩,⟨⟨(R u65 Z238 65),Z3030,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u116 Z1019 116),Z3619,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1587,(R u105 Z2307 105)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3179 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1167,Z3787,Z1167,Z1167⟩,(R u103 Z1798 103),Z2435⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3313,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u25 Z1291 25),Z3908,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1968,(R u116 Z2663 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2686 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z638,Z3337,Z638,Z638⟩,(R u25 Z1345 25),(R u103 Z2020 103)⟩,⟨⟨Z163,(R (R (R Z2863 u24 24) u40 40) u52 52),Z163,Z163⟩,⟨Z921,Z3525,Z921,Z921⟩,(R u25 Z1464 25),(R Z2195 u44 44)⟩,⟨⟨(R u78 Z284 78),Z3085,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1058,Z3670,Z1058,Z1058⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2358⟩,⟨⟨(R Z483 u9 9),Z3230,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1192,Z3847,Z1192,Z1192⟩,Z1855,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2736,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u78 Z715 78),Z3393,(R u78 Z715 78),(R u78 Z715 78)⟩,(R u89 Z1382 89),(R u103 Z2064 103)⟩,⟨⟨Z186,Z2957,Z186,Z186⟩,⟨Z954,Z3560,Z954,Z954⟩,Z1518,Z2258⟩,⟨⟨Z308,Z3120,Z308,Z308⟩,⟨Z1095,Z3733,Z1095,Z1095⟩,Z1727,Z2382⟩,⟨⟨Z519,Z3258,Z519,Z519⟩,⟨Z1237,Z3865,Z1237,Z1237⟩,(R u103 Z1900 103),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z745 u16 16),Z3434,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1411,(R u41 Z2090 41)⟩,⟨⟨(R u1 Z211 1),(R Z2996 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z989,Z3601,Z989,Z989⟩,Z1569,Z2276⟩,⟨⟨(R u103 Z342 103),(R Z3156 u121 121),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3762,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R Z1761 u97 97),Z2415⟩,⟨⟨(R Z562 u73 73),Z3301,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1253,Z3883,Z1253,Z1253⟩,Z1942,(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨⟨Z147,(R u103 Z2819 103),Z147,Z147⟩,⟨(R Z772 u80 80),Z3496,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1433,(R u105 Z2146 105)⟩,⟨⟨Z250,Z3042,Z250,Z250⟩,⟨Z1026,Z3637,Z1026,Z1026⟩,Z1594,(R u105 Z2314 105)⟩,⟨⟨Z386,Z3183,Z386,Z386⟩,⟨(R Z1171 u24 24),Z3803,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1815 u97 97),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z599,Z3317,Z599,Z599⟩,⟨(R u25 Z1295 25),Z3915,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R Z1974 u118 118),(R u116 Z2667 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2694 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u78 Z646 78),Z3352,(R u78 Z646 78),(R u78 Z646 78)⟩,(R u25 Z1355 25),(R u103 Z2025 103)⟩,⟨⟨Z174,(R u116 Z2871 116),Z174,Z174⟩,⟨Z927,Z3533,Z927,Z927⟩,(R u89 Z1485 89),(R u105 Z2200 105)⟩,⟨⟨(R u78 Z288 78),(R u116 Z3092 116),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1071,Z3677,Z1071,Z1071⟩,Z1639,(R u78 Z2365 78)⟩,⟨⟨(R u78 Z498 78),(R Z3234 u64 64),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1198,Z3852,Z1198,Z1198⟩,(R u116 Z1860 116),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z3399,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,Z1399,Z2068⟩,⟨⟨Z190,Z2961,Z190,Z190⟩,⟨Z967,Z3572,Z967,Z967⟩,Z1553,Z2262⟩,⟨⟨(R Z326 u39 39),Z3133,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1114,Z3745,Z1114,Z1114⟩,Z1731,Z2389⟩,⟨⟨(R Z536 u9 9),Z3262,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1241,Z3871,Z1241,Z1241⟩,(R u103 Z1911 103),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z749 u16 16),Z3445,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1415,(R u105 Z2106 105)⟩,⟨⟨(R u65 Z221 65),Z3005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1003,Z3611,Z1003,Z1003⟩,Z1573,(R u41 Z2283 41)⟩,⟨⟨(R u103 Z346 103),Z3165,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3767,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1773,(R u103 Z2422 103)⟩,⟨⟨Z568,Z3305,Z568,Z568⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3893,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1946 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z151,(R u103 Z2823 103),Z151,Z151⟩,⟨Z776,Z3503,Z776,Z776⟩,Z1437,(R u105 Z2150 105)⟩,⟨⟨Z260,(R Z3051 u121 121),Z260,Z260⟩,⟨(R u116 Z1031 116),Z3644,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1598,(R u105 Z2321 105)⟩,⟨⟨Z395,(R Z3207 u94 94),Z395,Z395⟩,⟨Z1175,Z3822,Z1175,Z1175⟩,(R (R Z1840 u40 40) u44 44),Z2467⟩,⟨⟨Z606,Z3321,Z606,Z606⟩,Z1314,(R u103 Z2005 103),(R u116 Z2671 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2705,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u78 Z653 78),Z3363,(R u78 Z653 78),(R u78 Z653 78)⟩,(R u89 Z1368 89),(R u103 Z2029 103)⟩,⟨⟨Z178,Z2875,Z178,Z178⟩,⟨(R Z933 u81 81),Z3539,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1492 89),(R u105 Z2210 105)⟩,⟨⟨Z292,(R u116 Z3096 116),Z292,Z292⟩,⟨Z1078,Z3701,Z1078,Z1078⟩,(R Z1654 u94 94),Z2369⟩,⟨⟨(R u78 Z502 78),Z3239,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1229,Z3857,Z1229,Z1229⟩,Z1866,Z2522⟩⟩,⟨⟨⟨Z88,Z2747,Z88,Z88⟩,⟨Z735,Z3417,Z735,Z735⟩,Z1403,Z2072⟩,⟨⟨Z194,Z2983,Z194,Z194⟩,⟨Z971,Z3581,Z971,Z971⟩,Z1558,Z2266⟩,⟨⟨Z331,Z3140,Z331,Z331⟩,⟨(R Z1118 u24 24),Z3753,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1750,(R Z2403 u39 39)⟩,⟨⟨Z545,Z3293,Z545,Z545⟩,⟨Z1245,Z3875,Z1245,Z1245⟩,Z1924,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2805,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z763,Z3460,Z763,Z763⟩,Z1425,(R u41 Z2123 41)⟩,⟨⟨(R u65 Z231 65),Z3009,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3615,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1583,(R u41 Z2294 41)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3175,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1162,Z3774,Z1162,Z1162⟩,(R Z1789 u33 33),(R u103 Z2426 103)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3309,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3902,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1950 u40 40),(R u116 Z2659 116)⟩⟩,⟨⟨⟨Z155,(R u103 Z2830 103),Z155,Z155⟩,⟨Z896,Z3509,Z896,Z896⟩,Z1442,Z2169⟩,⟨⟨(R Z269 u14 14),(R (R Z3074 u52 52) u64 64),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1036,Z3653,Z1036,Z1036⟩,Z1602,Z2332⟩,⟨⟨Z402,Z3211,Z402,Z402⟩,⟨Z1179,Z3827,Z1179,Z1179⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),Z2475⟩,⟨⟨(R Z614 u80 80),Z3325,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u89 Z1322 89),(R u103 Z2012 103),(R u116 Z2675 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700641 ok700641)
