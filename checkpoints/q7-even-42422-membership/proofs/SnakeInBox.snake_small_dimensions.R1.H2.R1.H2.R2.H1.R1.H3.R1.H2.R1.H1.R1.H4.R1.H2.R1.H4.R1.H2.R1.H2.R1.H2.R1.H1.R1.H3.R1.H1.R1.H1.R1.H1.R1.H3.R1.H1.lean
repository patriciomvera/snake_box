import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s697826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129453998121) (lf 57349) (lf 57349)) (node (lf 87421443301511) (lf 3326231) (lf 87421443301511) (lf 87421443301511)) (lf 97318390292621) (lf 125358017388676)) (node (node (lf 22541666164741) (lf 202317723713640) (lf 22541666164741) (lf 22541666164741)) (node (lf 51131384569877) (lf 3522869) (lf 51131384569877) (lf 51131384569877)) (lf 8855301943827497320616) (lf 121510062301325)) (node (node (lf 24740957921293) (lf 68727732002875) (lf 24740957921293) (lf 24740957921293)) (node (lf 123708011454617) (lf 3359063) (lf 123708011454617) (lf 123708011454617)) (lf 31339638497305) (lf 1810635)) (node (node (lf 1187857) (lf 141304224686273) (lf 1187857) (lf 1187857)) (node (lf 57728185999397) (lf 3449251) (lf 57728185999397) (lf 57728185999397)) (lf 95509714830349899919687724) (lf 141302345375905))) (node (node (node (lf 2483200005) (lf 16846282987) (lf 2483200005) (lf 2483200005)) (node (lf 1261038683667218440) (lf 3522845) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 61027123585063) (lf 57729259987013)) (node (node (lf 110512261111943) (lf 66528306045013) (lf 110512261111943) (lf 110512261111943)) (node (lf 990879889489084556) (lf 3408193) (lf 990879889489084556) (lf 990879889489084556)) (lf 3825639445) (lf 7449665551)) (node (node (lf 112710479093899) (lf 68727329235005) (lf 112710479093899) (lf 112710479093899)) (node (lf 55528894341157) (lf 3514795) (lf 55528894341157) (lf 55528894341157)) (lf 106115288703129) (lf 68725987057693)) (node (node (lf 88520417976457) (lf 3318163) (lf 88520417976457) (lf 88520417976457)) (node (lf 792726454291169416) (lf 3506557) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691372719) (lf 7315726437))) (node (node (node (lf 1006706695) (lf 68727060930637) (lf 1006706695) (lf 1006706695)) (node (lf 7969714099905612644488) (lf 3309863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 131403384971431) (lf 972891882211819716)) (node (node (lf 1006739467) (lf 66528440279127) (lf 1006739467) (lf 1006739467)) (node (lf 10551960982613777367054) (lf 3375433) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1499191) (lf 132505178546321)) (node (node (lf 7527046286980775231620) (lf 17249034463) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1026919682631049348) (lf 3228009) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4094124059) (lf 139103053652125)) (node (node (lf 15944596496389) (lf 3178761) (lf 15944596496389) (lf 15944596496389)) (node (lf 10994736881380184383498) (lf 2064508) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1441187619047702584) (lf 7449944167))) (node (node (node (lf 11208351879) (lf 7449927727) (lf 11208351879) (lf 11208351879)) (node (lf 10671595675) (lf 3457325) (lf 10671595675) (lf 10671595675)) (lf 97318524493969) (lf 59928551710789)) (node (node (lf 11476787339) (lf 13872496543863466164280) (lf 11476787339) (lf 11476787339)) (node (lf 106113677910173) (lf 3539277) (lf 106113677910173) (lf 106113677910173)) (lf 12819292311) (lf 6376054855)) (node (node (lf 2080497671) (lf 1153056760510791870) (lf 2080497671) (lf 2080497671)) (node (lf 127005875314855) (lf 3178869) (lf 127005875314855) (lf 127005875314855)) (lf 35738222026797) (lf 193520556818524)) (node (node (lf 98966248267908) (lf 3375377) (lf 98966248267908) (lf 98966248267908)) (lf 24741897609229) (lf 1153027619828400288) (lf 15503777959)))) (node (node (node (node (lf 1106053) (lf 108807751456828358694338600) (lf 1106053) (lf 1106053)) (node (lf 100066162573463) (lf 3473689) (lf 100066162573463) (lf 100066162573463)) (lf 96768634470564) (lf 4899528711)) (node (node (lf 40133852274697) (lf 132507191877809) (lf 40133852274697) (lf 40133852274697)) (node (lf 10478164998020038606868) (lf 3506491) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8855301943827363070096) (lf 936861435992506508)) (node (node (lf 42333143932933) (lf 2072827) (lf 42333143932933) (lf 42333143932933)) (node (lf 8265006124671624773784) (lf 3178845) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 66524816023593) (lf 2056415)) (node (node (lf 1224988445433233416) (lf 141303956119745) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10920940896786378440740) (lf 3162491) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 35738356244511) (lf 9445746397716005126304))) (node (node (node (lf 9463472261) (lf 16846250155) (lf 9463472261) (lf 9463472261)) (node (lf 101715094462613) (lf 3473695) (lf 101715094462613) (lf 101715094462613)) (lf 11142328850567594852390) (lf 1477237857281687620)) (node (node (lf 92919001325701) (lf 13724936103172250435636) (lf 92919001325701) (lf 92919001325701)) (node (lf 17044242358287) (lf 3522881) (lf 17044242358287) (lf 17044242358287)) (lf 7852236853) (lf 1504262753647902734)) (node (node (lf 112709673787525) (lf 14020088513050675216444) (lf 112709673787525) (lf 112709673787525)) (node (lf 10773348927599370608644) (lf 3228003) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 136901614280857) (lf 68725718491165)) (node (node (lf 114909770817677) (lf 3416479) (lf 114909770817677) (lf 114909770817677)) (node (lf 1400875) (lf 1245208) (lf 1400875) (lf 1400875)) (lf 12953575599) (lf 7852630117))) (node (node (node (lf 1543626759) (lf 68726792429613) (lf 1543626759) (lf 1543626759)) (node (lf 7969822190145161560200) (lf 3424553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 131403384938639) (lf 972891882211819656)) (node (node (lf 1812062219) (lf 1684412239320891446) (lf 1812062219) (lf 1812062219)) (node (lf 105014032031895) (lf 3490121) (lf 105014032031895) (lf 105014032031895)) (lf 7986421815) (lf 1080978823225868432)) (node (node (lf 25839664226315) (lf 16846348479) (lf 25839664226315) (lf 25839664226315)) (node (lf 56628003282983) (lf 3178861) (lf 56628003282983) (lf 56628003282983)) (lf 8254906427) (lf 53332690001951)) (node (node (lf 29139004465157) (lf 3326217) (lf 29139004465157) (lf 29139004465157)) (lf 129204361732267) (lf 175926223011896) (lf 7986864231))) (node (node (node (lf 13356032135) (lf 16175194343) (lf 13356032135) (lf 13356032135)) (node (lf 10671579275) (lf 3408175) (lf 10671579275) (lf 10671579275)) (lf 132503030849681) (lf 59928551710733)) (node (node (lf 13624500363) (lf 1693419988130267192) (lf 13624500363) (lf 13624500363)) (node (lf 123705863954585) (lf 3457359) (lf 123705863954585) (lf 123705863954585)) (lf 16577388695) (lf 5839052823)) (node (node (lf 87420906365067) (lf 17249050849) (lf 87420906365067) (lf 87420906365067)) (node (lf 127005338427527) (lf 3309941) (lf 127005338427527) (lf 127005338427527)) (lf 68723570860077) (lf 141302345490653)) (node (node (lf 30238650343447) (lf 3490065) (lf 30238650343447) (lf 30238650343447)) (lf 59926403964941) (lf 42336097181701) (lf 62129454243881)))) (node (node (node (node (lf 1089541) (lf 7315742795) (lf 1089541) (lf 1089541)) (node (lf 13745439023113) (lf 3244315) (lf 13745439023113) (lf 13745439023113)) (lf 96768634421388) (lf 6912925767)) (node (node (lf 79791760533807327459983364) (lf 132507124760752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88521223397517) (lf 3326269) (lf 88521223397517) (lf 88521223397517)) (lf 168229171806260) (lf 6375956551)) (node (node (lf 81000833945388945089052676) (lf 16846250171) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351717) (lf 3244383) (lf 1351717) (lf 1351717)) (lf 94300641405253634983526424) (lf 2056347)) (node (node (lf 88520417992845) (lf 3187075) (lf 88520417992845) (lf 88520417992845)) (node (lf 10920940896786378424328) (lf 3244411) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 34638576082975) (lf 876645))) (node (node (node (lf 10000375941) (lf 62129722712141) (lf 10000375941) (lf 10000375941)) (node (lf 119309428007063) (lf 3195173) (lf 119309428007063) (lf 119309428007063)) (lf 91277957943849737030778894) (lf 1477237857281671176)) (node (node (lf 110511187435657) (lf 139104933028021) (lf 110511187435657) (lf 110511187435657)) (node (lf 34636696838159) (lf 3227973) (lf 34636696838159) (lf 34636696838159)) (lf 93091568025198314593222676) (lf 123709085556937)) (node (node (lf 95118293049477) (lf 139105067245789) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517145063557) (lf 3391845) (lf 99517145063557) (lf 99517145063557)) (lf 136901614182553) (lf 16980386013)) (node (node (lf 114910844559497) (lf 3490053) (lf 114910844559497) (lf 114910844559497)) (node (lf 32438613270539) (lf 1409068) (lf 32438613270539) (lf 32438613270539)) (lf 12819325087) (lf 7852564517))) (node (node (node (lf 4764917767) (lf 110016824868412175078228012) (lf 4764917767) (lf 4764917767)) (node (lf 32437539397643) (lf 3162411) (lf 32437539397643) (lf 32437539397643)) (lf 8781505959783715651726) (lf 5167996939)) (node (node (lf 5033385995) (lf 136905775440055) (lf 5033385995) (lf 5033385995)) (node (lf 7010483411371519295630) (lf 3260747) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 3691307031) (lf 22683500628)) (node (node (lf 1140973575) (lf 16577847519) (lf 1140973575) (lf 1140973575)) (node (lf 56628540203047) (lf 3285391) (lf 56628540203047) (lf 56628540203047)) (lf 94905178124558541550600218) (lf 1843423)) (node (node (lf 10182981046451145187332) (lf 3490059) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 102816082649227) (lf 141300197695665) (lf 7986798631))) (node (node (node (lf 22541129293831) (lf 16040911023) (lf 22541129293831) (lf 22541129293831)) (node (lf 15944730714125) (lf 3522863) (lf 15944730714125) (lf 15944730714125)) (lf 106114751766673) (lf 59929625468941)) (node (node (lf 24740152582155) (lf 141303956283609) (lf 24740152582155) (lf 24740152582155)) (node (lf 88521223381137) (lf 3195219) (lf 88521223381137) (lf 88521223381137)) (lf 35737953558553) (lf 123709622395033)) (node (node (lf 96217938927759) (lf 17249018049) (lf 96217938927759) (lf 96217938927759)) (node (lf 1384489) (lf 3228023) (lf 1384489) (lf 1384489)) (lf 68723839311925) (lf 123709890961617)) (node (node (lf 47832447000599) (lf 3227925) (lf 47832447000599) (lf 47832447000599)) (lf 59927477723149) (lf 11953940565910847266820) (lf 66528037642341)))) (node (node (node (node (lf 4630585349) (lf 7449960491) (lf 4630585349) (lf 4630585349)) (node (lf 10330428896601853558792) (lf 3375389) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34637770743823) (lf 127007083520135)) (node (node (lf 92918464454791) (lf 2007157) (lf 92918464454791) (lf 92918464454791)) (node (lf 121506572181645) (lf 3309887) (lf 121506572181645) (lf 121506572181645)) (lf 12483739828) (lf 6375956495)) (node (node (lf 86321394720907) (lf 68727732084797) (lf 86321394720907) (lf 86321394720907)) (node (lf 29139809902597) (lf 3408225) (lf 29139809902597) (lf 29139809902597)) (lf 101717107875993) (lf 68725987057749)) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716705222821) (lf 3391869) (lf 101716705222821) (lf 101716705222821)) (lf 11732412989545260630046) (lf 1925349))) (node (node (node (lf 13221666949) (lf 59930564993069) (lf 13221666949) (lf 13221666949)) (node (lf 119307280490633) (lf 3326245) (lf 119307280490633) (lf 119307280490633)) (lf 97318524477583) (lf 114912455614601)) (node (node (lf 7379382255801213173892) (lf 138555110105268) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551816850382935736334) (lf 3211591) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12148056213) (lf 123709085556881)) (node (node (lf 6346382602072256233604) (lf 140754468946140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125906229502117) (lf 3424615) (lf 125906229502117) (lf 125906229502117)) (lf 9150449853405299277976) (lf 16980353181)) (node (node (lf 7674638256168252850316) (lf 3358983) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 58827831894059) (lf 1671244) (lf 58827831894059) (lf 58827831894059)) (lf 12819226783) (lf 16443547813))) (node (node (node (lf 10134560903) (lf 7584211047) (lf 10134560903) (lf 10134560903)) (node (lf 1270046982634954762) (lf 3326251) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 106114751783085) (lf 13758980235)) (node (node (lf 10403029131) (lf 66528440393833) (lf 10403029131) (lf 10403029131)) (node (lf 8191210140627843072142) (lf 3391821) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12416639143) (lf 7852433477)) (node (node (lf 25840603750411) (lf 1153058960071049438) (lf 25840603750411) (lf 25840603750411)) (node (lf 100617059377319) (lf 3457393) (lf 100617059377319) (lf 100617059377319)) (lf 12550758555) (lf 1843297)) (node (node (lf 99516339658901) (lf 3260685) (lf 99516339658901) (lf 99516339658901)) (lf 1053944578930204810) (lf 1153027620231119024) (lf 16040911047))) (node (node (node (lf 40134925950983) (lf 1657386792662171752) (lf 40134925950983) (lf 40134925950983)) (node (lf 51129237069837) (lf 3277107) (lf 51129237069837) (lf 51129237069837)) (lf 132504104607913) (lf 12249124504285601153036)) (node (node (lf 42334217674763) (lf 9445854497302812229816) (lf 42334217674763) (lf 42334217674763)) (node (lf 123705863938193) (lf 3342675) (lf 123705863938193) (lf 123705863938193)) (lf 66524279136281) (lf 123159866572952)) (node (node (lf 783705509597364358) (lf 141304224751857) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31338833174537) (lf 3342711) (lf 31338833174537) (lf 31338833174537)) (lf 33538661785629) (lf 123709890896033)) (node (node (lf 10256632915856673923078) (lf 3162391) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 11068532865973856059404) (lf 125907571875973) (lf 66527500738601))))) (node (node (node (node (node (lf 90117) (lf 66527500509225) (lf 90117) (lf 90117)) (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (lf 95119232770189) (lf 1630279)) (node (node (lf 40133852209157) (lf 202317723697256) (lf 40133852209157) (lf 40133852209157)) (node (lf 51131384569869) (lf 3178809) (lf 51131384569869) (lf 51131384569869)) (lf 8855234388183685070992) (lf 121509793800333)) (node (node (lf 42333143965709) (lf 207816020156522) (lf 42333143965709) (lf 42333143965709)) (node (lf 123708011454609) (lf 3408215) (lf 123708011454609) (lf 123708011454609)) (lf 66524279119913) (lf 2056413)) (node (node (lf 9346855575561) (lf 141304224555201) (lf 9346855575561) (lf 9346855575561)) (node (lf 57727112224777) (lf 3473785) (lf 57727112224777) (lf 57727112224777)) (lf 95509714816837451367415836) (lf 9445746397716005191888))) (node (node (node (lf 4630683653) (lf 16040943819) (lf 4630683653) (lf 4630683653)) (node (lf 1261038683667202056) (lf 3359007) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 61026049777679) (lf 40136939708425)) (node (node (lf 84122371432581) (lf 68727329169461) (lf 84122371432581) (lf 84122371432581)) (node (lf 990878240020267148) (lf 3440961) (lf 990878240020267148) (lf 990878240020267148)) (lf 7852204085) (lf 7449862159)) (node (node (lf 112711552835723) (lf 68726792364093) (lf 112711552835723) (lf 112711552835723)) (node (lf 55528357404677) (lf 3539297) (lf 55528357404677) (lf 55528357404677)) (lf 136902151184565) (lf 68725718556749)) (node (node (lf 97316510998665) (lf 3326211) (lf 97316510998665) (lf 97316510998665)) (node (lf 828755251310133384) (lf 3539325) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691372703) (lf 7852597349))) (node (node (node (lf 1543577607) (lf 68727060930605) (lf 1543577607) (lf 1543577607)) (node (lf 7969822190145161576596) (lf 3326247) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 131404458746027) (lf 7969930299079227113608)) (node (node (lf 1812045835) (lf 66528440279095) (lf 1812045835) (lf 1812045835)) (node (lf 88521357615247) (lf 3408201) (lf 88521357615247) (lf 88521357615247)) (lf 4228325431) (lf 132506252353681)) (node (node (lf 7527046286980976582788) (lf 17249001663) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1368103) (lf 3359083) (lf 1368103) (lf 1368103)) (lf 8254890043) (lf 1135030266232406172)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (lf 10994736881380318601226) (lf 1441187619047702584) (lf 7986815079))) (node (node (node (lf 13355835527) (lf 13503521126143666995246) (lf 13355835527) (lf 13355835527)) (node (lf 10537361547) (lf 3506477) (lf 10537361547) (lf 10537361547)) (lf 132503030849705) (lf 42336231399437)) (node (node (lf 13624270987) (lf 1693419988264583224) (lf 13624270987) (lf 13624270987)) (node (lf 123705863954589) (lf 3359055) (lf 123705863954589) (lf 123705863954589)) (lf 16577454263) (lf 7986733143)) (node (node (lf 3154239495) (lf 1126035162746568894) (lf 3154239495) (lf 3154239495)) (node (lf 127004935774343) (lf 3195253) (lf 127004935774343) (lf 127004935774343)) (lf 35738222026781) (lf 23623114846)) (node (node (lf 98966516703364) (lf 3408145) (lf 98966516703364) (lf 98966516703364)) (lf 59926403964965) (lf 1613893) (lf 1108016365720617126)))) (node (node (node (node (lf 1138821) (lf 1925227) (lf 1138821) (lf 1138821)) (node (lf 100065759912070) (lf 3490073) (lf 100065759912070) (lf 100065759912070)) (lf 792728653582860428) (lf 56630687899719)) (node (node (lf 40134926016521) (lf 141303419117745) (lf 40134926016521) (lf 40134926016521)) (node (lf 10478164998020038606860) (lf 3178813) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 450613) (lf 990906280989769868)) (node (node (lf 42334217674757) (lf 16980598971) (lf 42334217674757) (lf 42334217674757)) (node (lf 8265006124671624773776) (lf 3244381) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 66524816023577) (lf 1826971)) (node (node (lf 149534722342924) (lf 141303419248833) (lf 149534722342924) (lf 149534722342924)) (node (lf 10920940888539839889416) (lf 3187075) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 35738356211759) (lf 9445746397715736690848))) (node (node (node (lf 10000343173) (lf 15772246187) (lf 10000343173) (lf 10000343173)) (node (lf 119307280507029) (lf 3490079) (lf 119307280507029) (lf 119307280507029)) (lf 11142328842320922066958) (lf 1477220814650114056)) (node (node (lf 110511187370117) (lf 13724918087123332661300) (lf 110511187370117) (lf 110511187370117)) (node (lf 34636696870935) (lf 3547567) (lf 34636696870935) (lf 34636696870935)) (lf 3557072917) (lf 1504262754990112782)) (node (node (lf 95118293082253) (lf 14020088513050138345532) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413531813) (lf 3260771) (lf 99517413531813) (lf 99517413531813)) (lf 106115288604825) (lf 12839366271999003951132)) (node (node (lf 114910844559501) (lf 3424517) (lf 114910844559501) (lf 114910844559501)) (node (lf 32438747504683) (lf 1277980) (lf 32438747504683) (lf 32438747504683)) (lf 12953575583) (lf 7315693637))) (node (node (node (lf 2617368583) (lf 59930162339885) (lf 2617368583) (lf 2617368583)) (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (lf 7010555477762724118670) (lf 972891882211803272)) (node (node (lf 2885804043) (lf 1684411688424226870) (lf 2885804043) (lf 2885804043)) (node (lf 105014032031887) (lf 3539273) (lf 105014032031887) (lf 105014032031887)) (lf 4228309031) (lf 1080987069898653840)) (node (node (lf 1140973579) (lf 16846282975) (lf 1140973579) (lf 1140973579)) (node (lf 30239321546759) (lf 3244397) (lf 30239321546759) (lf 30239321546759)) (lf 3959775259) (lf 6510338079)) (node (node (lf 46731190509573) (lf 3358987) (lf 46731190509573) (lf 46731190509573)) (lf 102815948431499) (lf 106115691389089) (lf 7449927751))) (node (node (node (lf 7305658333200028598407) (lf 132507192058031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550660251) (lf 3440943) (lf 12550660251) (lf 12550660251)) (lf 106114751766697) (lf 59929625468997)) (node (node (lf 7453250302387237781643) (lf 136905775554777) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106113677910161) (lf 3490127) (lf 106113677910161) (lf 106113677910161)) (lf 9076653869361651826838) (lf 7986667543)) (node (node (lf 96216999387275) (lf 17249050817) (lf 96216999387275) (lf 96216999387275)) (node (lf 1035927981531660455) (lf 3342709) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68723570860061) (lf 123710025212065)) (node (node (lf 47830836387863) (lf 3522833) (lf 47830836387863) (lf 47830836387863)) (lf 33538124849165) (lf 46734143692805) (lf 66527500755017)))) (node (node (node (node (lf 872488965) (lf 7315742763) (lf 872488965) (lf 872488965)) (node (lf 31337759301653) (lf 3277083) (lf 31337759301653) (lf 31337759301653)) (lf 1433647) (lf 5839052807)) (node (node (lf 79791760605864921497911300) (lf 1153054011731607728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 121506840682651) (lf 3211583) (lf 121506840682651) (lf 121506840682651)) (lf 1499317) (lf 7449698375)) (node (node (lf 81000834017446539126980612) (lf 2056379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140078370853) (lf 3293535) (lf 29140078370853) (lf 29140078370853)) (lf 106115288719529) (lf 1126021967398912154)) (node (node (lf 97316511015053) (lf 3195139) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318121824421) (lf 3277179) (lf 97318121824421) (lf 97318121824421)) (lf 34638307647519) (lf 876647))) (node (node (node (lf 11074117765) (lf 62129722712109) (lf 11074117765) (lf 11074117765)) (node (lf 88520954912905) (lf 3227941) (lf 88520954912905) (lf 88520954912905)) (lf 105015240155307) (lf 114912455614661)) (node (node (lf 110512261177481) (lf 136905641205941) (lf 110512261177481) (lf 110512261177481)) (node (lf 52228882882575) (lf 3260741) (lf 52228882882575) (lf 52228882882575)) (lf 12416622757) (lf 132505178579145)) (node (node (lf 112710479093893) (lf 1153060609606975708) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229469349) (lf 3539301) (lf 125906229469349) (lf 125906229469349)) (lf 9150449853405433594008) (lf 15101304989)) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 58827831877675) (lf 1425454) (lf 58827831877675) (lf 58827831877675)) (lf 105015642808479) (lf 6778560549))) (node (node (node (lf 4765048839) (lf 1957999) (lf 4765048839) (lf 4765048839)) (node (lf 10404224882845128286218) (lf 3244331) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 8781505959783715618958) (lf 58829040082955)) (node (node (lf 5033517067) (lf 16577781943) (lf 5033517067) (lf 5033517067)) (node (lf 8191075032088930599054) (lf 3293515) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7986405415) (lf 6241820741)) (node (node (lf 25840603766799) (lf 16577847487) (lf 25840603766799) (lf 25840603766799)) (node (lf 56628003266567) (lf 3375473) (lf 56628003266567) (lf 56628003266567)) (lf 12819325099) (lf 15101321375)) (node (node (lf 10182981059645284720644) (lf 3522827) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 129205167055019) (lf 141300197695649) (lf 6912794663))) (node (node (node (lf 40133315338247) (lf 1080995317913796782) (lf 40133315338247) (lf 40133315338247)) (node (lf 33537051025429) (lf 3162419) (lf 33537051025429) (lf 33537051025429)) (lf 132504104607917) (lf 12249124504285601153092)) (node (node (lf 42332338626571) (lf 136905641107641) (lf 42332338626571) (lf 42332338626571)) (node (lf 106113677893785) (lf 3227987) (lf 106113677893785) (lf 106113677893785)) (lf 66524816023607) (lf 136904298930329)) (node (node (lf 96217938911371) (lf 17248952545) (lf 96217938911371) (lf 96217938911371)) (node (lf 31338833174565) (lf 3252619) (lf 31338833174565) (lf 31338833174565)) (lf 35738221912093) (lf 141302345474265)) (node (node (lf 30238650327047) (lf 3277077) (lf 30238650327047) (lf 30238650327047)) (lf 11068316684945203691532) (lf 11953940565911115702276) (lf 62129454227529)))) (node (node (node (node (lf 1409392645) (lf 8255266859) (lf 1409392645) (lf 1409392645)) (node (lf 1261021641035644936) (lf 3391773) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 61027123585067) (lf 15436677319)) (node (node (lf 110510650499207) (lf 68727597867109) (lf 110510650499207) (lf 110510650499207)) (node (lf 720662262378037388) (lf 3326271) (lf 720662262378037388) (lf 720662262378037388)) (lf 1482805) (lf 7449698319)) (node (node (lf 95117487743115) (lf 68727731888189) (lf 95117487743115) (lf 95117487743115)) (node (lf 55528894308389) (lf 3440993) (lf 55528894308389) (lf 55528894308389)) (lf 136901614297257) (lf 53332555767837)) (node (node (lf 114908697059465) (lf 3260675) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716168319113) (lf 3416479) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405487) (lf 1925351))) (node (node (node (lf 13221798021) (lf 68727060930661) (lf 13221798021) (lf 13221798021)) (node (lf 101715631349897) (lf 3162407) (lf 101715631349897) (lf 101715631349897)) (lf 131403519221903) (lf 119311039013061)) (node (node (lf 7379454313395251101828) (lf 136355885383860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960965571011592206) (lf 3260743) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16443154597) (lf 132505178579089)) (node (node (lf 7526974222789667537028) (lf 139105000128732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 125905692565637) (lf 3506535) (lf 125905692565637) (lf 125905692565637)) (lf 1531963) (lf 139103322218701)) (node (node (lf 7674638256168252850312) (lf 3383707) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 58827026554891) (lf 1835104) (lf 58827026554891) (lf 58827026554891)) (lf 1581121) (lf 15369543845))) (node (node (node (lf 11208302727) (lf 62129856897071) (lf 11208302727) (lf 11208302727)) (node (lf 1270046982769172490) (lf 3375405) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 97318524526737) (lf 129206375243915)) (node (node (lf 11476770955) (lf 66528440393785) (lf 11476770955) (lf 11476770955)) (node (lf 8191210140077751713934) (lf 3440973) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12416639127) (lf 5704818709)) (node (node (lf 2080497675) (lf 1153058960071049406) (lf 2080497675) (lf 2080497675)) (node (lf 96218610196615) (lf 3482023) (lf 96218610196615) (lf 96218610196615)) (lf 16845856939) (lf 193520556818524)) (node (node (lf 99516071190661) (lf 3293453) (lf 99516071190661) (lf 99516071190661)) (lf 1053944579064422538) (lf 1153027620231119008) (lf 16040911015))) (node (node (node (lf 13745036271621) (lf 1657386792662171752) (lf 13745036271621) (lf 13745036271621)) (node (lf 51131384569883) (lf 3309875) (lf 51131384569883) (lf 51131384569883)) (lf 132503030800529) (lf 12249124504285601103884)) (node (node (lf 15944059559941) (lf 1153058410315055288) (lf 15944059559941) (lf 15944059559941)) (node (lf 123708011454621) (lf 3391829) (lf 123708011454621) (lf 123708011454621)) (lf 35737953542185) (lf 136354476007576)) (node (node (lf 783713206245908618) (lf 141304224751841) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 57728185999399) (lf 3375481) (lf 57728185999399) (lf 57728185999399)) (lf 68723570810925) (lf 141302345441489)) (node (node (lf 10256777044239291973655) (lf 3211543) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 90673421238057828838834188) (lf 125907840311429) (lf 57731139051561))))) (node (node (node (node (node (lf 90119) (lf 108807751488355205487820840) (lf 90119) (lf 90119)) (node (lf 100615582834823) (lf 3408153) (lf 100615582834823) (lf 100615582834823)) (lf 97318390243469) (lf 5839069255)) (node (node (lf 40134925950981) (lf 141303419363537) (lf 40134925950981) (lf 40134925950981)) (node (lf 10478020865789331144716) (lf 3211577) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8855301943827497320592) (lf 990906280989769924)) (node (node (lf 42334217707533) (lf 207815952908346) (lf 42334217707533) (lf 42334217707533)) (node (lf 7084274890716363292816) (lf 3424599) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 66524279119897) (lf 1810587)) (node (node (lf 1224988445433233416) (lf 141303956250849) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 57728185999369) (lf 3506553) (lf 57728185999369) (lf 57728185999369)) (lf 1564735) (lf 8302034753247350751392))) (node (node (node (lf 4630814725) (lf 16040943787) (lf 4630814725) (lf 4630814725)) (node (lf 88520954929301) (lf 3408159) (lf 88520954929301) (lf 88520954929301)) (lf 61027123585039) (lf 57729259986953)) (node (node (lf 92918464454789) (lf 64328208916533) (lf 92918464454789) (lf 92918464454789)) (node (lf 990879889489035404) (lf 3473729) (lf 990879889489035404) (lf 990879889489035404)) (lf 4094074917) (lf 1504262754990112838)) (node (node (lf 86321394720901) (lf 14020088513050675347548) (lf 86321394720901) (lf 86321394720901)) (node (lf 10773348923201055662084) (lf 3162467) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 101716973658265) (lf 51132995575837)) (node (node (lf 114908697043081) (lf 3350935) (lf 114908697043081) (lf 114908697043081)) (node (lf 828759099802173576) (lf 3383707) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953575607) (lf 7047258181))) (node (node (node (lf 2617319431) (lf 62129722466349) (lf 2617319431) (lf 2617319431)) (node (lf 7969822186296669536392) (lf 3375401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 131403384971407) (lf 936859236700815496)) (node (node (lf 2885787659) (lf 66528440148023) (lf 2885787659) (lf 2885787659)) (node (lf 122606352326799) (lf 3424585) (lf 122606352326799) (lf 122606352326799)) (lf 3825655847) (lf 1080987069898653896)) (node (node (lf 1171471) (lf 17248936159) (lf 1171471) (lf 1171471)) (node (lf 30239724216359) (lf 3391851) (lf 30239724216359) (lf 30239724216359)) (lf 4228341803) (lf 1826911)) (node (node (lf 46731190542357) (lf 3260681) (lf 46731190542357) (lf 46731190542357)) (lf 102816082665643) (lf 175926223028284) (lf 7047274567))) (node (node (node (lf 11208417415) (lf 16175194347) (lf 11208417415) (lf 11208417415)) (node (lf 12550643867) (lf 3522861) (lf 12550643867) (lf 12550643867)) (lf 106114751783057) (lf 59929625469003)) (node (node (lf 11476885643) (lf 13872496543863466164280) (lf 11476885643) (lf 11476885643)) (node (lf 88521357598865) (lf 3408207) (lf 88521357598865) (lf 88521357598865)) (lf 12282290327) (lf 6376054807)) (node (node (lf 3154370575) (lf 17249050873) (lf 3154370575) (lf 3154370575)) (node (lf 100617059360903) (lf 3228021) (lf 100617059360903) (lf 100617059360903)) (lf 68723839311931) (lf 23623114844)) (node (node (lf 1237015) (lf 3440913) (lf 1237015) (lf 1237015)) (lf 33538124898317) (lf 46734412161093) (lf 66528037642343)))) (node (node (node (node (lf 1138823) (lf 7449976939) (lf 1138823) (lf 1138823)) (node (lf 100066162565254) (lf 3522841) (lf 100066162565254) (lf 100066162565254)) (lf 96768634470540) (lf 47833655336967)) (node (node (lf 40134926082057) (lf 140753663541456) (lf 40134926082057) (lf 40134926082057)) (node (lf 85837127663780156267462668) (lf 3244349) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 483381) (lf 990904631520952460)) (node (node (lf 42334217805837) (lf 16980598971) (lf 42334217805837) (lf 42334217805837)) (node (lf 8265006124671624741008) (lf 3277149) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 66524279021593) (lf 2056395)) (node (node (lf 149534722342920) (lf 9482761497348356702400) (lf 149534722342920) (lf 149534722342920)) (node (lf 89464347826474012186542088) (lf 3195259) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356211743) (lf 9445746396616225063072))) (node (node (node (lf 11074084997) (lf 1126030764498567338) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462601) (lf 3522847) (lf 101715094462601) (lf 101715094462601)) (lf 11142328850567594852366) (lf 12101532526851584983048)) (node (node (lf 110512261111941) (lf 13724936101521842143284) (lf 110512261111941) (lf 110512261111941)) (node (lf 34636696870927) (lf 3178821) (lf 34636696870927) (lf 34636696870927)) (lf 7852171301) (lf 1504262754990080014)) (node (node (lf 112710479126669) (lf 114852565098911132447113276) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119098552453) (lf 3309923) (lf 95119098552453) (lf 95119098552453)) (lf 136902151184553) (lf 12839492372788570325020)) (node (node (lf 97317584773257) (lf 3449251) (lf 97317584773257) (lf 97317584773257)) (node (lf 25841543503883) (lf 1294366) (lf 25841543503883) (lf 25841543503883)) (lf 105015911243935) (lf 7315693605))) (node (node (node (lf 4764852231) (lf 68726792233005) (lf 4764852231) (lf 4764852231)) (node (lf 17044376608779) (lf 3506473) (lf 17044376608779) (lf 17044376608779)) (lf 8781505959783715651750) (lf 1663051)) (node (node (lf 5033287691) (lf 16712130791) (lf 5033287691) (lf 5033287691)) (node (lf 105014031999119) (lf 3162443) (lf 105014031999119) (lf 105014031999119)) (lf 4228309015) (lf 1080987069898621072)) (node (node (lf 17043571204103) (lf 16846282943) (lf 17043571204103) (lf 17043571204103)) (node (lf 56627600613383) (lf 3260781) (lf 56627600613383) (lf 56627600613383)) (lf 8254873643) (lf 6376054815)) (node (node (lf 46732801187861) (lf 3391755) (lf 46732801187861) (lf 46732801187861)) (lf 129205167038635) (lf 106115691323553) (lf 7449927719))) (node (node (node (lf 1122313) (lf 16175194287) (lf 1122313) (lf 1122313)) (node (lf 12550627467) (lf 3457327) (lf 12550627467) (lf 12550627467)) (lf 97318390276241) (lf 51132458639373)) (node (node (lf 1155085) (lf 136905775554745) (lf 1155085) (lf 1155085)) (node (lf 123705863954577) (lf 3539279) (lf 123705863954577) (lf 123705863954577)) (lf 1515577) (lf 12618104422856248573974)) (node (node (lf 87420906365063) (lf 17249018097) (lf 87420906365063) (lf 87420906365063)) (node (lf 1035927981128999046) (lf 3162487) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738221977645) (lf 123710025179345)) (node (node (lf 30238247673863) (lf 3178773) (lf 30238247673863) (lf 30238247673863)) (lf 59927477723173) (lf 55530236715013) (lf 66527500754985)))) (node (node (node (node (lf 1409359877) (lf 8255299691) (lf 1409359877) (lf 1409359877)) (node (lf 31337759301641) (lf 3293467) (lf 31337759301641) (lf 31337759301641)) (lf 34637770743847) (lf 6912794631)) (node (node (lf 79791760605869319544422404) (lf 1153054011731607728) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 86322065875085) (lf 3244351) (lf 86322065875085) (lf 86322065875085)) (lf 1532085) (lf 5033746447)) (node (node (lf 81000834017453136196747268) (lf 2072701) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741763391493) (lf 3318163) (lf 24741763391493) (lf 24741763391493)) (lf 106115288719513) (lf 1810525)) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716168335525) (lf 3309947) (lf 101716168335525) (lf 101716168335525)) (lf 11732417495893935570990) (lf 194620672491620))) (node (node (node (lf 13221601413) (lf 68726792478797) (lf 13221601413) (lf 13221601413)) (node (lf 101715631349909) (lf 3260709) (lf 101715631349909) (lf 101715631349909)) (lf 97318524510351) (lf 119310502125765)) (node (node (lf 110512261243017) (lf 139104664461493) (lf 110512261243017) (lf 110512261243017)) (node (lf 52231030431767) (lf 3293509) (lf 52231030431767) (lf 52231030431767)) (lf 12416622741) (lf 114912724066449)) (node (node (lf 112711552835717) (lf 140754468946164) (lf 112711552835717) (lf 112711552835717)) (node (lf 125905424130181) (lf 3359079) (lf 125905424130181) (lf 125905424130181)) (lf 9150418326558640242840) (lf 16980353229)) (node (node (lf 7674566190327676371080) (lf 3522821) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 58826892337163) (lf 1572928) (lf 58826892337163) (lf 58826892337163)) (lf 12819292335) (lf 107598678076773038304034852))) (node (node (node (lf 79187223900077411688054791) (lf 7584211051) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1270031589472165898) (lf 3260715) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 8781505959233624260750) (lf 1486246156249423882)) (node (node (lf 80396297311661228071944203) (lf 136356019617974) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8191210140627843104918) (lf 3342667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7986405399) (lf 7852499029)) (node (node (lf 2080514063) (lf 16577716415) (lf 2080514063) (lf 2080514063)) (node (lf 10847144912192706764806) (lf 3408241) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12819325083) (lf 15101321375)) (node (node (lf 10182981059645553156100) (lf 3178765) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 129204361715851) (lf 141300197630113) (lf 108203214782563847118569510))) (node (node (node (lf 22541666164743) (lf 1974385) (lf 22541666164743) (lf 22541666164743)) (node (lf 51129237069845) (lf 3195187) (lf 51129237069845) (lf 51129237069845)) (lf 132503030833297) (lf 12249052438445024641036)) (node (node (lf 24740957888523) (lf 1153058410315284696) (lf 24740957888523) (lf 24740957888523)) (node (lf 123705863938201) (lf 3277139) (lf 123705863938201) (lf 123705863938201)) (lf 31339772715033) (lf 136903761928345)) (node (node (lf 96217938911367) (lf 17248952513) (lf 96217938911367) (lf 96217938911367)) (node (lf 22542605918217) (lf 3277175) (lf 22542605918217) (lf 22542605918217)) (lf 68723839311917) (lf 123709890961569)) (node (node (lf 47830836371463) (lf 3293461) (lf 47830836371463) (lf 47830836371463)) (lf 11068532865973856059428) (lf 125907840344261) (lf 62129454227497)))) (node (node (node (node (lf 2483134469) (lf 7181262891) (lf 2483134469) (lf 2483134469)) (node (lf 1261038683667218452) (lf 3473693) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 61026049810447) (lf 15436669062)) (node (node (lf 92919001325703) (lf 68727597867093) (lf 92919001325703) (lf 92919001325703)) (node (lf 8117288054694580748428) (lf 3350935) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094107701) (lf 7449862215)) (node (node (lf 112709673787531) (lf 68727329366109) (lf 112709673787531) (lf 112709673787531)) (node (lf 55528088969221) (lf 3473761) (lf 55528088969221) (lf 55528088969221)) (lf 136901614297241) (lf 68725987057741)) (node (node (lf 97317584773263) (lf 3285391) (lf 97317584773263) (lf 97317584773263)) (node (lf 6789194545579406164104) (lf 3441021) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405471) (lf 15705358564))) (node (node (node (lf 7231862348606289805445) (lf 62129722662989) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 119307817394313) (lf 3211559) (lf 119307817394313) (lf 119307817394313)) (lf 105015105904807) (lf 114912455598217)) (node (node (lf 7379454317793297612932) (lf 138554908639412) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551960982613777399830) (lf 3293511) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16443154581) (lf 132506252353737)) (node (node (lf 7527046280383705464964) (lf 140754468896988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1026915284316102788) (lf 3178857) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228358203) (lf 123709890863261)) (node (node (lf 7674638256168252833928) (lf 3424519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10994520702001000833034) (lf 1966192) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 35738356260921) (lf 134155788124324))) (node (node (node (lf 13355786375) (lf 7584210991) (lf 13355786375) (lf 13355786375)) (node (lf 87421711769739) (lf 3391789) (lf 87421711769739) (lf 87421711769739)) (lf 132503030849709) (lf 1679437)) (node (node (lf 13624254603) (lf 66528306077753) (lf 13624254603) (lf 13624254603)) (node (lf 88521357631641) (lf 3457357) (lf 88521357631641) (lf 88521357631641)) (lf 16577405111) (lf 7852433429)) (node (node (lf 3154239499) (lf 1153058960070918334) (lf 3154239499) (lf 3154239499)) (node (lf 127005338443943) (lf 3506545) (lf 127005338443943) (lf 127005338443943)) (lf 16845856923) (lf 193520556818524)) (node (node (lf 99516339626117) (lf 3326221) (lf 99516339626117) (lf 99516339626117)) (lf 1417261) (lf 1153027620231053472) (lf 16577781959))) (node (node (node (lf 22541129293829) (lf 1657386792662171752) (lf 22541129293829) (lf 22541129293829)) (node (lf 33537050976269) (lf 3326259) (lf 33537050976269) (lf 33537050976269)) (lf 132504104607889) (lf 114912724082885)) (node (node (lf 24740152582149) (lf 1153058410180837560) (lf 24740152582149) (lf 24740152582149)) (node (lf 106113677861009) (lf 3424597) (lf 106113677861009) (lf 106113677861009)) (lf 35737953542169) (lf 136354006106264)) (node (node (lf 783713206245908614) (lf 141304224751809) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 57727112241161) (lf 3408249) (lf 57727112241161) (lf 57727112241161)) (lf 68723570810909) (lf 123709622460577)) (node (node (lf 10256777044238889312262) (lf 3277079) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 11068532865973856010252) (lf 112163609419908) (lf 66528037642313))))) (node (node (node (node (node (lf 141837671120900) (lf 108807456308923179341512744) (lf 141837671120900) (lf 141837671120900)) (node (lf 100615985488007) (lf 3424537) (lf 100615985488007) (lf 100615985488007)) (lf 792728653582860428) (lf 6912811079)) (node (node (lf 22541666230281) (lf 141303419363505) (lf 22541666230281) (lf 22541666230281)) (node (lf 10478164980977407000588) (lf 3277113) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8855301943827497287824) (lf 8117504253868195217548)) (node (node (lf 24740957888517) (lf 16980599019) (lf 24740957888517) (lf 24740957888517)) (node (lf 8264866511433774596240) (lf 3490135) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35737953443865) (lf 1827019)) (node (node (lf 1224988445433233416) (lf 141303956250817) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10920724715757726105608) (lf 3539321) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356244527) (lf 9445746397716005191840))) (node (node (node (lf 78582687194285503361908741) (lf 16846250187) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 84122774184073) (lf 3440927) (lf 84122774184073) (lf 84122774184073)) (lf 11142112669538808283150) (lf 57729259970569)) (node (node (lf 110510650499205) (lf 13724936103172250566708) (lf 110510650499205) (lf 110510650499205)) (node (lf 1302559) (lf 3506497) (lf 1302559) (lf 1302559)) (lf 4094074901) (lf 1504253957554880526)) (node (node (lf 95117487743109) (lf 14020088513050675347516) (lf 95117487743109) (lf 95117487743109)) (node (lf 10773348927599102173188) (lf 3195235) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 136901614280873) (lf 68725718556701)) (node (node (lf 97317584773261) (lf 3391749) (lf 97317584773261) (lf 97317584773261)) (node (lf 828759099802157192) (lf 1179664) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691307167) (lf 7047258149))) (node (node (node (lf 4764803079) (lf 68726792429645) (lf 4764803079) (lf 4764803079)) (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 131404458746023) (lf 972888033719779464)) (node (node (lf 5033271307) (lf 1684412239321022518) (lf 5033271307) (lf 5033271307)) (node (lf 87421577519247) (lf 3457353) (lf 87421577519247) (lf 87421577519247)) (lf 3825655831) (lf 1008921229187940496)) (node (node (lf 17043571204107) (lf 16846348527) (lf 17043571204107) (lf 17043571204107)) (node (lf 25841275035655) (lf 3539307) (lf 25841275035655) (lf 25841275035655)) (lf 4228341787) (lf 6510338135)) (node (node (lf 46730922074117) (lf 3293449) (lf 46730922074117) (lf 46730922074117)) (lf 96218878664843) (lf 175926223028280) (lf 7047274535))) (node (node (node (lf 13355901063) (lf 132507192090799) (lf 13355901063) (lf 13355901063)) (node (lf 102815008776331) (lf 3359023) (lf 102815008776331) (lf 102815008776331)) (lf 132504104607919) (lf 51132458688525)) (node (node (lf 13624369291) (lf 1693419988264484920) (lf 13624369291) (lf 13624369291)) (node (lf 106113677910169) (lf 3440975) (lf 106113677910169) (lf 106113677910169)) (lf 16577388711) (lf 7986667591)) (node (node (lf 81604190059559036492267526) (lf 17249050865) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 127005875364007) (lf 3277173) (lf 127005875364007) (lf 127005875364007)) (lf 33539064438813) (lf 123710025212113)) (node (node (lf 17044108140551) (lf 3457297) (lf 17044108140551) (lf 17044108140551)) (lf 59927477723179) (lf 55530505183301) (lf 62129454243913)))) (node (node (node (node (lf 9262121092) (lf 8255283307) (lf 9262121092) (lf 9262121092)) (node (lf 1253401) (lf 3162395) (lf 1253401) (lf 1253401)) (lf 95119165653132) (lf 56629748359175)) (node (node (lf 79790579942186610048679940) (lf 140753663541424) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10478164998020038557708) (lf 3309885) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 483383) (lf 990906280989720716)) (node (node (lf 80999653353768227677749252) (lf 2056427) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8265006124671490523280) (lf 3211615) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 94300641436780481776877608) (lf 1663131)) (node (node (lf 149534722326536) (lf 3162371) (lf 149534722326536) (lf 149534722326536)) (node (lf 10920940896786378440712) (lf 3219847) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 35738356146207) (lf 843877))) (node (node (node (lf 13221568645) (lf 68727060930667) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507017) (lf 3178789) (lf 119307280507017) (lf 119307280507017)) (lf 11142328850567594819598) (lf 1477237857281687560)) (node (node (lf 92919001391241) (lf 139104933028069) (lf 92919001391241) (lf 92919001391241)) (node (lf 52231030431771) (lf 3195205) (lf 52231030431771) (lf 52231030431771)) (lf 7852171285) (lf 12322920488879004368910)) (node (node (lf 112711552868493) (lf 14020088509751603462204) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692598437) (lf 3342691) (lf 125905692598437) (lf 125905692598437)) (lf 136902151184537) (lf 15101305037)) (node (node (lf 114909770817673) (lf 3482023) (lf 114909770817673) (lf 114909770817673)) (node (lf 58827026571307) (lf 1376296) (lf 58827026571307) (lf 58827026571307)) (lf 12819325103) (lf 7852564549))) (node (node (node (lf 2617434119) (lf 110016824881924623630630956) (lf 2617434119) (lf 2617434119)) (node (lf 32437673631771) (lf 3522857) (lf 32437673631771) (lf 32437673631771)) (lf 8781442908838841073806) (lf 7181279307)) (node (node (lf 2885902347) (lf 16712130743) (lf 2885902347) (lf 2885902347)) (node (lf 122606218043535) (lf 3244363) (lf 122606218043535) (lf 122606218043535)) (lf 7986470967) (lf 712789)) (node (node (lf 25839664226311) (lf 16846151871) (lf 25839664226311) (lf 25839664226311)) (node (lf 30239724199943) (lf 3211631) (lf 30239724199943) (lf 30239724199943)) (lf 8254873627) (lf 1576312652513853470)) (node (node (lf 10182836931263069331460) (lf 3457291) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 129204227498123) (lf 141300197744801) (lf 7986798663))) (node (node (node (lf 13745036271623) (lf 16040943791) (lf 13745036271623) (lf 13745036271623)) (node (lf 1286173) (lf 3506479) (lf 1286173) (lf 1286173)) (lf 132503030833321) (lf 59928551661581)) (node (node (lf 15944059559947) (lf 136905775325369) (lf 15944059559947) (lf 15944059559947)) (node (lf 123708011454623) (lf 3162451) (lf 123708011454623) (lf 123708011454623)) (lf 35737953558569) (lf 136904298930377)) (node (node (lf 96216999387271) (lf 17249018081) (lf 96216999387271) (lf 96216999387271)) (node (lf 1035927981531652230) (lf 3211639) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738221977629) (lf 141302345490649)) (node (node (lf 47830433718279) (lf 3195157) (lf 47830433718279) (lf 47830433718279)) (lf 59926403915789) (lf 55530505150469) (lf 57731273269289)))) (node (node (node (node (lf 2483101701) (lf 7449960523) (lf 2483101701) (lf 2483101701)) (node (lf 31337759285257) (lf 3326235) (lf 31337759285257) (lf 31337759285257)) (lf 25841409253391) (lf 12027736550504451858438)) (node (node (lf 84122371432583) (lf 140753663295664) (lf 84122371432583) (lf 84122371432583)) (node (lf 121506572230805) (lf 3277119) (lf 121506572230805) (lf 121506572230805)) (lf 1532087) (lf 7449862219)) (node (node (lf 81000834017453136398098436) (lf 68727732084829) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 55528357437477) (lf 3375457) (lf 55528357437477) (lf 55528357437477)) (lf 136902151184567) (lf 53332555767885)) (node (node (lf 88520417992841) (lf 3227907) (lf 88520417992841) (lf 88520417992841)) (node (lf 92919941079177) (lf 3342715) (lf 92919941079177) (lf 92919941079177)) (lf 11732417495893935570974) (lf 1892581))) (node (node (node (lf 11074183301) (lf 68726792478765) (lf 11074183301) (lf 11074183301)) (node (lf 119307817394325) (lf 3309861) (lf 119307817394325) (lf 119307817394325)) (lf 131403519221931) (lf 110514274869385)) (node (node (lf 6198790635083801870468) (lf 138555110105316) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52231030431759) (lf 3342661) (lf 52231030431759) (lf 52231030431759)) (lf 16443187381) (lf 132506252353741)) (node (node (lf 112711552966797) (lf 1153060609606975708) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499013) (lf 3408231) (lf 99517413499013) (lf 99517413499013)) (lf 9150449853405433495704) (lf 14832738461)) (node (node (lf 7674638247921714299016) (lf 3547567) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 32438747488267) (lf 1638472) (lf 32438747488267) (lf 32438747488267)) (lf 12819292319) (lf 16443547845))) (node (node (node (lf 9597689991) (lf 62129856929839) (lf 9597689991) (lf 9597689991)) (node (lf 1270046982769180699) (lf 3309867) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 97318524526761) (lf 15772262603)) (node (node (lf 9597722763) (lf 2039929) (lf 9597722763) (lf 9597722763)) (node (lf 8191210140627843104910) (lf 3375437) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12819308727) (lf 6241820693)) (node (node (lf 3154255887) (lf 16040845503) (lf 3154255887) (lf 3154255887)) (node (lf 10847144912193109417990) (lf 3441009) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16845889723) (lf 1826975)) (node (node (lf 86321931657349) (lf 3244301) (lf 86321931657349) (lf 86321931657349)) (lf 1053937981860438154) (lf 869299194036617376) (lf 16577847527))) (node (node (node (lf 40133852209159) (lf 62129856946281) (lf 40133852209159) (lf 40133852209159)) (node (lf 33537051025421) (lf 3227955) (lf 33537051025421) (lf 33537051025421)) (lf 106114751733905) (lf 12249124496039062568972)) (node (node (lf 42333143932939) (lf 1153058410315284664) (lf 42333143932939) (lf 42333143932939)) (node (lf 106113677893777) (lf 3293523) (lf 106113677893777) (lf 106113677893777)) (lf 66524279136297) (lf 136354476007624)) (node (node (lf 711647915559436422) (lf 17248821441) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 57727112241189) (lf 3309943) (lf 57727112241189) (lf 57727112241189)) (lf 68723839311901) (lf 141302345474257)) (node (node (lf 47832447049751) (lf 3326229) (lf 47832447049751) (lf 47832447049751)) (lf 11068532857727317475340) (lf 112713432342661) (lf 66527500738633)))) (node (node (node (node (lf 4630618117) (lf 109412288176133265261412394) (lf 4630618117) (lf 4630618117)) (node (lf 10330428896601853558792) (lf 3490077) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34637770711055) (lf 1646665)) (node (node (lf 110511187370119) (lf 68727597867061) (lf 110511187370119) (lf 110511187370119)) (node (lf 990879889489084564) (lf 3375425) (lf 990879889489084564) (lf 990879889489084564)) (lf 3825639461) (lf 6375923727)) (node (node (lf 95118293049483) (lf 68727329366077) (lf 95118293049483) (lf 95118293049483)) (node (lf 29140078338053) (lf 3490145) (lf 29140078338053) (lf 29140078338053)) (lf 106115288703145) (lf 53332555702301)) (node (node (lf 114910844559503) (lf 3293443) (lf 114910844559503) (lf 114910844559503)) (node (lf 828759099802173604) (lf 3473789) (lf 828759099802173604) (lf 828759099802173604)) (lf 12953575611) (lf 1876069))) (node (node (node (lf 1105927) (lf 62129722662957) (lf 1105927) (lf 1105927)) (node (lf 6789122479188201341064) (lf 3260711) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 96218744414351) (lf 119310502109321)) (node (node (lf 1138699) (lf 2023543) (lf 1138699) (lf 1138699)) (node (lf 10551960982613777399822) (lf 3342663) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1098979476296204436) (lf 123709085524113)) (node (node (lf 7527046286980976582794) (lf 17249034479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1026919682362613892) (lf 3211625) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4094124075) (lf 139103322218653)) (node (node (lf 1220629) (lf 3522823) (lf 1220629) (lf 1220629)) (node (lf 10994736881380318609451) (lf 2031736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1441187619047702584) (lf 1892455))) (node (node (node (lf 10134610055) (lf 7449960495) (lf 10134610055) (lf 10134610055)) (node (lf 102815008792731) (lf 3440941) (lf 102815008792731) (lf 102815008792731)) (lf 106114751783081) (lf 51132458688581)) (node (node (lf 10403045515) (lf 1693419988264583272) (lf 10403045515) (lf 10403045515)) (node (lf 88521357631633) (lf 3490125) (lf 88521357631633) (lf 88521357631633)) (lf 12819292327) (lf 12544308438262509764628)) (node (node (lf 25840603750407) (lf 1153058959534047422) (lf 25840603750407) (lf 25840603750407)) (node (lf 100616656707719) (lf 3539313) (lf 100616656707719) (lf 100616656707719)) (lf 1126004372998013082) (lf 193520556818524)) (node (node (lf 85772108734596) (lf 3211535) (lf 85772108734596) (lf 85772108734596)) (lf 33538124898341) (lf 9445602264933327044768) (lf 16577781927))) (node (node (node (lf 40133315338245) (lf 202317723713644) (lf 40133315338245) (lf 40133315338245)) (node (lf 51129237020685) (lf 3391797) (lf 51129237020685) (lf 51129237020685)) (lf 7084346957107568115856) (lf 114912724033677)) (node (node (lf 42332338626565) (lf 2056315) (lf 42332338626565) (lf 42332338626565)) (node (lf 123705863905425) (lf 3473749) (lf 123705863905425) (lf 123705863905425)) (lf 66524816023605) (lf 1827037)) (node (node (lf 783713206178758790) (lf 141304224686305) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31338833158153) (lf 3424633) (lf 31338833158153) (lf 31338833158153)) (lf 68723570745373) (lf 141302345441441)) (node (node (lf 10256777044239291965446) (lf 3293463) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 97318390292645) (lf 125357748953220) (lf 66528037642281))))))
set_option maxRecDepth 524288 in
private def p697826 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c061827119fe16ec649818119e2083c18682a7177635942a084a71952094c2488a1109e226644cb800700de07b466787649acb33fc2dd8c93030233c4107830d054e2eec13880c31a86336a6b1c9b3163e1d926b0c6cf0dca0754250822099e33584138801b018615042538cf09ac309c45d58cff17520b745d6801b0186324c5dd8d1f153e2a9c4dd89b314462c7c3b287191ab6355c0e886d1000e27b43a4814d03ea26441608a0f19bd357e3a48760992709c45d5824b037e03b464982a29abb2b8c5d28ac09aaf1b5c4c78d57132d349e69381d49ab71b5c5778af31aaf26444cc89ed1422355a6accc5910da114a6abc259091a07526aac08d0441354e4348ce69aa32ef45d9886d1121353e5d88c7b175d35365798d4b96e62842649cbbb19fe09c45d58ba705e22ea417b8bb505be324c5d64d498a16141c5df8baf12f2310a5c4cb8b1711351e4ea81109a8b171c6a1ccc10ec932a62a08ca89a83163469fc7611a7b33042e34d3b96422a9a649c27117561c546498739178134d63608bb6998f29cc2484ca994ee26645088258992709c4061801b1a6a32a4088810f109a34e46638bbf0a161d9458c8b1f135226cc5cc8aa71256170c2a782af1925331e138801b11ae331a69ac2710186006c2ba8565021e27544c88a0f04b132a64ea89d7132226645078a7313e232a42478258998f34e469a84a1095e331c2e44d398dba34de3b28c07125d34d60ea89ed13ea26444d08a7316d21d9458c8b1f135226cc5cc8aa7192e17242a784f1092133fe1388bab049606fc67f4d339a560752698c54f125134be4f98d2d9816001a515c9b3145507ce2c681f3058134ae3688d2993da2e2c5774d27892234964f68d23971629ca690c86b10ce1e7268fc5c90b8a12842a38cf09a3b02d45d74b0f971e2c3a66dc5c90b8a13c427e854719b6094a68dccb90b8934662e48d179976220a68ac1e50441344e2e28d1199720632687c1d50a9e343636e89289a171d94684c18d1a0f2c74682cb5b13cd340e0c68d018b9232e665c89e699ff03b414d4cfd964633ee2e28cf9936e2aa267bc075068e088467ac38f19e72824525cb5b149533c612c8c91039d33be65f876099db23ec5df4cd399a61d92675c99115de1b42612cb1f184a24aa674cca510fd339e432879c99cb2c5c671cba514cd3386052800e99bf151c12c4ca9995212440ea854f0dba24a466ecc070ec9336e2488cd99422335e5b98a7699ab2c643b04c938ebe2c644d48b99125e227c6494cd39946220a668cb5b16b1333e1108ccd99662c6a665c2d505ae05b41054cc9895e24ba663cc9b125d3316121824900b208324b6c96d177d330e3af8cc1954e32fe5908b1e997b171465dcb5919732d6c5524cb7844232d65518cb39702281a658cb5f195f0e3c656c9b7149d32ae5cd8b989953123412c40a7814e2eda653c883194b1d6c651cb5916b62c72603cc0717313286051800e993f05a40074c9d89da142464c823e99372e645cd8aa0993302bc5d74c97925224ac3d488aa992b182431549d9933a2762649c25903aa32465078b8b13d9323e4008882991b17dc3254c8b8aee1712644c4dd09ae2572643c95d11de1e1a642c5dd0bc216742d185230931320e3a98c818e621e2263fc7050f1131f62c285c698f70cb42084c7986b2126263bc57318eb101c5d84c7385fe091a638cbc916aa2b9444086ad10fe1f14417879498df24dc4588c6518b316bc62c4c639212318a636c6bf0dde1922635c573189a0ca45398c69971628ba633c5af12162572632c8af187e318e3a8895e98c308fc5d44c5f915e23da62ec86f120e256a3b6c76d1212257262dcbb701162eba62cc5b50931253e457893c9297253c4a5845298af16242df4c55838207146064c5384c60a72628c5e90bca30360038c0d0da1313e3a88788989b15bc2b18490989705bc0b5800e98930edc0ac842c988f021c5d78c4588de225a621c47b112d310647683a6987f21bc438879c912b21b444a4c3d913623a261dc3f91873287461bcb5b14c130d632586490bea17dc3ce8619001d30c649788e918622e62619cb5d110130c65cd8b7c8b5316a45d94c2f8eba30b633d8c2b963230a65cd8ad8984f23a447187e5119530965908ba09127224c5de4c238e961d72610c833183f2cb43ca4c1d875610b25f9c72117e62f9c5778b8b16c1306e213842d147a30663e68354982f1ea43d883fc982b001c4d0899e98270eac1f94c118e961d8a607cbf3000e303657a8c0b96a2266a604c5130a3e1262601cc030ec9301e5cd8b18980b21a444a4c03963230065cd8a1a97ff1d8c5feca23174a2c5a468c8fd11f622c4468849897f7149c28d849897f31ff44744bf78ffe23a25fac6570d152fce38d86d085db0bb45d34bf18e421d925f7c7650ec61c6c5e94bed8f9213543758beb8da22bc44ca8b6f11952fa637786f3176e2ea4046822297cf1b544564be582360f1c2054be38fca1fc43ca4be189d223525efc4bd11752f462858bd1016a2ea25eec7fd11bd2f6e1b0832b09312f665d7835d17652f5e41e88310f292f56441887f0fe22f225e9c7470da12f46276850907470e8c5d74bcf8ffa18a25e6cbaf17620cbc2084bcb8d6a17d43474bc990aa21643ca4bc7908a220a5e2c88111061f244068794978723a446f84c91195) (ReplayFast.packedGroup 6 0xafa6f8cbc1175a09f438a84a11776094c00d810d01ea2ee46f08bbd108637c46ef86dd125e37d65cc8b9b1be72c646114df18942163426385c5153e2a844dd89a914462e6415e892f0e921b746f74de188f63782638c4ef175a1c542508bbb0dfe1c0c63887351772368c2c285890b1e1d942488bb3163a29e44af89af133a214c4368b5916562ef4440887f0fd22f5a6f7cd2b03a537b6360889698e31c0c37f850909de09bc38a84a117762f043a1865d18e2368c6f5c01b0b0a16242488a7314f6257c4c889a110a6275457b81130e96031c0608bef1bd31aac6f3cb171bcb2e945714de18d76225a6d1c27d1b4931c613e801b01ea37842c285890b1e12445d98a7314ee29e44af89911332267461f886d16c22e444cd8b2b0f3e2ef4003874b02c2210c6d18c709bc31d2c6f04de3800e27545c5898e9bc309f466185c49bbf074c4f68991131e29cc5778007092216246ec8d7f0b8937765d28a9e9bb316246ec86d09bb71b940fe4dd98e9207d415e4dd78b1e2eca6eac6090c0a31426e9c58f19f937461218cc509d223ea6e7c8b1126936ae5d48ba705ca36a413784ed176a06fc0768dab177e142464e8baf040202bc12486f71b9e1cd45dc8dad821a2ec423681b302d236b41d34dcf85ca1c545dd8bc10e861ad46cb846d08f611845d88bbd1766210c6e6c85d1b971d946dbcca310fd36ae5d38da904fa1c542508bbb176a235c6d583710dfe1c146db8da49b930cb41d34db797520b942c284c305ae14440b88a83176626442c38cc69b572ea45d38da904fa1c5425084ed17762ed400d81bf175e13bc6db86ff0e0a1cd45dc80f71b561bd45db876516362c7c4d689b3158a2a9c2e28dc197520b942c282d702e22ecc2c3849114e629e44c8899d13da266c0e980070db601e464a4db7975e06fc2768ba9174e0b946d4827d04de1c545dd8bb501da2f0437f87010e061c143a18dab0dea2edc6db8dc11b2e116c23a8bb3177a371e42e8dc5900222046e1cca30ec9370635d8765177a2c7458f8801135e26cc5ac8aa7110217144298dbf8b0a257a6dbc6f5176e2ebc5da8bb11b7e1d9458f89b3154e17146db82e51b2e161416a82d7040205c40b48481001e23344af88650d1217ec3ce4dbf8d7636fc4008bbc9b7f1aec3b28bbd163a210c6dec9af16b2220a6cbcd97012e06f26dbc95d1b6316142e24dab85ca090c12482010146003c0b482d70b0a36926d4cbb5175636ac6d88da905262eac39c8db687930f245d94db784a62eec38a821309e2142c5df8507175e083c5d58ba7094213b400d80ed17821cdc3818bb91b6e1be40598765162e26ec5118dbd176211b41d3832b065e22f447b88cf119a12643ce853b079a12442af8a730b0a264415c89d50182043a6dec575109a36ee58b8b19137626a45118b99125e1b740ea89ed132229cc57784910da216243a482bc9b6f2f042838baf0a162efc2768db7176211b447e8cf1117a1ee42084db997162c926dbc50b177e13b42ba884d11fa226469b4da99b522eaa6dac2b91b672ff43b24db1974e2eac5d482f11b51328604b8ca09b5736ac5d34daf82da003a670c09919c136b6196800e9b572eac5d682df1b5306fc0768da78e0a0a6a6d2cd430b89368e4d48da194ba2e64495892f0dba22ac3c887b1120a367e2a683f49b3b25744af87d717c1366e217887f1b33299c5d28b529b2f06e40de8169194136563ff887a9b271f4c1aa4d9188c62eca6c7c18d085a09c667189e084a7094c1388bab049606fc07687330545363644b8bbc9b1722345de4a0b970a2c845054d89935e279c0c64d87972a361658a8a149b0726945b54d8182aa063235ec6bd176d35fe54f8d7d974a288a6bdc9bb13c135e6197832b121535de276850d0bb22ebc1958cfe9a9b09646a686d09aeb2ebc1ac8bb29ae71e8c4554d71807e01b40388073175e2edc29886f51adf23ec12284e9041935b61a384269ad313a41054d61932e001a6adc86d111d352e0c68cb90b7d094e1388bab049606fc07682530e720a8a68fc8530d55242e67f85d90a5a302445d890b126933fe2cf85a5093130662168c19084d33c6195841099b724a440789049927001c12c82559a96265a129c271175633fc1298bb505c22eb41798ba919262eec061801b01da33c412a854119b5343e4cb803f000d336e12c876514222c744cc89af132e279c66d4cf19756092c0df8cf09a1334243b14255978209c45d58cff04a62ed41708bad05e62ea46498bbb0186006c12a4a17934a285a654c1e90582130c11042558eca32a44c889ed16322c744d489af1732279c12a8259142226644cb8cdb800e01bc0a6818c9953263c003806f029a342a507c9e7135e2c743b24255891a343a129cc93030233fc5dd82710186006c2dd8ca91a3e083c18682a704aa336c5e082711756030c12581bf01da150425382a304a61d045078bb9132204146abca8b0b0509565518aa7135a26cc5038b1f0eca1b5c6ad8d5704aa1b440038a0f0ec601bc4c889ed1ac1347e07681bf049609c45d58bbb192632a4061801b1ad2347c55389b3163e33c43b24d6b96161cb26b4cbc104e22eac125801b037e03b42a084a70546073c3a089f1177226640828a8d0b05359e5b98af283df07bc1104d65899a0882654c2711756092c0df80ed195233c638a82a29953)) (q (ReplayFast.packedGroup 6 0x24a266dcbc1174e2ed466d8e249b2f0b946cb4da19bb2124264fc32d193d336e5de827d04fe2ea4250801b01da350c2e284c31c7a2eb41728e3f17721aec6cb847b08ea11a45d78bb1176614242c3849114e629dc4c8899913da2d845c881d30dba1d9458c89a91732336c6d04e3f97520b9413e827f003603b407b810d176211d46cb86c1176e38cc2488a7314f226444ce89ed1336074c00386dd0db618243b28b1716322c6c4dd89a9135a2b8c5cc8ac5125e18ac3348041111e214c3544e3388ea161471585871c662eca71ec4a10e8616245398a77132226644f68b9103a61b743b28b191c7726a45cc8e2c9c732c6c71bcb81158938ce1728171036611441e38ca09c4b2ea45d38e19837e03b45d582f1054937de129801b0e321c740888df70da11d0e2618589092106760ce8e250e8534e622b845308a20d641e28498901f214c43f474397762ed40ce880f042e1d0c38a8765163a26bc4f3818d028a2c7c4d98aa716b22c644d48ad90a1613c4107818109422f0470c8e031a7209bc645830f0b0a1bfc38282d702aa2eb269cc0c1003607547198d390229380e4ea89d7132226645398b651c0534e62ba88431a7138ce36d884110fe1a6c33947439c4a1d0a67ec32f0f391d0e2838baf177a13c45dd87150942006c67e826f020209f40778743176211bc6c8c88f112e1acc3b28bb7163a2c7c4d789b313ce2a9c7194cfd977a2eac2838baf042e13c4250873717762f0438a801b177203cc3b28b1d1b2226bc24889e714f206344ce899b02a2001a407cbb5033a203c7128cfc9c6b1ff43b28b1b163a26b44d78ac516fe279c5ac8881110620346d38007131e264c4c8899513da2d245b781d310a21b743c788cb17b938ce2e28e2b092229e44ce899b000e38c60398e2f82a20632715c5871c4f21b45d94e258e72040c39a8bb88e731ce45d54cfd97761c54250801b178233f4137810104fa03bc3a18e2509e6389c3b28b19163a2c7c4d489af13662e645ac8aa7191638ac2488a7314ee26444cc89ed1722074c36e8e2d99b624ba715cbc10e2a12842a4892912561ea446e888117821c542a489290dba074c4f68991164a2f22713c4f30942006c7134e298c6218bc36d86091a5d389e5d88bbd08de225c3598bb70eca2c6c6c889ad09222b145398a79132226744f6899b03a6001c36d8073192938965dd8bc106e21c546fe84c31c2f350c6454dfd894214445418a85132226545398b631c2d36a643588670f3a0cbc6fe839e9a4714442488d23150533f65d5873719f936462b28b1f13662a9c2e285871b22388a6d3c0730c5e01340c64cfd8942006c0e789ed132229cc4c78bab17762f045d4871504a606fc0768bb901e6001c6d48bbf1b4e13cc5d684910b121d942b28cfc9b4f0b746d34e238b0e356c5d94db589ca08326d4cbbb0942073c4f78995150a2eac1b88ba90e2a06fc46b8511098e130c382829b05ba2eb40a68db4901f06745da801b175e36a4081827d17721cd44074e21831a387e6838760901f203c5d74e1993da27d44c889a114e62da4701480f97762f0428484ef0e2a128470c86dd0eca2c6458f89a913662e64553892f1252171440785491c3b124453b8e1b93322e444824e1983a627b44fa8991134229cc5b48e179a1a1242709c6310c5e063436d804d1a5f34bc0e94e0398e212426d4cbab0e7236a26f5cd7d13c136a625084ef0036073c4f6899114e612444fa89a116d214245dd8715178234363b28c718aca2c6458f89a913662e6455385c50a92343464b419d894213b45da8253003603b45d38da904de09f4638820f0a1613c41098507042e07145df8baf033a2eb41848deb0e6a2eec27680ed177204345d886ff0e06384c23685850b1e380c4af8bb30df230fc0598e15865e0e9a6f5cbbb04de2f043a18de1177a1bfc3818deb1762384c23685850b1e257c5d98c3f065e0e9c5f28ce09c2717145538e1193662c7c6084deb9bd602cc35a81b5037a05142308bb30b1e17146bf82b89c171d2c15d419d976a067439a8e0a9c1b38343174e0f893216cc2254e0d9102220c3e5883f0f2a17cc5928b8b1559382e38a8bbb01da2ee40868bb108da1d9458f89b3154e1bfc38185c50b0a380c4ae88eb1269380e2c288fd11f622bc206895f119a380a704c40d1c0720943ce419d84de1c545dd8bb501da2f043a18de1177a1bfc3818705033a2ec42368dff176e1be447e876511322c6458d8b1f135226b44d98b99158a2a9c4978929101e20ec70187e70b8a1e542a48b2f1c0f1244702c9a514f9380e32e86310c5e17cc5568e0193222bbc30286d0833b2ef438a8bbb01da03d46f58dff08c22ecc6a185c50b0a161c2488a7912ba2674467899b1996001c0ce803f04160b6a6ffc6b501660e940db816902da003c2fb86451bf71f8430e4deb90861c545dd8765163226a45cc8dab925e226437c88fc98e336a45da8dab174e2ea46388baf015e2eb438a84ed01da37ac37f87030e6a2ee40868bb108da37ec2c2858f1766257c61f832f073a37f6220840a9bf709f46d28bba9be30af415f8049000e263c4c98991132a27b44fd81d30d9e07f26f5cba718e22ebc5d6826f0e2a2eec1298df10e861bfc3818deb0b1a131c3b28b171376288c3a582bc9bd72eec32e827d094237ac6d24df98d6a1bda6fbc7490182) (q (ReplayFast.packedGroup 6 0x13c428584a104a6006c6dd85751c06043a6ddc765042613c42508dba993f338405f80b3176e2eec5de871d0eca2c6c4d68ac5163226a45cc82170942006c0df80ed1c862eac274c27d038a2104495892f09d2124464f89010fe61f9c6dcc8ab0f2a36e45b04e4385be0b3a5ebcbb5015e141c5d78ba71bc22ee45da80af17762f0410984a104a6006c38e8765162e26ec5118bd7175a1d2c15d82bd02c21d0c0608c0b800e302c53c4df9853a037c072874b05760af40b285851c4a37562288bb297af2eec5da8bc1015e1c743b28b1b135a2b1458c89a91732141c5d78ba708f6142c5df821709e2067425084ed003606fc0768bd7074a0e9c44b86c1176e36d45d5827d038a03dc08684e917621244195832f0a76126427388bd11ed36d616f82a497af141c5d7847b17ae06bc44b4bd78a0e2ebc67081690166026423d850b177e083c27686f917ad36b63ce832f081535be46688cf06de1264195839e993f18c46ea862e97af23ec447895112a6233c10582d889d329cc53c8991133a2d844cd80070c1218ac2f3866f115624ba167c25d053902be0ce8bb5193e0b3c5d38ba9177613a45d780af094213b400d80ed1b5a2ee45eb8bad1ade0bc45d5827f04fa1d946d28b1b163a130c3a1858f135a26bc5398a7514f22ecc5bf8b59132226544ce846113da2a0c5b78b2b074a074c288835d0d9e1b746d18be30ffa202c5db8bcb0f39368e6fc88809adf2e9c5dd84e9175e36b45dc8bd7175a12840768da304fe09f46d284c30e8635bc53988d719b72644541851097af2ea45d780af1776128427681bf01da0b9466d888d17ae09245d58bb304fe09f442e8765163a2c7c4d789b316b22a9c43f85c50986161c2488a7314f226444ce8a831656144446b8be30dee20cc6ff846d176136b65d480af09da06fc6d68bad1b6a0bc45d5827f04fa04345d8846d074e0cac196832f1b4a16142c78bb3187e312c69c4db5837e13b45d48dad015e03b411f8e41021a2ec423681b3074a017c6da4e41837e386e0768e3e9b5b02bc07682e519b608fc5d582011b5937e646f87c9178535be5d481bf09da02bc124858f176611846fc81bc97af06fc0768cdb175609fc3b28b1d135e2d644468bb312672174440488d815e11846fe44e98a122efc5d48ba709da06fc076888d17ae2ee470d82e505e22eb45d5827f04fa1d946d28b1d0b0a163c4d78bb316b213a44298c3f11022f2c4008bb689d313a4484893289d323ec47e82451ade13a446688b1115e017c032879d09320f4c22a4e1b8a122efc5d484ed037e03b470d82491b4609fc13e87651b4a2c742c289af12122d6444088531267256c47589329b4706fc71f4bd78a122efc5d484a109da006c0df8e4105ca0bc45d68bab04fe368c07b874314f226744cd8007007e35bc37a8bb710022f5a720c509177e2ea427681bf01da386c12486f5176e38fc5ebc01b04fe03dc3b28b1b163a26b44d78ac516b22204647866f0c6218a403c87cb000e2f5c713c99f162a2cb2446c4ef17522e9c250801b037e03b403680b119422edc05f88011c8222347138bad19b62eac13f8765163626b45628e289c832ea417282f1175a377c5d5488d975202c45db8801194202fc03684ef094206fc076888d175a377c71fc2a5175522365d480b1176e200403681bf01da336c5d5827f1119389e5d48ba7003601b40588ca1176e02fc6ef81cf022238664f88b7313ad377e129801b04fe09f43b28ddf16361b6c704c9ad158a18c2446c76516362c744d689af158a2d64318866f191d0b3e5de8c9f174e06745dd8bb5059e2ee435d888d1887310c5d7488d81da1aec3458ba909da2ed40df8509177e38245d68897111a11a47128e191c4e2eac719c27f1b45389e178829d036a08fc073805f02fd386632c8ca09c1303b435d868b037e0b9432c87070e1a328449981b5049208fc16688eb12b932566f28a9e859f2ef45d384ed1776094c00d80ed059e2eb470c827f01ee04345d884751c4e32545d783a5111e0e9c3ed832f1c1132565d38bbd021a2ec423a80f704fe1284129801b1929389e23a8ba9094202bc5d78c95911e13bc3a58e25192a37c2712c58f1c4d386670c8ba89b9328a4574cb5b15d1370636d862a992b288c4dd8b1718450b3e5d48bbb003606fc0768cdb175609fc13e80f7021a2ec423a888f10a62ea417284ed037e389411f8dfd036608045d9814502d20b1c167800f192a37245d74c9589de2ea423a8d970d822edc2508765192a2c5c58d8379137626b45338ac51b8210ba712cba9094201b40578baf09de32565d484751b2e1b045db876516362c7c4d689b3158a2a9c2e28e33092229cc53c8991133a27b44cd81d3000e1b6c64a4cdb85ca0a9264fc19d17762ed45e08cdb1c4a327c5d34e3d8e960afa6fec2e51bb305c40d94c9f80362eec13f827d1a862ea427681bf01da17142618e3d175a0b9471f8843176237645d78dfd015e11b464e83a70366080464f4dd99c7e20ec4178ba91a86171471e8bad05ca130c25081bf0a12386c6ec8a7315de2c942488bc90a9222045aa8b59135226bc5cc8b1d12521d8436e8bd29c7f2ea46a185c51c7a2eb417284c3037e334c70d8dfd11ba34da70dc4ed0a1220045df8bb701621bd41244dd9932227b45b081d30dba1d9458c8c71135212445cc8a771c36) (ReplayFast.packedGroup 6 0x9fc13e81c50eca2c5c58f89bb13662b8c553899f176211b467e8bb302e237fc2dc8d391c2a30fa706c8530b7234e26ffc8b11bf30cac25f4cfd90ba17142c3849114e629ec4c889a113aa2bdc0898bd3018e0304355499f8eca2c7c4d98aa7163a26bc5ac8b1b135a2b1458c89a914ba2c5c4dd8ae317722ebc07680f50b8a161467e8bb308c205c41d381b706221ad45db899f10a6215422883a907ea21dc706863099fb17142c3849114e629e453d8991133a268459e899b15ee001c42e8cfd17a6058c43f88810d5a1e843e288089bb311846ec4d29976a2eec0ce8ba7015e045c0888507175e13c46948a2c9b6b1d943b186d70e9234ca6d7c41d10fd34a65dd8bbd0942006c6d7846d08c22ec45d9810d108a217443f8b59135e2c743b287630dae2f4c69481d49b5f2eec5de84a109da006c0df80ed1b6a2eac13f827d01ee04343b28bb1162e2c7458f89bb135e26cc5338b59154e0e941d38343065a0cac1978d251b5e2ecc1ad835d06b2339c007879d0932208422084471bc3099c2af4daf90ba171443f85871062124453b8a7913322674529899b0782001c0b1842a9a4b05a46d74ce786b234e42d68498965b34940ea411197760444516cbad0e96084c2508253003637743b180c116460aec4d1c9b714591b06197888f0fb6339a088c507175e13b423d88970d822edc1d383a51bc22ee410b84f109422eec00d81bf01da268c6da8bab04fe071407b810d0eca2ec4196832b111e003c429835f0222126429d849093af343421749a38a0e2ebc2858bbf1bc22ee423d820f09da06fc076800d1c862eac0868bb1111e2f5c3ed836f09ce1be447d4407800e26944d14117974e2ed40578507175e338405f810f042606742508bbb04a6006c08b8bbd080e37e45d38507175e338405f80b3176e026410b84f1041e128400d81bf01da390c0b48bab04fe09f40e2876516362c7458f89ad135e26cc5628b59154e37fc0d881af165a044c4ea89d7132226644c78ab1000e1824701c62b0c5e1e942f94b2d817e17142c28cfd1766383c429899f90fe22043d088330fce1e545928b2d13222684556899f0be6380a707c45308a20d640728e0b84160b426ffcbb9174e338405f80b3176e03b46ff811313aa1a3c4c885e3131e380e3158609000d37fe67080bf01662edc2e2858519fa2ecc2308dff10a621fc44087a110661f9c34787950bc62cb43158e01934218244cf80069bff1144074868a99fb21742c3887f110212443d088330fce33f2203cbb5177606745d380af021e045c5de8507175e338405f82130942094c00d84071bf32eb46eec74b0ec62c5c4dd8a23057a0aec3a18161181536ee4ca8ab8880f141c5d78ce1042e13c4250801b037e03b47218bab04fe09f40e2810d0eca2ec458f89b3154e2c744d78b5908da33840b480bf01662edc0768dbb17660f1c20388530222124429d8ddd17c937de3ed879c9bbb0e5c1958e0e9baf16cc24c4dbb90ba1714440887f0b0e1fcc3f388311adf124467ec79514f2327e5a88b2a880f113c1cb8406822f141c5d780b3176e338410b821309422eec1298de108f62ee408b8bad112e06bc3a58c9f04fe308c58b89bb111e288c71282bc993f1d2c129801b037e03b45d58df9144626ec5608b170eba1b5c33681d50c5638044f641178a0e2ebc2858de1177211ec67080b30132085c278820f094213b400d81bf01da390c0b48bab04fe07140868bb1112e223c0d78bd71766223c42980bf176e2eec3b28111022e12425ebc47b17ca219c4358cfc822f14ec5df8413022e22c424c86f911f609a46b484e305a1045e6b788f682232c6c4d68ac5162e26ec5718a7914f626744d0899b15ee001c5e986090d4a198c315410f821e2f5c5de8bbb176a2f040578507175e084c278850b041e2e9c0ce825301da044408b826f04fe07143b28b17163e26ec4d98a23154e327c5d683091b7606cc0a28e0a9b7711846eb8c8a993f2ed45e0827f0eca2c7c4d98aa7163a26bc5ac8b1913522e6413e8bb9174e128427680ed193e210c5d8846d074a0e9c1968343162e26ec533801b1c06044c05f80c1018a003c1ad8bb31b0721742154c9f925e24ac64f846110fe21745d94c9f9bfe2edc64588830a921fcc6c18490822f2ed45e084a1003636ac5d681170e3207544f689f1132226645398aef13ae1d0c3688c9f1bed045e278850b04a6006c3b281170aea210c6dd41178942006c70181169b572eac5d381bf01da36d2686cddd14cd327e3a48bfe8223043c5eb8bbd17762ed45e080af0a0e2ebc28584f1041e2e9c25084ed19c202fc088827f04fa1d946868c9e9b0729f46c188aa9a1b006c4218e030225327e5d38bbb0eca2c644d48b99016636ac5df4111803604444ea89d71322266453989f116ca12440ea86d71a1913a64d78ac6821f2f5c5de8bbb176a2f040578507175e084c278850b174e0674129801b01da1c744208765162e2c644dd89a914462e642748e1d193e2eb40878dbb1c8b03042de82b89c3b2efc25084ed04fa0434497892b1762226423688f7074a0e9c27387df06560cbc24c879d0a76202c70e4c9f837e36d45d544e997762ed45e080af17ae2ef438e8765163626b45628b1913522e644208507175e142c10b84f1174e0674250801b016633845db80bf193e2eb4274810f8eca)))) (q (q (ReplayFast.packedGroup 6 0x2c5c58c8b1b163a2c7c4dd89a9135a26bc4d98a6715c62e645bf89e716b22a9c0c685c5158a2ecc56686cf0dba102c5e9c49114ea2654228ca930b31102e2848baf1762115c2c284f3094215244948c7b17a626444e0840b001e00fc71a80948817115c1e38173081611441978c3e97a7263c5928b6d000e2f546d1804717c621dc40886a8959b2eec25081d313da26444c78acd15de001c0238bd30d4e1ab440b8654958b161c2488a7314ea29e44c88995133a27b45b7899b1656074c00386cf0dba01146d18be310ae21fc409842a950b2ea425084ed037e2efc6d2858509861d9458c8b1d135226bc5cc89e7031a31c4248853b0a92161c5d98a8503a61b744948bc11bbe126410188cf048a13ac37a835918b52a164f689ef132226544c78a85158931c65398a7913222674541899b158b1444038800690d702bc07681bf033a02d45d4810f175604045d880ef04fa09fc0888bbd1776006c0c18765176a12845dd8d430b8a130c66d8bb309da21ac5df8509175e115c0a880071336267453c84910a760e9c1d2832b18f121ae58e89af13ce2c6c4d68ac51752128427681bf11ae21ac5db86f5048a080c0a88007131e266c4c8899d16c229e4248853b18e235c624c899f9bbe2f02435c4a11c2621ac28848979782242449c4111976a2eec0ce80af054a2ee40888bad0942006c6b88bb102aa267c13f827d01de225a4cfcbad1ae22ec40aa84a104a6006c07681cf1b5a27b44f88005018a26444cc89f914e62c2c3a18da1144628a44dd89af153e2c5c53687650dae2eb43a184ed0b8a376c24884c509de109c5d78bb308de267a6edc5650e59368615c82bf098e376a6b8cbad17521284129801b037e040407881cf13da26444c78a7315de001c3a1814d1c3a1b5c6d08a231376278454f818d0b8a35c42b08bbf09e612426d0c7430572131c6d04e1d89421d0c3b28da5162e15844dd84911446131c15c4e19811606326adc157176611746ad411181da06fc5d4810f175604045d880ef04fa09fc250801b0222225e3b28b1d163e26bc4d989e7154e225a4cfc99f111d225e0c685c50986225c003899b133a29e42488e2b0b0e2ecc22e888e912f01c40398baf176e11bc35988968223128400d8765163e26cc55385c50986336c5d9845d02a2001c4cd899d14f2388c24840b5854a2eec5da80af033a1284129806d016a13c41098111175a37040c68d0913c2279c3a489bb135e288c58e82b90eca1d0c36b8a7d94fa1b444d28af89b83128400d80c1029a001c4c7899b132226744ea89ed14f21d0c2488dc11c6604526e0c01b020215840ea85c50dae350a088cbb51776067405782a5016a141c5d784f10a1601b4250801b11f6040413f827d01de07145d88765163a2c7c4d789b313ce2a9c0c685c5028a336c5d98dc1092229e453d899d1342266c57b81109b83115c2c28765177e128427681bf0a7638644c88b6118e22f046ff8dc1093138664c78aef022304440034deb94f212426efc8b112793706467835918be30fc2294da98be607547248ab299b7053c2c382ce933f11bc6d4486788c6356a088cbd302a2342205ac06d17722ed42508ba9133e2eb44338bbd02222ebc04e80b501522edc00780bf1a5209fc13e8da509861d0c6ef8a730ffa336a694c4a104a6006c0e78dad13da34a44c884c70986263c003814d031a36466f582b8822301b42508253003613bc6e0806d09de219c5de8ba90942006c6948dad04fe0442694c4a1003604040e789ed1322263c53980070e8612440a685611a25219e5d4806d094203b46948bb11b222ebc04e80a9001e02fc6d6827f10cd36462508253003613bc6c88dc1800a03bc06081cf031a27b44f08991137627e45398a230e860afc15c874903f936462778bb91762128400d8dad04fe09f47238d909b5b006c08a8e19039d34a603684a104a6006c08080f1039e27b44c8898f14e6001c3a1814d031a27844dd8a231c79267e5d48bb5003606fc076899f013a02a400781171756040413f827d1762219c5de8ba9013a02a400780bf016a2edc1b8806d09421d9458d8b1d163e26b44d789b3158a279c553818d0b8a130c43585110ffa38a2435ca83150a26444ca898f13de001c0e9804d1b81219e5d4809d0152003c036846f111e387423783c710ce21ac6d6499f975201b45da84a1003606fc0768baf133e2ec40878bab04fe09f40778d29177a04463b28b1b163a26b44d78ac513ce384c5db8509177e1bd40368b1d135e279c0c684ef094213b40a88007131e266c4c8899d16c229e4248853b18e20442709c8011c2539264ce89f29a5301b46948e4788ba38765d98e158eca383e58e8db5935e279c6d5c157031904460888bc09a532ebc27784a11b2133f60a88609031a18ac516ce3713c9267e5d481bf01da04040878baa854b2eec5da80af03020674129801b037e03b408180f317560a945d584a1037e2ea40e789ed1322263c5398007021e2eb43a1814d133e010c15c8a2313762c5c5d684a11b6923ee5d581bf01da23ea4cfc4a1029a06344f389af163a36d2152c20f11f60c3415248fb84c20a8a167cc0b0921045e16e82ce822323ec47e88cf11621262087c2dd054902be08b810f176a02bc5d3819d177604445de8d29145a141c5d7850b177e085c2788ba7094213b400d81bf1b56) (ReplayFast.packedGroup 6 0x2eac5e0873f17751cc65e0873117751dc63b88bba8e6b2ee439a8bc08e5f2ee43978bba8ed31da45dd47778eee2eea340c68117711cee5dc8bbb0e762f0239cc73917811cde5dc873717551cf65dc8bab0e7a2eea3a8c75117751d9e3b38bba8ed71dac5dd47578eae2eb2162c2c517591d4e5d6875317751e363c68bba8f0b1e145dd47838f062eea3c5c78b17752f965d98ba717ca2ec2448c8911779223e4478bbc99072eb45e08c831775119e5d98bb508ce2ef222fc45f176911965da8ba708ca2eca177cbb5175a0bbc5dd4971977e25c45da4989976a2efc4c48bba88f32ed45de8479175d11f65de8ba708fa2ed2181cba717760c0c5da42d185b21c2c168412b974e04ac5d848fd92ca22c447e4ed18a161d94767c8e71d9b2c6c765cb8116fd3b264af84e312b13b1e42188450e832f043a08bb89d8b063c0c5808702a6117a643c7331226321a761c73f121231ba22fcbaf08be2eca760c08b010e2edc378c6f117513afe044818e9d7b12ac0e94ebb8dde1bcc5db808917513ae639d86f106021e3275bc15503152c2e58586ac9d6b148c28b849886b3080c1ac851909d53aae29281d9049132064bf8c8093d3051c75549b393d20e3c4d98a4c9d6722740e28eae9d63286c5cd8a049d5f088c50588e89d5b15fc2084eab81de09340c280d513c22e944e54a7186920d1c64f49b7936e29c2120c24117513aa64408ea783163a965ae8ea3964227a2750c8df1d3f227444f8a7c958b035c5624e9d8d621cbc3c44e9b9c1601941684e99837a04a469281ba9d2f071453eca7d092125de4bb8bba9d2b2204749cd9908593a461e2859b08993a3e02b80e1001d3a3603683a49d170e941cf802d06813a260438d089d0f0fe41fe83ab075e0c4c18b8d6e9d0b14242e34e839c3e063a205c51508153a062c2858f1cff0b445d64e7d8aa6126273dc029027535660b982670b5a0b5a638cd59176517766388bb28a731784604859f0bb914de29c84930a6d39e61118e77936e283273ac24f049a0b3a739c1eb133539c657a86d085a70b4c5d642d585aa2eb2737c3110721347668e8ba89cdb07ac110499d908e26726cbcd97175939ae0818e699a02063a733caa90c6226dc5654e659a36063a731cddf031d398612a825a9cbf138c3f14e518016394272ecadd16b62e7a564c9b31591396e46e863099b3124466c825a961f1b443a78b0f15e1396630387eb0c5d395e4238e558bce19ea729c50b18b5394600680b893371b4457a8b5103ce266c0034e4f8d5a35743174e4d8c0e18146348a6715ca30a433c4e4b849a314263cc5e718f619ec6148ac298d31aac63c86ac8d1f04bc3474b6d98d22db2724c5e10a4233fc2ee4937926e2f02723c05702ed38f62bb8e358a121722719c6050c5d38ae3478bb888a7114c5d94e27931e001a686cd0d085902f6005800d0179388e005800d0175375e5d985ad1bad38762ee8bb48a3b147429484989c2732e40c34ddf936e27aa2d9c5b3176537760ab8d029bb7163c4d48d809b8302b4050800e9b5b124c24b84d71a720f6a227c44f17653686276850b1af723f45df4d3b931626145da850b177d115622a8bb284ab0954003499796e6265a694c1e7059d267644d892e8eab1d544b9895c90d726744354ce783fe336e36889fb171e2bc264fc7951c4e001a63dc7f70c61290e25d833e934b26945214ae3892207fc53a8b8f13f526ee0c389e113762b8c35686ab0c0e31e63028a6698e30f142254c5b9352063a5f1c58f057d2f5647087d106ad2e662748b8296f72b8c5d28b7a965b1aac585c18915df35ec571445d88ba2ef2566c357092228f45c78a74958b00a40074a8589da14242858baf17520924539c09d0152003a121c2431751299e3278a238da21e5464f8af493f30bbc2ef49f18eaa257a4d7c85d10f926b62bb85c8935327a469d85c6934303b4082841188222ec24ccc7d30f8e18ba4cac84d0af60ff24c8c3ad085923ee2f085dd0b3a3022435cb2b0f291d0e59487948cb71814356440b8a4212621aec59d04be0b52185c65118a10a962ce85da847f06e40de816919c1073e43f8883125e24ac3e088150f4636e2087c1b3111606d205ac09f0156003a057cbbb176a02bc250825300360a9408784f10426085c05a8bad1b8206344f089e7137626bc5118b1d05721d943a186d704fe2cb20cec1d5022326844fa40b5976a043c2838baf042e13c405a82a517722eec057819d094213b400d80ed11f6040413f827d01de2ec43b28b1d163e26bc4d989e7154e06342e2814519b62ecc22b83a7074a0cb4195832f06ba0d64673835b0882003c3ce84990cb6099c075410f816a0a945dd8bb5015e060425084ed04a6006c0df8ba902222ef40878bad039e09bc077830b047e07946ee41cf975a1284129801b039e27b44f789f1132226544cc89f914e62bbc4e18a8d16161d0c205886b000a03c46d08a23144e26ec4d689e1153e2c5c5a98b05031a17143b286d71bb612442c184c7099213bc49180950da2220c31287490dd921ae20584a10036073c4f6899114e61d0c4f889991616263c1298dad1a52001c70e80430dae0ae451189bb153e17142ba872c881703040c18d28821f02bc0888ba9016a0a940ce801b037e03b40878bab020209fc13e80ef10d60a9c5da8bbd1776128454284f30eca)) (q (ReplayFast.packedGroup 6 0xbdc5da42fd974e2ea417e8bb486032ea45da830117750bb65dd82ed17591df63be8bba846b08d45d4423384662ea20d0c1a1174d06460c88ba685230a445d5423b84762ea217acbab17520bd45dd42f197562ea41788ba685ff2eec5d482ff174d0be65dd8bab05f22e9a0d4c1a9174d1de63bc8bba835f06bc5d3476f8ede2eea3bdc77b177522164428bbc8ee71dcc5dd496d92da2ef24b7cbbf12de2eea4bdcbbf178225ec5dd4969977625a45e04987977e2ef44c38bb4930b2ef45df8985177525e65de8bbf12f22f024b2cbbf12ca2f024becbbf178225f45da496b976a25ac5e04967977a259c5e04981977a2f044c08bb492eb2ef44ba8bb492e72ef44b98bba92ff2ef45dd897f17811e063c08bba8eff1dfc5dd4983976a2f044c18bba8ba7174c5da498b976a2eec4c58bbc92ef25dc5da45d58baa2ed248ac8d717bd22de48a88d7116d1bf646b861f041e1bf24c6c8d7122a21d42dd875913190d061ee834082870f7413781810cba050a09dc26f0cba060409d48739766312c5d3448987ba0dc40c088750b76122209fc26f07ba19740c0813e861b083c3ac85bb03020a9c186430784de1d6410782a703020c1a187c26f0eb2060410785bb061d186e30f861a8827104c43a8872987f30fc5d948bd922a22f245dc8d71175318e5e08c63177511362268bb2986b2edc61a8bb886131d64137820f0b760a9c1844c5d976631745e0476d97821db45dd42a385462eaa14fc29f17550a6e14d8baa853b0a745d542a185422eaa1e9c3d317650f661ee83d8879b0f345d843c987922ec2222c445176510de21b8bb287ff0ffc5d8444388862eca219c433176510d621a8bb2879f0f3c5d843c797620f1c5d943d187a22eca1eac3d517650f2e1e58bb087af104c1ee83d687b7104c1ed493b92762f0249ac935178111262248bb2888f111c5d9443f887e2eca220c441176510f621e8bb2872b0e545d74397872e2eba1adcbb306b62eba1b6c37106d90e4e1c98bae887310e45d9436986d22eca5edcbaf17b62ec21b1c363175d0dbe209836e86cf0d9c5d9436186c22eba1afc35f175d0d961b28bb286d70dc4209836a91ab235c46a420d854e0832104c20f054e0822105c20f0415316662c8bb29173245446b88b88a67235c10785bb0a6514d646b8371041e14d21e2cbb3078a2ec2633cbc118ce2eca486c90d178109961328baa84d709ac5d645a58b4a2ed22d7c5af1765167e2cf8bb48b372ecc2cd8bb48b432ed42d08bb2859b0b345d642cb85962eb22e7c5cf176917362e68bb48b97172c5da45b9975a16e45d945b38b662eb22d8c5b1175916b65d685ad176516ae5da85ab175916a62d48bb48b4f2ed45d685a71765168e5da85a3175916765da859d17590c1613785bb041e060415383048bf717ec5dc45f5977217d45db46338c662eda33fc67f177117de5dc85f7176d17e62fc8bb68bfb197430f85fc8c7b18f45db43a7874e2eba47cc8f9177d09261248ba8848b09145d44247848e2ea2639cba9177631cc5d345d78bae2ed22efc5df176923de47b8bbe91eb23d45df46478c8e2eda468cbbf11a22f02322c645176d192e3258bb68c9319245db4c6d977e2edc5d38c6d177519063208bb697a32edc5e88bae98df2efc5d98bc118de2eea204c4091761103e2078bb0927b24f45e0493992722f02206c40d1761253e5df894f178117862f08bb48bb7176c5da45d98bb22ed2364c8750c3e19740c086c88d8b1d6432e88750c3e1b12366c759030221d430f86cc8d8f1d640c0865d0c3e1b1a31bc637176d02865db80a1175d02ce5db8ba701662eba0d2c1a5174d066e0cd8ba687370e6c5d740ab976e02ac5d4422f845e2ea211ec23d175102c65db8ba701622ea2053c0a7174d028e5d380a3175102b65db80ad175d02a65d780a91751068e0d18ba6832f065c5d34d1d9a3a2eda052cbaf014a2e9a04ccba701322eba0d6c1ad174d06c60d88ba6816f0dc41078181016d02e60c0820f0c3e02e2241c41310ea06041b883dd090512061b885bb08260f7443a8480867f0dc419f433d86e20f7419e453786e216ec46b820f0a6d2fa65dd8be9177d196632c8bb88caf195c5dc467d8cfa2ee205dc1810c3e0dc405d414187ba09bc32e8140827309bc1ee8181027104f61ee865d030204f20bbc181054e05da0bcc413030205e20bdc413054e06040bd41b383662e9a16bc2d717590b6e16d8bac85b30b645d641b5836a2e9a0ddc1bb174d180632e860083c709bc0f141e1841e07820efc26f041e077a2ffc61f0bfd10062008bb0880b10145d84131976204c45d5412b82562eaa097cbb9174e04bc5d8446d97622ebc2368ba688af2ecc5d88457175d11ce5d88bb508e62ef2238cbb5174e11c45d8445997622ed422c8bb2826b2ec409a8bb8824f2e9c0938bb088b72ec45d3845b176505fe20982a702fd05f620982a7030205f2242c41310ea16ec0c083dd090911fe20985bb06e206041ee847e890f104c1b8818110ea16ec24341b983722e9a0dbc1b7174d06f60de8ba6990b2efc5d68c85176904ce5dc81331755048e5dc8123176104765dc811d174d04a65dc8129174d1ad65db8ba70d6a2ee235ccbb917761ae45d346b3977a2edc3598bb88d6f2ee45de86b717751aee5de8ba70d762ee23a0c74117551a0e3418bb88e7f) (q (ReplayFast.packedGroup 6 0x321c5dd4bb3977e2f045d58bbb1d862eca5dccec117752ede5df8ebb17752ea65dc8bc1176a2eec5d48eb9176d2ebe5df8eb517690d665d48baf17660d645d64bbd97562ea47558bae94872ef45dd8c8117810dc61b88a428cbb2ef469d8bba8c3f2ef46908bb28a3b2ea428e8bbe86bb2edc6e08bae84df2eac5da835d1759060613781810cba39ea107c20f0302187c7284d539aa62ef23aacbbb177a1d545d64e0b841e382c5d64df9841e3a6c5d64dd79bae2eb25d8cbaf1bf22ec26f0cde11759388e5d98bb51d222ec22eec5dd176131167468bae8a732ed429c8bae974f2ef45d78c4517611a3e5dc8ba70d1e2ec26d6cbb11b5a2eba4f8cbad13e22eea6accbb31ab22eb247dcbb5175a23ec5d740b5976e02d45d443dd87ba3a2c5d742a5976a0a945d649f9976a2eec4fc8bac9c1b2eb45dc8e99174d102e5d4840b176929ce5d48a73175d37fe5da8e49175102f61b8861f041e02f26fec3710c3e060471142a783020a9c7234ded97722eec74e8bb699e32ec46788bae97af2e9c5d78bbd17622f5c5d94d3997622ecc69c8bae9b3b2ebc5df8bc11bfe2ec26adcbbd1ab62ec24cfc99f177d33867128bbc99432e9c6708bae8eb32e9c6508ba8822f2eac5d48117175916ee5d68bab1c862e9a11fcba7175e08fc5d640af8eb216ec0574d719ae22efa46bc8d71b39365e5d48d97174d1b065d88bbd0d822eba6b4c20f1ad122365d48bb3175e2e9c4468bac90cf2ef45d98867175d37665de8ba71bda2eda6e8cbaf17662e9c6ec8bac9b9f2ea45d38bb31bfa2eb26bccbb1175e2eb47068bb29aef2efc1538dd1175135265df8dcf1781043e5de810f174d34965d38d25175933165d482a7198934d65da8bc1175e35e45d84cff977a2e9c6a48bc099972ed46bb8bb0991b2ee46468bb6993b33fc5da4895976622545de490b97822ed44858bae99332e9c1078ccb175931c66388bbc98ff2ea464e8ba6988f2ef46238bb090e321c45d9486990d22ef2437c86f176521964328bbc920f241c5e04297852e2eaa0eec1dd175523364668bbe84bf2eac12f8bac84c32eac1308bac91d723ac5df4c41977e31045d748ed91da2efa459c8b3177d22d645a8bc0915f2efc4578bc0926324c45e042c7858e2eb2112c22517510b261648bac8897112c5d948cf919e2efa103c207175922c65df88b11781075e5d481d7175507665d581d91751076e0ed8ba897c3235c5f04201975208045d64227844e2ea2101cba904062eb228ccbaf0a322ea2632cbc1177e2eec6328bb2921324245e0494b92962eca2dbc5b7175916d62da8bb291e723cc5df48ef91de2efa28acbb50a2a2ea2295cba9176a14ac5d7451b977e146c5d74527977e149c5d74521975214845da4525975214945d74529977e14a45d44531977e2ebc2988ba8845b08b45d44523977e148c5da4517977e145c5da422984522ea2118c231175114be5df8ba90a5e2ed237acbb7177e1bd45d4433b86762ec2197cbb1065e2eba19ac335175d0ce619c8bb086670ccc5d74337866e2ec21ccc399175d190e3218bb698bf2f0462f8bbe873f0e7c5d743a187422eba1cec39d175d0cae5d7832b17610cb65d8832d175d0e961d28bae86630cc45d7451f975e147c5da4513976a144c5d74c09975e30245da4bfb977e2fec5d74c53975232645d3452d977e2ebc2968bb4980b30145de4c43977a310c5d346898d122ee2346c68d177108161028ba88c3318645db409b976e026c5d3409f976e027c5d4409d975202745d740979752025c5d3426784ce2eb2134c269175909765d5825d175910ee21d8bb282d72ecc0b58ba682df2ecc0b78ba682d32e9c0b48bac82e72ecc0b98bac82eb2ecc0ba8bac82db2e9c0b68bac85870b0c5d64171975a2ecc0b88ba690db2ecc4368bbc833f067c5d3419983322e9a230cbb3175e11845d3447597622e9c23a8bbc88d72ec45da846b175d11765d8845d1765118e5d98bbd08c62eba23dcbbd175e11ec5d34887910e2ef2234cbb3177a11a45d34477976a2e9c23b8bae88df2ec45de846f175d17462e88bb48e672eec3998baa97eb2fd45dc426384c62eaa627cc5317551a2e3458bb88d0b1a145dc46878d0e2ee25e5cbb7174e2f2c5dc4c4b989e2eea3c3c78717752f7e63f8bba8f131e245dd423984722ea2378cbb70de22eea115c22b175108de11b8ba88c7718ec5db463f8c7e2eda379cbbf17761bcc5d446358c6a2eda377cbb717761bbc5df46f98eb2083c30f86f88df7083c3ac88d70df51bde3ac861f11ae1bda478c8f1177d04de5d58bb9026e2ec2096cbab177204b45d34195832a2e9a201c4031761047e5d8811f1755046e5d8811b174d0a6614c8baa835706ac5d34295852a2eaa092cbab024a2e9a0c9c193174d069e0d38ba682332eac08c8ba682432ee40908baa911322245de46398c722eda358cbb917761ac45db46bf97762edc35f8ba68d7b2eec35e8bbc8d872ef45dd86c3174d222e5de8d35174d21d64458bbc8d971d640c0865d10ea1b2a170cbb5175a0b845d542eb975a2e9c1758bb485cf2ed45d682e717510ba65d68ba905d22eea172cbad174e0b945d442e3975a2eac1718bba85bf2eac5d682df174d0b765d58bad05ba2ea23bac77517750a4e1498baa85f72eac5da82fb17750bce5d58ba905e62ed217bcbab174e) (ReplayFast.packedGroup 6 0x7f272fc411081a0cac196832f078a0f241e38499001e1e746ba83a51d1e017472f4f57979a187a7aac35f06c2003c1e7879c9ea70e941cf802d1d1f113474784529ea31f5c1d28f4980b213aa79ec1550d553cce37a82469dd7210443f4e058dea192222ac5b908a92f16195852507452d663ed836c95eb021c3ff8aa9831e3a944404a1b8e6224da19ec523116225f46bd41a585d60bb417281a50a0e0cf450d8af515521ffc7994b1f9e7a253a554c5071dd61c7c3b28b23163a2c7c5558b5b16422aa45ac8b850b8e220c41e8bc511ce3cca5e2cbc5099e2cbc626ce0518993cce4588f329e7b1c0c49a4eeb8a0e3baa5f7c6d106522bdc5e4cb15146d2bd617582ed05ca0694283833d01da04bc2b985c915422a945538b9b16b62c8452e8b59163e2fbc57a8bc897df1fd43f48f3d16571e5457acb2b16a22bd45f74f3d90660fe440c887e9793220c440883f1791286e07687210aee17245508aa717362c8450d8a5d163e0a3c14581c11e8204bc08e8843001e0fe401f8f3c867b0bac0d281a705da06a47a4833c9e9f211c3d7892e9e9b3b5c3b04f4b95562aa42e44f4996fe3d1e2bb8f2d8e423cae3b28b231ddb2aac5548e3496ff25b46c6433d834e3caa0d2c33d034e06840d482eb16fe2c8c58e8aab16b62aa45ac8f2d0aee15cc0d2811b025e003c24a8ec506b601a442e8881074e102429383db0ffa1e64300864496ff0bb43b281a105da0b940d3833d03520bac38f812f0ae63cb45508aa317362e0452e8b7f1d8a3bb45f88f089ddb126c24a8eed1e8b2fec1d34eed8a163bb400780691e8a1ff47924f458a16239c4748f450ec93bb608e8eed02353d16076871f025e305c5f986e30ec53cb619e81a703420bac1d38a6189da172219ec2e505da0bac076849b06220cf439085771e5a0cac7a2884307fa29745308b9b16b62a845aa8a1d173e1724147850b038a073a7a2c2eb03520bb417281a7067a3cb41998f439aa6224279ec54b019e398279ac5071db1343e5b98d0e9e5b141c63ec577149f1c8476c433d8622069c69282e505da06840d482eb092a3cb452788531e6a141c79f8f3d0fb231f4097811d067a003c3cc806907b2104c2dc844a98fb214c7a1887f0fb212ec692871f108a046c19c800f0f3a019c410893b0eca1bfc3828b2305b62aac5548c7c9e872d7c5ac8aab16b62aa458e85c90ae604bc7a0c71f0ec93cfe0468801072222045248b8116ad3cf632287bb067a18040974f359e5a069c17681a105d60cac2b9831101da3cf408e8f349e7b1c7c4228f3b8eca0ff479ccb191e6f2e6c52e4a4f85d6068417682e51a4a069c7968a4f065615cc25d84b309263cdc2e485c50a1616147628f35001a036c6ea836f119a259447b4f358656003c0a08f349e6f0cac18881a7034203b45508b9b14ba0ff4422811d001e3cd619984bb1d8a0d8c39a879d120e24ea527c4bb149e1ffc799c9651ca13cc639a89651279293e283831101da293c2b9833d0b921e7c5508aa317362e0452e8a4907fa0fcc1c8838910660ea40408343089e3cbe1d68a70949f0c4409784030e3e1d945918b1d15562d6c5278aa916b20e242e38881068610842274f2d834e3c22795c1a91e53259c6c64f278de635ea4f3c9e704462d6c5044f258df61922791c70d12753c861a1842e9e3f17d43de4f1d8d66224278dc133001d3c662f186849e13259c7844f1781b6003a78ac06d1ca63472789c15713d72aac4f5818a9e230cac1cf4f0f8b0a256a786ce3f01b20a7a785c1bf04453c264478d53116a39422fec02f0bf93c1e130829e9e0b055c0c54f039a0a062a777c32b1ddd3c061d38eff80b60dba77ec9e716b62c743b14efb8d8e363277cc853111d3bde25b84bb073d3bd62b985c8834b0694621c96718853bce38a875e9de30464092800e9ddf0f242044eed8ae63bae38f8ed89dd312dc25d839c9dcf163c2e24ee58a4a3b8e0ec8c60834b259c0d24ee185363b563828e3e9d831bdc12441a5834a3b041d384b71ca13b4e69e8762941b2c8c4db842e940f354c44741a58d86222c24a806d1942314c0d281af03363b54769850b141a16142e38aa3154e2e045908a07163e088c3b281bf1dbf1c5471f4a0d8a1628345558b230ec61d143a58edd84ba0b5a506caa9141a171c11181bf0536039412e8ce10b1e375276ac1a51daa15cc6784ed58d861aec38f8c531daa3b6e2858ed98eca3b5e66085c89dab1b0c629849511163b4e458897917f63b1e37c8d7a9293252449b4e438a16390a762c3a109660e92761c12710e53b0625d8e509d77036c2044eb986560e9a75ac35d074d3aae38a871f12fe24f25a5c8ad19d62d82594c79516962dcc5944e9d90da223a74dcb19163a2e6c5ad8ad916b23a626e0c67b0bca3702605cc0b18993a664188879102e19e256ecb5b15b929e653c8c4c9d2337e438582d8806b2f641ad879d001e00d43de4e8d824e3284007835b07413a2e3fb88ac9cf703b408682df0365394649a8703127929d65c78a75092139265538e47997e1d8a721cd430b85389619983a69b8319ec33c85e714cd34ee30f888e9a43142c3b18ecd11d1321e4b388669903354c7644bc1897a07825dfc0ed020a04043a082a0975b38742f0859b18110b461688bac91fb2efc47e8bc097573b1c5d54bb59d8a2ed25ddcbab177e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff2806c46520193ffe4c48ffe9fe30b8c7f850c392e23fb2860c46b0a7116ce4bd8c8286b316cc1ac50bf88d623ea711c4591c4542f64b78c4a84df0b841374c6392d2318a5fac73517e942ee22e8d8c8d1f1aec34750b988c636326cec5271b3916ee08c85ba97cb116c5f24ebd80423af285bc5a71ba942d66cb811d0eb142ce130829ca0730b8481c4fd38e8a3f4a858c1bf053942be0ba800e9e37048478d50ad840613aa855c10121531c8483950a79c7e0a840eb825d001d42960ec8e3ea1470d14673509385e6161464e82bf03b2424a850c345071d427e1a28426933739b44cd822094f7159c53d509d8756190284dc45301c20f6284cc3130721425e0f5874905810d061a083a0a12b135c1508e3f0aaa12d424c509384960a7a848c3a500da061a847c52b0bc142362f8890517122ab24cbc007132e2e42845c24b0515422614582bf1afa2862843c711126d42160e0828ea1071824317508183c20a6a83fc221044607a40f381c303820b3a185c679061619ea83ed07902520474439907b8eb206ea83cc1bd037205ac3ac5077862200f283ac6fd0f1941ce507818ea0e32824785506f82aa41b63a58d08a0cf05543a59066a0d70274834c35b0749419e38e90658ec2341c0c550638bee19126ddc7950c2e36ec5934abd8c2e0d5455e8b151481201e3e38795100e2c945c58b3ca0c30d241a28d6ea0bf180c322505d8e3a1d9282dc5a908992ace5a88ab2a0b3021c0c7505797b2114c227859b07b1415647f892aa09f06ec82781bca0a7026c0538d25001e046c0dc5051847e410c827c1271a494136093800e95ef2bdc368504b913e24ba824cc9d0bb1411e33c86510c9e327a822c3c1084d410e0dd81b902363282820c4f9207f07a4110503d9d3e24ba81dc2e720731784205859d1c3940de7de85d6a06b0f14206503383ae0a6a818c3c5081540be399829ea02f178480b840aa05b22742f8502b8a560e92814c7050535409e1708e1ca04b05142294c478ff230f25e4cc4701121af24facbc913e9263e1108e6d044607a40f38007131e264c5c58b8f13da2dbc46588e3113e22740ea4c45810e3112811cc0917b2388a810c2eb1909407e33c867b0c9e19442f385e9193d3ee63d98fb8a03b0cac7a2501b85c2321280cc2fb0bc1405e2cd8e1ca02b2f647884a5197162942809c5a705ce177a808cc0113c5285612d83c3142a2c5452b500f95261652806c2f71ff9402e17090098b4e3872803c087030940165708a6595562992801c3f920033cdc4f14fff85f63ff670e8ffb8b362ebc2f04ff9862e1fec52e4ff786920e3a7fac1bd0376035c0a0800902fd3fce02b817e94bb29741fe4f2f9e5e10b27f8c7331fdf1d4c3c44fed9c3a327429185e09fd705946344fe98db6008c0ea4fe78ad229ee1d583f8932b0c4c4ca464194f6124202ec6410c96017430e4e1f9c3e3f7a7f2c26105a93f8e64e85da9fc31bfc385829e9fbf04140c74fdd82a634227edc2a1053e00c40f04fd984ca0a82726c1c3038a22aa56cce4d0d592b1e58c8b1d17362d6c56c8ac70c5e181c3028dc09faf16ac4af4a5d872229745cd8a469fab13d41c74cc79716331a713cb8b1c4d3f4e2d589609acf1b446b38ace9fa324147e7cb8913d9398e7318b229f9b054c0c54f2f885e0ebc7974fcb8486078c7e4c2470056090a7e3c3010f193f16379878c9f7b16747de4cd78922335c5464fc385ee17827e0c6f919d93efe39c89369f7b168c24c4fbb921a256a7dcc7a5072123ce47987311f6f243449b4fb585420a7c0188bc09f6722c464e4fb189da0e926dacdb515493e8e1c88a4995460dc65c08a48844b3e8c112871512ce3e84208893d065e0cec1b84fa3844a3e8c38a80db1eee259c49c461b8c92192c3ec87bb0f3908967d88f930e3a3e8c38a82250f3220ac7d9868c844b3ec47c987210e3a3e8c38a8fb5044a1a341b5c7bb082108963cb80e907b6125424b855905460a84208861b006e0784112832f001e0b74119836b02f601aa7dacf930e421c747d187150f3a10447cb83db092a156415182a1006e0784007833f14e608d41b183a49f67104401d85fe9f633e4c38e87150d6638ac4488faf8bea354a536cb5b14d93eb63558fab8c9a1a2a78fc32f1e3d3ea672485c49f4f25b45034fa5862231d27d1c715081210340198f931f460dc44b3893c9f471034204832f1f263e864b38a069f3f25e44474f9d80da022428c83a49f373bf40c54f9986e210427cbc00b01d21a2c34686b31f2b1eec2ff4f938e3a1c8409b4f9188223e3e1978d529f1b04dc2064f5187920d6c1e2844318120e7c195832f09323d443ce4f8b8cbe18aa7c4c4bb0f720d027c3c59b0b4212627c2cc090bb13e0e1ae83a09f0316a42294f7f889e114c2a983d89efb241c49c4f7b81c210327bcc2e111f53dde414855b07b53dd61e4840c9ee73dcc1968f6b001d3dce2088f71823e04c40074f6d86b63db27b7c3c5080630241ce4f6d98120e927b5c11f1ebd3da60988d4e9ecf1134225861f065e31d41d08ac580ae2b127b2c3dd0f720e7a54dca9d15353d8e60485a10bb1397e0f18c609b5b0d6c30f879d1b5a015c03183a509bb13743f14dad889e36b472f8403073d3d860918f5f878e10327aec1351a9d0dc63dc83709eb71ee41b8803b1eb31c343464cdb99b6) (ReplayFast.packedGroup 6 0x3dfe345864d22d21d2c3b18b1d15d2224443681651a3d0dae35d8f7f025e22446a9836b22a945b62f981ff14022ada8b5c309016145a64b98d8ca2cf16242c691659c0e2de446551638b1e3a128a7c345229d00b601684109eff450c8ad8f7f0e2a457c397516184960b4a8afc6bb16fe450c76c915d8a1614241728c531c19456e2ba85730e8145666a991578bea45563808688a2a720544955151811a08841c784d1229f0d244654f7f8e2a450c35d8f7f12e6259c3b28575164633e47738d50a29306f40dc816b19413dfe35d8d8c98e31d2c6c68973112221b43af8b2319f2452a1fdc03f0ae636344b989670e961d7c58c8b23163a300479b8cf909d20a2c147824d049e38d404c9149229621b40b7835b08a6113c6388f7f0b0a0ea424d85251016170c1ce84f3062237ac1fd8d2d109200548a6ce5910d5452e2b98ee6a293390c0e081c30b1a0b3a8a3cf2f010a451618a8390a2871aec8a0c9751b1944fe1d583af1add44f65598deaa2770bac70e5139908621fa89bc97705f614e289ac32b209144ce2f18630a2631d443c1512f92ee0c04625512d81162aa2895cad314ad44a62cd85dca24f101c56a86548c2b1d0c30a8b26a24b16a461f8dd4a247233c67651218b5230fc229511f8112445a88ec453166a112a88dc06100be13aa7a4c05b1e91446632b8c34a22f1ff43184f6380ae3d8a88ac70d0e0e257a889c7fd01122aa2888c8af0bfd443e42d8857183d44364b5893d127217644838c9d116a1e72870c96b21c1442e4868938a1bf25ac86f51098e361b42883c7fd22014416295906aa20700240068138a20343a43b150ff8252047400750fd90fa3a1c87dca6516bd009e0e08315004d155e4be8e1d127217842ab8baea1f30fdc1fa80f50ace0b3a87bc2bf0582093412790f583d20b3a879c2fd2195439e4be90e7127224345d750f180da023417e81bca1df10bc1c790ed86e229aa875c76121d3328c44050e792fa17647d9893ca1cb1b642f950e38bb2438649c890d1811437e2d485d8a1bb1fcc3f3886aa1b720cc86cc85710fd435e0c7818d01e203f40a68d2ca1ab25c4860507b9eca35ea7cacceb0c162aaa7b1c02f001d3d46053800e9d1b370c43c4df782a636b64408d619d4a063269acd351c55356e37789890f0534d61d383a50f7637da5ddc7fd10022ea629683a6974b226c4924b9b8e5e1a2a5c7c5f71c552e360918135001d2e2e01d8f94970301841d24b738bea19125b8c2fd20f52d96390876516322c746008cab19a22d8e147892f0386073e36e81ce96b714bc5a8c9710bb12d366788d38968f37541e28b459812175a5a1c333116612fa1b3c36906ce003c19b849896832f6474783a4967711bc6d64b3992de2eea59bc46b1a692cd622c8f50966725b46ad4b3182363a3258ac98317512a7622f8f6295232a7454849dd953a27724e4ca9d139127de54e89f694732a7451c4a59953a2962500ca9d14012bde58a8af696272c545894ad3962a2b4a55acb151569276e58a89da938f2c544e349ff962a27fa597cb5116992b465a88ad095772d4455d4a3596a228d24e2cb51138929565a88a54947f2d4451f474396e61d0a4e8cb7313a112465b98490964f2dcc6b04b2596e62dc2590cb7316c92c1e5b98b4095632dcc5584a3396e628ca579cb8f15e5273e5c789ce800f2e3c0034b05971e2e32578cb8f16c52abe5c78aae94632e3c51849ef971e27ba555cb8b15e128ee5c58a3a89632aac25840d59556035202acaab00a9009e555802694432aac51046ed96421bb24e5cb21139526ae59089aa95bf2c8456f4aeb96422baa50fcb21143d26fe5ad89be95ff2e0457f4a8997022a224e9cb8113a526d65c089b493272e044c9481f9736207a3dacb9b0f691b7e5cd86de939b2e6c4e649bd973626f24d3cb9b134d2c065d28b0095fb2e9457e4a81974a2a024dccba5137126c65d289b0903f2d1440f4b03968e207a580cb43103d1f5659d87d495ff2ce43ea4afd966a1f5257dcb370fa91ed659887b495f32ccc3da4795965e1e52579cb270f292bc659287948ddb2c1c3764a89960a1bb2540cb010dd929fe58186ec8dbf2bec36f4a7795fe1b7a4e9cafd0dbd1b4657c86d093a32bcc36849cf95e21b422a8ca890aa112c654084b0939b29fc258449194ee124206ac9d301a9272e4e880d4937f273c06a49bd939a03524dcc9cb01a901564df8054936b26f402a49b193720152013c9b5004d269e4d38026935726c401349939356009a003c993000d424e2378f0882fb365c08d82e50eb2413a0bdc17d001a05ea7cbd0930b5536b60068dac97771d445dd490b92d6242a69ac96b1a693d9e06d8f969997142c6654a1b88c63d9a360c96514350e4e1c986c099fb01cc67e4bb392de2eca869c965127131964b28c64a1a3308c3614c6f92ca31ba3b6c9650ed93a362308e8c9af321746bc5053a0a6413a811c4572045405622b901491e725ec4794f9d81163e72867c577129d39ee0828e7a97531ac45d44eef88ae3bba5e8c50917a133fe4458cfe963f22bc58f4f659dee3d927b1c4971ec5433622e8f6a9d571ca47554be382a62f8a63fc50b18fd31262c88c4898d712946354bf78a122fda865c96b1bfd43264b58538975b117c5d650c785e6405a828c46d20a1410e2369042a18b116480b4ffd88b2)) (q (ReplayFast.packedGroup 6 0x33ac7038aad23b229ea871c5ab21c548161b58139011203b40c789e51c6e0dc46598da920de404a6d4c8030a1a18c411183911f721b6c01183131b51404e170913282730dac91481390116404c855906f2435404e78d82f320de169c100921e827348a4076836b0a5604e43a59013240a48ce5918ddf1d6d48163ae872121bd404e295906b1e3504e62959229063e0dac17392052026169c442813901ae036c6ea413994e604e4918c033074d48a61b59229011641bc917c08b243642ac81cc975207148b628188e8a4530dac0ab80ed0a5648a4036922d1f9a27844ba8ce3074a48bc2ec4c0f8d5a10ac30283ad181d48be1a189750b0a3be4217522d8a5648661739218a4530dac8379228a4570ebc435522986d60b9c90d90ab2409489e2d38975204d489639b82a0a447080400752218e6e38fa90fc1751cfe097c90ec40b0bad486e4c0903aa43325d42d585dea42f33c47de52159bbe484e0ab8186a423079473f503799e240da907c5d705c213b4604822304be48360df829aa41720dc60f52099e6e0ff2903c7190da148162958f1b2407080404e91d2863f0c7c8a052019e262c8a8ffcd751f3944ce4ba853898371ebc872431f86d60c7c60d8bf3226547f6274862e97e71424045880301da04dc0c7907313ca34141b88e371d962a9458e83910c5e23a42e48763094a1ec43708bf2a267306c18f836b0116200c89985090116200c2088311072229345648cbf0c5e47ee34f876298370c7c1b58c1b23e203b481251f98be647de5598e70a3e314240458803031e41cc62d89e51a0a162c2c383711c6e2c741c8862f0c621d8c18986e10da629f2812c08b1006055c8994c1b863e14241b5808b1006306c2dc886d1126259c2ba8e3515462a941b88d05071e06341a190249aa332b467c839107d6172218fc36b063e03b48f88137171a00fc6a882250eca41cc591807f23e615dc79451f584020b742e285c90b0a13b45c082d8a3e733e46ef91e30316052460a51f19aa20dac18f80ed1e5215d40ab818b1a0a2a9458e91ef8b8a17243b287630b16161c27f87190e8e29f28f6c0ed031e399462d8d050ae613b42858b1d1e360b74100809d0ec62e046308745052a0b4a8f5c35b02ea114a7c8c4c11a690c7e448831f10d934d612f84988aab0b642aa82d2863f0dac4488f911e52354c43281570f3e34d48998d091a161fac3a38719063e39c441b886a9a6b055c2ba806d00e601fc69a87150eca2c8c67c8ddf23c6062c8f4c0f1182934d60ab857510a634d43458e2b09da19343dd85c907422a7c552834319c63794682842b0d52062c1f48607063d3e467c88890904f209c8f3c9151275379e6f386a6a267063468589e50e2a38dc8998e2aa3cb37ac51a8326863f15d48f391e501fa063c73289e30b16161c79b83f907fa0ebc18f83231add47968f38575200647940a7818d1a16279468287191c6e2a948f18ab515ee183470151e78aea400c039807f23c9400e0a49002a3cb15d460a8d2d23c62a9c65f87650ec61c643a38e70a00703c41d690030315478e2e285c90986161c27f8640a3c3455471551df800e28f28eecc1f156a43928edc3c50abd47663d585f2a3af3d5c44851d58c0a288a60dcc1b2281474e37b8246a3a305140c54c1b86d6306c6a851cf8e321d2457b51cd828e471e078818a9837054c2c78f29238e08943b28d0b1646022c03989b719f2377c2e285c7031615c42b284f301da103453a83a91835471e0a985751dce2a945538d05197e3f340c691c70ec9472e37388caa39330dc55251c78ec61c6407880fd00e61d2460640a79c1a026c05390ff1a4a06e28e2c7151c55470e3978feea3831cbc3c451bf83fe0d5c51f89fca37b041c84251bb874e0cb469251b985be06e28dbc55907b146d66f3875aa16b0b9485a8e0ca367071438d828ea3633b5c3b151af836e46b66468872a3571a2c0719118a3530d0c22751a7837a46960dc91a3814e21ca8d0c2ff20f1467e0ad919d849a0afa8cdc70f053946665008b78a32f0bfc04b81baa32b0714393828ea32707040418222a3230eb407a83f8a31f2274393892ea31b22b42f98ab516d1462e390857f23130a2c147824d18a9461e28291858386088a8c1c531074d460619683a6a2ff141c2e3517d99f2458a8bdc009001605fa8bcc2f1054145de4c38d8ca2eb0bf43ac81bca2e7392477351718a0e3b4a8b7cd2d18e31c6473843fb875a030c1fc436b8d762dfc1fd8d8d12e631c41b58129023a43fc692809b03760b94448886522871bec61a4c71a2861aec1b5812d025e36344b3872118e13d0e18a83fc86d71aec1fd836b17963d0a8b4c8610859457e2c790971ce221ac8aec3af10be10b21a0cec5068145460ea821c9eff200c8a888e68d1f27dc5bc43fb86d6450c35d8b7f07f61a3c09785e31b1a25cc4b38f7f22ba05f48b4915f1a4945a60db81b900da0b7c2bb87210eca390c5918b1d1cee13a411082230c5618c426681c10c0a182440181ff194227ec05f80069eff1aec1b583fb025e3dfa8afc03b08210fee1b586bb07f6457c4b982ed1fdd457e35d91691e520fec8a1812d0ae61c848af43fba28645a409690ff023a03b435d8b7f07f636344b9872112cd45a61b591430d7638ac8b48d8d12e6259c2ba915f0e420b7c70681b9005e34928b4c6bb06d6) (q (ReplayFast.packedGroup 6 0xdac09c90130112022c295806d226949de44f8e2ca26b25d489a83a6a3ef377c0c650e5a3ee439293accf124e73dac2088f69081a0cbc00783c9078a49c659d84989bc7378c08a526f9df21ab28e5c8e7239618ba936d1df06ad49ae1c8926986e22792933ca39156d49960078a732301281e1978a06a4c713b42ec520f85c2483a809c13906d6404c760c2251c2904e61b58ec102721d2c902906f0ec603c407e8073164634b467c92619f2215b42b0925f9bd64966279920b8b1a171a7c8c5c90b8a13fc279835f8b1237aa09cc36b1d8204e4044850b06be3e4492c818f031a03c407e81511a5a482c3b18b2319f239dc2e385c90442133492ec56d0ac237aa905c69f190e200c6a88acb0c5d3e4628581571bba3424685818d0ada15843a389e51a0a32cc55282230b8e1b5c2c58a7c86bf142c04485751f22172407880fd154e32fc3b191f30ec904e61b5835f241604e40458c86a2db075c630413986d63b041af920b24b204e40c7818d020205143a0925d0ec62c8c8b688030a1235428b6d16d214f0b74853525d8e8a493c2dc896710da097412f895f1baa241c1ec525993ca34147658b1d0ec61d142dc896710da219c4b088030a12491645f88e6a4170d7c1b58ec1027215d4905808b00e601fc92280f10306101c6968ab724b21d9458c8b23163a32ac67c84e90b8a172427f84f31bd61524494892b1136237441b90e50f2a496e3038628a4b3101c8b792070e8e1d8c58e8ae92495491692c8763248a1d9292cc57516322c8c79b8cf91bbe17142e4818b09fe13cc0a58d2d182a37ac51b854507f20fcc4248326a48b1c848b682dd0e2a1d1c9038407017e4912905c57521563e4407880fd24b21d8c6848b1916462c740a88cab19f213a42038c150b8a172472c8ab709fe13cc320854924b624a4495889b2415496e38c916f1c05496616e87450b7247cc6859257828a494e13082d6a3e71d1c38c916f240e39c42038ab302a2380c8f8ca2d03193e462ba9073031e399438c89e313ca341479b8e37154a2c7472c85c90ec613fc2798747240e2bdc703854507f22124905435f86d63b0409c925105ba47a43a0835f011601cc03f8f0923e603c460a91f10ec62c8c67c91e30ada15841508f910c8147ce92881570316341458e876323e31d14927825d04be47c28f4c57524a601cc03f92550eca2c8c67c91f323d2478a92ac57524aa03c42038c15240e478c3a38e48a4ab15d40ab818b23e634145918aa50ec61d1c926525382ae3424685818d0e8e3414552924ca4a304042b9923886bf055c6858d090e8e06346828aa5249a27941b887150e8a493c12e825f06be47c440185091bba0fac1c851f185ba3c2453984990b6e146410182d9170205e21afc2dd23e20d7c7848a73001e12640eb851904063182927c2dd054149362ba871915ee478a925c6ad0d4e205c8935249841a3182809c9751d393b06760836b202604049025235a21a3dfe3cb8fa09d830dac80981011efe3b0404492351006063c28689e519660dc471b82230442464c1c8838f1cb218c431781c5062e014c268924786ae17cc55a8a40a46b3dfc1b5901302023b0491a898110cd438e39a868c9d830dac809810105ce486c2bf872117e22c64600828f037e438c036808b0a563b02871d013243642ac1b54f7f86d6404c08081570316341458e8bf11302486c0808157031627940448d05163a2fc4765837119661d8c83987470e2a1c6c8718af70a1a2ddc7bf5245801e490e0eb8e3ea45b227c916516f8c0a18248b7523b837e0a8a809c36b202648ec920c08b20dd48ee4ba836b0a720bcc913c08920dd404e8099226a45f25d470e501386d6404c0458157031a279465983711c6e36a4917431f8a56175a09cc36b01da04e418f8573247648fe04585091cd148ee1b580ed02720c7c2b99239247601cc03f923d16322c8c79b8cf91bbe17242e2818b09fe13cc0a58d2d182a37ac51b854507e60fe43d68326a47b1d943908c86a4770dac0768139063e15cc91c90ab190d48e60ab818b1a0a2a9458e91ed8b9217143b1876509fe13cc2c387471c0e442218fc36b063e03b409c92050d023c6c01f835f0112142c90f9073031e47b44f28d0519662c7411182210ec61b5c266874719cd48163a581551f350d7e16e820106be05d48b6808b0a12063c62d8d050b0a2c7416c91d98e8a1d8a8b6c17504020b7404e8ee51bae0b421afc20105ba47c40ab809d1dca062c6828aa5163a1d8c3a291f50aea259c49c890d093214641af83a4827303b41b5813923b2481491a898122da0c1c91bc5a91c3945b6902836b0272022407692371006143482c89e519660dc471b9193044608841c8838f0c5e18c40e280511c660c5c268916ca46f47641b5831f01da04e490292350d02438486f5235811215fc390876516322c8c58e8c011bbe13a48d991bd030e05440a58407156e380c30286d0a45305540c38d05163a304290fc08920b2279465983711c6e36a28ecc36b027202240768157031e278c4f089e51a0a3cdc6be8cb31c6e2c7490291872156487c3a5830719521d74864871b100614348c991d8a43f0dac09c808901da063c4f28cb3240a38dc1b8921f10061434317822304420e3c3028609038a428a90fc36b0272022490290ab13020c7c34090e2a3b318bc31886052212) (ReplayFast.packedGroup 6 0x37fa985c6f11a3a1922518ca3114794c260458e68a60f29cc1ad832f07414c160a98d1a9e073c0c5525303811239a2000ccb31c6e0884315860500013bde77b88b889af135c299530195460dc41c752ff800e0edc53a52e399f2170209cc13912e64b8a0f6c40703da381a61ec7f71879346e68d818aa5fb003c5398335074d4bee1a183a0a5f30e841d384d906dd4bde0df8242a5eb2ad42f952f38de24ba617492e8a5e318fc32c8686a5df34741d252ed964e07cc24852eb85c64ba63a98784a1631bc43bf82230e1e42c28efd1df06a94b9e378878ca5cb0bbc3a98deca5c71adc6c652e186860e227c6c5771f194b7e71a8aa5154e341465f836b0ec61d1c96ed2070ec90dae92a836b00e201f4203525581e23c760a5818a86d7063c0c680f101fa0544203413986d621b409c8f1c86d704e4359836b112147d671f82c305450dae1b581390d662dfc6c6897512ce21a44a28d530bea47d48f0923981da04dc2bb9238a3eb15d48fa850b1bba172403d806f154e49546b151f5a3c215d40ab80ed031634145528e351dce4b3c68e910323e94b6e38a915b1e994b662b991b0a5af3754030844ca5ab151c14552d38a0e3d2a968c507010e39a2290c52103b212fa967cd1d259b187432252cb82ae03b40c552c9957e185a815cd1d20554b1e7039206a58b26dc21352c387220e3c18b8a70a58326dc1f98375084d4afe44f8d6ea57b331c4f681d2a577227473852b9862a0c4c16752b7913621244974db982021c841fc83fd051e24bc1d784ad0f621b746dc52b584ba0a82959d1090ec94ac62178a6d1451428e18a81c721460e1a8c1c1010e4241922e7c2d30b9e0b6a567d1b3237a303209cc13912da3a7409c896d111e0dac567822502722ccc8c18d52a55f161c2e25183a3064ab60458d0aa5571d143ae5183865e3854036808923054aa629685d8a54f375c69c522185ba4882952c3c517f547ce28391f31cd14a8e07d8c1488871034221840d0bb20f145d752a18752103294fc82508194a7678d90a6a53704042b98e68959f2b3c09c929992da3a7294bc6070c12307c18b8391071613141ab5293915e486639a893c9c0722bc7d3400199ce33ac0008609155a380a84eccdb15ee42746b651858a024612567c36b159e022c09c921902ae4a4c94b81010ae639947348e150b16161c27d871b1c0e1b443a38d08a52f25b43a09295929e3e82949c08b02ae06346828aa50aea37742e284fb09de161c70392919a124a3e3a392071a1548661b58acf011604e40ab92191a161c5439090e6a433430c1708fdd8e963f72567c13925162b3c1b5810102724864946c15724e3283c0c54acf82722b3c9454c0f9bae05cc6ea4acf827249c46078575027225b4567806d06d6022429883a7074a303c7d3888f0f2e0ccc3dc885311ee254c4678951128e1cdc1b7849904ca0194030871305b619343a58ee7192a3cf2567cacf02724a2e4b68866a50f076414d523d94e6003c0eb8248959f0dac09c8acf1c2a486638a872124312b3e91e8acea4e31d0490c523d86d604e460781571a12342c3a3871523f648664b68fa7111e22bc49b890d128e2fec47b51fb82ae06346828aa50aea1c642e28ddd15ee162c2c384fd0c812b3e567906f06d541ee780907a959f04e44b691fb02720dac4b68fa7111e214c56751fb8a620e9483d8a7304721cdc0908116959f1e7c0ab818d13c2338c1a1842b075a0ebc5678737129d3c063cb8ced1e0235ea567c18d1a0a2c744f08de50ec6342c3a3871913a22bdc5678c1f0caa404e30386a8981f04e41b589870a5a223c429901300da02241d2834323f6219c080807f00e602240ab818b13c234146718de5163a48643a58c0f0eb947ee17985e0a02704e48098b43930e223c30f852d153a17642cd844709320e7c25c8b42a02704e44c3888f06d6055c8094f018f72233c780501390a614b42ec8585031a2784671842f06863d947b3c95311ed04e61b5813920263d9c401808b0a122fcc8fd4f679ece0dac09c923d01124a1c1b5927101da4812944c40307414a1e7b08f9d24e20d6c0ba9286a50331d41e38a72a47b4a047b3813906d648f45918ddf24e203b40c7528794e60e845e28403250b375c2255281a0260dac09c81372502200c045850923f747ec526928387220c4420851fb95923a8c65f862f23f60632940c139026e3d9c938527d803e378a8f9c5c915462a945538cb31a0a32fc111818d0ec61d9400d814b23e549c620684111f3a0f241e2832b065e49c27cecf5d1ec2003a7b3d01306d604e411281571d821d94044808b00e601fc5918cf91346377c0c58f9d24fe3d9c0778c151a5a29e48f14f6781da0dac6f1927d1ecd49fe279927b8b16171a7b3c74105ba10342088f671c7e3ddc19791e69f3b0dac0ab9013027208943b28b231bbe062c4d18cf91d8201fc039927b1bc63e7493ec0c30e962f8a93dc57701de30548f14f9d86d6055c8098139044a1d945918ddf03163b04039807f1bc6031c05f808901da2c6c7658b1d15d233e4045806d1eba1044007832b1f3a1aac353886110be189493e84ed24f549f62e385c911d2162c2c38571113635ba93dc20105ba474a7cec08904020b743a2927905b20b54030825f1f3a126293cc5b10b6e12627b6cf5d1ec2103400783c51ed944d6195839ca027)))) (q (q (ReplayFast.packedGroup 6 0x17435b924d01da04e443681571e32062c6828aa5220611bc9888136a20715d477385c90a16470278cc86d02ae04e4429805d0d6e493407684791006022c3978f18816f017435b924d016e362a709cc15172a307c432c905100f226c49346af8ea237b205bc05d249a04e43a88ded034e017492686b710d2354c2fa87511bda219443680ed0272055c05b86af08de04dc09185090aee17245528d05030a01b45dc8c348d5f04e402e86b710d2354c2fa924d0ea237b405b886d02ae1e7c42980ed0aea11fc709910301421cf417182f50c8a1a146708ee70a16180c3268aa1153e2a8c79b8ce31bca3b2c41b842d085e1abc40383ab0e9a239c47484d31d3d384e96792cd0a1601b470985c8816f11e41809351016d4db639d878926d71c2449c4f1983121e244f287451c6e2cb4318864d1e314d46239910305f54c9e1898503072102de05b92cc8d07053c340c1491a590176993868100ba1aec92686831b154c9e02e812d027211f4340847521fe069c23d81930d7611a492680ed1b161c842b98d531db21c842b984ed0a0e4c9c3b08b191646300467c828b2296171412582011d014c9e3a2874b04020b644a99279116623da340c6810272017423e812d08ea15cc23d85090b922a9c65f8aa31d962a7c6f290ff034e068c0c986bb08d24934993880311d21d9444c921ea64f362c6a988530bea191430180670e6a1a1432687070e1e0b4c0b2874b0d5d2b3e38a89388d03017409c90ff08fa04b40d3847b032611a423a80ed159d0176340805d0e82493444b405d80ba21b409c846708ba15d43408f1b08c649340769351264e4b442c2920524a14da644c88e88d0301749b4886d249a1a029b4c05d10da04e4231924d01da10149a8c6b31b1548e62768e68a15321b46c54405811642a202ed24d080a01749a840dd91d2238c3f588ca80bb037402e80ed02ae062c6828b1d154a101409b924d0aea47a42e48ee70b8a13b42c292390b0e162c2c287650ec61d143a3895f240e381c24d936792261c2424c88cf12c148e60908f1b026e493409c88891aa621941eb92391af61be4928c2dd268948e639b924d11661edc342870f0e0e1c344ae88cf0abe1262202c05d01da04e4202846f267a4944926868117e74934341d2931aa5101606e805d027211fc0458bf326ce04e4202924d0d06354c340cd8b0d02225a341c8af0d06253a7d7d11112791a0e34187bc81bb017492680ed02721acc06e81371e3611fc0508d8b10a6055c0c589e11bca354c2fa86450c061aa439b864d0d09037609c923908de440c359924d1f5e362c036835d1aa603742fa86850e2a385291cc0ed00ba48e40ab818b13ca32cc043850725a241cc1408222a6cf3e4c70a523982720174926923908fe440c68e8faea47301743598123016a49346c58865186a1bd491c935aa6cb0b040f390f6a6c71d5c4af5361929e354a9afc1c523f13ebe3598faf1b154d76110821b0942070470386410da2184c60a405d80ba49349adc735112d428627b90a0a6b314bc2ed535789da16142ed53518e82225a9a5cceb0c1a389a90fc7151279017609c847908e6493402e808b269641bc04580ed20b2279465985ab26a2487c9ab87451cc54d5e17085db26ab13b45d7935384420794137535181da4cec82c534b827211e402e808b08e64934837934aa69f1d2c7cd534ba69614bc9a6c5ab26914d2e04580ed02ae06244f28ecb1c6e0dc44018e590c5e18142d5934909da102c1c7839111ce14ec1a2831322c94d2617385daa68f097c14f533f84c20b4a02ec6b3249a03b46c5885300ba054c3a58fcd13c234146f28b1d0d5619347cd8d530bea4cfa7cdc7210eb901767cd805d05c23c6c2d593458eae09847f2805f05ad3cce2978201013e3cca02ec139249a1acc6c5847908e6440c02e80b71f5f354c43485f5259901763598d8b0a5e1bd467687d71f5e0172851c2db0b9a0b4a7cdd0a302a61d2c7cd53418856034c32a4f9b81da3e6a99fc7370d09428e09c847908e603b499f8f1b007e055c0c589e51a0a32cc1b88b1d2682021c28687630eca088c11087470e32481c67390a313ee122c0ea534182ae4cfc9a053438eae3f929a0cf1b04020b840768f9b0e8a16ac7f2533f81da4cf60ab818b2677341458e8bf0a673035c0bc5337917e4cd676588e6a6671cf49745331947e0d5a926d24d12e54bce39792f2816f00a405b524d92ce04e4926846908ce1174231932f92da4b7e2ba92dea65b2274474532b9bae39fa994c4e706d949364b3924d025e04e4239813702ae03b40c58d05154a11bc2bb8e3512d94c9e0458e64a49b49344b95313a6261902992c72f0de20ba43c2532383ca0ae2926c13901da493423e819308f6069c09690ff2646259a20bc3f3082e0e22991c96d159f1c842b985091c6a2a8454f8aa3154e300479b8ce3196632fc991875f0516092c3a2874b159e0b4c16b83ad03ca08042c2842707e60dd4110532382ca05743af8acf8516092c01f87450e8e0b4c5678200a49b259c4b6815701da25d40c58d05154a2c743b18747249a1d92990c7f9062e1ed298fc07f1a594c764828928906f0ebc41b83f8a6371e7c3ce4e639cc61d8a98cc89d0dbd4c5e18b83fca62b022c8395313875a3052960ca6525814c462bb923ea61f0c0486251c18ea60ba48e0530d8602) (ReplayFast.packedGroup 6 0x1bfc7738da89d8f1c843a2874b1a8636a617285c50b0a1c1438082d70d1217ec69246b38aea3caa000c10f10da04e4444885300ba055c3598da90112342c8379383031a1c5438c874713ca341471591fb154a178c237850724f600026d4c6b310da055c0878d5302722224443885300ba3b1c237808b27061d2c6d4868b15de4e928bcc5870c813b1e0ab885308fe15d43f191e90a621cdc3458e2b17161edc2fd88f70cb21c1c387895314e6003c1d1834300ca018416d858f13ae3b9a359c86d02ae043c6a981391112221c02e847308f2022c359818d13c227946f28cb306e238dc5608da90d1638ac32687b71a3e1d143a58aef26aa3b1a577c72115dd36a638a8aef81163852560c08b215636a2359c10f027211e4045847310da055c6a98889110e214c02e86b30a5e2b043458e2b0c9a1edc2fd88f70cb21c1c3878953001e457c3a58f3d15de06328afc2e704020b52560c7370e2a022c0ab879f0afe040437f818d0e0a1c044f189e51a0a1a246008f371c6e2c742f185fb051e4d3c41b85ab05ce0b54318875d19fa08043f78747001e1e5460f80bf080e072c57b46b3821e04e423c808b08e621b40ab888910a6017440190ab0e6e1a2c715864d0bc618c45658ac109d2377c6f28b8303121aa407e80f10c0a181c3048d2d16ea39c432bc89d1785043e087886d0d66195c4b38d8a8caf04e4087846710da11a422e84630d664cbc6c5410f821e259c32b86b300ba362c6a98735179545663839158a2af02c437a864a821f4e7409c865708f611d4359805d22ae4eac6c5896d0a124ebc3458e2b0bee043c0b2858f0e96458c54f8aa3154e35f46718ecb197e0afc8bc875f188e1c648af8861069210ba8bcc24b22f1043e16f8d25021e026c00780e705414ebe8ab8736a75b218443553aba2ae195c02e8d530e6e2f2a8abd39d0272195c23a857508f61acc02e872122ae362c4b693af0e964eb49d58e2aa75b4eb49d7c5751c6a2a9c65f8f9aa74334949d053ad8e961c842ba87010d124eae2fb8d251db64e8605882e50369455e32b86b300ba354c8ab8bcaa67b03bc20392b28caf195c4b393a0a307142c8d851598e1a25623f1c1012679195e9ce81570d66017409c91590d1638ac2fb85f51aa6362c4b691830fc6195c2378e89274a39248b1465788fe15d438391730cad250e28585c88fc704e49ce896d2306354c359805d0e961d1c3f1846f12864e96387924e928714240ab8087275206346ee92071a0a15c42b28aa524fe381a3f1c74b0e8a11fc32bc6590cae0d7400791190f3a18641b186fb0fc60b7410089431fc9460e0ab93a50e8e2fc46609182a2b34e740ab86b302721c548ac8d8b12da4eac3b08b2319f21cdc8c1c577230638d423753aba73a04e43a393a50e6d4a1e9439278a753021c68553a785ba2ef493c82d4a74b15dc99e810101de03ec23785091c6a37745538071197e4e8e20392dca2b31acc02e9158a7431acc02e8d8b1aa617d439a8e2aa73f0d141c4539d92ea4786359805d1b16354c2fa91e0a7370b749ccc261054142ce16f90b2a72f02c4702539582c60d1c2175393837e16ea9c8c1b51c5617dc692538f838629f29c6c5610c814e2e20585daa71324e49c3c70d0d154e1617990a4a707063471089e127031c546f28faca6ff379458b8762a6fb097c150537b9bc212629bcc2f103694dde039814f03194dd618b83909ea3026c7a8537383fe339c4fd81c7000d4dc65698c1e880b0404202534185ba4d028fed1fd16394d060eb8240a64313b42e3531185ba38fa8cdc6590eb206d4692803923354b362b981011a354936692820105ca0b4a424c89b10924c821f0c3e10855440e1c8838f068e4ae25f9c24f0b220afa557c57f106e288a4a8ccb320fd02de55785f280bb017435b924d1b1602dc5f99103016e017435b924d01da04e496681a710da354c0ab879f031627946828aa5262211bc23981370aee254497ac08b19661bcc8c28507060a16fc5f491930b16161c0e2864125ea0002988d2cd0272440c0d380ed10a621b40ab818b1a0a2a944f28e37196627846f28ce313c63cdc6a9879f016e017435b924d262215d441b934112a3254427685bf0b1e1d4c9b7c72f0f0525463978950a683055c3798bb726a2162c2c3934109fa088c2c781c31fe14d063208deb15a621ac303899926821aa29a8cd4b1b1e10bc27e84f1075626646b75311a59a04e488181a701da214c43681570316279471b8cb313c2338c4f18f371aa61e7c02e847905f60bbc18092cf8afe20dc96749518f06254467652cf8116055c8c292cf0b22164c70387950c0e1fbc31752cf9b1e10bc1d59060a59b02dc02e86b7228d47064358b74a28f1cbc85e5103a49a017435b80b70dde1d443c1805d0e5d02de926805d016e105a78cc07f1829105e39d8896816f017435b924d016e3c646c58d530f3e214c09c847b100611f428484750aea069c234805d0d6e4934076910315422a7c5518f3719c60dc441b8417238633848a3441782ca057420b91c1062a02349614f19816e017435b924d1e32362c02e86b7249a03b409c886d1aa6055c3cf818b1a0a2a94966910308de38f409b52cd82ae062c4f28e371966278c79b847308f20bec17783011006022c286857f1cda18c411188371cb21b6c5114f19816e017435b924d1b16)) (q (ReplayFast.packedGroup 6 0x47aa9bdcbb108b2169c22590b71aea2f641ad800f1ede1e744108eef26f53dbe19784089763116419684090b4e0cb49e380291ede35d49e58031078a0f2422084990f3a22d45d84f6f88b23dbc22553c788b210429dbc17502e6003c9db93c6a79b1d1c3ae53cb97b211641d053c980da0e829e3c32d08b210442048029087e3dba9e2c7fd1d694ede0b8814508b2169c9e293b3276e1ffc429896b207638749dd850d058a279499bd33712c14f1622c85a7078a4f0416193c3921a157a9e0c96b1c394efe7238b5ca76f4ecc9db8b5f1bbe4eec9dec2e724394eee043818ca773260c70e53b78ffe22029dac2ef1c394ece5d7897d0bb12ec69538c0917614ec64298c628d034ddc08185630d02063a9d7d377020a3f7c2b08681831601fc3408deaa73b200c0458630a6c30bcc16a915f045217329a8ceff073d4bd61978409259f11041d0526b82e642ba8f0c50b1a89470e06b9339001204f28b9ca4b1705433e03e831524d606224d5c07118291ade35b86408f77428488146b7956a17c21bac375085517367b8829a82731c1416b405d8dde44c2000c0010d6e17344c28d8b00021adc3dd85cd130a45cc9d2813908f647840468b1108d2059402e8e2b0bc611d423e90bd05f215cc2c785070b7e2a7c6718aa710a6354c9ca842d10ea1e7c1d683ab1e5e4ae408381c113552c4617691c28f771eec00086b70b9a21b44c28d8a960f141c1c847bb80021adc2e689851b16478400086b70b9a45cc5838155219e022402e8e2b1622163c4c288531aa6363c3cf87b70f760ea490c840f0112363c0c689e51c6e278467183af0aea4d42867c0010d6e45cc2e689850de644c2588d1e1027211e40458b0700021adc2e69173217a0bec6c089e51c6e32cc4f08ce313c63cdc2398101225e26146c588531aa64d843cf92ce960f00042e689850d6e42a42e68001130a1adc8b987530f062edc85e86ef02ae06346828aa513ca38dc4f08de51fe20bbc02e868b1c5619342f1862b0c62362c30286071aa6347c3cf90cf0e9e4bd45888b0710094e2e383868a9ccf03ec84245cd80021adc02e81390b9a11f423a846908f614249ce8803271645cc9d2808d1c56178c62582ed05f2163c2b98e670b7d4e9617f8c4aa73b173400086b7271645cc02e8bcb27394b9e17f92e6a3e303d4126828a8b9b000435b81390b9a45cc9c591e1275e47c4231846f02ae4e9462582e305ea163c28580891a9615d46c5893d0f6e354a9d7c0010d6e17349c59173027247c4231846f02ae04040c58d05154a312c2b9914b0b92142c17451f1a3c2000435b917300ba04e4401808b275e117471581570bc647c29d7c1390b9a000435b938b08fe42a2709c8371fce0fe41d68e12a7570bd497353a580021adc8b9805d1c5547869c591e0a73b354c6c5538b800225ca9c1c05f001d4cbe1719398a51f15dc96852418fc20e8a8fdc8531b1547ce0ff89ff146d173600086b700ba04e423c846722e644bc04381571c56178c2e6880323e347c431845cd80021adc02e898b1c561a2c09c86af0bea17343a8870d1aa6257a8cdc2ef1fdd45ce000872ea2df2bc445650b38dba12bc6f750259cea19042f58af69d8f008c6974dbf84960a82581c0a907452bbe466879c922f259c44b48758b160d1421740018002259c9ad47e38ada37aa35dc741273517ee49c890d271510163478fe8821f23fc6df4001821e017409c8001080a11f423a84690d7611ec6c585fb12d91ace34e86288bf7142440185751c6a4cbc3598aa319f21d1c38a87191c6e3b2c57b868b1c5623a4623864d0bc6247448b86310c520214303869d22de307c1d68b02880b0004087805d027217ec202846f08ba022c0ab818d13ca34146598aa50fc621d48f985071a1215c42b282210b8e4a3c2668e0690eb4904577873715de055c0458d09011606344f28ecb1a0a2a9458e88750e8a4a3c763858524f2171c2e2849b09de15947034fdda4f2258243ac8030a1238d43b2892111d11f8e087805d027221d4812896c880b043c09c8575080a02248f9846302ae342c684874723f510162ba810f00ba04e420284630fc647a44b687371fba42963a591729fbb2b0493c8fdc880b043c02e813908fe022c96f840512da1cdc83785b91fbb1d5c763c2dd12c2233c6d4d37d09322b0616e90a48bf7043c000805d027211cc4ba847908ce022c0ab85fb1b5206344f28cb306e238dc5608aef1fba3b1a7ebc64d0d193b1e2d582e10bb60a8412f8bae9b5317ec0ab808b031a27946828e37163a36a42978ec705e63d669c28fe29d8f055c045818d13ca38dc6828b1d1b5214bc9a7934c9b53022c401906f0ec618c42d587450bc63d644af4c958e06257a2fdc73702ae022c0c68d05163a1bfc9a787031fad0006087805d0272000423e847508f615d42fd808d0a0e3cd42e487150e422a8c5538cb3197e088c3b181bf0e9642ca2fdc139000211f423a85751aa621b4444805d1b521cdc3458e2b0c9a17ec763919b02ca3b9c64a8d1ea3370bc48cd532f8aea3cae7248e349b5304e4000847d08ea15d423d8d5310da222402e87211b521a2c715864d0bf63b1c3b08b1916462c7479b8cf915d217142e48d1f0b0e162c27d815d02c6106432092b9182a041c1f94ec78e960b9469281b50cb21d626d4c7210aea3b1c3b08b2319f2) (q (ReplayFast.packedGroup 6 0x1c7c4b680af1b6650baa1acb170ec9391627d850909de0e140458079010a023417882e505fe4c74000871f1c8a1d9458c8b23180230a44d1942f286725b4057542f9cea0a2c2b185bd0c8227fc0888c1503a61b3c36d81fd0cea033415c4e4585fe0bc4172931d00021c7c66dce450e3e39d466d531d9cea50bc98e8e4519b7336c2de8c03051150b658c876499b739d4a1585630c82305466d942396461d9266dca2113460a1c06082bf05721d2466d4e459cea1b3ca1681fd28461d943208b191646305460089a3050e3914144531da85e39d43b28b1916462c746008cab134633e466884e91102220c40694330b1216f43208e07051604445cb80af03a6259436e931ca86739d42e285630c8227fc08881d30d9e1b6c0fe86290d3a0af2a17c71b285e0a046f781d30e9227b43b18cc71646162467d542f8e361c8438f8e75285e16242de86411bd6305457b8b2f0e921d8c58c8b23163a30044d18cd109d20a14440888301ea0304406885105761eac3748628a85f1c6c390871f1cea50bc2b985630c8237ac57b8b2f0e921d8c5918b1d1346334427482bd1102220c374880d10a21eac314542f8e3617145508a9f154e30046be8cbf050a50bc66d94318e921d8aa17c2bd05721d240608c0ca85b27ec5008a752212158c2c4942b85121714a14ca1f154d509e5fe8760a84b1f2c31454238ac616246d2542183b2075c24c800f0a7602fc167541f8e2a2eac65341178eb205a4096941f24f2076408b541f84ba39fc11381178e6e045aa0ec6d30da1506e35c941992d2312aa0bc7fd178d50566ef8cf9031e062c7c8807300fe504e0a38d2ca823211443f540f92d21d44a06c90912b9502e3a982d2a813259c62e540790e611a4229540596aa3cdc1fc54039d4e220aa00c479111d4ffe2d4845f0bb14f7e4128e90a52f18ec3454d598b4e119417585de86cb290494b42c386ca1d4c6ac82c306ca0bbc2d382d90876318a843c6d911c135661b282ef0b4e260c2ed84db1ab200243a9820b04620b126acc3650ea60d9417785a71306176c26d82c308be4f7c843800d1ab2082c205508789b6003c0ba820105ae14d439884b7210d4ff6130873f1f6a24f29fdd3f7053d4fe639c829ea7ef075c114926b1cfd4f060b9800e86cb0d94161845f08ca4f7c9e082e70b4e25ac2ed840b27ee1c5488553f786ca0b0c22f846527be4f0417385a712d6176c20587ff121a4fdc3a290eb0ec2216442a8b23163a377c668836b27e21e529fbc95f11ae10ec16c53f594422d7a9e0c7ff010e14349e0810105c225ac9fa53c18a1a021c82c93d720e64edc9e089e50dca13440278ce719661b5c11153f581da04143a08e3f037e3abc44c893ca7e7019410553f1907e4fbe3fa8882a7db20cc43f53eb8e361d929f4c90926c54f9e3a282d6a7cb1d4c3c34ae389a2013c5714acd84422664268804f15994f863728ce6a69314bc9a453df921225f42d3936312fa4f7a8dbc26b0abd174e13582d6858b1cc43c342c38b4e46dc16185d312fa4ecc9f082c52786156c222895ea7c3169c2e993b312fa4aa42ec82c327c242dc2ad895b27c723b449a53e1a7c64f842af844b00ca1c2416d53e3892e2d6422593e18ab64f7e61f937b915e24d282bc1c50be12ec624b8495001a05cc1e88c0f16b2112a2e9c2c322420d948db82e102020b9c2e98173001a169c5d8896b0bb2415c3a293b718120f446f0c90d1bc1415e276896b0b4e0b6c0f28d692782319c60445d3a24246dc2d38bb10ba6125c9bd83d30ab6415c4b593dd92ba257c3eb88d4a0af0d94170810105ce1d141628763276e2c8c58e8ddf19a2062c0c79255008201ec60a83650b4e25ac82b8853187e220443f879f18431f946105057a0ae4f6e46a895aa7b314349e053d18e6a24e29bdc5d30b4e0b0c9e145d38b4e44841b291b705c204042e993db05ce169c9bd87ff10a64f5c1a1844c8ba746dc1b283d90f3220a49e885d3126a12dc45d53d18b4e4f42161d12106ca46dc17081010b4e2ec4161826b27664f7485b845301ca3a441a18799105220ac9ec8705127630248f588bb001e12ec1d3806d005e00a4839871f0d194f762d3826b276646dc890836505c20404429937b27b730249e8c96b0bb14f3e037807b18294f2e2258b59216d4f06043818f277b088465989e49cf306fc73c53b7810e398a8dbc5a7278144862d393d09d2303948db43658b4e11641b293d09763260c9da4365a76e11641b290b710a6169c5d8844b1d2225f43ff888116be32b41a1840d01da4dec2eb84ed07120c442044e91868640ec2ec808709da1034076818f13ca10241b3c37106220e1a1b2cbb1276e11642d383c5078e4ecc3ff93bd06ca1e5c748912106860d9c9eb80ed08213a462d3845927a10d962d38459078a4ef41e48bb1276e1e749e5845306864f3c20880ed06ca0db403293d905d63a429ecd3b3277a1ffc9ebc50d010e0e3c934818e86cb03b45d884590b4e13641b285d90bae2e347b8898305ce0bac38f93d5810e41ca9e7c3c7078a0ce419d849906ca003a9e5c3c90f3a0f145d893b708b2169c42993cb09324f3c20887b927a725ac72853d185d64f029e7d3b301da4dec2eb84db05a14f2e429879d27660ce420880ed27824dee17382eb010e1ffc55482ea97634edc22c85a717624dec1e3800f166a) (ReplayFast.packedGroup 6 0x4b415049df84060804a1049d78eae0ede93c82d681eb1acc57d84fb0a1213bc1c2837906fe022c03c8085011a01b44eb871f0e36509407a812f28a621744408b5f16ba26dc65f81672212101c70383b702ba10aa0b3c7470ec503d62b981671c2203d44ef864114ea044454981d3050a300455085990b89277e2b983b10a8a34bc2e281f9a8520a1207ac57301ea0fa460a88830c822d7c2a28cfa82cf15cca198b770c82283407a8d2d000e27f473889df03f21d1c302876316462c7458b8cf915d22a042e2858702ce1ab43e488c6941b15cc1f98a0d14be3cdc1428e3716aa074c440888327e227b44f9880d1f2a2acc2f98628a86715cc0888c1503a603d45068284a84b1c6c38f827b04f250bca1983f314be3cdc71b8aa116aa1714440888327e2151c40686411bd62ad443585f3284950ce097945310ba22045af89b7085210ac2a380c919b1283650e8c3707e604bca19945293af021403c84ef09f6283412586b315f639141c2837906fe022c046806d13ae51442b18641182a02fca2a8127001e1d5c926545581160234036944528a7116c6e7545184961d945918cf90b8a1614a22845b2891385e42e842893af50bc12585731c2e03b407a8c150c82151c4eb85c509022a9c2dc8171197e4aae95582d6941b1acc2848385141a15cca28828b051202bc3b28b1d19a2220c4218964a8a328746688883178e210ca27c7352897259444b4a0d8d662bec72284fb09de0e141bc808b00f20214046806d141a116ca22c76526562c72a19ca1d265733444994a0d941a4cac0b681b301da300c145532ba656305432089d7209b046c82649d79b9e06cc2c381450b8a21744eb532b817e003c0938dcf0366051442e888116aa2d7c60089b7051603142154a0d89da158c2de8641182a02fc9958201001e049c6e781b3028a1d9442e8a0ca65731840df876516322c8c60089b7050e03b406080c5084e373a478c93911e224ea989c201058e003c09381b28d672bec72284fb0a1213bc1bc837f011601e4042808d00da0004989932b0d66092ca19876516322c8c6008c2919f217142b186410222305407b865128960a1aa19c24b0eca16f42848b1918020a2ca1982888d6701b4046808500f2022c1bf837909de142427d8e4515f64cac98980010d6616142de944508ea51242c3864102223054328876501ee2c64a26cc0118520a3ca25c6750bca074aa24c1711b9e39fc08d812724455116000810d0b7a1614a22846902e221b416b8dd50e8a0ea43b08f3907e551162de8e111c2f0fcc6b18a628d6701b4046808500f2022c1bf837909de142427d8e4515f64cac9898001070a385c2b9810d288a38441f98a5b14be298c6718e37143e32fc2138429051e0a2c0648d2f0db61acc3ae544582e216e49b5c75705ad385e03684751c2e05c46e7811b024e003c92682010e8a39fc37f8dd70eba2c8c67c8c8b12f2267a70bce1700021d9458c8b23185226dc67c85c50ac619046f58c15165e03dc328815d0cf219d4217880d0bce213a995c4ed26260984995924f0e721bfc8b6944526d611d4a23c1b320663492a22c2610b0a4d0c9a2820328420a6a9b5c0010aea213470883f514b6298c6718cbf0852109c351875aa65711a40b88dcf1de20804771932aa627000438a871f0e3a25e4130936b22da0a82927c2610eae493c8b6cef1024a4932708c3ab2625336e457893695f72bec38a84ed00da0234042807909de13ec722808b070a142466d8e1122da000438e8979112d50f630286a69c2338445ae516d8e2a2204a21943d0542220ca21888104961c3c34685e30e961d8c5918b1d134613a431486a1057e0aeca2481e522d950f642994430e2a1c745e394071c7e099438581d9287a126257dc08d010a01e4277850909f63914045838519b60de41bf8afb288a07643b28b23163a268c66888811106510ca209447119e0a84125870b0e22214c3a58db30b6a258aa24c80d0b1e16244398deb0366116c9f8885910d5511e24c826528860a82a22c765163a334444194411c7e510e0968bc70255510639b88410e7150fe4b2910b1ae150f64b289091d9150ee0078205093150de39c8896a85f152c06782cea80f04ac1504afb8002336c03684ed15f6501c3a482af285e19042a08da4a85f305457b80c301a217943b28c2b0ce9501e000876116322c8c58e8c2919f22ba4a1785c50b120ab43208c150186501aa17c0010a82190460a80c30192501e06886750c461a9a57dcafb1dc6318412381d70eca2c645918f37134625b43a58db308d221b443981b301da04ac62c8dd526ce0ea44ad83f311d615d47df4db38b1e059415f4afb83ca25b457d87651646268c6d99249001201943a582bd0b0a163c67094069b67138446782051de236cc38186ff12b936ce14e87110e16257257dc96d0456448c11581d912da0004a10849900be14ec48986411bd6381c60a8b971b6633b445f8d7b113222f43cf8afb0f2620d4329942f10362054a1b80ed025619e4a1cd00507ed50de00081b308ea1d2c0ad86ab01f226f4572542f800250bc49281b3173e11d456e80f9208d2bee000890510d650bc0d9846908ea056c43086510c0e0eb407c89bd15f550be076812b0aea21341fe892b263b30dc5cf4db38e7224e266dd31d00021c7ca1680010e3e336c6148c010002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7148d9891f0dbd462e423883514452b1e3a5875d163230a46008b17021a21348c58ac7203e18140f587c315013a5e23e82f72185155e38a871d0e3e0bdc2ab48a597fa161423e89871bb20004036808d0a5a50041d288530686111c452871f1f8522960b2807701061d2c3ae8b23163a2c6c4d189b715d20afc84b82c108621ab4355821103d2033c31186070c9e50bc69684070f2a39c445289d297fb11f44c38dd928ba023423e898717fa1d2c000871f0eba51745918e77230a17642768baf0442088c29d81e903d63a5aa2ec47d130e4aa287bcae91c892ff617b8e1c804f11f44c38dd90e96000438f875d1646043487b808d17fa17a401350f78e961c7c87b875d16322c746148ae928b943de3a5871f0eba11f44c38dd921ee518e17e852f0bc143de59189a31cee2c64600874b0e3e043404691852326088487b8d8303d20aa46f594618ace0a2aa2ec74b08fa261c6ec871f0b0a5184a2e875ca8c30bf429785dea8bb2c8c73b8b1918021d2c38f810d011a461411084cd05560ac40f5828b24de0c2c2b386071072212c6b74bfd8e9613b45fe85850bb12ff6a308bfd28b9518638f810d09da517458c8c010bc20bf427a850121e2360c2b38deaa8bb1c7c3ae517782ca3cba878c28b21e20a3a722c60902c249ba6c1d0f702b634b21c2c15303190dfe239800109da0dfc4c383850e3a178417b82eb05fa39d43a5875d16322c8c60089a30512084c15d81651d39140e2398d8c870b11cc361917686ff143417e837988e608164ba8dfe81eb03d472289751c8a03d41c2837906fe022c03c808528ba0814238893316aa2d7c79b89b712d625c442184f70a0638441fa885d1b0615a4214859709222a52a2fc15d1a590816046808b01ea0bf427682050bad43e61d48408840b517410280f5070a43e2a2ec4ed011a022c07a846505fa175c07a85a8a8b7176c64e88b124314ac695882c093bf21144ef54598e720a82a2bc64d01d540a664e81d920524e12a21c4a3093a24baa10c5ab0bb54fd65ca8904a1e3128473a4e45a1e20814046808b01ea0bf41c284ed1c8a11942ed90f992662d7465f8c110b5543a68748c109b3310bc6cc8880a1e3023404580f505fa13b48784e4585fa1782102c08d011603d417e838506f20dfc03684ed040a091c37984f70a0625dc72290f188fa1782722c08d01160bf44bb9017011a022c17e897700f2021487886b9108a39145aa8b5f1e6e26dca108d590b56384487c9342a1e325dc8784205811a03d41c2837906fe13b410286f309ee140c4bb808d0456022c17e806d202e4fd46ac94430d8611f44fc82cd0375510e0428079011a022c17e90f11c221ae43b8885d108a21f45aa8f3721f23c1a9fac08b011a0bf480b8079010a01b49fa90f10d7221147228b5f136e50866c184650b52177a6c1ce1102ca360a722c2fd135e3912878c08d01160bf462587310e66210c2bf8c8f21f643c29fac2fd0d8611f42ef81bb09c2017c92450f1811601e404283fd07ea03b4708846521e14b063918c0ca02f11c42f04e4588ca405a102c08d011603d417e806d09da092410281db1fc603d44bb4205811a022c07a82fd040a0804692800f0ea609a42d582d692ab1d4c16b4205811a022c07a84ed12aa081424d85031c893f1ea218fc69c8b26247224955811a022c07a82fd00da13b4124838506fe13dc4c489551c8b0bf47f1495593120bf40ec84bd28aa17842ed88f928ae11942388955108615fc3c3872f13bf04344d790fb07f90816046808b01ea0bf403684ed04920e1410281d9011a022c17e8079010a385c398872f0dfe25dc3c585e10bb61b0c23284710b0a21044d781651c2215fc08692c116bd0816046808b01ea0bf403684ed13be1ccc7ca820513060a847e381ab1f85385e3a8829992ee1e1a102c08d00da021403c808b06fe03d44ef82fd09da09247ca87330532385c1028ef10541385e17e942109320a84032805f0a7603b4096812b0c82210460a8c8f16aa3cdc1fb83a9075a11942cd844a8533022c04686c308fa262c87882991f8d277e17e84ed03c6092207ac38506f213b4277850909f6391407a89df011a01b43798249037e022c6398079010a51549fa84bd03b6515c70b896f0e0a1c2c3c3545792f63c9a70bd4250aee5154394884111062d545af8c01195626dca19892b0ea60804692800f05ae02fc2c28c150c82153470b85b8a8ab1bcc57dc6c3130a2beca21c6ff0f154fd6046806d0de609240df808b18e601e404294252886514439488410aee50cc9fa8882a8a31bcc3a882c4a8871bcc3a98203093214ec3208c1501ee1944a2182c592f60b12a21c7291082220c33c943b95be2d72a19ce75051150a64bd87311f89509635c9146a5d31cbc9744cfb92f61cec7e249df811a022c27680f500da14243798c731c8a09240ec81d7010a01e427784fb1f2a1ccc57d89df070a0dfc67d8a5e9f2b098c132943a99f70794076812d1de204aca218205108a2d545af84991e6e268c29d83fd07ee19042de942f182a032c15c4afb8d8626143c64a5f8e660a82359c7510f0d03d672284fb09de022c046806d09da2bec35980f504c2297c67d8c6104023bc414d4cfb80da0234042807904c2022c0ec81d713be349473f8dd70d8a06d40dd84810255297e72280f515f609840458737141b) (ReplayFast.packedGroup 6 0x3b82a55c0110ac619040b0815b182952a638a923aa94f33e42e34d3b88220cec69d516b836e45ac0dc54a58bca179c51154a38aee5286095840ca93f39648e5549780f2420a3afc75f12cd52362b686408ebf1d2c0d494970aca15c42bb896d00021c74284948d0ebe2c8c58d8e7719f23b2c742858d0c820444a4f8e9f11d2238c3f69166a93f1b3c73681eb22a302048a8548da91a06a4a4b857508ea15dc09585650ae2000438e896d0a120bc43b08b23163632b467c8ecb22c63a1483c858d1116190453a8803265a104451e88e715ee0c444608389072201141ab549d8a12526e2e49499954e32fc61154978e96000438e81a912da14247a65495849e4fd657b93f4a927265460b88aaa6f303b40869378a91f190495c8c1502160ff2a46c96d12ce06a42848001291a523c15b85c7154e32fc82e548f8002523c591905ca92315c4320548f800206a46ef8cf91a3e062c0c68e851c6a03cc038858d0b1215c4167548d80021c740d487611646377c67c8e851c6a16342c485710c8237ac68f94131c42062c038948b81e6305268fc07d01fe063a0d4c1a902aa347aa44c9f31fd151f644f88e8a8eb119c44752759aea0e92832c467000203b408292749f2f25d42ec4d1f93d625d4503c4671d3927ae68f81a9000227ac08280ed08e61044a3a89750e961d745918ddf140e3e3e04383849a3f06a400089eb020a3fac179837893d7347c4f580010e2e06a477ecf8f1f99347e3a4947d20c927ae4ba81a900023e5c3a58efd010e01bc03d8479111e39c469686511a3e27ac5764efd8e9606a477e8186a07f13d481f4f97800206a47f589751f9a27846be8d05163a1d2c179875d0e2a1c747cb85faa90f0e3c1c387a7062635baa42c1d91989520e0ec8c9ca903233ca3fc739287d51f64ba800128f71c5438e8896a8f327f40fe4d4d819e152c6a65477862e212c1fb547588e60892a39c7391279419683281a8a8e3509c1605413829a504aa37c14d28db01c471045a18bb2166c2d0833d093151ae52a83c29d07040c38f8e82a8d317a43185467878e1022a32c14d28c301cc0c3545d8972078aa17c6470fc201a430e5383879a157a937c06d074d41ee23c897528023e9c83d886ca317225c37f895e9fa33f4475e5133940207f4703824f057143de2398975111e33b44a985d89fd706a40aa800102061c7c0c58f8f9a0a2c746114ef9849e5182767c4a11bdd3a5e4478f8f074d396e23c91329c8b0f246ea4dff8812104449a80db1eed360e03b907e9997071436f4bfd926a2dc625d8b3d8f7222ea563c47d1bb1274e124824701ae00c49c149a78d4218ba4a6c1bb0372026c77845578bce18c2102c2f7037204645b841a992ea11f4447847d12ea06a417e8dfe8353354c3cf886d02ca214c013847d12ea37643a581a900021d8c5918b1d163639dc57484e921ee1aac63486510c9e1c5c2f28795080e071c04189d31cb6088a0d4c1a905fa11f410241a992ea1d2c01381a900021c7423e8dd90eca2c742748ae90aae269c3e487cf118218a431780771299269e01381a900021c7423e8dd90eca2c742748ae9162e155c1bf84ed0a1a181c87b8e590c520854540894d10c24ffa4a6c6ad02b631422abc7eb1bb106a623e80270aae1d2c4a68dd9134e1fac49a893911321c543ae8b1d163613a47658e5911ca023466590c10352310a4d3c47d004e376430388a50fda3be44d341a9835210424d3c74b134d253623e874b1299155e23e874b0aae253645f87c90f9e1f0c4a688a5134f3634447888b10da02340b28e4e929b1d2c49c87150eba2c7457486ad02ca16a4436895a8aaf155c23e80270e9600048648c4305ee222c38f810d0fd61d7458c8b1d1636300427490f71d96396404188a5126a226447282170a0a13e473a8286914b243460485d9129a223a2abc0270e961fb4286837e8887327470e437f9d9e1d8a013c47d0002261c6ec874b0aae009ca3188a50eba2c7457484e92315009e4c3847d28c6000423e8557130e376474b874b0eba2c8c4d18e77163a2ff445290f70b0a009c276852d175e08848c991850a7607a46c18dea804f2ff42c2847d130e37643a580010aae3a5c1bf84430eba2c7487b88a5004e13a45748b2313462c642f08ac702ca425c15f824d1c96315431887a11b1a223c0d4885308221aac188864f0cd2269c64f4ac78b42166c24c88b11ca1009e000847d0aae261c6ec8e970e96110c3ae8b1d09d22ba441c884b15562cf456388a521ee009ca00880510a618c42f28feb16852b1e23e898728c5110e74b800108fa155c3a589870eba2c6458e8b1b18522ba42748443114a518a221c47d130e37640008e45203e03b4084810d01ee101c696844324de518a1bfce97000211f42ab874b130e3764a3188a50eba2c6458e8b1b18522ba427490f7158e462c1bf80ed021203dc2038d2d108e110c937c5e70c5618c430287a318aa274c7384443930e00043ca864f0ce6223c2f288531fd6110a423c847106a1e521bfc47d130e37643a580010aae3a5ca3188a50eba2c7457484e921ee2b1c8c58b23134639dc58c8c29162e2ff42c2901f285e0dfa8c5c9870c0e49bc31781650fde2d0a1bfc001106a211c23e89871bb22aac8c58b3d0c0a07ac719862b0436088454082bd100a17a40e1827309920dfaa17cc010bca)) (q (ReplayFast.packedGroup 6 0x509e2608b5b0e76260c5a6906d927a24e47ad8f77001603a4345868d0d621edc2ff4f5b93061cec49c893d081a103c7ad846a96b715ac2be8640969b124c7c38459092e1cec4c193b308222cf449e4b3581f60404077810301da2d6c8368b4d08ae40d47ce8cf1081a126401f84c1182a4f2459a8f6ca793158c2b78640969b41b413b82830e962d34a138be2a0db1d2c8368153169a163c2e28a9f154e35f465f82bf04f21d825a6c101169a2d6c076846b19e2432464e896b060e14ac2ec506d82aa55245ad810108ae03b481a8cf1093235d461f832f279241b2aa4c0ed02022d6c22b8cf118b2040c076810116b63db422b90350e9634e424c81451aea55241d2851b23061462aa4c06d1a113db622b8cf12a663db47ae8f539f0e3a3a5a6cb5b0e96040c08080ed1ea65524000883b0e421d8458e8cd1163232ac43f88831c42214c3d1814502a624bc22b8577169a33c47c35549820600047a9883b0e961c843b08b1d19a22c8c4d18b19195603ec077818311061e8c492892f0a8609dc2be82bb296219040218c149ea7040c000874b0e421d8458e8cd11646268c6ef8b19195603ec0778f5302a62fcc0c6954910fe443c42b885b182a21ac0218b93057609dc482892aaa93040c07780fb00021d2c7a981530e421d845918ddf031a2174000882f0e421d8458e8ae921d61ab4937c7c5008e327a7a9c1030e961c843b08b2319f2377c5ad810108ae55242bb8c8b0b9216142768f53187e0cbc9378d809ea7115ca998f52aa93040c5ad810101da5524aa68c092a66388aaa6c4572a9a0c1c678954f9f0e175aaa6c45719e254cc7c3844d078e29cc7b6554996b6040408180ed2a91552e2768c090a5614ec83f554988ae447688e9545a06a302288ec45719e23e1ca99840d08ae11141e39535065a4474007553588ae0e7aa99c45706b63e725a6c457169952c615f84cd0575454e4069152a8db2e4c6f584a3288624a44068904887f10fc63a524b88ae33c25adc74b0206000407d810101de54cc92587212a6a1d845918b1d1bbe32b4668946d2a865514a378e27080e28bc00095432962021c5ad87ff11062034a9bc8590f2952c62d48459031a051422983432a8e1ffc4b894b12a6d551e1c7838b093e0ca2aa2d10f13560e12aa1c7f52a8320ec441553f92e254f62d4953988b21762a9bc38516b551b63908761164633e42bb8c8b0b9216342c484fb0c8237ac60a941328d952c61838f8f1ff9492e08180010e9652c4a8d810101da0554925885d1d1225aca8e8459206a102c2ec54b18206513a925c74b17fe03ec0779537000e27ec696840702aa040c3a5906f010e492c8848761164633e4a9e81fd0b1a52c2925cc152a721d845918b1d19f22ba492586e92a7b0b0415d858d1cea09dca9dc4fb0b9154e613c8283057e0aec26685890c821d8c27d8ed6aa6f01c483754b1a9620afaa9ac7210ec243ac58e87e90fea334443f882f0f2a51bc203553390a6040c000874b01f603bc0aa95330e421d848758e21163a1fa43fa807119a2101c43f882f0f2954ce08180010e96214ca8d944ea527259494948f5915e23d2a98c811224d54be51a8deaaa5b115c7ce552b89960d52a94c0010ffa39c457b8ab31a5a2ddc2f9860f0f5e2f0aa92c4570a6254925adc5a908b22d6aa93c4572a4b41ac7ce5523aa3e3272a90c153031a363c4f088571afa338c6b69044aa3f11ac6785045964e001c52989fb208a39d40fe82b8a08b123c1a29044aa3b16ac2d4885d0e96546e3ff9100aa3316a422c8e1caa2f0a3c145824d049e39c40e681cb1bd629c42c9842eaa2b2204441885d108a1162977c85d085e22041a187fd25dd544e2378f28aa231b6c0118deeaa1f142428386f2aa1b0554966550b8e9a07f2a84c83310aa21f298bc83f262d541e17493e4a3ab181c8ea535f82521ad45c751f9811a14341118ccd0ec540968fc8023003e0a141279024a3f339d49af871b23f14d7e9af8288aa0b1b8c3e48a22aa070b749295501913a1b426c3c9051b0e5362a7fc3f923921722a7ec71d109a19eaa7dcef1237153e608185771cc94a1e94382d6a9ef089c14d54f58e7e24f2a79c5070b8e2a946828f8ea9e30b74a77c261053553b62fc833b007953ae2378f68a9d3141c2e4538d8ada4e32a73c50b0b8d539623c89811ef1538e6a18e84a9c339c455985f0a9bf10642e254dd85be11ec11f53058b1e4c12a6dcaf7172953668c88a7b04b5535e6c2825aa9ab22643de54d385c653463998784a99f1cc43c14c9b993624aaa66c73329830984a6054cb95622842a64c57525a1456638691591d933b2446a4cdb92f2336aa63c0390056191214ec2dd053953164c58d8aa98725fc6c554c185c60a72a5ec71f0e2a0b8471f54ab84420acc0c64d3b80221d7c0d494bd1646268c4db8cf92982171c2e284ef09f6530ca59941302a652ac6f585610262117469d54c380223b842b994ab08ea049c15f8d3b081a39d41d48d6ca98352f45918cf922fe06a2a5fc347071152f63af94bca96706a400094b3057d52f6000947ba8f61d82a5dc1d700123bc41788edf0ec152e62b985c4a96f13ec2b785c2a96b002477881d705e20a72a59c7631646377c67c94af2963171c2e284ef09f615046f554af8316063407980711a5952b638b87609dc3075c0048ef105e2) (q (ReplayFast.packedGroup 6 0x25dc04f45538d121de4346409f81da040c0808b350636027c2a9846b2a8a154c0808b35020603b418d809f1cf955560f382c0a1cb22748724e7d88d61764a8f8f869abb35743544e4f8e9a1814727455381da040c0808b350636027c0778e7d0aa54e1e216842f0782294c3a18353164d4a7e52c86d0969b094c15c4553969a154c2358cf1193a4a7a2a9c7510aa54a7e2358cf10ea24a7c9c388d30fae1264aab895ea70f1ac44ae872f270d4a7e0009555253e104aaaac72f2aa9555e2ad840caaab1ac48ac868aaaa7334443f555180de34b2a13c1e723bd416e51e83549cfb2cd44bb4b4d92ee0004235885d20b639f41d48b4ca11f20bc43f506d8ffa24ca82dc301211d2d360a98089031a363c4f285850b2232cc2ec84ed20fd0c6e39d898320da2d3204fc10300022cd407d810101de0c6c3ff809f2aa2554c82d808711023e3caa1885b13ca0dc4a13505b80021ffcaa8850d010e11642d48d8113ca0dc41c783431102550c42988590f2a416c2298407078e00fc0bb5553810e2d7c6ef8d80aaa325dc0008301261e055442e888116be377c70c86ae813f040c000882f06361ffc04f953d9b7a2e7a04fc09f0636040c000882f0ffe54f444f8927102a21ec5ab8ecb2459553e5bb88caaa7b040c000882f0f222cd418d87ff01f60404397954910f62d7c6ef8e77195a54f489786b12a9b022c6c0554990aa0002a9ec0870a1a54f41c88a35065154f62868eb32a7339b473846438bee02ac321504586522e6e51c879489c339b457b431b966a03ec08080ef020603b427087510aa605540008e191002022c4f28ea306e22d745cd84ed0a5e2ebc1c783910a760c44a978347068a411460a8d2d1bd621f418d910eaa5f1164a90c3c518e92e6e6f6800102aa38647518b5d13c237944008b9aa84f2aac5388a2f2a8d411641d882f14e20e3caa384f50a0254ba5cdc00117361ab44d786090c0e20ec4a8c82f193d138659a89890206027c07d810101de1d144a894270e8a13b42a98155010e13d428090450c8230540f384e113ca54841a38decaa4318244da504589da1d140aa824f1bda16448228e190aa541164f189e1180235f415c81e703d6084c20390449bdb2624a9e49518206040459a8155131203ec07789510a76093c5d78ded2a42079c27089e11afa0ae42c285912a7154864c4874502aa37b4043848d091e00047138007145e28f42a98e19100227941b8838f07220ca43c78357010e386440089e51d460dc45ae8391065220ec4d750458da21c9c1444ded891a1d140008301261e37b43a68b9b0b223864400808b2a4243bc4f083b9068e35f4671904492a3040c59a874513122544a13c3011ab71bcc397878692a3040c59a815501de1d142a980871c3225444f245538d62356a270c14d2775027e59a810301f6040413b827d013e0534270806f03ce509c2a984590b5225dc2ec84ed043236266c48a089eb71ffc74f88e0969b2d34aa48f5a8aa70d1c0f3806f029a3e3c4f089e51d4635f44d88cb306e22d7415d8219093a0ae42c885930922331c6f58a8d145e1604304874500021ac4aa68553135d553600087ff1ab71cbc6ad5427813e040c0808b3504ee13840f3806f029a09f4235818d13c227946be8cb3057208642c284ed2aa543b60c6902b9d4a220a270c03f21da11ac7ce830108d614ac2f089890bae00fc0008b9b205613846fbc0731bed13863788d1d048e1384106502b80021ff481586b109be0dbc3f0930aa1db0c040a6800100e225dc862885d068e0e144f089e519c60dc421785850bb613b429787ff071d154e41d882f2a8e0d34435409f84ee2cd408180fb020203bc0768b27182a294c04f8f5b0ad62d6c2a990ed09ed49a622c852b0656553a876c30102a643b45378ea3145652c43a28e7d1c3225dc6f650ed8b260c04501834508d614ac4bb85e08aa703bc07d8c1501da040c0808b35013e3d6c5ad856b164e294c13b81e90aa6054c2c982b9145229b450183451cfb11ac2064d9190ba21fa501c427085e20641e0455381da040404f84f788b2103204fc0ed0206040459a80ef01f63054a13840704fa09dcaa4809f16b50ce647087b10651027eaa48001013e154c5018d9108b20f241e2930f082212644c4831106560ce43fe84f701161e741c887bf06e22d5caa18881110620343ca4d918752054c2c98b9b1b1e022c2358cf11cfa554a5cdc85d0001280e04481e91406054c2c98d910709280e0448459078a104424c83110656200427a839119e608622a9c4ed0aa602240f48219141234141c28459078a104425984988aa714ac205852f1002022c1e2838524d2428204fd54d0752027c24c83c50aa6054c2c98a03082211ac1a2842714de28ac15c94b103ca07a43a283010de202d46f685d1048d280e2c983a900020c441ff955309da280c295852f068a1ffc21390ed0711280e2c9800103d20ae45148a6d066f2174216409f892a547c5cd845908220cdc25c84b3001e5554aa8809f010e13d410c8a031afa055415c409f813e0c043788248aaa307a43789550aaab1614aa9c9770bb155460f281e9013e09125cdc6b107b620ac5cd554d87520f1c07483cb02a6164c24c951f068a109c5378ea31c321ac45cd55498e76260c49e89390ab6126425d88b5082211647bb800b01d21a2c34685ff0d61) (ReplayFast.packedGroup 6 0x1d0407687110e161c3c1318155127224ec345868d11321edc358863b0c7a17dc48a88bb0e96003c71f84bb096e103c20885d5061a09140f2806505760e8c5e88a270ffe121c76584370866238445f8962846700bc936809f0e8203b415182330bea245459a423381da027c3a0868d0cb2027c3a0926d01da0a8c346855d005e38ac0aa86b10e961934150870d0e0e24e449d889916e2103c20883db0baa115c21b8433061a14243ff82370466258c32388bf0c0623845bd86a68abb1e64413402fa4da027c3a080ed005e1a342ae8b711e451576076809f0e8200bc3468e2b0aba103c20880e910560f6c21b84330d9a318a017d26d013e1d040768b3d0f6e22ec48a8b8b0bfe124c25b8e3f05461044004802f0e2224e438785d5041a1a2c3c0830d0dee091259ec09f0e822cd6484893a8abb027c3a080ed0aba0a8c59a8039171617fc20787b70ab624ea59ac0ed013e1d042ae82a3054249b47158b35121a24ea59ac9150f72103c2ad89390d9a1e022aec49524da027c3a080ed0aba156449d8b3d081d039e00580e716694e2622b9034a4db027c6194f498e220a826fbcdf7120e1e726fbc90d11a130ce3a0944a80bb1ac402e4c0b8c12181c9364bb7a24612625a0c813193d2cd6888868c8f571d444ae409f8f56040c04f8b3501f6040407780ed176e4e24000815516821cec6058c330b1e24cc42e8b5f1bee366467c8c150b8a171c26293c898671cec4b7899f18b2115c81a8bfb093235d4467839f074a0cb4aac8f490171302e0aa8c0b1c323a8c5ae888110a655225a0c1550002555cab98b411c3255c4751885518652d065a09575987e0cbc9404b4182aa4a049258c5908ae0cbcaac879d01122d02ab9c001101655c422b8f74aae3055470c8d051d462a945ae956f91022164694554992de267c49c8c5926cd34a62bb8c8b2a8617242c4858d10d613ec6f54c0b82aa163c499885d16be366467c8347068a302c2e24bb78f56040c59a9371176e027c08180010fce1fcc694956f02a6163caa4556f820604046948001100203b422b9281065e3dd43ce52a589fa1722940c457082134a60aa9281020600044008bb70f56027c07d810101de34a42c2858f10e2115c5a0cbd916824a942264d29813e06346828aa513c235f407d80ef1a26171c13b85630ade13c469482b8968306346828aa508ae2f641d2839f065a02e401f8c151682344c2e3956389e24f225a0c58510e22d02940c103000220045db87ab013e2cd4080853125020554ab1858f2a4d558e0c68d05154a1bcc6459562a503040c00088010f5614c43f987e7176e027c59a80fb020203bc07692812a9205340a9840708ae41ac3ca880b0f3a0cbc97e83c718e94a062c7955908ae4a041d355498206027c0c68d05154a27846be87ab166a344c64585c704ee158c2b7873b12f60ae44a784c70f3a381c4058794976f1eac0818001013e2cd407d810101de01b40c18bb727121f9c40087f3011201cc2988407182a1e5440595490f3a0cbc1d183a70686115c2c7910f085e338c54f8c8b0e7625ec4a755498a620004aa483a508ae163c8879563105e55b6645956b997621faab1c73b12f6442c468554986862f643ef858f221e10bc6768ce312f62a7c6455389966a1eac08193718d6225bc397805c96931f943f8881126e219523d5c0ed0206040459a8001013e03bc07d87ab16924e245528cd12a922a8c76583710d62558c3ff956aaac7000435889331106220440688592ac655aeab4803f0e5e5502ab4ce2713820252ab1c50900e2001c2038a3d0f2a1ea43d688e10712134c1ab556198b21132aa4c103013e03b4077810101f62cd45a49389154a34146c053898f561ac4ab18d2d007e55242e485770e7625a49c455498de2142468e95491916163ca96555d922220b2aa0d5411c555526358873b0c96550634585f70cb2003a5a4c09f01f603bc2858b4916be39dc67c95630b9234b413e806f23bb079c10c4b49813e0c140818b3501da03bc08080fb0f5600045a4806f080e477442a88590d5e25a43ca87f12a81477620386b1000221fc44087a10fca47743ca4b4981da040c077810101f62cd45a4809e9a2316242c68dea96930c143d586b100022d243f287f11a22552443f91dd905e3e8a5a4c3050f561ac40008883110220345a48d1110763e8e4b4936c9a23307c4358c152ac605346884b4990b200023d5c0010ffa2d2428580892ac22b2c5af8b87223e18bc440888317f21eac3e5880d23b92d2600087fd1f465574ab08acb16be2204441880d169205340c68d05154a558c59788510f56559e304862caacb003c196955aaac7496453c8f90969320340008e27169221443d59116aac3377c67c818d029a504c60a9560aabb01cc60a8d2d2aba2d7c67c95619f2249649e4555d811601b400087fd2aba5564aad555f971638aaaaec9330001556e22b8cf1206a12646ba851907393e8e00087fd2aae15dcaad84571f461042aadc7fd0a1238d40458aa3154a0dc46828cd1071e3864aa1888111061f340a689509f4715dc00087fd062255642848e3501163e8aaacc32f06560cb488d800f0e5e2e2c32c868ca237316461f8d3908ae4b5c1e483c50f3a126446985192235555e2bb81530b1e322c6898aa500e6334460a95459102220c41d910e9cfb1c9c57b409f966a)))) (q (q (ReplayFast.packedGroup 6 0x57cc2e34123878e048c63a509ba1361132affc2f9284957f642e86050e8e1ab2679c31319e557ee1a284f519ea40fa749c85d1d2533ce280918519e60e42afcd3bf110557de486859f12b557d638a8764abe7200404695f195462a945538e3719a232fc31788812bdf1a743b155ed90ba57ae6db8762abd332346bd8ced0c923e2446788cd074601a41b755e78ea63f72af2c4bb126d4c8e1959322abc7334444055e189fe3842aefc1030315577623585d6abb70dbc1d146818ade1a02aecc8812baf32ec2e355d585b20b5c101826b0931488e2bb942a83b7092412381db2445574e6eb82d905ae080c69a55d1a63e03f4696531f8316063c020931eab9f117c17985d6ab9b268c6ef814d031a010c16055c980fa3052adcc83f0fe2220aad0ccf929cd565e7539138a57f239c47187f1257d47660d495a0a24b053403781869f3b25c49544b158ffa0224815426d87ee0fe42528326847b2c5418082f3035208f413687211dfa3e74421857f17e22c645918c011e6e32ac6ef828b051e0ff48c7818b049a12ac010814d1a5d4416145909198720ff27ced09108d614ac7ce909108d6519a848c46b162a0bcc180826d0e4214ac88287651646377c8485105865e1e74196846b0a5641ac00783c9065e11ac89280d71ee93e7653983a684db09b42358b1505e60c0429591d90e2a1c7c7ce896b0bb224e464e832b2a3e10240918f769f3b09b458a830105e6476438f846b220a3e728ecc52b23b248ca991c46b074d48ce4b593fea3b32c5477e830084db2c5418081a9047a0bcc136845f1f9a34147518b1d16ba50c486fc76520931c6cadf426da46609b2788c3c3101f29643ca426d847a2c5418081a928620bcc3b2826d0e363a8c5ae95bf12d64c8a136c52b1f9a437a11ecf11162a0c040d4852b12e2203c824890927fe3f344f18d051e6e2c7411e88b12b9108f648489710a5632748c591d914e608f46768d7b119a233c45784990f3a09b4412855ea31724248c551d992124764869895d0e0a1cd4467884509324d9e2af83a907460c441fb51d992121bfc49c504992e22c5418081a91e220bcc29593ff1f9a278c7518c011e6e32ac5ae91d8901f25c429593ff101e25c47888b15060206a41798fcd13c63a8c6008f3719562d7482491d91a91412647f89090e42210c2bf892a901f25c458a830103523c44179852b193a3adc4f08d051d46338c58e8b5d27fe054c824890926ce210c4075049a0921d1437f8f9b127141261a1895d12be233c429849908560ea42af870517e2434a788c52b08d625c4acb81531f9a27846718f1120920d0c4b8846b0a560cac2ec858521f2109aad9c009001a04ea788c46b0a563c444b89048ab2f25c4991c52b27fd42460aa8bd921214766421857f1b72216c43f4b15ab66054cadc8b152b2e3f344f08d051d4635f458e8b5d23b24c8aae5c5db1f6624daae1c5a50bb54c8e0a9852b2b861bd499189712b96176c4a98c9d116223daae5c90912b223acae4c9372b8f1c5461153238352210c0d490db11061d8c3b290dd0e924c8c73855c38a56570c4b8833d1fc5570e0d48971108621fc4298d7b19da233c66284bd193a4d9c4af5597ab662c544b881532b7214ac3798fcd13c630043a887870e2a1cc46bb95970e652c5658a8e5a93eb0c9c4fa81d2962b56cc0a995b91f9a3a8c5ae95c3162957163988896962b217489c888110fe1ff44228b14ab8756cc0a995b903523f34ae0c9e11a0a3a8c6be8b1d16ba50c4adf8765264714ac38a871b0e3225ac2ed8585193a0764786829f14e6092c9918ee2ab7f436c7388af72b7620fc887886b2b7b1f9444055bb910621fc3f8910eab73062c6828b1d218225dc4b5846b0a56175c64e8bf120ba04dca8f55b790a61132934c52b08be49a41d355b58352262aad9c45f0a5656c62d485d69cc701b473155af9a3a0e9a815d02b031d56b622f85d6ab57116415093851f0e175c2058559081956a64208896ab4f04f400095a59086220aad1c0ff00fa0622ad0c98b2b25567e22c85d6ab3b03b4150559b8e66385aacccea510fd565e0df857f051d565633b86790da617c268bc7ff1a2e3a12ac3c7fb0bce0c5c4258af90cf6561c1fe559388ce1af46c65591869626c24c9c3150bd2264aac7c6d90be156362778640ab1713ec2df5589838a086aac3c7151132248449e55858e4a071414355838bce212c33b558189fa15b42df557f8f8e1f4c316480595e62cfc402557d982a295aaacc6bd2ab155ee62a80152ad155e6394884d125555de394828eaae715e41fe55718db2237aaacc98b08f23632aabc733275550ee08285751a354e3e38a873d108219e29c4c0c7102249ba936c7f1107e21ea7aad33516ad3c8e15c825304312f4636e821c96f71fd460f43e987d221fa5b8caf320b52cf60e2938e966b2bcc59f8808922b02fc88c482b908615d4ab58ee6904f21fca1d867a8f6f134412c82b88f033c6c150463d898a134410c45d581da19e22aec1530316004c1c2443396ba21fa151c457271210341d28f55093108ce28580891d5d00be04f80ed0e8249b40178233121a24e449d8433081e10441d483c50ab2054c15082a30baa24542c785f51c561a34358864d0e96217479e842d086f26dc57644338e8224345b8893a848b1ee448a42338466092c017926d013e) (ReplayFast.packedGroup 6 0x211438f857319815ac603a815f03ce0d1c4d856af8af2070c1475573862655cab56d5f329d15aae38c8af6ad5322c479856a785ee490ab52c08d23fb47f43b156a3803e0ff2b50c1c5044532de283808d29d207ac65b569f90ae20bc43d569d9eee31d2b4dc32707f95a664828926ad2f38448efd1df084d5a560f38220ad2725a439d8788ac771fccb1d56918fc20e82b47c8432c415a368a58aa5154e334465f94312d171d94b44d0db0e3639c457b90dd1102220c41f910ead0f14b41d25635825e58d2b42c001175638aab41c8430aea32f443d56818e5e38aa842c01f21090136029804d085d59fe4008507011a22045af8b5d1cee33e465f822329d20a043b2567d86920e22915c42f085a0d24915567b8dba0a3ab3cc357134a1e52822c38f07220d242558021208959de3908e8caceb32ec43d567399a24572b38d0dd110159be23083a0acdb2204b35862896cb1c84421857f1d1a1ff45b2566b95922d72b34c58f1915599e00087150e6a59963b29663908636da26fc36f09be139416d56618a0e53a465accb50445597e1108e7716bd32c63ff850d196221eab2ec81b1209596e0da81b7061211da7fbc7e91fed59661e58c74acaf0d1c606565590ae216c6b749bf937e28a415c4cf783ce33da8e0d1c11195594e18a8107212246f2b28c2bd04e709cc10e45438e3224bc49285431209593e57b910eac9b2bdc5bb56499cea5922b25ce0716d5592614483f1050d3b2676489588caf307c4358af716ea195ab23c7ff10f62d545af8cab136e591695b8f2eac87318492484e5073958b62e3962d0b89039e073874b2c85039e3ac82f12c8a1d6408c80b105e2210c4228f3101ce0a82b22c119280e0394206564381621d64629871528b621745d58f6aac832eac09582f10e5a06cc236845b03461c542c78d3f0ec22c8c4db816510ba10bc1bd90ea8e5b3b840a2874b05e2068c439858f10ba58f435586ad0c9a2044b1f87150cca04b4345868d0d6a1cb438c91111e6158fe3a58d3f21d61d843d087c51646307c4d189ff0582131c02886e903f958f62c78aed1bca268c4db8cf9162e0afc21685c50ec2092c1f38715280d2c2683590fe8e5b18148ea8ceb10762c24396563b8fce307ab1cc4612c6f314c0d9563588da06dab19c165058158c623681bcac5b15942b8962cac5f202c3ce562990fe2204aa1882f2c5158b62778e06ac572c8c3b156298fd21e520d1c9710345589e07681450369516e40090ea9e933d2449c41a3ac4611f423881a31086211429782fd28b5068e29782fd034624242ed8d491939589640e83ad0ca9068e0d182fd0a5e3f8a0d1c52f05fa176cb11847d08ee0bf4b1381b1034602c4b1490290e425892b14c6f31f8d589e29782fd2c521bccb135629ac4611f423b852f05fa58a40ec82490dea20044418b5d197e308c38a871d025a4e12b14d62308fa11dc29782fd0e42589437a9627849212f46bd56259002334ab11c52f05fa25c42f056218e42334ab0fc4e5074951c64218841025e10328f2c87f19463e6a8b2c0650749457640088809fd720048804f4d87fa401433d4f3b83b249e4a814f39868a0d248b24cef8aea1c747a64bb791fa2eda661c381093e4792660c10d19820a3c50e8c0115ba30dc6688aa10cf619e41fe83f910fe220c2e285c90f66207424f85450f8216346b74cc1998204346618ae1185228845328b551df20ff41fc887f110612ac40c87a70f8235ba661c10d0cf619e436d8023198617142e485890942381c95e8507185e0ff479b8b5510fe220c40b87a50f821e52661caa115462a946008f3706e2334477c83fd07f2220c617881d06ee0e0c3f48381290d3306086848b0b1a17145508a9f154a300479b8c291afa334414583fd0cf619e443f824d00421b6c34b869b26ca07cc6974c2f804612ac3d991e494b721b42318f9e93bf1c7c4ef41cb8e96043438f81cb0b1e16447f588451e72277eb0f86db185d072ea38874b02ca33bc8ae871f021a072c52d874b02ca4224126824f19860d1c95c834913be06a479d8cc08397296c4ef871f021a1d2c0b290890396587e147950d98023352661ca5b13be06a438f810d0e960594844824f2c3e58840e5828f143228746008ce3186e2a84217958b10c237ac743884b10d5072e3af81a90e961c7c0e686db039654343ae8e7516462c740288043136e13a43159395111647ea52dc9df03521c7c3a58cc32c2d277e38f810d0e960594844824d049e21744ef834519de10ba4efc85d108a05940868a5b1afa338c6f282c1272a10bcb0e86ad25720d2437489df10021fd46dd4f3982ca1d2c086871f0b26163c7f5884510ba296c6f286ab0d5a588c308875d1e723a1ab11c6d11c0e0c4c4ef87f50fd2299a52dca5b16a63a1c3f489aea8e305943a5871f28e158860b2874b021a1c7c1558cef085e218442e81a919820c5c79dc84b1e75330643587951ce207dc703875d1982562a677c71f19de29bab0fc3af2c3a10dc213561d8c9e217c355441988361064355561b8bca4752b0cc58b0b7e1314217561789de58562c585beac2705140b282db05ae082c17256118c3a018c03382daac1f0a3c145825b19b228440e689d0ac1b259449a560b92ca24dab04ca7b075e581e86e8deaac0b02247ef8a2d945a18bab01c4f11bd5369638f8da4ac03)) (q (ReplayFast.packedGroup 6 0x1d7c4c2472dab8e586c19d872d05fe14740958fd8ac371cb439995c7867614bcae3857709da586cb6dcf4b16bd586eae3872d05fe0d8cb0d8ec30d7e1ae4b69c841191d3b0e22d82ff23423b0c0dd561b90ba586c7759146ac37457435f55c78e5a0bfc37995c7058952ee07b86510d52586c33a549ba976576442e949aab8f1d44396c33b0a5e1474276872d2da604bc0958127209a1c7cb6d95c71a4a08042aa87451a7e16141358e7eab8f14bc28e890d09da571ab6dc52f0a3a13b4172890d2b8f571c48689650b0a163cb6b83c50e16157ab69c33b0a3a1cb4b698965121a16c43ab96d7a7c62572b69c52f0a3a13b4b6955c78b8e2a9c65f89652b8e24e2b69c74b12ca2434a5d8acf1a7d52ee2c7949b88b640d26a0c25f28b134a641890d88e5b34a4a4d872d2da63502a4dc33b0a3a0bc4095852f16be2d7467c8cbf2936116ca2981b30e9652ec439549b85e213b4a2a825f05360a8411481d71a4a1bfc2aa54558b1e171a6a0cd2905e204ac19d852f06c6147429d84ed2a861cb4441887f10021fa43ca94550e3a04ac42e949b28a615c43a58d411c0d526e42e949b28a5515635a885d08b606f2396c33b0a3a34a4095836310821cb4440885d08b60f14a38472d85e2200437a86b5191a06d439693a09a530cec29784ed18f92ffe2bb8ed892a724144358b92897320bc8a9887e86770d8c5ff833b034612e4a2a895312ca5b5c69456d99a52068ab6bcbff28aa12e44a98965105e5b3cb69c85510fd5b3e3908dc2ac4320bcb104953897251545ff833b06c6068c4a996cf1a5233b46bd88cd2da555be390956e9a531d2c7cd8b23163a33e46688d292dab1fa4b1956d3913215dc390880b105e1e7449787b917462e845108cf9197e322cb34845b082203b414582af1f355b3e39086f52d9e20044178cd2ad9f1c840d186f5100255be3b28b23163a33e4668956eac67216444049538676515425c83631ca222bc458890912a633b446683cd879a1e724a9c6f511d620043a5910110a6256c42e8c58879b24246768bb7079a3df43808705105a254c2af545589720cec3a59454ac172c7c7d3545589720cec5ff9451834611d41b1875f00021c7c3b08b1d15d22c8c67c89b71346223c4298ce1296e21b47d38db302ca1e7c127961d20c210ba80bc58f2c6512e617f945505fe1bcc25c896f1cbf1d443c544b986c62ffc19d81a305fe1bcc1248c730d7e200435c81bf12de12e42bb87291082220c5aa8b5f180232ac67c828f051224bc2e285c9021222642c684fb11f239d4467803f041912e617f945086770cec37982e517fe0d8c4b78753202e1e1c3c587150e621cbc36186bf108215dc6478b55195624bc44c8f2686770b945ff833b1a4a12e472f82010406003c24c826713ad488e420887889730cec69282e517fe0d8c911824903b612e408d8be5036a06cc3ab826908ea11c416b885d0b0a23f46458aa519a2457443f88410d69488e19d8d2505ca2ffc9118c610402003c08d945303665b3423a52238eae06fc11584bd05b20b4c2c285ab04961c44382960b0e42488a19dc1272d9e11d4208833b1f4d5b3e093945305ca5b3c5ff96cd049200dc20856cf97fe049ca29836300160b94b668249048e076c01c820309325b3c13582e513ae067c8ab56d1851e0a24061825aad9f5b1c486963d16ba32fc3b2871521a55b361b186f52d8e59cc3b287152d97242447856c78e42371ab39cb1d2c833344b1ec85d22b92ffe770812b05e25b1c0da8bff08ea5904b1e93992ce61bd43628736ace7092412381d9052e0804101800f09321c041e580eaac830bc43798c7314be58fe12481d91f2958f65ff847108b604ac17896c7036a11d41b1858f05e221740b2874b2bd65904b1e82a10d561ab412588112c7e36cc3328a292ce61ad2b63cbff08b611d40958d2510ba5b1cb64c74b0e5a57aab63cd2505e21bcc639805f02fe037c52f5181aad617125ffc2f102560d8c0d981451dc2349443981a3230200fc02f82470de65b1c3a582a104962ffc6d956c78e96163c38a87370eba2c8c58e8ed3134633e457484ef09f636cc16085c50a8219046c289ff04b207f432886e90d4d460677082f1025606cc00780e1294145964c290698d8636321b1cc530a6211b41b18393874a0e9c4b6839286c741a41b1812f02565b1c0d1916505fe1c7c2c78765164633e45ed8a2aa2cb0d8c09591810236003c2988c5308da5b248b28e5ead9314c475c56c7a3020d8c08d800f025614c4629846d05ca0804630945d074d5b0669281b297b7171c2e2849d098a158c691436397b64604834853118a611b41d283a706860cac1b196c105fe0bc451582e4ad8b22646bd4a2b8b1e059442e874b085e29bc6718a2b197e2a7c6d9876104f61712b60c3430366051469280610b1e21741b7842f09ca338c630824716a61bcc0f1872d10fd2f6e17e90d486c746042368c530a620e941b1800f074e2f6c1e5840ca30314c4629846d230141a62988c5308da46042368c530a6241a4439800f02360f1cb608c591baa30fc1978c74ad830cacb6056c38656446ab60c53118a611b41d356bf8bae3ae47de56bd851e0a2c0688c54ad770c0c2f056b98f9e1b9c5114e55907a395253bc5e5038a29dab27c5e70bca593a61cca7b18723be2b5bc90d12b95ad64b29472ad67) (q (ReplayFast.packedGroup 6 0x52ba2fdc96b0bf54c4e1729312914b259c452544985ca51225c0c0571701515ea2095a8932702144c9538fa71e1cfa8c5c96523154fde2c794f2a1cb1ebc872507b8a5a41ea11ac23527ed51462009288a60f0034983536d8d624db294ac96d25292d1e2358b4699c30b74670440f90ba103a8b2c47b22c929de3928a76a8530b74ae9541b8afe55e2a00c2f32b554de60829378a6b725f49ad4e1b8206386a3d5c96f0f554f162ba94a2a49f1ce4927530d8e76506a890c4652241045e16f8116a6031ffc9e24f8d8aea3e32973c5751c6949363978c4a9fa71d2c7e9519b813e3ada8a4c2fb2b35330e3d38cc2a28325acafb5129835253124e9cac513a500be0178000976316b45d84b118d722c427ccc6bf25cd3d9e4bb919a9e6700249264b4388f22d0a755c479228137164bb930c99930b9c7994a5f88b244a2459c4612291029e35a80a6834b069416f44e39d5600021e7c1a92ab10d8e4c39400867700dca2e423b8ae233220d7c5e70ff618c2073c36306761d6407381af1fb208ec85d86c30e965144866423b81ce11d483480e708ea06bc0d1823b0e9605942c7888f10a60f3c1d4842d1c8e29ba1e7c0e708ea528211dc0e7035e1d2ca2841af8676039c23a823b0eb2046c051836305ca34940d7896d09c6080c117840d07960f3c24c8ced1af622cc57744e384d239fa0d8c25d29ee39fa0d7c96d035e10341e5849909c63e6447b41af9f4e223c4598f668333169cacf40e794be234419d8197036202c41b188010332068c980874b01ce57e20ccc197067602c452f86c5033223440d78363100225c408b8dc50b0a16e46459287997624ca6e2c721033606c43ac8dc5238b214c42e8fcb878e37526e2cdc5016123e61d48c7483330cec0cb81b101620d8c400875928c623e41e3893316be26dc0cc8363067602c440088d114be1d640cb81b128c623e41e3893316ba32fc5af8cf901ca066c0d7811b1f961d143628f9b0676065c0d781169f970b4c16b94f70b0a322a728c74523893386101825d1cfd234646888f98676065c0d88ce10eb123464b2833b0eb20f2c11d8fcb0932394446888cf11f12346728833b0eb20f2c1e7823b115e23443ce4e51867608e43ac80e5078e297c0cb81af023639427e5c33b0eb203941e38a5f032e08ec0d7811b285208e4728d6cd0535297e19d8197035e06c411d875902361bcc52f8e51250e25ec20683cb1f9650a64588d7a9f9712641018fcaa50f25bc943540b85b23754225820316b14a1e0cb86b910820cec11d86f314be394439481af03620d8c05885e10aee323c5aa8cab2d8a24ba52fc1970d721bcc19d819b035e06c4058836304761d6408d80970146068c52f896f250e15dc3948841191e2d545af8cab136e33e44978199191659a444c858511f2375422588cf16b14a1e4b786f319da25bc37988cf0e6233144cf81e294bf098c52f511192de448a207c853285106b64b7878683330ea41e3885d0b1e0594216419786761d640cb8263081e0cec3ac811b06c6065c1788afb035a39442c780b1222206647bd51118de653443a2885d02ca45745af8b53136e379421686ab0752515a728c2f10eb2046c0518d2504ba53dca0541ad832e0cec3ac81ad04ba028c69282f1023639443a292869ca30cec0588363032e0bc43ac811b15f621748ae8b5d197e06b404b875b076f1c5485341ad86c6065c178833b0eb2046c57d80b110ba1d2c7f54197867602c41b188010eb20edc17f82e5032e06b488883c71ca25884b6c4e5192ca394445788b1187e50a662c8dd4a223103c1db82ff05ca0cec058836310024444980d6212add44461b1833b01620edc17f82e50eb2046c05189651ca244444aa874b1002471642e90ea92ab1c7c8e243b7881e0cec058836310021d6408d806d15f60edc4aa81992852526cb1196c72c824c0442e915d16be2d7467c8cbf02ce52dcb39ce07256559064b28e511162126410182691d01588ea1486f3288d526e2b185872935586e420872ea88f25bc3a9878a976f25945db5429881e0cec3ac811b15f602c41b1880100da163c98094472852158ca4dc5c52c822a92a23c58f100213ec42e95d8a60313bc1a293010b8d50a6207833b0eb2046c57d80b106c602fc6f58a550b1e21740b2915d16be2d4c4db8cf91bca10b4b3483c1103a1aac3a2874b12ca1bcc3c5495582363dec0dc43b7876e103e2389622876f0cec3ac83cb0a76046c57d80b106c6103c27784fb1c0e255420681992ce61d8c1db874925650ede3a2849504ce0eda4aac363081e13bc29d84fb1bd60cec3ac811b15f602c405194291bc22d7c67c96691a4a37845af8cf92cd2099c2d889549bc32004b4f954322ba216c435440f86761d6408d8afb01620d8c036840e95f7116c83c440f8796103ca2a85c90b8e15dc2c28de0881f2004551837107220c44207423b8a5e0cec11d944708ea0d8c0588759045a147457d819902362004276885d293645741338b5f1d02529aa23c33b0eb214741e58ce1823610325ffcd251cfd2bee1e5811b08b61032396c5dd16b2375219dcce10e5a2bec23a8001067614bc28e896d2b8e511c276871d17fd511e172812b04be511a670c33b0a3a14bc396847515f60d8c3af874b000213b4ae3871d111e338469f55c7921a380c49a4afb8e5a1bcc17f8afa9fb3) (ReplayFast.packedGroup 6 0x39443ab93609ca3167417383ff0bae14bc70e97030a561ffc13587211ca20b5c2ce82e707fe175c1358e1d0a5614bc3ff97030e42394416a822d028a476c95697072d9d476e0818841280539464a08e5123b55c1e429859d05ce175c295849705aa457c118885d02e60f14226800f06da1f842fb8646ad9f1ffcb678880ae0b32fc5f8570385ce0ffc8655701879605e2b7fc97d26915be670c8ea522b90ffe48983feadeb25c49a455df94e22c9c2158a53078133263908dca96831cdcb7a437d8e423e6c8758e2116462c743f487f500e201f41be8ddf136e33440c5842b10fe03bc5a0484d9ee240ca1ffc45908d611cc135859d0abe10041e583ff0ba2577c135859d05ce332437f884c999309ac2ce82e72df220043ff80b50dea3324124800f0072192cb7f87070d961a32b7fc17905ad5be61738e511099577e13582e70e2a0a84390896a909b0b5c8af817887ff09ac2ce855f08020b9c1ff87152dfe0a821ffc59d04d6157c1e583ff08022132862c6ff05412136239934908d61ffc17385db08b2394442682d705aa457cb7c8881028a08b4114800f218a2d7c01e8ddf2bbe17da426c85312bd210e42688430001431617385db269213b4295808b2dfe41ccb80810121895c0604588030eca342c8398b23163a04046568cd108e60e3c211915cadff1c543908938adfb015c0bc56f98816097c9b05215a42a2d7ab7bc75305a955f6abe83c2adeb080494e429986025bd43a98298adeb52bc398872f109a5be43bb86bd2dea21740ab887f16aa2d7cb7e8f371bbe5bdc00b8188adfb5be43bb96f502ae1af442e83010a56091ca5782490e0a1d4c3978731109a1ccc2bf8715037e08045aa8b5f18023cdc6148ddf136e0a34b7b91910cf60624a6c87b32ad228440228a33085e0c9c2c2849b05ae078cb7dc00b02f15be6180875312ee1e2aa65d4cb04b552be295846b295d5bde180852b048e080442183fd0afe1ccc5de8261214e1d4c7de89d305ad5bd62d3845f0a5627e2b79c7ff22895bc617085daaddf1d9458e8cd1164632b43ff80870a1a4ea44408423071d3ade0808ef9051e3adc4f18f3707fa55cc18a92bc9d6f040475b4b3d9df22cf414756ed92f624f2adbc3432b6d5bae388829eadd319d41f88672adcf0874111804303fd5b961d58587085959f657b8b4b16ee0c4cb3e88caadc7080439c8ef1214d5b864578d7aadbf1c142af47ed86921fb41c756dd9072193c33c56cd89da176ab60c001020a3c12b05c60900f226c2ae3c8af28e553ae63494b38e9a2bda89dc57909f617248e49572888711a46ec40278886009c23a9068804f110c735956f0936009cb66913aa8f711d46ec513b9cd6126c221802722760b7ca3d513b800211d489d888b16fd51ee735849b0886009c27e800108ea439c89d812b276a2c8c73b8f4b094e088c036808d29d65b029dac0010eca1c5438e9294a27713f424681c30e3e15bc3b28b191646300473b828f0512088c8c980f700ee3982873c4751116414a013c475004e3ef489d44439cd655bc24d80010886040c0e190e7276a1c7ca3d84731f7a52cc147857d2b8e4ecaa59d4b3143951ee9da90e71cd6110cab7848b09fa15bcb0585c8a76b439c73584430002040c24d8bc9276a13f42b78e68a76b11cc7de93b4a1cf39ac22181c30002040cab7849b02a65b74b6f8bc908e632745bf8e1d030e1de44f18c0121ce15f4abb4443893651ecb6e96df08e60bec22156df9cd65b745e4956f09fa376ab6ed56f02a639ac4f596cd89fa5afe2c7874b1da5582e5518aa5154e32cc6828cbf0eca1d8c112846f010e08840c682230dca053c0a49372a8f751ec7358fc509fa55bc4f3808708de0894b5f960aac4315c476b560b88de582a4f3c15709fa279aa3dce6b1f8a13f4ab78bc902ae279e6ee818d094e279a7e2c473203539aeab780e72c4239ac23984fb2d9a51ecb6e82f52c820bd46ed808b0d7a1ccc7e256ddaade5884735847309f6039c00081030ade1724b62caa529673414782547ba8f655bcb108e6b08e65b3427d953b0b8e15c42b78585290223d46768d531f761472a3dc001154a2a9c6828cbf28f60004073956f2c42055c73584730316040ca2e84fb29665b3424d87450e8e49e473887172d8a520447a8d5312c152ce00081530b1e515454f8aa51afa341468f874b29655b3627d80e70dea022c07386f302ae377468585711d831c54a254e6b81ce55bcb1096cd1cd61bd4379808b1d815b3681d81a91b8939ae073956f1cd6089444796211aa65b14b63c8af11ea251cb0656c589f65afe2b88ed89cd7588427d80e72ade00045bf86bd011639ac6ed96678e66541ab23cd052bbd590639993e4ac4708047b856219e0255ba77fc39f074e139c77f4f018a6211bc073800116fe3e9c197839f29ee3c0436386f2abef0f1420455d39aea1262ad7ccb3044556ae1719252ab531d4ca14559b8d9e561e0ff82209cd713ec2b78e6aaaf332e4a9d556f88ba3a72aacc45d14360e841e3835ca9ef14c4ad754f3893631627a2cc75078a3d120a1c287038a0a2c2538a7c827f04fc0058142a977056ca5d54c59086591aa5bcae12b0d483e235920ea75f15b49d750b18ee642c2a57c2e72d7d528eb33872ea6ab4d54297549b85ba0b420d8c2dd03611cb624b872ca8c71174447545dab46))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4455889d10e8617c43ad860b0dc63f4281cc5ab05ce02449a182030402126477881d929dd40ce4bb90329ab31ccc85343ff87fe1ae4397912e87ff16ac048840b05ce0ffc5a08d59267631826acc0a325561d621ffc5ab1322486c048840b05ce1c8416883ff014602c43ac809718a644846928d59040640e45ae8cbf0eb61d148db5039ac7a11949e595a5078d356673f82d901ca1d143ad8b1d19a258f42328d59128a42da168d0ff040205b416843ff85ce0ffc2d5921c87ff264439085ab24360b9c23b847108ca1ffc421857f10ba21e45aa8b5f16ae2d746008f37195626dc71b8cbf232224ac95b918f07fe06d40a28d25002240e42a48f2e87ff067c35a875b292e1d143a382d71ce2092c696810707fd486e2d5921aa43b024490e521b8122102c23e921aa693314c1d3833b18c126464b59032819b03344c8533b83ae09845ff52ab84ba2ffa90dc2e70bad36ae5af8ddf1b5546de13482d6a2bf2c743ff95e2a2431ffc3fe8d1c8b9f173c37f829e8e5b0b2c39650fba022063a879c75712b91c26388870905a9372e38f88451b9541de4cf8fbca09709840ec93f8805300a409e42998de2347414c50338122102c9a649c78012078a396c1d926750c6e076810102060c6a24bc729108219e43288d2d182a37ac5ad904a87af0f14396409181221d4c24b826b07ad04d609a803718e91dce29595dc87af02443a983d68ba3193434343d78122167417382d507ae25dc2ed82310f0d0f5e4e3859d05ce0b548af814507ae024429d87310e5e1744081877312ee176c9a484ed0a5608c43c590330d7a11cc2338803011605e40c480bf13ca0dc43dd50338a560f5c779c7ff23b51dce048859d05ce1dca2e8c0910b3a0b9c0b487590ba21dce4bb8e1c8ba3067c2e885db04621e2a2e8c5d10ee609224e3c59d05ce0b5404882290ba725dc2ed43d781221674173825f0ea609bc16b8733205e0a84114822b13a502462ce82e707ae024412f85971a4a2ffc16b82011de243122cbc125206502461eb859d05ce024423e922e8123167404896f4892f167417385d28123125c42e83d70b2e11dc3ff80910b3a0b9c4408b5716ba3b2c65f896b121a176c27688e711d222fc44c895d126e1d14779459781220f5c879422d9c4e2702048c4970b3a0f5c29d82e7045a0514692801110ba40e42eb84ed0a561ffc4998b5f16ae26dc7658091085a10ac2658597152648b453a40918ffe24cc5ae8cbf16ae3b2c5af8cad16aa32ac0088721075251c483b812718ea0c441c88389068e0d1487d857d16b6271c60a8091077630f483050fb925e24ac44f889b1036418283bc7ff10ba1c842bf94c5125e1d6c4738747099e3a7a81cc85d0e4211dc23891390afe210c5aa8b5f16ba3cdc65589b7197e4644495918f0eb61d1cb2b8af708562e542acc3af120908b639084970b3a0f5c173822d08ee1ffc4998b5d197e40e42ac92aaa0731c842ce83d7045a11c4421857f092e11dc3ff893316aa32ac49588ff236d3f4642d8afe97630fe41fa80ed20ed08b639084970b3a0f5c29d82e70bae13b429587ff12662d545af8c011e6e32ac656822d28e240e42bf92b723222ec4497892b231e1eec1d7889f11fe01b4830855f03660e2412580ed1fa20a3281cc40d209a049c100826b17fd2ec62bf919107f21eec076806d036508b61d485591cfe08b410081b3209a03b42bf884307f1125e2ce83d705ce05c423291210bae3874295852f0ffe2ec43ac8dcf01da125c1d483c50afe210c1fc90fb1105125e2ce849705ce42dc225894516b210d610082d8845b028c1168bfe87ff0ff4ab9828d062a34ba1ebc3ff207204041eb8435000216749b382c32436055c42e87ff1d514d9eb7a87ff2d1d479e65f92dca07310d4135859d05ce2d043ab82d49283075c93543d7886a0ffc135859d05ce14ac81c8b410bae39fc22f933b12821d0490d82a1024224342af83d70f32479a4a0d03905ce09ac29584351682167473f80010bae117c42e82d507fe210c43f8b551e6e250437f82a101da3c6c384806126cd250629585db14e603844a0855ea6770a6c5628c60a4371674b7f503987fe040429582e724364cec4b582a493bf214caa9443584d6167417393c322be0b5c4ef83ff086a14ac2eb845f238605e415080e126c110d6135859d2786457c17382d505ae277c1ff843503ae08a400785d70bb605cc2418974886b09ac2ce82e727860b548af82d713be0a6c14f9339207208c42eb843526c31c0c2af503993be09ac173829b07fe16749e182d722be4ce40a293611086274c2979039020a1ffca0153c393be0ffc135859d05ce43149e18fe0a63b4c7449756cf985232ac33d8925113617c2a2cd061071d40e62339038a787075c09e870901b6157a9b0c2e70b3a09ac1ff89df27f2075ca2c813d01b64f0a616c2d70e720a7c15081d701ae04f24efc3ff020a1c7c61689df251a0b0a4efc3ff020a09ac2ce82e713be4cec90dcf050a56167417395ac985b30b490d846707fe0414782871f141d30b62ce82e7185a14ac23c85d6985b0ffc135859d05ce277e9b0933b0afe041442183fd062e0c541fc871f031e062c038808b028a032c16b84070e8a2adc3b189df0be230b29b0d70514c50ffe17383ff06f14ab63288c0c9ca31c7465243ff8b3a0b9c1ff85d704d6) (ReplayFast.packedGroup 6 0x174c7f385eb13220f7c1d79061071526464218fe7132a338c1fb899106920d141a39061203e4ae442f865312362c024c8c42726ae0e3a2f5c105011600a40c789e31e6e210c7f3899513ca0dc44f08ce302aa0ff418a88372006418496185eb0b0a3cbc4308e870f2a131cb0584068da7200c37991488bd75b3496145d388ce431a21dc02902aa25dc045809f030e278c4f28ea318023cdc71b8b5d01224c3c2d48299108615fc1fe83f9062a0c5c1d4836510da119c6ea92d702ed0d962bf88431002542443e885915561d0c5568a5306ca3be48f883c286cb1ca439391d50be618b214cc97701224c3c2d4802902aa022c04f81871d462d744f28e3706e2278c60083012196119c400950905321bcca07939d292e18bc9938c630fae18141b2885311aa544457b887d09821b4c2f596488533024418090cb08ce25dc3a8878b0f0e1b2439d409181220a64173c977112d0a66048802902aa022c04f81871d462d744bb8301053241b43798e16853300a40aa808b013e061c4f18c291e6e30046ef89e100020de439494b7108615fc77c96dd132a19ec801828f20c217a42f28d2f07fe07d4b05409180520554045809f030e279471b89e318520c0438a80910de63964401872f0e62525c5f0901f10860de2048c7310e2a00a40aa808b013e061c7518b5d13c630a4600830105ce0a642c9809100020de4421857f0cf6179475b4091a0da024214cc02902aa022c04f81871d462d744f08d7d13c630a479b8c01060210ec15f828705321d34297906d07fd10ee01481550116027c0c38ea316ba27941b88301049e093421d84ed0a5e200c83687bb06f110ee4bb83010bb50ffe0008379108626547e842e78e2a00a40aa808b013e061c7518b5d13c63004180859f0b4a102c17383790afe0a3c0df8cc485cf2004b0d89ae85330ae414381e525ed08be3988938812325dc180935880530b9c048840b005216ac2e941db8d624ba20ccc2870ad6096a014c02907fe264439081db045e024420582e70eca2c645918c011bbe06640c7818b00da01f40388249037e0a3c143856b019239820ccc991243a0ffc0ed80290e421d9458e8cd12a8603bc07d81990532443c60a8071029e342a14cc3ff005204042d5809108160b9cacf419980520ffc07d80ef0202264490e81db0e421d9458e8cd12a86024420582e7110221fc3f4882f0f2a101c0388d0b029e06620edc2e703b643541ff82991a3a01b490e802913224484164843a9683547c7de443b83b611ac6e24299a95e076e1ff921d255608bc01489910122102c17388430afe040421d82470492080c0df84990936076c05f8daf05324cec836815716aa2d7c79b8cab1bbe0ff441b8fe70312486c00b8b409b5f0ffc0148101132215fc421921d0e420a3c50e8d05186e33440c58daf07f14cee173822f07fe00a4080921d05321d4c4c487870f161b24397443b88760ffc014921d132201b408088432556448490a8882a557024420582e72147169cad6422fa43a264421d83ff005208bc3ff90a30de21c845f88cd316462c7441d882f1bbe334444092ab00fa01c495180ef1e394aae685818f01de03ec0a892a3880e54da851d21d087608bc3ff899107fe00a404590a31086040481542c98e422fc4669907316462c7441d882f01de03ec6ef8cd109d2369c44082c90c5d428e048840b05ce066411783ff17c2487281dd66b0c5d2f8642e81572df122de3708e70883b05cc1e3844a845f16ac1738091081656b42d583ff005248744c888b70de22fc458c8b23163a3cdc6ef8cd1045e210c2bf810122720fe420e818a916f10ec37b843b243a1ff42d5899107fe00a4048840b05ce1d4c8368b5516be2d5c79b8cab1bbe38dc45b84990ee6126c421857f020229ec8c883fd106e486c2908b41964e389c5c88a2f138f219419348b78926080c16a82d904d25bf40bc89c718c1148603f80250c6110ee2d596f485931f2c64f422f8122102c17395dc827b03bc9514029968216ac01482c9243a0ffc4c8809108160b9c9a18203040208ac11784990bae5bd41308757053e0a6ca8185cd0e0604f40198521116e1e5c5f089630876120caed4b418b560b9c5a093429fc31b4c7e4c89d125d3386a94934b0dce2ab460d8bdc844f1d4c7f2405784c240ba014c5ab05ce0244205903905920ffc02b8b41044e00a22e6c25d0536035c16b402984c23f8414d950301ae00a202bc2e70122102c81c82431f92076424c80570b9a003c67080d7207517362e69038a0771bfc853405784860b6416a89d300ae0a5c8534d5984023562396c7531fca0984115902e8b9b015c1308e7e85930b9c04882c90b9a126410193428b9b0b9c16481d9268a09842e645cf9ee2429a164c09108160b9c7de81d90e5a0b242e7903b04c20a7c37f90a28b9f0b9c2e75201a40241722e7c2610b9d0b2610082c90b991cb6166872ca43b024420582e70b5625d42ed521b829e51828dbcb1920b93b1e6008c2919560a3c33d918f125e12bc76350b78316347c34150398492091c0ec8203093140ce23b85d687ff16ac048840b05ce176c1ff89709fa3544433d43ff87fe2644819871d243621042d5809108160b9c2eb847708e211943ff893316aa2d5c5ae8f37185232ac65f90390afe04348c7941b256e29ec41b957307fa19ec8308315120a)) (q (ReplayFast.packedGroup 6 0x4bc0b788410376102c43c8ca3269d025e048847105fa06f404b81b28ba700a404881a305fa1ffc8909268812f025c2e9840b0a2a210404884711b8a00a40d182fd03361d2c7cd9269163a1ffc66888788bab1e6c1b6440b8ba602442388dc5012e1b1405880290e96145438e884105fa102c7cd81450d362c640d98c290ba9102e014809108e2371428a8f9b16363b2c58c8cab10a6025c38e88410b52068c17e86c510b2215405892690ffe3f1c44d892511fe175c276840b11c20f142af88bf0e16258a7e3c029012211c46e285151f362c6c7658b2313462c646558c290e3a21042d481a305fa21ac5c98a971f8e093c482892b124a09dc2be889d0bae19e46f58a6709da40a646288e69f8f1454014809103460afca5885950ad63f4204bc09108e2371428a802903460bf46b5874b0ffa025c7e38b23163a2c6c4d18ae91d96174c1eb885910aa40c4276840b0a56311c29d922d10d640a4a588deaa063024423882fd2b6140a660f8ad3049a1954a1e86569fa324bc495889f113621ac6f5824f0a920afa1ebcfc7163a3344014809103460bf42388d6b0ffa0f5c43c4fc7812211c46e280290e9604bc28a8f9b0eb61c54a0043d7812e00a404884711b8a1d2c28a85d31f360f5c7cacb1d15d21ab22e9c09108e20bf42e9903129410f5e28a882f1076024417e84711ad6181c3028dc50052068c3fe874b1f362c6c7658656812f024423882fd025e16a40a296390366025c1eb840b0ba53d6643c882f0cad3b0e83c8ec302361d62793c05306a93c3606983c09de720ec75bc7f110f139862f388489c2f024417e8471025e06f26d7c09105fa119483e4d7794b22e5a6b5c6b520f933a6ada81a908fa41a2662c8bf12b92c0638f8845194d145604882fd219611f401481a308ee1ffc232851512ae1d4228ac9090a29255e3a5885d2201145604882fd219611f423b896b0a2a255c11749918e3e2114669495780520244a8e81a28a2b024417e8029034625ac4ae895f0fae235428a85da8e5730fc8c546d3ac5210bc1a28e068c770ebc42b842c841b3cdc600828f07fa06fc18884be8123024410680290c1b027c90245fb8316063c03e94128bd705340a38c1489ef25f42ed44bd878a13da200c8bf22810ffe38a8bab19a50bce3fe8cd284cb1d2c42e8ce884c72204429840d25ae3dc211ec9d11ad508360148155047a102c489859f04ca157c01480910352083429587ff05e6098c150829f01da00c41ff80db03163a8c5ae95a70bf50ffe076802901220f1420090cb1f263bf2131c7ff0e2a5104669423d85e600a41ff896b097a174c0a98263047a11ac07690290bad174e2d4959e84c708341798029012206a42e98841288204dc9c282a11c7e098c38781d70d1a1a2c7ca85e30bd638646ef8acb273917ae05a863b048d174e3ff85d2897b0ffc4b58091005206a410684bd0bd616a4ae745eb805202440d483ff12d608341798153097a17acae0818c8bd708340148091035217ac3fe87f107fe25ac25e823d01fa03c442181532ad2010c3a587632bd62c8c88789a32b9a361421d45eb805202440d483ff12d6210c2e9c74b2bf10ffe1ff94368877164412c82ba87ff024401481a9041a0bcc1ff87370876210c25e8bad0e9657b225ec8430ffe220cafc8cd316be1d2438c8ddf0da239c486b807d00e2504c8e3840687ff024401481a9041a0bcca2b871d07fe1ffc66943ff8ba600a2106c2f3005202440d4820d12e2515c25e83ff0ba708f408290c08a5f25c439c89092b950ffe37a808b05e614bc01485d316be377c1c283fe897b25c429782f32b860bcc25e80288ba70bcc4b8852f012200a40d48c8f0dea33b446784bda90a3f8a1bcd6a91939083639b852f05e600a404881a9041a25c4861843b09060de221dc2f3026e3d621ffc97106f316a42ed430188a60384226420d805208f40768737270a14bc17989711fc502460148301012214ac11e80ed013e25dc86081050e7a3d620f1c92712561b543954091860202444bb86af0de200a40aa837903c6083477986bd1f8d0836106840b121a1cc44bb8938841b00a4180897706f2466c7518b5d13c2338c6be81e302aa024435786f10bb616142d48c9d0936083435e8d8b12ae1e2a106c7ff10ba26bc9ca842f107a20c41a4834520c21e54899874d17e5078e29780910de20c041bc83ff0492444412389770052083400481e287ff14bc4bb86f1060200a40558d7703c7078c25e8f2686f30244378914886cb56648cd42998e7a4eaa0fac845205502460458301005210ec05f85d3013e0a64048800106f21ca42bf818f1086278c4f08c011e6e30a477c828f132a19ec1ff80230db634bc0fa92bd029a1834ac84091811600a42e9809f031e3a8c5ae89e51c6e278c79b8c01053225dc048930f0afe210c1fe83f9262e0c541b242998532174e4bb830100521b4c2e9930f218e119c0aa8e191d462d74ad2873f1601174e0458029070a3a8c5ae86d30ba617ac39f82e68ba71b4c21d89770602174c39f8f0d290617ea21dc977060210ec4c8873f127217ec49e96eb097a3272580c5a90bf5264621d86d3005205544bb83010ba638647518b5d0bd6569498745eb860241b44d786f310821cf470b45d380520554045800106f204140c7884313c627844f28ddf1e6e30a41b894b7132a) (q (ReplayFast.packedGroup 6 0x1d4c83c839f074e016c1078fad2dfa33b426f877d06c2082c16940b9a0d211bc0ab8089031a27946828cb3163a4ed4171808908de1d4c84c907901720e7c1d3805b1ee14266276852717f649e412f82d505ae079402f9339241a0862846c2e32c8102e62379079073e0e9c02d80b90056533283cc46f065e3e9a834c46f000240c43638b7ea06326147e3c6f32ccd3ede3ff88828af7042c07c8c148ab31234189857b125615641fa4fad89ce1f7c1b74f598166394619783a69c2f00a44b885db175e148c12f829b1c1600240f04dc58fd21fd43ca4daf885e15142154d7784be3ed47db4d67acfa122c5a545d18e6e1ad40968b531bca0bdc67481b5028a349435585f70ba133a617b812d183b4ad47a840a385ee059405181a90e96217421d951b183a04b47f586b52186329c2384ce195d23344355887f0c9a2eac3454ca78ec657ac58e8bab15d23eb2651c813103a21fc3558aeb95d62d7260ec0a303521d2c42e843b2a36028c0d482f7218611c442282650e2a1c742978517287d1c2e4578fbe88770bdc23b870b01662f7421d80a297bb04b435a81bc887706a442e80290e96059486190c90ec6210458c8b23163a32ac4d18ae919a21aacb0e8ef310f219443f287950e8621ac50b8b910a8639c40f5843b212d150e44e85428e1711dc05181a910ba1d2c0b282f70ec62c7458d8ae919a23b2cafe86ad0c0e430c86487fd1de63d6232dc85d282108164bb86ae8147059401482050d861ae435f885d014611dc238808d100221144d78b5f16a62d5c65689b71bca38dc205865b0ee60bf438584f51c0d1dce2c88c1c8e170e441c78317062a0d1479786158b22381a17ec5012131028e10286c310ba1afc35c816505ee00a417e8845226e02344008977135e2d5c71b90c3035e028a28ac52d13125aea17ec12b05ee25dc80c8e1d0e664252102c2f712ee1ccc62541a3862e4182051c0290a1a2d7c65689b707220c5470e85851e5d025e092917b0369024639990bc805300a40488ce90a2a00a404881a305fa025c42180a30afe081442e85d312ee1c2c394810d1dd62d545ab8f37185232ac8c883fd14f620dc33d918f283626744978025113e24145c88a3315622c9c3a1861509220c9c2f883470fce230c57f470b8d7249322e9c74b23c9081604884650146145404b88430052068c17e82050ba6220c3fe8d6b0d7e14ac58c934e8ba72d545ae8cbf0a564d3c35c452b995630a479b857f10861ca4086852a840b145404b80a30afe210c0148091034636bc394810d040a1ff44418b551e6e30a4655852b87f219e4b6e941b01a615341ebc905063f35dc1e1420581220bf423290791b5e028c04b85150052068c05881bb02de21cc0088033006208142959642840b0434394857f10861ffc4418b551e6e30a4655931707f219ecb6e941b231e153484640a38146024423290c712ee16a428a8097108600a40d1874b07ae0c7c01480910146119486389770e9616a428a80971086068c17e8d6b0ffa08144418b5716ba38dc7658cbf17ba23a43ad84c901ea1c6472c862f0c0a2faa1ebc0290122028c23290c712ee1d2c1eb809101461194863897700520bf46b581a30ffa04b428a889d012e210c441941f16aa2d5c5ae96a71e6e38dc7658cbf10e61d6c0d9892100da1d64318862f017e338401296a287af00a404881a30a2a028c23290c712ee1d2c2d4809710860c7e38e82050ffe329a102c09108ca0bf418f40a38a2a025c42180290122028c42e887f16ba32fc10286b50d7e1c746114205812e028c28a8843005202440d1885d10fe2d5c7658e3716a637940b287fd081608142c985910ba61d2c4bb86b907ae3a7c474922d01ea381c32dc6310bca1b422e9c0290a2a02440d1885d02ca025c421887f16a637945ae8cbf081608142c885931d3e1ff45ab8ecb0d5a181c2e9875b17861c64b2645d3814600a40b2885d012e14544218091034621fc5a98de50d5a181c20587fd16ae3b2c5aa89770d720f5cb0e8e610cad102e3a6865a840b025c01481650146145442180910346217443f8b5f136e10b41d583ad0ffa366431d8b5d197e2d5c7658b531bca2d5410289770d720f5c9168e6120c10f5e04882fd08ee14e2102c74b0d8a1d6c35586550e32359a051c205012e145442180290122068c42e81650e9621fc5a98de50d56028c23b87ff0c9a2174421887f16ba32fc3ad941f0e3a04b434540a3805208143a5885d02ca025c28a884310fe2d4c6f286ab0c9a2d7465f8b571c6e0f5c10280290122068c17e81bd00da02c489080a287af024401482050e96217404b8515108621fc728812c840b1ccc89740a3812e1454014874b283e18c43ad85e30e3a1a1a04bc09108e2028c04b812b040a0f5c8ba4097812e024442e802908e237143a585151f362c74668840b01623fac629440b812e028c42e85150ba6488c70b40a3812e02442388dc500520bf405186b50e9621747f5852b18a64c8c64e87728147025c05185d3081624ca2e9c09108e200a40d182fd0ffe14ac1d3832b193a175a205c029012211c46e2874b1ca214521ebc091025611c47bd40a3812211c46e285150e3a210401481a32242334a04bc09108e2371417e85a9012e028c058875910e6046c8e290790d8a0f5a04bc5d3012211c46e2851500520bf404b904d0256) (ReplayFast.packedGroup 6 0x13fc27e849f093a128460381ad130a40c47358843076e4244abb43b781da041408686c329b906b6603875313d613f41db84ff180e1bcc27684fb18a631cc0738841093e12742e783fd186e2e7c0d645cf81da04346ac43b793d6210427684fd09f613fc60386f305d23f8c24d85cf01da040c8db8b3f10ba21fc5aa8cab076e510a2e7c9eb1082301c27d84ff09fa127c251849d0b9e0ff45318f371d462d5443f87531011173e4f58841180e13fc27e91b70b9e278c65581ad835a510a8dbcc070ea5173e4f5884109da13f427d84ff180e1bcc1748fe309461274404887f16aa32aca2187150e52173a7f1c09d0402091a59fd42902ea46da404c841035a24bc404953c835b0ba43798715035920263e08841125e2e7c56e867b0cf21e9440b8af3167e2024313818e980f128c24e871d180e3f8a98ec0192ad146de0b9923c9fc727ac38e84fb09fe13f424f84a3093a13b47f180e708f6210c4978ba314ca46dc1fe847b01ce314c73d816925fa3e9a8dbcc5302da39ec1fe4fe393d613fc27e849f094612745d08d3792da39aa5d0c71d1086041498e83fc93d7128c24e84a1093613b401485050a0227ac7de8ba10e3a34dc23c89871ef2177c1758103051e30048db4d378e3a301e4208d36974326241778fe293d700a42808505093a128424d84ed2c36301c4c489eb1f0e117c2ef8fff0606040c1478a1f1742591c4209442ac8f262443349eb80521414603850113d611dc28a4c0789da126c01485052c36301c0d449eb89da126c24e849f00521414280961b0942054cb2389eb180f21043b28c072885591e4b881532c9a040c1479647143943de3be90f6ac9b0bec860964990860414800c3fd2002062ab0dc71d0e52262417d8fe29fdf1b247f747b58bce1ed2b05c3ad137957a6a43879506ae179c3fd9566a7f7375c12f82dd27f5579e71b83710fde55fc1c549938216264aaeecc0104b60a2aaedc4ef0b8d408623e9020a8d3020ca3455cf818a0cdaae5d03524e935860ab8d611265570e4b28ced11ea1614b6b895b0eae163c61f55c19b164dec6a955b181661ad4af4494792ca30fc4a388f4ab5b256c96b844d119a233c1b655a780120cb4b4892f8a70321743a581650b1e515469f9381153d479622d812f0d6a479260ec12d05be3074acf55a58d6a02cc2309317191a06dc2fa90ff06b60d02acfc12d05be06d2ac8c2df014d49d624c8bfb24e951ee4bc947a888725e42215551911611a44a6548b81fe522aa9bc96d2add54761ad80a1074953be22b924b09320f147c654e188ae16e4a1754c590aa423aa57c4fd09e2381aa42c6b5025a11848dc5483a4164a94703520b89e2482a93dc4f124f551862e485c509fa13c42a48bd2a5a74b4c5af5457881a51061e2844117f60e92a1ec0ed209a00fc8c4543b98b234e2201d04d16620d6c201844aa86f30fca17d1eb2a594e1641d9384a84317242e385772802162c2c6940ea83f38bc0c7818b00f650460a58c14a81f1ad422d82df20a5500e0e18c96a80315942b88e06a7df1e5442c9628a15f4a049f7832d215d4fe60088013031a1ad40598d252c694fbe9259281254e0cbc61f411393ba044c7178406a757220c43f87c127554f2e22b93c3a3d63dca9e0c32d278138be0378e2ea76b21649d5c85510d535ce4f18ea319562d74492892b110612a46b9538596322c746558cd1124a1e8c44153678aca524280ad01526b33bbc3ce4f7388ae3dca149c2d905260b6a6abccc71aad4d5e249836d1ddd444686580ff01e644429a7c0e91eed4d361e3844f072e10229a5c7e9071e1f34440533b8fd2216c4405329907a4fba991c45b1ebd4c5e059864a9e87042c7a1467f8cfe191a207c3c508e2103c0c8840ca61f598c7cd52f7801a05a47054367878a388c6ea92d7068605147b8818d18ea0d9c4f252e98b565bc20fac10503e94ad60638654a43b0b8490e52ab92e2176a934c87f249b216442a8c1ea44721742e94b7b8fd22dea90ec9712841486e07d818ea3cb06dc7b08f50a38f04bc35a87150e420bdc0de82a10372037c7a8517b8b4e0b84acf51759ac221fa2d0c45912fa1682899c05b26513bfe2358f5901660e945ec835b0f3a41347ba4b51a85e0e9245ec46b12e22d4467685a9193a23341958efe8f7325c49ff44bb89761ee445e512f8b5625c42ef5121a19603c407e91118d0634b4037818ca197063c0c5807b0d05431e7e690d70aba03c4aa85099a9c219ea0d1c2fd0722068c1c75069963a41727e3c473204d3c660148f8f23b13c060a8818895b301cc78c44dfa63e37aa05cc0b910860004082857502ae062c4f189e11a0a300479b8c2919c62a9441b83fd1fce137c394828f06c2395c25580212c320c9c4308b9a89bf02e4000815709be1c5438e82e3287616143a995ab23864e6226fc0b90aea000408281571a36000405c8843020a055c0c589e3185219ec2f285e91cae15d44f28cb31a0a3cdc1fe8fe707f22c7471b89e11bca162c20d896d185e2b643b28fc7161e02247198cc304450d86394828f185e19ea05cc157000211bc05c857712da040c394818b13c634146008c29154a0a3c145824b1b1a1b1c78081c306c213b42938bfb0b7e14ec2c584df11da3e9c19787bd0bc63364328867489bf49e423795e70eaa354c2ad8f6e86c300042378d8d0d8e)))) (q (q (ReplayFast.packedGroup 6 0x2c6c37384d50c1213a476581ff0c62311c99689fb004602da955c00100520234400888122022d7c5ab8b5d1cee38dc7658cbf0c6218bc5f886e12e3e1d14955571f8a1a48b49aacd2b04454aae2d582e1005202349aa92aaae3b1ff4a0a8b5f11055c6e04f85770a1617245508aa5180234148929188aceb59d4a74571993123ff2b8bc2ef0d7205c423281b8ae2b210c6008f370516033c1fc57139ea217dc43981b69a33142c3fe8d18ae233934496570f907a1fcc669570d921a5c2e28e8bb6ae130a3c14480c30a8e3362b83c4c30e4215dc60097070a8e0a22b83c7210aee30041478289018633626f0d6690aee17246ad87211bc2128c250970319565b44497884301cd5c0e390942c9bc300042bb85c91a6e59a4645858b1ab61c846f58d231b8637826adc75305d225bc6ad56d18aee300465596d0adff15dc3908b5516be32ac67c892f125234dc4178904adeb25f495442558e42095468556eba4964a9a4e8c8a313a15b5e064818aada35b4426190faada31c84147810300020a2407796a7091a510c251882f12525b4450b8b9712095a9e66c854721f7322c5add705154d095639090fb16b600a42bb876516322c8c6008cf90b8a00a42bb82890a8e15dc14780ef013e03ec0a882552da143ee6598b1b17e12d6e390821b16b60acca8696a696b7086c0248223098e1c8487d80fb020603bc60a8b270002001c5b48b5b14222fc44fd8b19163a07fc6008cab19a21b3c14496d1097212342a78929192e4e1446e96cda546220287dc21b0446131c39090fb050e0a3c064856b0afa3362b53c09f05520a1a699c4ab004234ca695cfe90db634aab51c58f1a895a461a38075071d59f6043809f030959ae2839600accf4614b26d03f1c0d545e398944aa80724349d9478d90ba1e32707c02909da14349554b2d9a12473c685478d8052021caa1933b22ba220443f87ff108220bc60f8b2d1c1e1e32596d33b2a8621fc4178c1f15a6210444087ff22ba00a4043964d0dde262435892e5013e054c1c289e313c230046558d7d19c61b4c38a8e7d0f0607ac3a28b2d0576034432a46d3aa864cec43f882f10d622043ff96472cc6500c2be8e070b261b4aa01d66316ce2e4ca8b828f0d9e2414a0156638ad6595e127828aac9b00a4043872117e2342c5918149029e377c60a80fb2b911e363c687650ec61c643a38af68f1b1bbc4c4873d0d620bec3c65647aa864cec3ca88572c5157260c5818f0292053cae4561b963a13a45918cf9195a39dc40085072c02023411194e9071e129c29e8421159954f640085072c020234af9862f29d22b2c29e8e77195a088c110838f094e2b8a45bc8432056220c66995f901e22d7c5ab87191bbe38dc6d3862f2ba222da940c457065e0e9c1cf928100b62e321a7cc011e6e0a141fe81c1064d08b618184770bbd024e1a284f1069e088410e8015045a024a64dc5770e52322c4208c9aa9e71d343554c91908604343948c011e6e32ac147828b07fa24bc36e94d919223af28e4c84314f6472469b4c8392fe320aa6fc2e90de61d4c162549988521a6c213544d8852109c4308163193d4d463208cd902221944a2640cf8a96033c66c4c1380060c546098cd8a40300043638d8a9f2f000408288430e3a15d4507818b0eca2c645918f3719f2537c1fc4df593d6041490049eb93d637d474b847309da4d440368087074e0cac7de8f96a6a31c744f587651646377c6fa8e972196063a932d351074d432e23984ed01da040c17085e10bae261c7de850d2a3d3a5e38e83b709e21d945918ddf19f234dc3208deb219603fca45868300de342a6fac9eb0e3a13b40a981a90a16141c685806d072527ae0148df50a1211bc27989eb076e13b482e8b231bbe33e469b86411982347474b4df58e3a37d4a11501185ba40e27bdc46f20f20e4c676839f013a3eb26fac029076e377c67c8d371bea13bc237907916fe1b1ca7b4df59bd6348c68f868328b934de2b292ae872711bc1c94cc1a6ee522c5d0c18b031e052456c49eb80521c745d089eb0eca00a41db84ed16322c8c58e8cab1bbe33e457485c50b0a161c2c586411bd625b4284899d08de055c0c6818b00da03b407f80f30206305401f8047074e0cb40078cc10e8a58749d686ac9983097416e8f7b05ad27ae4b680290b7a159438e83b709e619046f5942314aa055c4f54ba18e3a0edc2c7815312da13cc4ef85650c8237ac52a8765164627ae6ef89b7031a062c07f80f3182a011450149dfa9323b9a1dbc49d0946127c4f584fd09fe06b41db871d19822e844ef8ee7154232ac49788411a6d277e24e84a3093e27ac1db8cc1174213fc27e8d3713be0edc3658cc093bf13b44f584fb093a128c24f83b719822e840d684ff1bea277c80851b788ae41ac93249df893a128c24f89eb076e33045d0871d09f6126c420944329e62e7c4ef8d38a023115c5bf4df58e3a05146fa806d0e9638826fac4570e3a0e94224874b0ec22c64655892f10822242660c9eb035a0edc38e84ff09fa039c4218df528850ede0d689eb09fe13f424e86f3076e404407382ff12de173c4208729198140c64399638a02327ac27f84fd035a12742508e6b92de301c08195772022466a603c2f510131bcc2e7c7330d650ede0d689eb09f613fc27e849f093a26148b281552c9239aa0d6c9eb09f6) (ReplayFast.packedGroup 6 0x39e66a3808d016e141c00092ab025a0b7cb958741231a58f471f8e7916bd5cae05b8d4700022004b95963d16be2d5c73b8cf91c6e0234719850729d2088c31885711a555cae05b92ab1a8e0004aff966b811a2004b3995f129d14aaeb9589b39a8e0234955459b811a141c400966b0b36109421089b303195cae8c68d47016e0234283800110025cac96894e915462a941b88d0519a22c1c1c78e191102220caa1801d01825cb6025880d25455cae6a380b7000215d409b96732e530b8c39e9398ae4b25bc9f256738ae215940468507100250943b2892311062d7c5ab8e77195a38dcb0dcacd071d50964008b1d2c36578a6a3c001016e351ca1280e72e4e5c942b9918d2c7a2d7c5ae8cf9197e585c2e485c502ce13ec2c39672ae4b351ca129724ae4f25ec58857258e8204b41729398a84b00045f09424adf30b7478354259a8e46364b292931e6216e43ab8c3f12be24c4a254d47800202dc400918d01ce210c4418b5f19f250946f08375816e000442e88011086220c5af89b716aa3cdc2ba82e506ea351c1d6815d07ea10ac1fc83731aa1351e00080b705ca210c2ba812d090220044418b5f19f2585c42e8b571c6e26dc5aa8f37022e06cc0a28d252dca0044a4b8d4686eb04b405b80011002220c5af8cf92c2e120442e89b716aa3cdc03680f500f202140d985c1028a161c6a383ad06ea0fd26a3d2b91c4e351c1fe5425a31a0b94b7c9424ae470e441c785c1062a132c6055717982a4ae408383fcadf30004400918d01ce210c4418b5d197e2fc42dc81712de71d5ca8156b7a9561aacb40c0cb01820fe2a55c0c701a60fe2955c00110023582923c6f312de541a8c6cd5b011600044008d612319486e12f9224a3f30b1c39b829ca31b022c0008801116e022c00080b7100257c4723857704aa1c845f8953b1a16508c58e814b1bbe13a490d8e28a0eb1cdc7eac261268608ac14e4e478e6e1d5c09b86dba442429c0ba8f3a8a430dc471b95470716009431640b7805202dc7ea85210db61cec4c186b9060641d236dd4ab00523f5428680b7011a0004400874b0ec647e458e8b1b09d23b2c88b88e900461b6c3d784af23191486a5580291faa143404680011002391c67b8f8f2bf627844f28ce319660dc471b82230722447c29084ab1f721b6c2f98aad156a389c663910f1891391ea55800100523f54286808d100205540c689e519660dc471b903f04460e441c7911f1cb2525c2908fb90db6491a5c2cb87170a4aac72354ab816e0004161885d00523f54286808d10023cfcb1e8b5f16ae32b471b8ecb222e23a47dc8025095a49f636c918ca2bb23b4b5b4feb8c0e21aa7eac0b726b5166e04688011fd64574b7c912d16ae2d740a781491c6e32fc318862f0eca007c3708407283912fe2cd8f87175e22c425f4fb58b52318a7b1d2930e551c2649e89390e223ed205bc029011a00044008709016e1434499885d16ae3cfc71b8ecb222e38cc7ea47279f1e3a8c5ae878c816f02dc39394aa9837183c317472780022f84384c0b70052023400088010e4e143438496f308ca0c0c35c8029025e06f40dc80bd1ec65a02384c0290e4e14340008709016e02344008c1b05f649f44218fb7162a2d7c5ab80fd1bbe39dc6568ecb21ae088c17e932d13e6075260dc0010a1a200404f8ebf162a2bd49eb89e5105e20ec3e68cb31c6e3b2c60f9193223e23a455a8c1aa4fb0004014850d011a200439e81371c7e06fc1118a091a0a13a40c78e191b4e49f488f4727816e1c9ca55c6b90606451a393c7090e4e210ca55554d837e40baa55c0011002220c9efcb5f1bbe5532393c709000202dc014808d10025c6417d809f1d7e278c4f28ea3180232cc71b8b5d207e4614318862f013e00048158aa92a8620bc3e5886b183e37ac55a856b2cc6093c3938285038217ca384c0b705de169c38486b908ca05c4b8b8e0d21fe04bc094805900b63a3c5ff93df08951c2601494ab0a1a000404688010e125bce4218fb716be2d5c6568e371d960e3cb7986310c5e311c473932d133217cc02984d3155a28ec1ab4709805252ac28680010b4e02dc177808d10025c8cb928a091706088447381e5117e25dc3a9870912b95c96286808d100234146688a4b09d23afc6d38fb71102550c1c8852101de20bc951572388b2169c4bb9026a95702dc1779719108626242d38029011a52aab8fc0f102960622a55c001191e2d7c6ef8b11100240ac0c68101028a40963a995aa816f00a40008801016e52ac4ab9024ad4b3a8c5ae9542a957000404688010a1a30443a58b1d16365a948fc84e91d96181431888e900464392955cddf1cee52aa93ec14724f9409601480b70002023440092ab0e961d8c58c8b23163a300473b8cd109d240fc3188971201a461400088010e965a9430486070c0a550ca62886b204a15ac6f552ab805202dc046906e9fab23a401290e499eb0d147ea40b78052023400088012556214cb8f850d0b565c8c175885d08ca05c47c080b7068633d2b91c001100200a404688b705920b8439b9721826e4e62b8fd2ab000220044b8971f05d62174806968f1ff95c7e4b88029011a200445b971f05c221747fe571f8e4209545f881c119a62c8c58e882f1076377c274818f1b4e03bc95140b78a1a00040468801044608840f282d90e8a1d8c1bf96a5163a)) (q (ReplayFast.packedGroup 6 0x58f45af8cf9086a17228d0ce11085510d600080b7029a2f84b1e8b571d9638dc42e802b0a12200421a808d1e7e23a488b84a50f62009493e4435800210d405b814d17c258f45ab8ecb0056142440091a10e761ae485a8481025e1a2c474870d113224ea8d0c001016e05345f0963d16ba32fc5ab8ecb16be33e4284880122e723a4254912d90ba576493f876502ce161c7aac6d514f92f8621a802b016e0534284800110022f847968f2a85a30b9416881b49e5b17245518aa5154e3b2c6688cbf11d2239c44088830ec61d943d486d510aa54125f0c435005602dc0a6800117c23864795c6b905da39e63a996929c33023428488011e552f861728be10ae6456c6a3c12d27312f86097945326461d62350c62f11d2239c30284ad1e71108e04588010846172221ac00117c210d2211caa3154a0dc46828cd1071e38642118880886b10d4045802b016e0534284800110021a843a989690b72318c484885312ba220445f8f548d4357c42e44435816e00040a686a11a8e10d2350c08b10022a8c5528e371a0a33443178e190d42220221ac43505c602dc73c814d01161424000880129ce14f408b8f2d0ada2f4a796c02b0e7602dc0a6808b0a12000440081371c7e06fc757889912d224f2795d4252c021d8c29e811702ce1664a9e8a930d3a29d42528f3e9cf300ac0008801086a39e45528cd11102214c766c5b918c539e600080b7029a00ac21a873b1a8e2ca478d81751b7f1d4c2dc95029a8f022c28488010ac615bc2e38cb7822e2f4a4a8c9692a0d10d604580b7029a142400088012be23a1429e81170b322a4c53a84a509520e448b98bf6822f132c267838f22e6239a015c0b7029a14240008801005610d408b89330b1e4b8c5af411792a2045c35c802b016e00040a68cb7025e116c39791a1011a38d45518e371c56178c88b4cb7805602dc0a685090002210cb6d8fb6886b02dc21a800100560534284880113675b6c499443592a2045c17686b9005602dc000814d02e210d468c8843025e116c0dc443592a2045c17686b9005602dc0a68509000242d422d88431f6e2d7c67c85c10b0a0b4400080b7029a254408b86b9216a116c4218fb716be32b4400850902e210d45ab8e3719f20bb401581b50eb202fcb91862e886b000405b802b029a14244218fb716be33e42e0858512a2045c17686b900da06d43a9843521fd045e01580b7029a045c1bac74b1e55045e00080b7029a25440158f2d0a12200408b893316be2d4c5ab8cad19f2379471b8ecb2c2e1704a749497245a311c473858706ea381c6f58b79136602143f691ca936728d44008d2d065205741c495fd1e71045e00080b7029a2544015966b025a000471a8117154a514c66888d190863eda015c951016e05342848001100215d42bb85650ae204bc4d988d10d721cf417c8e3f00560594499858f10ba36645a98b57068a3794765864108164cb457b402b88b606f40dc802b10e52346400874b11a257e24a8c0b7029a00040458cb71cf2254489694010aca15c46f58d4719f7055442a8859031a5a943ca4cb7816e053400089b312a11f363e6800110aa420cb3c495181161424400923f1c6a2a8c55283711a0a33441c8838f1c323edcaa1934b003a012c0608950936702dc000814d0aea15dc09b89b32e512ca61718e3f214e07640ba95a8936720044688fb719a62d5c4908ecb17ed234648f892317ee3b343b24851965221420a6c14d1366000405b8801196e5ab42c7885d2c7a57645af8507134633e44688cfb0b8a5a348ad874b025a0bc46df8db299f71ae417f8cfaad5b32dcb3fd2932d5259ce61f8c59231532de0a689b3000202dc4008cb71266163c5af8cf922fe039c2ba8ee6996f59cc0a689b3000202dcb3f86b92bfe451c17f8507011a32dca748aa3154a32cc1b88cd12d424d2caa194c5144559fe40096ad0e96039c42195f8ace7053400080b70aea15dc07396732bfd552662c9229987e318a0a6c9b3011602dc914814d02a6163c689414d829a26cc0458f312d5231640aa818d1a0a2c74608890918c948a604580011002358400080b71366022c0a688012be62d7c440885324521cecaa455f39bbe33e40c795db005e15b42b090d71bd548a60a689b30116000440088832af248a2af3c54114f9576e2c695daaaf30fc4017414d9366022c00080b7100239e40a6809f0aee063c8158e651cd23a8c417883b0b1213ec5ae93df9c0e4fba0a6c001016e26cc0458e79029a44b61c281530b1e3a8c6898b5d2802591a0a6c9b327be44b400080b7136639e404588011106550c0a6882f0b1205549f7818d2af2381a896c001016e26cc73c880128024f7c00088832a8620bc9f7414d800202dc4008883105e210caa18e790116344c2e28e65028e05345518de306e2007400f838b2bce59e26a3ca3f01162004440912d16be2d5c6ef8cad1a8e386273cc08b1002163427785c718b62a8c55283711a0a33441c8838f1c32220caa1934b003a0d2c0a389509a8f0534a09801d003e0e2caf38356936702dc0008d471cf226ccaf997272cfe21748c655f3936602dc6a38e79000215dca7495f3162325bc58852ab8e76512a4d9c9b3000202dc6a38e7925564632b2fc1e52cbd4aae0468507100215dc96894e901de03ec5518aa506e23414668838f1c32220444195432e59) (q (ReplayFast.packedGroup 6 0x144c650825f25ed297e0a6802b14be1ae417690510ae6351a52fc14d005600046d185770ade15cc236812f179a33c47ae840d1a4a35e490b96372d121ff4285888116be2d5c5ae8cf91d9632fc52f568992ca17fc39a934f92724d3c346563785ca58da90bc573225b11b47ae8d25025e33c45e6952d206a3dd4953809906b612643ce87d9040e01aa6d1c14d00560c6c6a3d15b0af1297e8968bf88af30b7c6a3431b85be04b4236831b03660294650825d0536104419581e118a50c6e2368f5d1a490536000814d242e368c2bc87fd14be0b0c18d960982ae21747544a5f829a368c1779217005615fc4bb90be8b47428ca998c0914be05d40b98b8d001e0cb4a974579829a368c1778029242e022401580010a5a262485190bf0bb6055c42e8579020216140c685a31b1e278c4f089e516be0f9c79b8ce3196626bcb04842f098a13441104da3829a00a490b808900025a243fe973b05865cf42bc85670202368c58a911320e6282441f82812d4a088c27c8e06ae7b25ac2d58029011200ac23585d921c2147c38a890b20e603b45e6573b80025a243fe814d0052485c04482c8ad130534015852d0052485c04480010f7216ac7ce846b26a704040ab8ebf1a163424751874716ba5a220efc97d005211ac9548f5d1f7a077c6ce5217829a00ac90b92cb8e7a0b842d589770ea6176c604826f85c2167412f826f05420b5c02f8f1aa42f00040a692cb00521ff4044802b242e22dc6d18a09163a1d8c3a285ab12d65bc427693531811485e015846b026e485cb9cc46b05c200a42eb920f181232cc12f8b1b2bea0a82b99c137078a0a6c09a81e0a59705340158f138a5a48722d1c1571bbe26dc0c483e5066d0a9627b82a50b4635c219ec6f9067931c66388764829b00040a68f130aee1cec96587fd2e665ce46b0893316be377c67c8f0524fe03bc56c93c8ae7315ccb9bc02b2e4254b2b99c7fd0112142c4d3896917065cb649e889917f15c860ba835b08ae5ccc83552cb9e2615dc0a692aa9e270004789808925961ff428582331ac2269c5528a0929ce088429e91e6934f341466884e9031a269c44052cb9e2602240a682e300024b2c0ab885d1ac206344f28ea319662d7443f95f104465536130954cabe3022424e85bd09e2363c29f88132c0d4b2e0a682e30e7a4b2c8c65527a8021b42965c5752e413c4e0a682e30e7a0004015929d013a080477284510ffa34d44998b5f1bbe4b2c9974d3584020b8c5948dd713521cb4478c2950481114629886f31fc5053600088f1029a1ff469a85630ade3c4c044972d1ac257c453a84510b8d3c4e69a814d00021ff4478802b2a4e217478995d90b164f22a93c5732a5a549c22b85b906b605d4b9ac5dd2e5d5cce292972f2e63375c2ee4d35829a00043fe88f11a6a0224119972d1ac257c42e3853d17a55c9e29e8d568467129c2548232a3cf13345e94da39a0a33440c783f1110534d60a680010ffa23c48f38d3510ba24ccaec8b570a7a162c7658da32dd712a44744d35a3ce1d04000814d05ba00ac2dc96db0ada15846d184c11b523c6c04e820102ea3b9469a8e7e9b530b746d451e7800205343fe88f105ba00ac2ba81372d5a097412f972f2dd62174836972722022d74a0091e6ae5f14642928498ae4f13042c584991a8a076476f414d829a15dca27414d829a30caacdc01b1bc553be93c93429353375c0ba8e7e829b23c400085750aca15c409b9727011226a4a008deb14ea19044fd814d21ba20bca62885516be57ac6ef8e770e8e38c4acd86d0935323c4044802b098253bc0ab858b13520632a77c57529dd5cb60448ccf2be2171c266822114123414668818d2e571a8c4404ccf9da61d8c2668cceae4f15d4b6dc2612d5b0b7409b922491e3000401584ed11e21ff428584f32d5a4f24a938f139ac224cc56c8b5f01de3c4aa93c5732a4d5ab6b5688f10a1613b4b6d4da38ffa381c6f58cc716d62de454585832e4627946828ea31d962c745ae81670eca56e45f38da2ae4738c492a95d0ad5b000447887fd09e6142c24e84ed0aea1594a008641029a2b6405f96eb10ba24ccb569100add700ac8db56db80561bdca9e56a590ae216c3ca48f1ad4a23c404496db0ac652bc8c681571a12342c3a39108adb723c4b5284ed12ca4f46a408fc091e35a9424e802b11e2158c69184c112ca5aa424c890d27a123c624e84ed0e820b74a9e96f903b2098415081370ac2348c2608499121a23c2b52c49d000215d42bb85652d4a022427894af1bd619040a690dd105e531442a95eb2d5b2d748f3c74723cd5a9609b802b05ba348c91084c103b2486c24c566b826e5baaad4c4f1093a52bc6638795151620fc2c1553d8e820b747f1929ca077481c00d87cd8dca086a21ad24b2875053605b87650ec6248c90386e12076220a05bcb23163a377c274818d031e369c31880c1003e3052015c001100202dc0a68509005610d4a9e95a91e5a1cec35c8969274a0234a748d1915462a9465983711c6e334481f8391071e22043d6963d0f9956a6a9e8435005602dc0a6850900022004045923f0b9200bc5518aa506e233441c883ef110554f60008801016e0534284843517c200ac971c73b24fb25a444b4be18e961d8c76995f922022c6c2c68589101a216476588e909521ea46b74435816e0534284800117c2) (ReplayFast.packedGroup 6 0x4374b52908e934f2204441883b2d491b366828cd104aa5514b1d882f21b109569bb813d1741077e14a8001029a077c12a81012536063c73289e31d463cdc5ae82c910864632164c4c310fe220c1fc83fd1032151424f960684ab077c0a6802b29c230fcaba928101da48e20efc0c90112356a064c2950002032401480890d9a077c3fe825502023afc83989e51a0a3a8c38d8e37163a2d7431787630dc256fa12ac001052a03240ef802901121ff4164973c83bf000436680c90052022414a814d005609549a981de84ab02243908bf104aa342c58c8b1d0382053c0a48cab19a2305425c8da68d9b032414a800100520b0c0a6872117e22c646008e67163a13a46688b231bbe32ac04482551a1612e471881c5029630546968e712c7638ca064c2950002032436687fd1ac21ff4039807f04fd1b3665a944e84ff2174499910116be2d743a38ddf197e4cf478240c9852a053472080c90112142c21285c91cd209fc6a140c99c8200043fe82950d9a04040649073031e40ac38d89e5107e20cc71b91d50c5d032614a810100021ff40a6802b00e601fc064888122023aa45ae87470d3e052c65f966d080e50743b240c98ffa3cb427f84f3020203243b2876302ce1c6c34b86a31ce21b44966818b1a5a381c4f185470a8a26f2064c10116322c8c58e8c011e6e377c67c8cd103161724adc888309fe20cc9518d350196032438d83f313ea0a12366ce4100021ff474086cd031e2aa44f28d051c6e2c74af7862e8d9b32d4720829500023a043fe80ed01f61cd436689a71c562c742f1816719fa4cf2740c5b90056115c0368e81171a0d6c0ba90158bba5cbc1d24e8188ae33c481a91ff0931390665a918c9c13149c94090149a6b1d9458c8b231802377cb6b828a996b000414a814d0e4234d465a8b5b191634dc2e48de10b1613f40448c031bd6342c73386829b4f58ecaa24d358e421ff45f8898d19a60b2458c8b23163a20ec417807300fe30046ef8cf919a2322c2e4888109fe5c1c057818b051603249514cb58b720a54000814d0056297c22b8bbf17e22c8c6ef8ebf01da55d4a174bbf88ae16e42989281286d2e0622b92a72782104252fc7210202210c5f88b19163a30046558cd112a30a3c11d81ce8f032e3492542958f020a5401592ca8f030a54014808905c200ac0008781058625ac97490bf0a5a30243fe885d04be2efc5544781852a00a4044802b000216ac78987fd116e04dcb9c470985c214b485146bb85ba080c2db934285971d4c79d429580021c2414a808917021aea14ac709052a0b8c165874100020534015932f253a055c0768137007e11443fe893316be377c4db8cf9242601fc3c085850e5a25423c0c85d085e170419b84c52bc11c2614a82e305961d040a6802b14be0224384850b084a390473447098056297c3a0897b05c61c2214ac781052a1aec044800117031ff46b046bb859630ca14ac78100020b2c35d80ed052a26a63fe9608852b00043c082cb0d7604dc24280ed0e824a7410082dd029a00acb7c8531052a2e040ab8e811a351e0600082cb0e82053401586db0f02463404487fd1a32142c41f88330b9239a45518aa501fa03c4478ce371a0a33446d396cc8f031d040158001026e115c20886cd2abd1b6e16e929d013a0804772826113510b2e00082cb10861e04704800105961e0424286db05c61cf4421814d00564cbc94e815710ba03b404e820122722d545af8f37136e33e41fe8311196a1614396875311e24e9a65ac42f0b820d0c276839c8f031b6c171873d0ea616e4ad5817504c21e0252fc2e30e7a4a7404e82011dca34d236dc2cb108600040a686db14be32d4704c08902ae21748ba4a5f9086400c3fe8a5f116e2b648f14cb58002053416588430db6400c015815710ba21fc5aa8b5f16a632ac6ef89b719f237949bb95d12dca1724b0c95fd1a4639c438c94428db70b2c00086db011222dc3f987e7196a059c3b287191ce25c8c4358ea316ba531265ac84316462c746ef8cd11c62063cb8f94c510fe03f495141cf839e24ba36dc5b90db6494478d46db8eae1cdc36d42cb826e0b2cb9444258a1632d42e442cb85961094b6d4a5f8ffa2a8c5528aa71d96334465f888111065a7c3b287631076237e48e87192a0a237a212c14d0112297c2c58587084a342468587470e32279c53e44258b0e162c0448001029e052421293e11c1239a4acd82229c13022427e94af0c8237ac60a8e0921ba20bcaf5887f16be2d746ef8cbf031e40ec3b24e0991022aa45ab801f1c114f865048cb319a22a8c440887f0b92485e3f987e7105e40dea57879494bf344c0a781490b8a39945518aa71bc632cc65f801b0eca1d8c10d82230e32131c9f042cb8056115c09b924b1bae55d49e1414d8056053452f847705d60b2c8644da39a4a175c1cd81b285970b2c015814d14be0bac23b80010afe168c828885d0d722fc458d8ecb1b461ff4b3b85ab123e175c27688e89b470b2c0a6802b14be0bac2bf812f08ee14b481b42cb829a297c175802b08ee0004096831b047e1ae46d187410542097412f8ca1181206cc16585d69b47351c42e802905d611dc2b4884310fe2d5c5ae8ecb197e430c3fe85ab0bae13b4604851311d2239c12f892125ee1d6c650874703663a7c0a284cf09a636626a3c2eb0052169c8518dd11812))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5342ba884312de39044f18d051d463cdc5528b5d0b8a1724164809f180d390606486f312de466c39e8de185ea1aca5c5c07f15b217ac0788d1a829b0004064814d011205540c68d051d462a945ae920b298a2e2c44187f30fce351e3ca940119fb520c66ec5890b892e2e00080c9029a02240aa818d1d462d74a628d05154a482c015883b16ca17142e4858909fa520c6f5879521ba58ca5b2c4570aee3e347ae952d026e0a541e2835b2aea31647479274926330fc22b8c59223605dc1e380e306022f646ba879d2aba126218dc0c9244e0c6a34accdd097117fe2938ec5074e2f64199879c86370004064831b108600ac2bc888310fe1fcc926906f15b203c490245ed98b2375422983d12ba515e6421857516aa2d7c79b8cab19f217242e2858d0b12348c24f84a307ea0ff4493965d01e20c7e40d831e879b341c75f431b8192489c0a64295826e492a0efc53108ae41ac7b9414d80565492064c1df0056032423b82eb2192077c014802b019211dc14a82eb029a00042bc87fd0bfe217449983cd16aa2d5c5ae8f37195638dc7658cbf17e20c6c4218695036601b465091171c6618bc72c80bf1fc254a457b85ed003e20dc60f46958ffa24cc5aa8cab10862d5c71b8ba11d962d4c6f28b5f136e3cdc42e81451a4a57f400889311472101c34a83ad091613e41fa8c3d064d24c69038fc90da11a564d28407075a52ac21586a90c0e0d522ffc001005603240ef8477052a15e43fe82eb0b4e05c434a8b5d197e2fc40968d468af303240ef82eb005611dc296912e879b00ac06481df08ee0a54014800101da04bc5b2812c83bf03240ef8f2b029a00042bc83cd0ffa33f21e6c57903be03240a6802b000246349498f312d5225943ab92791bc230cc7068e4108da04bc5c580a50bfe24c44ae88cd11d60f32498c931269e1032720ce41154a2a9c6688cbf02ce5a2a720c85d0b8a1724952858b0b0e37aca5790dd21b620cc5ae95eb197e1d1c9594b8b80563cc47068965252611b409783a7074a2e2c718879d120e257c41190e29c6323343ed89609c1b25948ae8bfa9bc321744408b5d197e36ae76087648be752044ae45798002077c0a685f30ffa36ac42e888116be2d7467c8cbf23da15e26d5c0010be61ff401580c918a60b940a68461111a43fc096835b04023cb42768c7f06760e722f9c1df289d15e606485788b4723aca0645798e8215e20efc0c9029a00ac00081df0ffa168c35c82ed052a4144230884312662d545af8b571e6e33e471b8ecb153217cc2858ba11612170461e85871bd6381c51a8b791b56020ca4f4dab864e38441fa4da790865b94b138fe69ab721746f58641138a2bdc302862f2cda00640478c151a6b011421745f3805603242d186b905da4144421800103be0a543fe846112662d54655814d18a634d48c78b571d962d7c67c8a99161238dc42e8d3723c6381c55a8af7172e1814317966d003217cc3c888649a6b1ae439e959f1a4a0984a5a45a38002077c3fe814d0b4633f62858f2c974301dc8414b11899e2f4a2d1c1df00021ff4064814d0056168c446893316be2d7467c8cbf23dd2c2644f84ff17f12a662799614811f010400c808e8b470004097968f0259077e0648b110002077c42e814d0b46210c43f8b5f16ba33e465f8a990eca34dc2e482a582ce0a9254cc0010b46077c064885d108621fc5af8cf91bc204b454c927903b2488254cc757025a0b949a19503058e349439b81d70539168e00081df0192053401580e70b461fcc3f3831b0e422fc458c8b23163a32ac67c8cd1097234dc81b85c8945b11b48dd81b28b472174499910116be2d743a38cf9197e34dc2e48765054b52bc90341df819200ac23081df052b1ae41768e0d047e026487f41df800203240a6802b0b7244b442181df052a0a943908bf116322c8c58e8cab19f2334449584b90b92171486e84f109fa15246f542a5825a0b7c6e88ca104ba489214ac843019205c401580012bf25a3c3a2812d05be0b5c6e8825d1941077e01580c908c222342988b088193000414a80c90ffa24cc0ef8029052a02246d540c980020a540ef802901120324177802b0a5a262485f815710ba06347518b5d10fe210c39d82a4852b077c014802b0192095400087fd05860a5417789f916be377c75f81010b4527e6177888312ee210c85f46959102220c4298843168d095622f85a70a5a26244fc41df852a053400081df0ffa1a5412a88f196be24ca12acddf19f209548f1469581924b8c00081df0ffa0a540a68695011234642858425107620bc2e48e6903822a8c55280ef11e11a5600081df0ffa053434a97371086220c5aa8b5f1e6e377c67c83f92e4617142e48545152e13cc2cc46958002077c3fe8295029a2e845168b5516be2d5c6558ddf19f238dc718818d0b8a172409e84f3153216642a48545100e493431786070d2a307c417881e945b00044fa813d1c6218245164ba1852a03ec077800103be1ff40a6807315b2060c713840715322ab44fa8b5516be2d4c5ab8cab19f2379471b85c50b9213cc2cc8549100e2e84417918f0da217cc65ac6050c512e86000924d224e404c60f48079076201a4fac8811106531442c883b183d077e0a680c9052a077c95586cd80021b345528d370b8a17246f0858b09fa52bc6f5864104aa3a8c5ae89a70fe6) (ReplayFast.packedGroup 6 0x7ac3a686051501206e3c88843237a24ac193881b07e9041e51a8a55108643741e18e3307f20fd473e8107125e1ec41934e41800200ac064814d0546382435c95ff228e0bfc13c85850e5e25bc42991150d1509e642185750b8a2a8454f8aa5195635f466894c510fe220c86e963b10a621643f98b930f2a296451c82790e9a39c473e81c5125650ac1a7c24f120909e613c814510e60afc1608011049a079c60a427999563cdc4218461036e328405f85ed09360d3c1278905078624ac13c83f8869f0d3c15f810702c23052704c2a3108615d400080c90e963824afc8c110fe61f9caf58b2310aa33e467e87949c130534064874b0546210c2ba802b1c8204b47044e419f361c8458c8b23195633e449785c50b92128c2c685891a453826015814d05e23b848184be1825a2032478d58926b9074609786b908da074404c952c901b1ae417c88b28547053415180c90b1e20340648165025e00ac2368001081a3d741d4833714de32fc60886b90e7625ec7d78e2a901b053400082a310ba03242c7816501ce04bc015846d101a171454f8aa519c6334419b887f075251c2406c14d00022174064858f0aee1594366874b21d23b4c90b95ea8d9b1ae439e82f9054206f40dc80df1fe50a8e0a6812f005611b4704903517f612649408d752a6a0cb4236903517f64c8c65082a283a358d46a78872829b03240a686cd03a2203467c8e811dcd203600087fd11e1074606486cd0b1e00040a681d10112142c5c5802f18b5074606486cd101a4c1404f81d1005d203600080c90d9a05343fe880d005e3f347518b5d1265203606486cd0b1e054c000814d005615dc2b28571101a2d7c6ef89b719f24ddc7e6855d24b2378c6f580c5147e10b4213885b06a9203600086cd20da0532366ce41029a0324366880d16be377c67c94151f2203f40788be0901b1b347208001029a1ff406495b91102220c406815510b249344358f91154a341492a8ad903191b3672086cd000205343fe80c90ada15847408b5f2b722204441880d2af2055442c818b10d634146f58aa524b13a062b0856d1bbe33e492c8deb0c82435c8e68ad89c831b34000814d0ffa03240178e411ccf02242859113031e269c7348c5b13ca2b2c5c38233196618bc4738e6d0f96459a720c6cd029a0324017802b08ae00043fe952d06b602740aa818b1d462d74440885919ca220c406911b0f3e2142672c52522691b36000814d0ffa03245c586cd0aea210cb8e888301fa03c45af8ddf19f23e445f0cd2d00e6435a5c5c7fd0112142c4d38acb16be2e1c88f862f1102220c5fc88e7187a1b9c3e5882f123e2c2448e886b084a5c6ca4449a78a16377c73b8cf9031a088415894e68d9b00040a680c90d9a074404f919b2e3a341441d882f154a2e2a0e8c0c902aa00040a687fd03a2220c5af8b5316ae33e46f28ecb24b217142e4858909fe269c3c988550816459c75049a7819200040a687fd11062d7c67c92590b8a16242e484ff1c0e2e5c5aa8cab1716241440341d181920554000814d0ffa00ac41d882f134e16342c48b8b15422a8c5528ecb1a0a33440c6888113ea01fc42c811110d61e546f58a39113e13fc19289cd265a07425c5c0c902aa00040a687fd1f222b4443588590c0e22045af8b53282a379495a86a8934f0004417883b029a1ff406481550b8a344c68d8a9f15462a94039807f1afa3b2c6688de31102030c42c82bf11bf1d3432b48778ffa1d2c43b91012bf23e4442a8859107621aa43bc7fd15462a945538ecb19a232fc44088830eca1d8c41d882f11bd1b36015814d000203242bb813707ba1cf417a8e3f03b20f9622b952d08220cbc88d43dd8ffa1d2c5f091012bf213cc42a885910760c6ea008794829b03240a6858f02a60004366831b260a171468980fd01e22a7c55280731716101c6718cd10c7658ec4418881107e5a9218dc0010192053436688770b1e054c966856107ba02240c689e11a0a3a8c6718aa516ba18ec2e3831b1106220442d95a887bb0004064814d0d9a21dcb5492930b1e054c242802b0a6221741f28fcd13c2338c79083dc87cb000442e80c902a655e41f28e9310fd21de2c781530aea17146898a9f154a2e2c6718cd12a8a18ecb1d46cd819205342c78153000200ac42e86cd005e4c147e689e11a0a3a8c6718aa516ba0cdc21785c7126621fc29f84c5093a57c469146cd819205342c78153000221dc36693050b8a344c54f807300fe338cae78de290ef0534000885d0192163c0a98877011235840c68d051d462a945ae85c72be221fa43bc5710aca0534000885d0192163c0a9802b10ee06344f08d0519c62a9421785c7098a348a43bc02b0a6215dc09b806d10ee1bcc17a873d1c7e091c15081d72c7d21de2b885650aee053400080c9134e2c8c5af8877110621fc3f9910f0ec6473c3b249a780fe01cc064814d0b1e054c0158ddf136e33e40c594551bc6348c26280c5084d21de49180c91dfa248c03f80730aee03242c781530002378c06289a710ee10b46728764934f163c0a989a728021d94b518b23098a4b120a6c14d2cfd0c6e2b0856d01121fcc3f390dd2c761e546f594af2416316c55280fd1a0a17ac0c6414d800203240a6857510860c6c04481551a2606342c685891a0a3a8c5528b5d0b92531444184fd2c0d0c6e18d80010192)) (q (ReplayFast.packedGroup 6 0x13b42968baf010e0d9a1bcc02b05d6029a083c001231a0de40a2817502e605c45c686b9215e021c083818d19720a9a35cc6b91c8d0de62dc918d06f215dc35c8bf1164633e4a748457254e47ac3c046b9a31a2efc5ad860f800246342bb872119161724a9d84c317a6151c2a48bf116322c749c28c0119565c1c668828b097224a400d93ef0dba27dc0e94379a31a00040158e47281e59ac19ec507010e041c1538aa3154a32cc6828cd1044638bc0c6818f2a8653149f7801b0296101a153c50729d2171c2b2857117a613341108a091966334458d827990fe248c3b24107810e041c5528aa71a0a32fc0c681d18d461d8a083c0870a0e53a42e385650ae22f4c66784cd0d46362411040c98a0e021ca74822304fa063a015c00100560324083802904f20a9c19e81d106f2183c23b83032191183e42e81650ffa02241c28e4f13c227947518ce3196638dc7658b5d0ee639644d79509107e1e545798b6f2082381c4658505044612bc47245d39c0e1e5430787d323410de615392ab03a3000419e80c903a21ff44ab41d1820e0a9c4b5802b0a5a0de40e884770bb10cf6083802b08be174c35c802b020e0a9c06480010e960cf46088b1b1d961004429910688031ff491984ed080230222e9c02b020e0a9c0e8893a88770bec5d644018802239a19ec2a7020e00a4015845f2dea0cf47c342a784f2041c064802b0002210c1538477116e10ec42e85d3060625dc70e897708ee167c60496ba916f041c01582a708ee22dc35cc6b9060622cc87f8099155f05bc0dd48b7820e00a445b80010ffa0a9c13c8843019200ac6088b19163a30046558cd109d221e45d085a9155e2cb42bf8721237a47c495b8bbb982a4932596c107005624fa557c85910aa1ff46088b1b1d961d2c2768c0906fe4cb44748c3d0a76227c9da8deb118a288a49fc2f7206522de083802b10ed0a9e13c8843020e00a4064800101120a9c0a9838513c627847518c011e6e37945ae89af10ba1fcc3f3840b116e027c2bf9195155d22de13c80010192041c0148089054e0e144f08ce302a6210c49f885d1d462d744d7802b0a5a22dc4bb89e519660bec2ed87730052161464e863b085e126c86e8deb03d21314110493f8ffa43b245bc93f054f000413c81070052022406488430056117c2d488b7226e027c2bf818f13c63cdc1fc83fd07520c440148089031e3a8c5ae902b10fe2eec429820f054e375245bc5a908be00a404488b70ffa3e72568cd75213509e6083802b08d609e40978ad1179a33c44854ad184f20004568885d0192041c015843b02ca04bc28a8b2d12ee0c0c8604b2d8ffa1d2c7cd9677163a2c6c41d882f15d23b2c20586ad0c0e195a28ac85d08760594235852d0a2a3e743a58f9b0b0a3274591832b136e31d41d4839f068610c2568c279025e041c015846b223a3db213cc107005600040648029011209e41c28ea316ba41b44f08ce302a611ac7ce8585193a0cdc19590f8927f00040648107005202241c28ea316ba341458e81530ec61d943a48719165a39c4aa287f321ba443c8474279820e00a404480c9005609e40178155030e341458e8c1112771cec4c190e127fd09e6083802b08d6074413c80c9013e00040aa8107005202240c389e51d9638dc659802b0b5225dc7ce93ff0ffa447c2768e332326439447448778a5a1ee213cc107005611ac89b81d18192041c9138028829b00a427c850514ea403a083c0c900020534083827903a21b3435c873b10ee0be47d148778d9a15cc4b493a50a1617245518ecb2e591b363fe874b0ec657e48808b23107e33e49da926083a3000408387fd029a0324015846d025e07440b2858f10ba22045af89b725420cda0e8c14d00561b340e8480daa5a02640b796348d9b00ac0a6812f08da40d436680c92a5a02640b781b306125cbc83546cd829a04bc015846d0002041c3fe80c9081a0ea436681650b1e217474a46cd829a00ac23682791eba1d040978cf10002041c3fe80c917c24c8c439874b194206cc1788d21113224f449d893f287509e60008107029a032401582790aea210c43b86b90d9a118468c82ff20f91b360008279020e1ff4421888316a637945af8cf9136e2d5479b8575019200ac0b2858f10ba366431d87731532170427f8deb147e2b4474086070c120d5213cc001020e1ff406486cd04f24a1cb344279829a09e401581d08d9b053413c812f005611b406486cd101909e608380c9000209e443b481b849e598c057828887bb11b4276850b18a60bc48188009065a075cb2142798002041c1ee80c8820f09e44b28107082d0a8eab5914a820f0324083858f0e963ea4083800101920a8cb46814d0e9609e44b2885d0b1e158440d90e92bd63b4c3f388332b51206e3a0812d05e23d2213cc001020e2174151882b0191041eb3f802b029a118400082a30aea210c70486b9228e041c07690ff032206841ad82791f62172213ccaa1154a3cdc66883f910fe0ea4429844e820f00041518843020e2a946688e4110fd041e06480010056053415188431c121ae4aff914705fe09e42c4858d0aea11842e48cfd09fa2b545bc8deb0c8228d4720887f16aa2d4c5ab8c011e6e32ac6f28e371036041c0db814510e6102c0088e7d1d0247c47004e818d5252ac32a410780da328405f810690371e4c463881b1cfa) (q (ReplayFast.packedGroup 6 0x2d9685a848113b300ac05986b50dea0b942988c8d1fc643fc9d048eda7121aaa2cac52d1179041e083802b26e101764b7802b0e7a01722bcc45b025e00ac8d7456b88b604bc01586b105f246945ee41df8aea210c8c0413594a60f0a083c1350af21194083897d0b524a4c79885d9276630fc4769140820f00040838135005215e46088b1d19a22c8c73b8b1919563004343874b0e4215ac421857f23e246f449781df27e224a498793b5080e2d9c0f380751c9a086a2b5c02b026a15e44ec812f0d0e1c8400081070052304458e8cd11646268c73b8ddf163232ac600874b0d6a5b54a62954327de2aac4358b610422461481f8deb0ad6093cb318289038a070464b81130a92056c9b2421195362c8c4d18b1918021194014806d00ea02040db8407028a093415f82bb29621654108856b051127662968efe8d0f119401586b505ee25348d18bdc8af3041c09a8029032e077e09a8876832f021c8374135820e00ac0ef86b5026a065c2b9857918220c245918cf929d2172423088b309da547487f45798002065c09a81df020e15e4b3f874b261e2154b6c4579805602c437a86b5235a56920cbc1350056077c35a8107000204bc0cb845b061245ac8d181bc826b041c0ef874b000215e46088b23163a33e45748cd1026a482c34394e927e25b542b685611bd64ed49f6886a8d0f04b401586b5016611840db814502d65c4c32287370c061a1c32686a6826b077c2bc81350a0e041c6088b2319f245fc2c28f63052b2c746688b2319f200ac00094c52a8650849f7413588b604b401586b5016658d414a927502d621cc1e29713065a04d401e4579825a00ac35a86f501620bc48d681b483bf041c30681de87af085c2e441df83be00040838c111646377c1eb967f093f15d461243d783be041c837808700da48140768457052a572a0efc1070e96077c8cd8d05163a3e6cb3f41dfacfe077c083874b00020f5c6cf876287af041c3a58e49020e077c421857502aa17242e2858d0b12348c24f90010002077c08385750b9217142c685891a46127c251874b0af2531407883d716321d8a1ebc8431e6e32ac1fa83d7124d077e08381df186624ee3a5800112762764af5874b1c922d926c4c0c70d4d2d9600088550e96366449d85c52a7616247038b6493b300043a581551b3215942b894011bd63624b1489d916be2d4c6ef8de50316063479e8013018e04526ccc58d09de3b4a6c4c00110aa24ec3a5940116cb3714afc493b82aa1d2c000883b105e24ec5b28d8910d6307c1af8ad3153e2a946f28d051e7a4ad40c54d8980021fa48804b65800224ec41d874b276a39241afd5db0b8a54ec1af493b905e20ec3a589230aca15c43b08b23163a33e466895db27bd239639788b78ea625bc3c1478185d2511a307c02b0d624cca153c57729d22a946828780820f00ac083937083b700ac0ed4107854e3824153802900020b0c08388530c1e1ae6421887f2bd62d7c5ae87471bbe32fc92a8e2f199e4e8a307c2a700520004161860f0d722fc45918b1d1bbe1e0666887808d7311642d3802b2a665a1c20ec41d06b9183e22c802922f60b842918baf04be5cca153c10710a6000401582a70c1e1ad48c68c3f108617d443f915716ba5c146cc460f80020a9c083885300563624307918d116e15d442188e510fe2d7c67c85c92a761714277854517a50a9e153817100564792153c10710a600048c686b9187e0a9caba928116ca04dc2768a4e854f141c04382a715462a945538cb319a232fc1108881298a1d8c3b286e52d562dea083c93b020e38262328378820f041c000893b058600a47048d078afe2fc46838c249c1324ec0008107058625c41708bad1b3e1d8c3b287450e2a38064b892e904de2eba6cfcb23163a377c668836b125124ee083893b1b1236642b98d9f154e32fc5f8918c9b3f05c401586b529d2171405984610b0a47ac87f81b69b3336240b8802b0d6a567ca42806d1ea246342ba96610e6e4e4a6c4c001231a15d44218c2513c634147518cab154a2c745ae87630eca531443f88830e8e1c6442c8af728c2307c3d18926984b210c92a8e2f199e34b460a8407184a2e4c6c492070e8e57acafc876310aa493458c89050f4e3cdc6cf4d8999a61d9458c8b1d19563344497887f0f464932667c07b01fa063a612ca15182a101c90387472bd657e43b1924d16321e8c6558926942b30943b2493b820e00ac49d85b90c1e0b4635a817101620b42307ca15231a1c8442185730202183c89d8aa12e2a13bc5274a15a31a00ac37a8a150e42210c2b98001005604048558b2d177e278c6828ea3180232ac5528b5d051e172425081ce977f49540c581512ad12cb600a801721220a3a50ac1712b49255e6008f37050a0fcc2a58a14927700ac37a810700020d9c8c685b9116e122447283a925ae375478d8173016a003c0eb91f926812396421857512760dac4f18d051d463cdc5528b5d11c924ee421857516d624a45aa8b5f1e6e32ac67c83f52a7617242e2831709de2f4c2a4892b124e1c644554929a7e253149f748e587ea17241c08882916f0b7437a8d1d0a622ef43ab8b3e86cf0b7401586b5016204b40b881b4820f000408380290586169c22c837906ce2fc45918b1d1bbe33447ce8781810e5314b6a95431c5e063c09e8c1e86cf11642d3802922f6) (ReplayFast.packedGroup 6 0x5140b4874b1f2a1d82393c7150eca2c745748cd10e4d1e8622b83c71d8a14521f2c3e500561ad4319860300021a3438a876516462c746ef8ae919a21e8442e81571e0a38bc685887f0d52004c49dc0c72a611e8622b8cf12876018ca964727800202fc369885d02ae17b435446d3801a54b228ac4572ac10f9601586330d6a180c346871507ca1d2c28a86d300c605e4a9646d38e2a00042d186d302ae1e842e8c1570e4e031c93845158e2a000405f8515028a05cc42e893a8a2b02fc38a80010ba214540ab893b8e4e1e863548de528691c9e6e185ed800201744408b4910fd0f960008761163a2ba42f68721236e14941f2472190ba055c35645a38b4650ea369c85d0b4635e22f6c0010bda051407086ad10ba115c20645ed80021b4c0aa86ad10ba145622b85150bd91b4e2e886ad02ae115c2dc8fca8ba3217422b8f5e8b4714948db45158656048a21bc14521d909ae0f08e3e820f004c08a405d80564dc402e935b020e000442e85a3086e09ac083805d000221742d185d106f205940148bf1163a2ba43a586ab1646268c5f98cd1136e39dc6ef8b191956300439085152c8e1b4c49994c514b2031c1e0811308560704009837b04451456097805d06f2041c28a80008ba310dc23845a38002041c135885d00ba00ac051959108e2210c43f85d10e8a1cdc02e826b020e028c700448380f601bc893437d80564a5c346426ba89e0004083805d005209ac241837d10ba210c43f95eb16be2d743a48ddf197e431c638448390862fc421b857f1632216c6008f37195636e21bec05d020e000417090c309063c4a135c10700ba00a4135815306fa0c1c39093a921a90df6135800100ba00a40838727026e017423595231f3909ae000805d020e09ac5f88b1d19a21e3402e85ab054b11ac7ce426b80ba16ac000810712e200a417092e9026e435428b80870f1a385c5af814523ed0176135875104d6017401586b512de1bbc9b7426b820e000442e802b04d60a940b2858f0e96304487495eb16462c743d089a3136e2ba484b9017085a10bc35681e719461f1c6dd42a584d60004083805d10ba0a941be8573086e5aa43ab92790b4653a45528aa719a232fc86d96d527e22caa2d1c02b1e62168c4b281071c1a56c22d1c9650b4510de4218cc886fb0a941358001020e017442e843712ca4a4cb54875724f20df47608765163a3344440887f2daa1fd4428880b0f3a2396466940c86fb5aa493c87571e6200ac35a80b308da38341be443780561ad42bb8bf1164633e4a7485c9016611b4276837da37658d2152c26b0002041c02e885d0056564416f82a51866077c42185750b16161c43f95eb16be2d743a38cf9197e4a949638764854b0174096826b020e00ac2368507054a5aa43a08e3f26be0782152c00100560a543b187650e8e1c643688af728422a946688933053353145bd426b820e0174073826b05321d2c724914a85330174073802b0d6a041c5b2800084d7017401580b101ce0004083885d0d6a04b417881b517ba1204b6489d880bb041c015826b05320a943589147060a041c135829900ba0a962c7874b182241bc7698b23042a268c80b429984d6041c00082990b1e21740ab919b13c2338c2178ea316ba3414552945512660dec5ed429985320a94619429980561ac44b78298854b0004083826b0b1e21740ef81570e9624ec15293051a26390400980c51a690a962c785650ae209e4a2a8d3f154a248caa942799a46131426392b084d7041c0ab82a504f209ac1be92cd0ae604042c38f0513c634146008aa5163a46cc2e48763295e300a1bec37d186509ae1be96a924f21d5c9498965054a09e4083802b0dea30cc2b981011e0a341455285c909da2edc6768df7119a1cd44af879d04d6208c389437d854a09e4000810702ae21740158575108621fc5af8ddf19f23c14612818d0b9203b408086f500da13b416e921b20210a9601586b111c909e6152873506fa041c21b8278854b0df408382a5289610de2bb8bf11b3e2c6452782172da10a96619827986fa0004083815710ba09e428380871bba38240c6427986fa041c0ab8279086e3c1468d8d050b0e2a9458e85c9054a1d92601c7470da110de00081071b3e01bc03d815710ba00ac60180c5018e39042c3843716be2d4c4db8cf91bca10ac2e486a90d5652bc37087d3259110de0838157000221740158933298a21fc41d8b350f8e1f1421584370d51390668685c49b3f055c4f38ddd1a12344c68584c30e8e161c9634279800221746cf8f051a0a3a8c58e8b5d04f1367e000885d1b3e15c42b281571c82300c00280c5018e0cdc215858b14ea28f41aa87c70fa6391e4998aeb95d61aa2720c02b000201ec9fc8e099a163a8c49184329b3f29bc6718cbf16a609e2601cde3022a01bc4ee929086fb300c39b837d0e69300e6cf944b06fb38242bb87210002041c0ab885d06fa1d1c7208f051a36278c2c58a4f1806300427d80032d4e0a2a720c10702ae000442e837d0e8e03ec87d8c038aee1c842c58587149e13ec6018e072e122e5cb2390b32dfd38262bb8001020e055c42e8e090b16161c5278d2309425b44b814e099a26346c00980ef1a6b00ac2e28d13153e55a46718d349b3f04dc9cd4d99813e15dc98248e58dde2392636c0b318d933a60f29160992f00ac35a8ce92b3d)))) (q (q (ReplayFast.packedGroup 6 0x2c745ae86a90eca24cc43f88110fca1fc44e4470f80021b4c24185ab02ae21740158e2f1e0a4fe41378b1d15d2334441786a884df1d1c3a2846b0eca4cf438a82e104de2d12241c1570002217402e802b0a16120c3878747122a2c8c5af8b870eca24cc43f87e50fe21f841388b751ce21b54613491589061c3c3a3805d0a16055c000885d0056377c73b89b719f238bc782927f29ce17249fc8587122a2aec6968617018a1f4c215491593fa37ac25396e68e1f055c000885d0ec657ac6848b23163a01ec0378ddf15d23c1449d86aa89070174285815700022174015870f122a1d94241887f16be377c67c8e2f1e0a1724063828327f2378a241c00100ba24543b2850b1022120c6828ea3154a2d742e4893312461f943f888508907055c782818d018e120a48ac00110ba2c8c58e8ddf19a22452387c00100ba1b4c3a3850b02ae21740bf86a90fca1fc45768ae71bca377c73b8cf91d962d4c58b8f0524fe539c2e4887f0eca0a0c2c383e51aae129c25496e72332309a369d37f0e410d6622b85b923d600ac369835d001e492c1968359254d038e000805d0056038c42e81570e1a1f943f885790fba2bb45918b5f10fe1744355837d0e8e09c473887650e361c3cb5645d18d221d8a1bec0010052017442e85790fba2d7c43f8b8716462bb438687f10fca055c01586ab0e8e1f841388b751ce21d9438a871b0e321b541be8c2709da54f2138cabb10d6185c409804700a60634138842a8af30174000870d0fe21f9442e857912aa1d1c2e889c116be21fc40889c990a25aac60f49c180ba000438687f10fca055c42e802b1bbe26dc782818d27f2031cab48045085636bc40e880f1e192556000885d0e422bb46f28ddf16a62456782882f818e17b2416c7dd15da000442e81570d561d1c014805d16be21fc591870d0fe21f940158d1d0b0a49e42db8bc5068610bc5378ce31d462a7c782818d27f20f94023933d0e8236a23f0c05d005649fc2c58a9f19c6013421688131b751f76000885d005201740158cf924fe1c060ab8ddf136e3c14380818c8e1b055c000885d005201740158d6112662d7c6ef89b719f23c1493f80130e0215e40639569008a10ac6d7881d1e1a44ac95a47018026011cab48095018a27042158a3b1b25038e0158d1d24964a9c0b981752ac90306000802b0c06030432680e30e021ad4386874b0ec62c7457486a50d4e21740a2845b036e3d4404d80e9238a113c2da87e106d91eb642e87278b1e5762386c70100ba000407187ff01821934301870d0a1a1c9c42e888116be2d4c5ab8b5d19f237947658cbf0d4a23a43a387350e6f11c41bc47359d0a53a493f87650b0e12a47aa472781821c0401586b508b605c40db8f510b7203a46ea470d80561ad402e80010ffe02c41729453036a21740a28aeb11011c06393800100ba180c060864d01c61ffc0bf86398b721c1c387870d12c61f74b08417f90ba055c72340e3818200ac0bf86b5016658d403180e3001e18de015870126bd05fe0bf8727018219343018001005618e431b885d02ae1aa45768de51bbe2c5c7178f05031a1d8c3b2801300da1d1c38a933d1c56378c31a89148c6f115c39380c1005618dc1ae817326991c9e060864d0c061d2c0aa8de7182118e6015863902fe030432686030002017431b885d02ae1aa45768de51bbe39dc4db8b53162e38bc782818d12661d8c3b280130fca1d1c99e8de3018a10ac19b834309960d5451e8a41139e27fc36b96e709da142c2358c448c6f115c67892a700c6038c007832d06b310fc1d0417f81821934301802b1a3a0d6435a846d2c6a05f40de814500c6038c3a582f10d4e05fcb89895523690d6631b8603018219342bc8457206a33c424c92a706b2018c416463781821934301802b0e9605543538aed1bca377c58b919b031a062ca188013005e4b744e489dd012a00140834579800200a402e802b10ba055c3548aed1bca377c4db8cf916a63c140c6927f126621fc00987e50fe20f9442888130856011404a8355147627021f2c05d24fe00044178d370f2a381ca00811589fe1722060c3e5018204542bc46199cda232a2bcc05d00021ffc01586890d1618d431b8715288a15e208ac11501820f94000805d010e1ffc286868b0e2a5bbc66987651a161cd441d8b23163a05444178e77195a3344110838f2daa1344b3c411581820f9402e80290a12045401580b10052000434485f70c6a4e849c08578822b000401480c100ba00ac344868b0c6a18dc08a8c350f361cd44c686ff0e063b2208ac05d07ca00a428480010ffe02fc30c885d1ac224ccaec807d00e22d7c2c58587182a389c6ef8cf90c82478c4ea8f050ade045230cc3e501821a2c38a86030e4e1862060c02b0c661a3400083e500561ad402e87ff0e2a1cdc043850d20e61d946698d0b01822c8c58e81511cee32b466882230722220400d87ad177520b63ee861c8e4f1d2c0aa8c230e4e2c8c58e8ddf15d236240c5473780ba00a4284873718fa1cd2064c0c908b118660b986188e4f1d2c0aa946f18463884591807d1bbe062c8cd8de28c330f1c0068dfb08a90f961f28603000200ac344868b0bee18d431b8727001e30d430c80630e6e1cd4b1a86ff0e0a1c0c41683a90792055c5f88b231bbe26dc8cd83370b0a5842393c71500021b4c42e87272c6a) (ReplayFast.packedGroup 6 0x1ffc5c6803f026e03b40648881155257645af8b5700fa377c6568cf91d96062c2e4814b0ac615bc6968c151bd628dc2678339105d032602e80c1005214240008013025e1ffc076885510b203243a386a3031627946828ea31d962a945ae8e850b92247444188110f522382064c0290002216442a805d018214243ff87631da62c8c4858eec8183004c09780ed240a03040148013025e04dc076800100ba00ac017885d02ae3c143698d051d461c3c58e8b5d0e8e4fac499887f1ce21f943f882708183004c09780ed240a0004009812f171a00fc076805d005600bc42e81571e0a120c4f08d051d4615e43868ce31bca2a9458e8b5d0fca1fc493f887f07ca174442886ab10261d1c55e842a805f2e3401580a106b6115c0ba8ec508ae375c944844a8027000402e801310a6030401780c901c600a43a581650026214c02e8763163a2ba4356870f005602cc35a82118c063c92071c02f08d6004c00080c90052214c02e802b0e6e09bc36981571a0a3a8c3878b1d16ba1d1c38c40c98026214c000805d019203063ff90e9005e00a402e850d00021ffc00988530e6e021ca8d88811b5a1d1c5af8b570296054473b8ecb0442088c47384d526e500be00988530002017401780e30ffe14244408b5f16ae2d7467c8ecb197e08448b180c1220223a43a38734818300ac35a93a1005617dc0604211802600ac01786b508b64c8c2068f51088a06da071c02f0026017407182110e96163c11b850b1da508de1088001002600bc071802b0d6a11b405981bd05e228ac1a183a509da4e02108c02f0c6d038e01586b5016658d42248873065a59ba017c01310a6000402e802f0ffe142444095d916be2d5c5ae89b719f23b2c65f85c90a7a038c108815710ea358403e80710eca23a413f89211275038e3a5943101c5084629e800100ba004c42987ff11022d5c7658359010e045c48a88e8805f08443a5802e8423004c00080c902ae214c02e802b090615e438687dd0fca1fc45768b2316be2e1c43f85d1105a1aac1be874710461f84138841316ea39c43eb87db0eca1c5438d86d5184e36a427690ac8247115c015832f024631d41ae92ce8193115c009802b082210347b08f752a5a0cac1978441088a0f141ae951d0f3a12643ec84db00d5030601586b50c85004e064874b0056004c35a800100ba08dc014847118222c8c58e8b1b1cee334476580c10ffe1434a8d96d506fe57e4474885d10aa1ea4343885127de4ed48e3821116ea0a5681f86188183017411b8029002600ac35a80c101663c9211bc0c90e96004c000805d046e30442858ed3163a2c6c2c78cd11d961eb43ff951b052a5b545fb95f910aa1ea442847ad80561ad440642378192000402e82370ffe14243d68013005602c435a845b036e05ac43997130c8745549af4237802600ac05880c90e961ad4060800100ba11b4b1a8145046e163c3b18ed316462c7427689b719a24bba11bc02b0d6a02c423681bd2c6a05ac43997130c860cb411b803c8193004c39b80c90026000402e86370ffe255442e951b11021d1c5af8b5716ba33e47658cbf0e6a2fda4aac01300561ad422d81710b7206dc6ea83c71ea118de01586b5016658d469285f70c6e1a22064c02b00261ad406080b120c64e82009c0c90e9605540098e8912a9004e064874b139200046088b1d15d22c8c6ef802f08d605549028d09233638bc0098de3018e1aac42e95331c46302462249c981921d2c4aac029005f00040aa805d240a1d8c0178b23163a33e40718ae919a22704a628ad5256a53cc42c89c912a924c6498943a81c700040aa805d1bbe33e48cd818d031600bc4e08abf0ec6481c58e8cd101c653144eac7e513931fc43ca40e3800200ac87580e310b2011c30b49c1a4b2500408a810692ab00043b18795163a20ec6de4107a802337470340e380022ba466886a713ea031c4ed81068193000402e80e30ffe032442e8157126636b45af8b57010e01f403889b719f23b2c01488750a123a142e48587220209fc47487471d3e24ee2548d5681930004071805d0ffe0d6428685b900362c8c5af8b870ec61d9444096d5110623a43a388550daa1ea4511401b810e017428680010ffe377c73b8cad19f238bc0c6818f04460e3c0a2814b00360d0c6f180c908a50d66000805d0ffe00a4284835922021d8c769885510b22c8c4858f4a923b142474285c9099e14f42cc88cb164a2a521acc05d0052142400087ff06b22204aec8b5f16ae33e476585c90a7a239c47484cf122b12a45e9435980ba00a428480010ffe215442c835916462d7c5c38765110623a43d4891d10a10d66351800110b221543a3805d005214243ff8cf91d0a17241ac890b8002017458e8b1b19a23b2c44188e90f522042476caf7249920be1c48391099601f42cc8d2d152d204629e805d10a2247c2b88b1111c10d666ef818d031601f4038933d2db5038e000805d0056038c1ac885d02ae120c23586d30e1e1d1c1378d051d462c745ae87198eca24cc43f87e50fe209c473893eb0e3225ac7bc426f8da61c3c3a38001090616ac235815700ba00ac7178f0527f209bc58e8cd112661f943f88dbb2a3e53145e6890a8e1f055c000885d00ba44043b195eb1a121fc45918b1d00f6377c57488ed1e091b4e0ab800110ba017436987470e1e27846828ea31bca)) (q (ReplayFast.packedGroup 6 0x5fc10382710252047487f887306b603047c042718056033435a8461007a0484059817f2cb605acb8981450e96304458e8ae90d12193482f86a6840f004c02e8573230505fe000805d18222c746688b2319f21d2c01586b5002604b434381b7230649640a295b90ada15846f593b519c104860668461007a1d2c009800100ba00ac0148d6b05e215cc3b18b23163a33e46688f912b724ed444095eb0fca20cc43540fd9b921aaa066c03d019a1d2c13740cd807a183401e874b0ec600f40aa874b00520004009805d00562c8c58e8ddf13462ba4668925503160634adc80fd2ad2011c02195cd0d5a0aec2c4924d00cf361412c403d807a004c000805d00ce0334090850b02fe15cc8c185c90e8e2a945538cd1197e437a0bfc03d00ba019c090850b0002033442e8013005602cc35a812d2b3e34942fb968510fe2d7c67c85c922b609c2090c47706f10336015806701661ad401e805d08c205c405381b70252047487f81a506b6375c22980c190de450a033c03d0026019c08080cd0026019c0808001007a030402e40cd84de3c143a38d05058e2c749f540c184de1d1c06082c30a1615cc94d85c900f601bc5508aa5180234148d99255181903060098d070001019e0008013007a017401580c101da3c6c01f806704de21740ab8f052c121d1c4f08ea30fca1fc46718b5d21b6307c6dd8af315a605fc51e86552c4a0e6406640678056030478d80a1024200f402e835b02ea09bc3a285b905b6019c10383590df600ac33f8c3486b316e43cd886f11aa1154414896285b70b6c14882d8858f0004009805d1ce256fc752912084df0004009805d0ec62c8c58e8ddf19a2333c92a8e2f2b72305492695eb18424402060c05d007a09bc37d80c084df0004009803d00ba00ac036835d017e09bc42e81571a1206346d68d0b0e8e279475187e50fe232cc5ae95bf21b617b436b817f043601446dd426f80560d7412e806d007a0004009835900ba09bc42182c30a160b1c91d8222858f28246598d051546063c1f885c884df00ac1ae817300020174009803d0b72097405f806d04de1d1473195f91a1257ac07e87e50fe2054442a8c9e84df000402e82d705b60b840f2850b044228246598d0519a22c6c0c681d110fd030601e800106b200ac13780c110ba0ecc324867d0eae0f94163444592d624e21f2c0010d72004a1d9c02b0c0618cc7d5817e873354ac21540c1805609bc2fa85f70eae0e64324867d00020174009803d06b209843898909121e1e745ec834108be142c0604399805609bc01e83590c660df6aa0868b001a4462137c03d06b200ac137864686b30004009805d0e2a2eac1ff87650fe22c8c58e8ddf19a2333c92a8e2f177621fa137c603007a09bc7eb817f82ae000442e801300ba05fc35487e50fe22bb46f28ddf16a6333c92a8e2f21b6327a163c26112121c4a137c68d0b7218e43ec82610eae58420fcc35b17b21872060c49f0aea340201ec013005200ac68e826f0d6a0b9485a803d0ae6030407690ff032608043ab8f330aaa0b64125972f0b0a31842e281bf03f10306060800104de217401586b500264e84a51827180564d7a01ec02b04de1ad485a82e51a3a04b4acf93a10bee075c01e8399191a3184166837c84df0304000801300ba09bc0768271058d0ce601992f8858f00ac68e82dd1e3608047729279268909be060800100260174137810104e33c146828ea3163a2d743b187650e8e4122137c0c100022174009939b0e2a59943a040c186b2004c19c80010052017406080ed04fe09c413784f309fe1d8c3b287470e3644247388e07058e1f943f8886b276a20cc1d9940510fd0b1e3a38001058e2a946828cd12e56062a137c02b06b2030413f80ed00260ce41378028858f000402e802b0b92171427984ff17a6151c2a283e5276a22045548ea916aa052c0a88c01058d0f96009800100ba56e441f940484ff16e478d80c9840205d4a4d40c186b2004c19c800100ba00ac06487e50fe2030408082710ec61d943a3871b1ce24ed4435883310fe2d545af8f371bbe0ff40c78017177d09c6009835902020ce4014805d00562c645918c011bbe33e40c78bbf0b92171400a84f309fe09fc5e940c18b7200ac68e837d018209c43a28aa7046e32fcafa80e286fb0b7483a43598056118417280a6867300a42b9915b0db509be94d85c915422a9479b8d0524aa2efc00a801707e60ff4409895681930004009802900ba00ac064888116aa2d7c6008ddf19f2495488087450e8e09bc2b981010b9217140c5818f09e613fc5e981510a8e0b1eabd828484ff151c14242718b7200ac68e8029002603043a2823709da038c8ad85c881930004009805d01921d143a386a304de04040c58d051d462c745ae87652b721c6c476426f8b720004009802b1a3a0b741ff80e31faa08de16e8bbd167d038eb97825f046a0a72064c00110aa004c014802b0ec62c645918ddf24aa03242b98101031e2efc00a801712ad0326009800107fe1b6a060c013005200ac68e82dd177a006c0b98175001e48f49a081d709da0b1c96d829c80371d5ca144013802603b409792050002017400980ed025e03043ff9609171a00fc06493d915ea021c9eb84d110a6215442c9073205659e42dc801b1f261ea45c38bf70585032602e80c1005214240008013025e) (q (ReplayFast.packedGroup 6 0x174000801b0aee270464594c51f222e5c2c48905100e4ed4ade8794805f004c015802f12ee4b92017c013040e00bc3978120805f004c971805d040e142c000801b0aee17245528d0519a238bca62802f1de622043f2812c805f000400d8207054e00bc4298859086a000402e801b040e142c2bb85c9154a3344a628d051c5e0514935818b002203bc089813d0f2a1fc44fa420780261d4c01586b12649078e03a8081182903a601586b1025e116c3458e2b2e2603a420641379ea22aba053c01300560bb4053412d983e04f4a0f40ad805654cc7118c0908ae0e941cf80ad06563d4a091c8431e6e32ac1fc8927113e3842078c3270fca2e6a066c24f049a55f2062c5630ade29d200dc02b00260334078812d026e00ac00986b1018a3fc400d81230ede08f410340c580ba0314284800101e204b409b80ed0ffe0554754818b10aa21646828ea3154a2d7492c8e850b924fc42c4856d1add048e009873d00561ac497540f181e2004c39e802b0d624e2a078c013005603c4066411d85f64e62078c05d000203143ff850901e22174393811c81e30174062850900021ffc009802b03c6098c378812305f203c498692e715462a946598ecb19a22fdc473922d188e21ec44e93b517da27cc10e8221002a0752078c01305f200ac35880f12d0a21cc137c63f0369048e015801304c61bc439e812284c7004c39e802b0d621e143c182f905ea098c4b441e380ba031428480010ffe004c39e802b0d6215ac0f1815504de1bc45dc89a71b5a06348768b8710aa21644f28bf719661a2c44c87a91cda42c432b921884df0554062800100ba1ffc009873d00561ac43c2878305ea021c4b48dad031a33ec6828aa51381078e103801a818b004c01580c5019b0bec10240c580261d4406680130e7a031409681370247004c090c26324f90316066812100ba000401580130d62048c2c794e715422a7c5528cab19c63414668885d02ca10b4062863b24da5b9413782f92d26210c2ba96830fca21ac5c98b0d2cba078a137c85d07d23c12062c01300560314059846d05f22f72062c121019a3c14062855d1c5e378a091c0cd00261cf401586b117c2048c13189690f0609bc5fa890904d609c43ce95e517b23efc25b83a284d700ac00986b10bea38aa131c00100ba142c2ba85c9154a34146688ccf1c5e4954adc8bbb2271048e009873d00561ac402e826304d61e2492582710f2e17d409191590aa509c662c8c3f12c2257c48789130f3a234c24c426b80261dfc135896884df00ac00986b125e20d72135c01317c20484066873d249609bc0058177001209aa005c00b03c2313a137c05d005622e4a1d8f1f187d098e0098be10e7a04840aa84570002033402e850b00561ac43c1896904de01b41ae818d078e34147518aa516ba4964a7385c9298a16142c4857104c637ac3f287f110d509be01580130d620df2090c1210056004c171820484230b5c00496fa82430844090801305c61cf41308a0d047b000442e802b00261ac4171811d01da3c147518e7916ba44e2108c0cd00261d4c103c05d0a16004c171873d04c24cbc78d817505ae0b4c2c281e529ce2a8c14f817f996606fc10e413385c60a82090c137023b004cb9440cd8056004c378873d0d620bd401ec7510f09006e01580130de2183a009c001002600f402e87ff00361d2c066850d1822546cafc8b231636215442c8843107e33e4765886b11d2226408e896b243104768c195db24b9033600d874b002600f402e80290a124b6c066811d25b200ac05886b5025a0bc40da924310e5033600d874b019a58aa078c02b0bee04ccb4240cd80ba00f4284801b0026377c67c95db1d0a172497385890ada57cc3208deb00fa01c460a80f10bf5006e0008013007a01743ff801b0a1a0334b47812105862174a8d88810e8e2d7c5ab8b5d195a3b2c65f88e911ce4fac57b8d6716ee1e3c18b939f11950486066803d00ba006c286800100261ffc103857329d22a8c5528aa71d96334465f88e727e22204a8493eb2a09033601e805d0036143400080130ffe0ffc066885d2a3622043a38b5f16ae2d7473b89b719f23b2c65f88e911ce1d9436a8735058e08f473889cf19d6325c9168c4713f627b40a28d252456004426781d52dcd03360008013007a01743ff83ff0056033435a81711839033600d8001002600f402e87ff010e048416180cd108610da090c26f0e8e00f402e850d0002004c3ff812125be2c8c5c3876517ee1b5411e4121810e377c6a89058819b00f402e801b0a1a000400987ff0586169c17088431f6e57e45af87451cee345416c401b8002004c01e805d0ffe00a4284801b019a15cc4d940cd802600f401480010036120402e85090ffe00acac8885d12663584b0495d916be01f403880f10b16161c67c8c15291a1722060cb5f19f24b9a00dc05d007a00a4284800100261ffc01585b9003615cc2e48aa51a0a33449f896d52a121e541b582d0803700a4009803d00ba0d9c96f8741003609fc988401b83ae0764935801a807b00f4000805d0056033435a80b30e9603040b2885d023a00a46088b1d15d20844356411d800221740b280130e96163c08e914b0ae62a7c5528e411bca33441d685ed0d550476000885d02ca004c3a5802b0d6a04b465340c1807a03343a5802b01661ad402e84610242) (ReplayFast.packedGroup 6 0xccc9359284827b11342278dd7066249aa094c39f074213b40368e68820300040748575108604141d483f914c63cdc7518aa1020235d41ad8bd902260484b97849902520e9c19983310f3a04be1ea800e825303bc000412187a60f443ce8a6125f9044e00080891fbd040600080e9108604142ba83a907f2298c7518f371542298407dc3a501df01b47ef402f865600ba074c45719e21044017c32f065a49ac61f92a68037115c678801a8027000422b80130d8e475a009c01308ae25fc01740adaa5e3022009c01308ae475a053c9852175027e00087150e525302035c06b030d024e00085e7187a2e6463d406b8002278c4f28c29196637040f7901e80d3262c1778bac80270004363845700262614017cf57111d004e017924b007a115c45c805d0c3e004c447405d865e1ef2009d24b1bae115c4428012807b17f4000402fa496006c015c4570c3e0cbc9678c748037375c22b8013a3d62e02000c03d002600044c18416800300f4009802b01d200bc000801b00ba1ffc01e8061805221740ab80871b59006e00d80130e5e01a200dc03d0056004c358801b060602cc23b81bd037643fc094806300c22dcc1a0401b800200bc42e801b02ae0404acb4069807a004c034830301dd01a6017809302ca00f4014802b00261ac400d800100ba217404f817b233625dcb0489e11d461f943f88ce31bca2d74a628795134a29640538b8d007e028403487510f0618d4035842b1b5e3c3435494f31b7501ae01f834306aa01ac2608208814f0004017801b233627846f2801302ca217401586b11c561a2c2fb864d0cb21aa4a79800f007e36ea049c03d0056004c3588f6680d30004017885d0056004c35880ac807b004c9718013007a1cbc049403d80ba000401e87ff00d200bc42e8843090221ec053917d16bd024e00d857700ba000401e87ff00d200bc42e812f012605942c791631c822a7c5518aa51afa338c7658cd1085e21ecb4f834910761e5452c88df005e059400d8bf3233e0f02049c0690056004c358875305da1e149af813d1c5500f600992e300261cbc0158069005e000400d81130b1e21740909683007a59a45528cd100ba49b43f28a9f19c6059431d8795134a21ac2bb8aa11956210c8c78e41075a1dcc07d842f154632cc83f80451ce20d540f58092807b01a401580130d621bc417f803c824303ec01780010226059442e858f003659a454f8ce3085e0d0c5528cd1154232ac2bb805d1c820ea401580690166004c23680ef05fe04843a2874d03421f943f883a51d8a14cc26081db0efe51c4644918f034d076e01580690166004c3589635025e46aa0d3ce7111fe21ac49383b91d3d0686034802f00022174a38887a8243004c03480ef05fe11b401780010226059442e858f003659a454f8ce3085e0d0c5528cd115463b2c6be8aa10aee0174720802b01662fcc160919f03d613440278e9f18aa04843f283a106aa0c4451e89cd14e90486017800100ba217443d969f1d4220ec1e087d1101d044e009872f00d2004c17680ef1086029c3a9801b0aee00ac059802f0002017442e86b101f61e1437885c915422a8c5528c011e6e32ac6598cd110f61f9408980ed21fe064c01f81210382384a089c01305da00ac089413d9a4a09ba090c21d19d20a12089c6b1272103ee01580690166004c358805d09da142c37882ff18e61e140f2874501de076c017801b202e35fc8a540ef805602cc00986b1025e58c2034c0fb00d203ba07dc01325c503be00d802f02ae000402e885d0aee17246ee8a9f154a37946828cd11e0a24cc77994c501f603bc3f2926f183e1aa456992b480d3004c089802b0d62017428592f2805f004c015802f00d203a6181820480d300bc00d802b0026017400080690e7625a47cc850b01d215cc2e48aa31d96048490c889917ed0486015801300d225a4357802f024206840d3812921fe03a41ad83a11f124862090c05d002601a439d802b005e25a47cc850b0002006c07485730b922a8c765826b187e04843ff801312d201743a88909248a2562090c0130e7600bc01586b1016611840db8b8f10e503a6009873b005e03a2034c05d0002006c2bb80691c6a2a9466888d1024104b69da8d108243006c034857700ba38d455183710a1200bc0158013025e1cbc9af8bcb10e630fc017845b025e017400087ff0056004c35881b700da3d441c783c7235101a600d857700ba00bc01580130d6202cc2308121108604b44388c3f0bea192c32286f10c3a01a4285816f074217240db8311154203b4904412d8242210c0178461003615dc02e802b00261ac409680ed21fe05bc1ad9197089e142c1d494fe825b00bc230802b0166004c35881b70e5e4d7c4394121805e1eb2056c6850c9a417c354402f802602b439d802f02260b9a056c02f022616a4014801b013e055402e8001015a210c2bf919b13c627847518f37195635f45ae83f9231e44e4a628fb72b720ea4429885908be4ed496b8dd50f2a39c40bb8a5903d61d3405f82bb049e0f0a056c00100ba00bc08980290036027c015845902422bd40569533187e3bdc78f4121805e044c000805d0052006c04f815510a602b43ff850d010e59f4759902b13ca20ec65993b52a71044e009801b2336278c6558d05154a3a8c5ae811312d21cec01586b126da0c1437891308227))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa20a7c0010206053a1d9c4f109fa52bc6f5879514aa181c78686a88747000443e85572d490dae00089e11bca278c61487950c9e587433b86790d521b84a0e414f8002346c1b58e650b8a05240a7883d106201fc56c8aa5080e5a94b1d95e2873300044208367154a17240d68d2306fb0de4b01436786ce00021bcc00122223a8c5ae88831a5243721b5c0010b8a2a941b3cd0519a233044418d292c750d660008cf91bbe33048f143358002022428582e729ce386c55181bf2b5d0686000806b0ffa032c3648341066a16143a981a1011235820d0c2e30342089a1a0c0010206582219ac13d00d61ff4065893316be33e4645820486671cc44848c6319b6354a198c00102064c0a191c2e919050c16171873f0f1101ae0358731122d0b9e0448e5285a311bc163cf7f04fd0a9e00089e51c6e39644f08de51c661b943fb961d0f290a7e39886fd0f0d09fe5e6840d08221e744148bfc80d7032c03580b881d300042c3858b02ae15d442181052426278c4f28f37195638dc1fc841b082a09fc07486051cb218ac2f48e1281d3000442181051e6e0ff46148157061603a43918323161e26ea13fc0010c1226d458586e5207a1c8c58742318ea60ba4b97825f05aa1ccc118950684570ba41308733053a541c0ec822b24f2089a138c0010aea210c082921313c627946828f37195638dc5528fe7106e0ff42e08a99035a381c6638b97145e219419387950bd21fac303862c83430684a6940e98002210c79b8c2907f20c2c1d692c080d70004065806b05d203a410287290aee1d4c0ab8f051a36278c68285850b0e3004552828b23c6092c6c282d505ae08040bc80bf2bb909be216842f25fe416a12ad4a5000103a600081030409027e174825f1ab25bda035c0cb00d6027c2c280e8813f02246da94e680d70004285808901964c0c0c78c5b0ae215944f2858b196638dc7038223037e055c72c809f108e01aa074c00102060b8c28580890ea6055c4f38ddd031a15944f28d0519662a94110822324fe07940df864105b21734a45803f02f1032e00080e9020a032c014808900d22114161825521562c543844255800201a44228029020a2c5412a406984de01a422f898111f60bbc135c26b000109be0008255130e09ae36390b880d30004421802901120414034871d20ba31e458c8b23163a30a46ef84e929fa061c2f4815100023964823423d85de23ea104c5b92451068611594cc81d7000428581050aea4c0a065c0010196118c07580e90342082411e82630b7225943ab890912be214c6e542638e724e6a11ec001108a0414a0b87fd040e2d7c1ff95f91bbe1d140c58145158250a2104c1a10196118c07580e9027a069c103c0010ae62114082941716aa2d7c79b8ddf19f2062c2e285c907f25a042a284c309fe137a0d0c0010196118c07581a101d221142ba82070e3a0bcc52f82090b725bca104c0010aea05140f783112c91081e00080eb05d2032c23182070de61b24a234207800203a4065846301d6505c3fe8b5518023cdc6558205000215d442281050e52476cabb918f03ea0104b408015047634ba102c733265d07be9358439160504861749257031503ae00080e90196118c0898ea316ba505c6828b1d154a278c79b8101011204cc2b98dab0279032e2dc80ca81c71ce471f40cb800203a409080eb034241ac422810501c6214c43f8b5516be3cdc6148ddf1fbe062c03683a706220fdc1fe80cb0ac215cc56c90a714ae1c54b6e83c281c7038c09080eb034207bc102896527d10816000906b01d21ff44c883ff214d07be09080eb01c6076e00082e912d21b243988c4a834f0004174897b0e623fba0d0c00101d25cbc29885ad282e2d7c67c8a610ae60b740bdc25f02f504562b6811482f708d414d412f80021d4c5fd8c6711de1cc436488b68243000407481131d462d7407594171a0a2c7455289e31e6e0224071812f026615cc090413d84c203ea090cdab12f6048439f8d71127a35d47b24133800221140828e6505921722097c1131a0a2c744f28cb3011213b45fd929b04be03ec3b294a90445048639f82e326f903ae43680e301d503ee39f813281d7259c44740e381d6038a077d4ab078503ae00080e90aea210c08280ef10a621fc5aa8b5f1e6e377c67c83fd0622298407540ef800203a408085751086041407780fb02420e9c18883fd1e6e2a840d3812980020c442ba81452c9104860368a7302e60682080c0010aea210c082808902264c0c73289e31d463cdc5ae82c881f700040748575020a13b40bd93030b5a14c46ea9417028a3a9a077c00101d215d4421810507520fe45318f371d462a845aa8113282e14c483580ef01f635d45ec839702421264198812f0bfd03ee07d800081df000429880eb81de0e9a071c00101d215d44218105020204a46ba835b01c60c441ca83fd14c63cdc7518adf1542044c09e861f0892111c19992fd0932099c075864d0cf21c1c3949502827b04f4198926b034f36c46ea413d9bae47446ea40e390da000407481050aea04040948d75111e2244071849502f60e9c036813d034337542c28e64827b000403681730d8e04f20bdc4ed26065cba071c00101d215d40828dd7181e37540a286c7130a1ddc07183a700da04f6539865d1cd1038e6eb84ed0a66038c78189ac825304a409e861f066a) (ReplayFast.packedGroup 6 0xfa633b800087a319ec00043cd8e520002173c67900010b6e6288000858f2f1c00042a78c02000211ac841000100f6000805101da00f4ad9813f08de08d4784875324f20b1c0ab93391e0a27946828cb3154a49fc16d80890a16279c20d82212d42158c9e48e07054e2bda16dc2e92ba90b1e4bf886684e3000409f846f111e000409f846f0c3e3dbc1e384410302514211ac00100a200f4ad980ed0e5215dc074841b05d21d4c0ab93391e0a346c4f185851802422c16b41dd865614941d340e992e6219a065c46f254e375429283c7236d00f6000805101da00f44bf873f0ea603a40ee91c30196142c173858505b6022408981e52779032e17180cb209649e20eec46f2126047c49e89391eee3dbc45d40e992fe118c43685b91e1227c48f5890d120e3dc4568849881971cfc17187530e5a1e1a02bc0010312279471b89e11bca3e2c354403d80a200f4065806d0112017499c82cb05c6015a02ec2e300b9032e02880cb0b0a03a47b882e32689032e171805101da0b9c1388f71013a01761008ee524f201661718226807b0b8c01e80eb00b2375c0ec805680b3118c02c8051204a49ac562923080b300f4075972f04be08d412f82e3205d00f623182e300a204c47b8926b06b600f46eb8ec500b21d4c99f403d86b6118c8f5844b0c3e514401e8ef700b90146000806b0052022406583d1058e127c5048b1d0eca1d8c38a871d0e2e1c7ca5e82e1037e0a842a9821b04ba13b426386e519ce00fc0289377001e27940ee8e371f7a18bc3fe84f6858f0004035802907a2022416381030e3e0f343b242c78002539482e8b231bbe39dc7ef82c700510f46000806b05de00a404480cb07a2040c1f48ebf1d462d741ff87fd1312196c85f43ff80020bbc0fa89f9130642fa1f4c06b05de11e44c588fa87a301ac1e8852d13124ba21e8c001019601ac057849f141200a404487fd03ea0b1e5a0920e815f11e44c58f7880d70004065806b058e127c58e8f41015d0df67a0800084c717142e4828f0b16161c2508d22815f000406582c707a2137c05788450ada15841f4837d04c50fa616380af019601ac24f8aa5163a0f442e3858b07d20ffa057c0cb00d60b1c24f8b1d0eca00041e885550b7a127426f80cb00d60b1c24f8aa5163a2e0c2278a090e2a1c5c9cd808909e21d8c6ab853f12ca02bc4f08ce30aaf055c19b40af800244440c78e71015e1f322aac4df019601ac163849f154a2c741e88a090b8e162c2c38d57094e0ffc2a9c0890445137e00080cb00d60b1c24f9068889f1ff43b2871522e613b428582dd089d0f46065806b058e127c58e87650002032c163849f154a17242e285870b161c549cd808909fa52bc1be8deb107a20c433883d0893f00046828cd106ce3304694883d221e58ec440445592be354c457960c888f00042378efa858f000403582c70e3e032c2238a0f2d81111e000806b058e1c7c06584550aee111c3b28b231bbe33e493f868088ab000403582c70e3e032c21c84470893000438f89eb1db110e61ac942287d3000404485610ada4ebc6638a7513ca27b44fd8cb31c6e07fe111822107d23fa40ff80510c550fa611182211fd21ba431542c7858e0fa403584490aea10e2224c2c7019601ac05c8447800211bc4bc8efa858f00041f4806b0196111c2c585870b7a0b1c2ba856d275e381c32089e51a0a2dac7658b1d0eca1d8c38b8af70dc6239c47187f717cd0b1e000846f03421d945918ddf198219042b88967058d111e03583e90196111c173844908aa01cc03f8483098249fc6d48aa70e2a358a241c0010ac215b49d78a751bd638444f08a3d0d06338c60c445580d60b9c16e8c5b20e613b438a844fa406429a224c001019601ac22382e705ba0fa40d090730eca01b45918ddf19f233042e38a8f09da27ac27f85830a761bdc81c4447800201ac1f480cb020a06843b28b231bbe26dc67c8cc126ee171c93f8a41151e27ac27f85830a7e111c0c18c18888f0004082806b0196068470a4439800225b4a4086c71b16354c62f851b28fd0fa606583e900d610d42c3858b0872111c1f286bb1f2e105a1f2c00112da4c0c74b83e4888f00044b6802706f219044f58d01198110e6000896d01e603fc082802706f219046f589eb15b21a0c68144358002161c2c5835915962c8c3b287630e2e068408284350872199478289e31a0a2a948f18d8515b2095c0a4960a8873000403f8073020a0d645c3900315b2101c8f186410da22a8427f86e31e6e238c21bc4ad07f910d60008105031e39a44f184ff1e6e19046f58af7146a1b84317862b0fee17a4335969a8837142c98144178e7236a21f4c3e900d617145538cbf07ff1d9438a939a87d301ac0658089034d0f9627693d087a700046f58a3507fa0fe41d783d30c6251a42f3832687a700043d38cc3100a17a43e2862a86f311bc5e68fa0834f000473285c5020a2a9c2378cbf044a1d920d0c46f044901ae00080cb00d60684102810307ca162c2c383990aee15bc0d38deb1c0e02241e983788733161c2c583e9248e0e6439843e98002161c2c581031d7e3a8c5ae83e887e3022471986d087d3000404493031a5213f4a57837d1bd620f41e843e58002081408181a100d6032c0a785770ade158c0d383d58002022462d84f1295e0df46f583d3907a20c41e8d6a521ba)) (q (ReplayFast.packedGroup 6 0x49c2469c8d30ffe14242d38103031e20cc55489e313ca34143a38697276a30a47658aa5123a0ffc8438e70927730a41e848b78206018c45c85a7116d245600482a6921f1cc47b3490b8052021c28681030ffe21740c789e51d4632cc1b88b5d10fa15ac22784df11db411411148df851647c438e92b9019a0fca469c7ff233634147518aa516ba3a1420e9259105222042c488bba76a37aa45cc9692b8922de9ea8028916b2a94682919a8c1b25fcac940638206183403188718b4e4a32191d3c923c5018e03186bd0c1a21c408195130ae63c149828d0506462a944a148918d7a530a438c60d00c60f3c4c0847911f60bbc2d3810325191836031896700c6219a2abc5d90e6243821a0c029230e16041a08a8d000609342f78ab10da617c41ff453f8a7e155a1a0c0290b0241fc54684f90921018e031860d0206169c1a08851805241cc3b2807b00de2c8c58e8ddf19a2062c39b8149080e305426e88218fca1fc460f460d80c6169c08188210c1a21c4448845710a220fc133802f805e0e82448c103089e22145508aa51852341466882e703161a6c43f48858ae610742e285c909e62f4c2a3854518760a2a438c06d20e5183630680629043018c01482c301b7117c18390c880c7036c1a08062888349fc20e85c70b0e37aa1a0c1030682055c78288450fca1fc468284df10d62a9493f841d1bd6158c2c38d1a883b13fc2b785c880c7018c06d8103116a115c428883f04ce00bc20e83a084cf115c6ba835b17b21104448879d081220849ab832d0932003c133938290a3115c2c288851bad20fe22b91eb10a200bc41f485188ae2144438832b28ce0d72438cbd908ae21444389357065633c425b8409078e00d245ac0db020615cc22788b510a621fc5aa8b5f1e6e377c67c83fd031e062c92a85c9002e05442859568916b018c766489188ae2242031c0db0206018c7e693051a0a3a8c2b78563154a2d7492c87371c0e275426ec881110615acb52406381b6040c8cd8d051d462a945ae9259116e25a426e806310a630fc440887f0f3e1f9426f879510d631347c844dd88ae161462c8f1529ce0cac21e8ce480c7115c45a844d08a60c041e483c502ee0d7438c951d00c63b145e6849909ba1e7245ac4571aea2f6442893db0656241c67884090f3a0f1c45a8034916f15cc22795b927563e42448c4411edd221678a832b074210f622b843d081121c622b8bd910a238949ac48519aea115c24c90351097115c24c8d39078a035c204832d0275036e081898301b60bbc16190bf108f113c422c85d2b323c12420c81d078520fe1808f8281b7036c4c193ff181208be486822e907b2a7422f85a927fe30241e2890d1ede30fc81193da81b7040c7e68ea316ba036c41e844f1b2120f64c1855b88d633c4208840d193a2ff42ad8f8481b7040c7e689e119c6054c09f846b10ba2cdc20483a901b610ac1ae92fa907711ac64e85cb1d71083ea208f6e8303083c0c0413188c604c47b8926b06b6518c30f832f073e149cb988bfa80035924000483999220002413c827000120d6b878000876f0edc00041ad835a0002419ce83000120c674b8000905f55dc000482d93d60002414d3290001208e8888000902737d40004811a1960002407cc9b00012036a4580008af715ec000436186c20002403d35100011f86a7e80008fbb330400047db9cd600023ecc99300011ed63da80008faf57a400047cda95a00023d6ce61000114ae29580008f534264000479b9fea00023cbd469000107d60fa80008eff3d0c00047419b96000239ec991000106be0d780008e77395400047379a52000239ad0b700011cbeb2780008e5b5ba4000472994ee0002393d6cf00011c9695680008e4753ac000471f9d8e000238ed6dd00011c6e58080008e3356cc0004497892e000209fc13f00011c5eb6980008e2752ec000470f9dd60002386d1db00011c1e61680008df75acc00046dba8ee000236bd5a300011b4eac280008d97560c00046c9ac3a0002363cda500011b16aca80008d7352dc00046b59e9a0002358d41b0001072e0e580008d5f33bc000468dac0a0002345d4bd00011a26a4980008d0f523c00046859a3e0002340d05d000119fe9bc80008cfb386c000467b9cae000233cd45d000119dea7c80008ceb54540004673908e0002338d1c3000119bea0b80008cdb2654000466b9fbe0002185c30b000119a682380008ccf407c00046659c3e0002331d0670001198673d8000827704ec00041418282000232fcf4f0001197674c80008cb73a6c00041818302000232cc6c90001195e36280008cab1b1c00046538d960002328cdc10001193e72580008c9b299c000464998d20002323c9a1000119164ce80008c87198c000463f8cde0002081c1030001041608280008c7319ac00046378cbe000231ac671000118ce33380008c3319b4000460f8e4a0002301c723000117962f280008c031c5c00045fd8cca00022fbc661000117d6334800081f303e400040f781ee00022f7c651000103ce07980008bcf179c00045ed8ca600022f4c64f0001042e08580008213042400045d18bde000207fc0ff000117362f48000821b043400045ad8e3a00022d3c71f000115e642580008ad720f4000455d906a00022aac8390001137e4188000889f2114000441b8ce600021ffc6750001) (q (ReplayFast.packedGroup 6 0x3fc4ee85ad279e1d94b10864093bb55a401f82dd1ed2103400780e501c2431416b49d58b8e2a9c65f86809377223c4aac46f1aa621a419792f8922f16b4a7181570b5a162c2c387f91a0a19e45c98deb0ae2227c71a8e3b15411fe658e868080c71cfc44b402f80c600bc39c89168e0334cc58346d58c021d9229fc2dd2e5e40e20e8d04b285105fe4b3956e80c31d8c47388e30eca1d1c3fc86d5169500be0308063005e1c045af8ddf136e33e493f817f0b8e171427f853e82ff01844aa802f0e022d7c67c8b5d197e2d5c7658ddf00c6161c0bf884123c616f44208b77151e1d8c3a381d08e0300bc4aa89b313aa018c0308955005e26cc4dd89dd24fe1c024f3d431012b02543b249dd8222142ca7391e11da62a8c3008cb31d962bdc37286e3043a0884471807b13b712bc0ea49bb805e255403080630b1626ec380c9b302ae2174499884110fe1ffc5918b1d1bbe1c045748f050bea1aa24ecc7392df126ee4d9850b137617244eacaa7139332fc42049bb8b0e162c4d989a11aae21044f38b2300de377c4068f04936756ec2b58847221e56f24d0c5870b16113cadc856d2caa21fa29fc17f0a7e355a0bfc1051e0901065528aa719a22682017c06302fe0104017819c934332fc420899d934215ac423924d2b7921063b187650e8e02563008af6805f01040bf895500c2018c04a802e8b072ddc61396e7095e19020e8c583091612a4613409596be2d7467c8cbf012900be0e8802f0ffe021c3428829110622040c784df01e638bc951402f80c605fc020802e83a3018c020817f12aa01846828aa5163a02540cec2dd0b725bcc1309345109a49aa0c1c88310fe1f943f888550f29025628594e70ec617243b28601180614f45488a9b0b06122c2cc404180822a94668844f10fe04144aa8d0503162a9c65f81d08083113c08280610306539c68b85c70b8a13cc27f85611bd627140ce8b5f1bbe062c0c78041108202520cec5611171060e082817f00c2018c2c28183033a264e0c581452de521060018840833b113c4f189e51d463cdc6148ecb16ba56e4163887f0ffe1f949da924d10aa2a5c5b38ab5033a15843e6c54507f106763ca8a3914b2166424584f3099e06740018f1107ee00941e8826d97ce238a0cec26d0d8a034c1e14183889e04140bf895500c2018c28585c90ada15840c1818b20b2333c5e984cf099a067434c869b2bd50676285844f061a18043e68b5516ae30a476583e911c61ebc2f88ab303391f36300850b2b72067451a8ab3064e17c44ce430d8eca30ac173419d96ce27cc3008be703aa238c505821c830727946828ea319663b2c58e8b5d0eca56e43008bd3099e1334471821d044222b400a819d16d105fe0aa830d1326041407f80f302fe25540308063030606344dd8aa7197e26cc3e68d1693770c340318993020a03fc079817f00c23a144d9d569007e3dca0c1c30d00c6264c08280ed02fe01846828aa51d0a060a186c30d154e32fc5528cd100c625540bf8993020a03b40c187ff11061f3631a8764861b0554031806112aa05fc4c981050f9a1634076818d030614243ff867900e21724688880d09521294520830d16be2d5c6568ecb17aa0e220c1d24b03051f366828ea3163a2d74a18874b0f9a1d8431a8af71343220c43f87f124991f8e92c87e31f21210600c8017089e29544ce8b551e6e30a41fb884107d1267622795b9058e21fc3f2886b102e2064a1c83e8932748144aa430d90524934440418388ae060c9838f72830730fc498417f92aa0184285830d240a03cc07f81831a8a539c38a8601154619f4739817e830703cc4c98183056e269cb1549938b1216344c9850b031a4f3c5bb86410e9630448c18b231636129c2548e771d96238c61389958dd608724c9c50b13ca34146598aa5163a539c90585c90ec650c43b28589056a180457b821d094e19024c8c56d1c2125fe076813c92af25a49f2495580c6250e39f927c9173113cadc856d117621fa017c4571ee60d6c050802e908f15ac26f8c1e88831fe49ba406180c6018422088b903520b840148981108e021c28685ab1f8e041482c93d5276e4f644f287150e8a079465982d9044619c40df91f49173260439f82fb0d7a312a428c0870ffe07d42868af5031e40ac42b89e50ad632cc1b888ec80c3211c3ff80610881211e2208063108e22e448e82e112d64ba48608c09020a24345678850923b25ac48e80ed020a156a48ec153031621446828ea30e2a180458e8b5d28621cdcadf8af708d656ec2b590e1183e1efc88648478882018c4c1860d079e02ba306c2fb2182041442344418882018c30688b711a706a44c08467201522de01480870a1a1ffc1618b8511d222644b594728c1b00a4220808700c6260c17d860d0ffe0b0c6c08ea316ba16a4a8c844f276221f2220c063088222dc45cc1a929c922de0318735020a20f64b5883c8e6b110490282c28883260c21d406380c622e42d388b70e6a1104a11473580c622e445b85090e6a259c43685a728c615cc76c4735916e018c3ff88d308822d7c414888126762472220c5090206377c67c873508812476284810310ae443c43595c919721102469c063117222dc2d3891d11a6370cb6a491d8ffe15ac66948d38ffe169c08188d300fa01c448e924d183e220426f8b55185219a248ecc150296) (ReplayFast.packedGroup 6 0x1d3435682c110b216243ca8905174927ae42a85e90d51224e11a8aed1bca33e45a9889293bb08d46828ea3154a2d7444949318b5a308a491c23516462c7467c8cd1112727040c148659cba24ba425c1510e3d08de3998d1d0a7e0ba45de8236819300a411a82e718522b745aa8b9f10fe24bc42e85770aea032410242378ea64fec11b47bd846a2e8c48289248daf03cc07f810502060ca45178a371c4e044402781d5043d06c611a87b2806b006c01782350ffe220c5af8cad006a00a4286808707220c440d880ed020a1b5c9e347218e4a0d3432646d78362041407f801b005e08d43ff888316be32b401a80290a1a021c1c88b571d965a444068a37245a311c19441b1806a00bc00d82350ffe00a4043902a806b00bc00d82350ffe220c5af8cf9195a377c36b81b125ce00d20d8c2350ffe220c5af8cf91bbe055468b81b11c691b5e28480871c5e53a4a73818f071e028640685650ae2132c3204035805e006c3de86f10ea61b5c2dc80350e421c541e695070192028201ac2e90de203b408180ab1ab200d416c47218a12006c01782350ffe220c5ab8ecb16be32b46ef8b5518520f4417385ef0e422194038c0711e011c8603e802507211b5e42580f3003600bc11a87ff11062d7c6ef81570dae26dc42e88750a121ef45ab8ecb16a637945fb8c4711ce22740ab87210d921b8c5874721913a21740ab8a712d7236bc39086e31d3d212e00d802f046a1ffc4418b5f1bbe055c36b885d0a122d5c7658b551852484c038884b104e0b9c2f78865880e2adc5fb8c472059212e00d802f046a1ffc4418b5f1bbe484c03881570dae26dc42e88750a122d5c7658cf916aa30a45fb922d188e24842e085871bd62acc69685ef0d891ef611a87ff0f6716b4669476985de42fa3aac105005216b49ea46b79a3a17e49854683908632ac09a8fe110863cdc09a83fd0cda1dfc3d986b6826b210c79b8c290cda0fe41f48491295617a409a45f983f20e922d1c3ff12460fa2281c80d0c810a4e3a994d281431bc45948d5901561da41498035a68249aa00dc02f0142006c01480350d7a048c28183cf23b2021c28688430afe0f3408181532cfa278c4f28c011e6e32ac659828b106e1ac48c78e6d2929140e35e802905de3d9c2d587530e0a1c0c16b82d50eaa017e02f8d68824725d428140358142006c014802f079a040c0d4868116322c8c6008c291956377c01a857f108646f43f086b1256e0a2c8d9830d0be2153c06894ca806b25d42398e9d02063c1200dc0a1020600bc2bb801b12e61af401a85a3024621b418f8aa125ce224a18fc843079a300479b8cab23e2598c1fc86b1063e5972091c8430aee0f340818ee718722a845528c011e6e32ac682828f07f20ff4358918f024659747e78ebc8b4700bc01a8843003625cc05083cd0206168c43685b9110a27c455088ff19561ac22d1c035014200bc2d183618206472442185771e0a055c4f180011a363004614858b06c1168e4218577079a040c9738aa1154a300479b88391a0a0a2c3bf90070d06284ca6c4035803602841b580350a331af44b990ba86d71af44b98ba6806b00bc2bb81032d8a38d200dc0a1005e15dc1e681030036210c7cb80b50316063c5968b5b110a504c7c8401b814200d400d417388ba21b44ee81731baa0f1c2d1417388ba21b40bb83c701ae492c63a832f126100d60818663005d006e050802f06d621b422e85b91e8e47ac00d81451baa114c95383c707922f641958eb5001e1e7425b85f90f79006e01780a106d616e4436845d1e8e47ac2bb83cd0206006c285830f1c861a0458c8b23163630046558ddf1d960a2c0c3824b0a8e219403684c1099e382c471926b02e622641968eb508220e842998eef0069006e01780a106d616e44368f470196006c0b991b70a4a146442548658b322f4c549889f160a38b2224c1030316346c4f18d0518022a94145841d0b92151c2798bd286d715dc22440a1805e0284014897510ca0bec35e8ff102aa396c8ec8f19010e36344f184731e6e04144218fe70cda0dac429912886d714344f283710fda32cc220964d06d521964ba8029035216b417085ab1cb63f1c08293d4814300bc05089730d7a3fc4aab850b13d615d42e48aa1154a3414091886d10ca224e231889290cb0414aab8ff102aa401a091c10510863cdc1fe83f91956054c41b8fe7075a061480393cf00de01ec5ca8a3710ca0c9c245965d024527ae35e8973217625cc5e489d58a16376a050c02f0142041405a818b02aa02840178f97122f21b42dc81050aea210c05a818b028a16b496f84631baa0ea41fc8a6315be32fc17386990ec102d668287f88143245c01785ad016a05543a587611646377c67c89d508ba028462c832b1ed63dcc204841106ba0d6ca2840a190da02844f5845d24963dcc1ad951d25ae556429983c9065e2cea050c45d1ee202841ad945125ad27ae22e8d1d1ee627761ad930719ca446a4eace351d0a06c633c85711a2102d648b845d10da16e49e189170b721174436802f033a14242d6808727aa1d9468580ff16462c6c0a28151195a33e47658453101a38d46238343146e15c405a40c98b7203247b840b586520e1a055c0ab016a49ac0d84917805e16b441696a3005e20b44ea802f105a245c23781570b0a162c2c387f91a0a3c140c680ed01e6)))) (q (q (ReplayFast.packedGroup 6 0x8de005801b079a08dca9b852b285908de005803506c215dc96886f500361af405382370f010d8601a800b00360f340148987010e063c4f18d051e6e30a46558b1d0eca1af46c581231aa6210c2bf83fd07a224bc18885e329a908de2bb831f13c62a84219403b98520b9a01ac0350052347400585310dea006c4b683931af60d8423194f716a200ec7c44035806a15dc00d823706c20dac4188a4e846f002c00d928a814f1af405340358016006c1e6898708f2363435e928d1685006e1e6800b046a00d400d8237005215dc114887f2a8606641eb818b0d0a01c40a592a287af15dc11a83cd13c634146008cab154a20bca9d81ce846f08d41e68087031e278c7518c2916ba0b9c43f928f12e221742d5852b0d2e116470e883305dd006e01a8235079a002c00d80290aee08a443f82371105006e01a8235079a002c42285b9003621fc44182370aee0d9200dc235108a0f345aa8b5f16ba3004614852b1bbe33e465f82e70316063c34c8f9b003615dc1eb882e86cb15fc1524035846a0f3401a80290aee0d942428b5f174621fc441954309721f0443588b506bd12166ef8cf9086717ec1af4365806a00a42bb8235079a002c0aa919b0e1a3a8c219823783321f0411b4199902e06648a94035846a0f340058035010e40ac0c787e90fea278c7518ddf180230a45ae966305ce0f4443f8817155621ac5b08b930f7a241436c8d72806b08d41e6800b06ca055401a919b10b21c340ce893b13c50d9611a836488bf16a49544237833a2cd41e887a310c908a62bb8235079a2d545af8c01185232ac67c882f05160b9c49589ad191608ec068854f098633620cec7a5166906665cf8add05cd050e0f4814281c3115c21f40d799a226ca064ccbb1365027e608874b1bd101ee5bb8b95046a17bc2038ab700f62d545be887910b21a4c34b924d1136027c3678bc2813f2df451284070da239cc53f82bb11d223141db8e7480f70f346008cab2cc62414492889d0e4d00d63c9885502aa17a41738ae115ae377c5108de5224a061c4f594f300f6185c55c8007139e0934369402f80460664842401b85de25dc860400b81c2027c01a802f0036002c11a80d7108a198c064845f079a44da06bc0f3020a040c2359137182241bc58e93cf19a22672064c155046a2114331818b08be278c4f089e51d46377c89b8c01185235f46598b5d2cc61c3417394c5133a21fc0c187f10bde1a5c9da93cf17261ef444f8ca91c0d002e070809f006a00bc2d580c90e2a16b41e682ef12ee1d4c5d6934504c24d0c16b820b02f2035c249800a8193038404f8035005e006c11a80c911062d7465f82350d020bbc4bb90c1020a21145d640c98fe21f9411a819d16aa2d7c5ae8c291bbe32fc0648681183e0bbc4bb85e9217e0414173419d846a267443f80c910ba341458e868105de05464bb8bac81c3027c00d802f02a2180c0ce87f101c205544ee8893031a062c71780c900f603cc319924d080e53cc368419d8a1608d44418b5f16ae377c67c8ecb01921724a7385650ae2248432084cf11c103860a8809f0a16006c01782350fca1fc40708b5516be377c67c80c90b92295c60f924d0aca15d42b8891b0bd2207c320927f077a03cc78e40e1805e05441e680e082a3027c285801b005e08a40a8899d0192341455285c913ba15dc0ce4229813e142c00d802f046a220c5af8b571bbe33e476580c90b92539c2b285710c82133c473419d81c2054600d87f10fca027c285802f046a2d545af8b571852377c67c8ecb01921724a738a57183e49342b285750ae217a432082e724fe133c07983bd103e246447140e1805e006c04f850b006a08d44ce887f10a621742dc80c91a0a2a9407085c8819338bc06440e18aea4f2a064c80d283d027e01780e10b5a0f3417a86f1006a34745de8603013e006c014823502aa2774449818d031603cc07f86332ad200fc02386a713d61d340648a0a81c3027c00d8029006a3474017823502aa248c4ee889303160634498919b01e603fc37882f5177a55a401f8047008627ac064888316aa2d7c65589a319f227045cb89f52a0227e2064c9dd02aa062c08280ed046a1f943f8879513822a94668887f10a62174a1d845718b205dc06f80e10f4235d45ec849918ea157c19789110f39027e00d8035005e027c2d683cd10961c3c5aa8f370191027e00d8035005e08d404f888316aa30a40ce81030e1a40ac1e8814b02a24c720cec01b005e08d404f888316aa3cdc0ce803501933474378853f04be0ba401482350ea616c411b93a7040a0b5c39981050aea19c424283fd053a0c4411483a6813f032404f484b90ba08da102c53f04be0814b1193a68193067417486f1003600a401a8d1d005e08d427688dd1fc6091c064870f16aa32ac49785770aea11267b88d58813f067417486f1003600a401a8d1d005e11243878b5f19f2171c2e485850aee15d43a9853f04be027cb1182d48893067400d8029006a00bc11a885d046e040c2bb85c908922a840a5884a846f1bc411b40c9833a1bc401a801b10ba08dc00d885d033a00a401781030aee032434d8448833b006c014802f046a334c3408b1916462c746558cf919a221fc42e8a0d11ba06742e44a0d805224bc0cec5770aea0672505c88316be33e44e086d093f324bc4928565120927d65cb89eb046a) (ReplayFast.packedGroup 6 0x1f4a1140df8b5a350c10840db8b5a370c3c64071808a006c081800b0dde01c40f087a480e3002c4b780450156006c08180290f1a2d7c6ef8f8f0b5601c47f84045815608d400d8103020a03fc07980ed0016036c2d680df02ae217443f8b5f1bbe26dc67c818d008a084403695690dea14c416e86bb0a7e00fc91e8da90b62097c1e59360842334dc2d688310eca171c2e48b230b1615c46ef88231bd5037e00d8103020a002c296897108d648742ec8153193a342c195806d1751036e00580ab046a006c081810501fe03cc377896f0b2a217443f8b5f1bbe26dc67c908d008b055c2c78d811a6e10bc2e38045076e131416740ab8036040c08280f301da002c06f821106ba0d7c2dc833d0dea0b7406d80ab04922504b79435f82aa24c403e8b2286bb00a44b88459032e406a108c0df0036040c082800b0dde25bc0bd908d03c325bc0f08c0680fb377c67c807c83c3055411a8507010e360468190ed1a0a3a8c2b285710fd21fd45528b5d24160d820bdc4591ffd01f6aed8679031a0d7c03e936681bf006c081810503c216b406f85b90eca2c74668870f10a64f2a06fc00b003603b4082810303c216b422b81550e9624c47108b1d00da33440bd870f2a3a0e941d3885317b20cbc195832d0f3a3164a1d9275001e244406f938283c3002c00d81030dde1e9400d80ed020a115c0f0806d06ba36041e38ea316ba1c3c4298cf118ea0e5c28a41e1803603b4082810300161bbc4b7845702f635ec2fd8cec82f7115ca2b83948293115c4b8845e81b70b74294851d1bae05ea01cc039054d01c64c4810305c200a407685db0a462ebc12f959d05361d9c10881e08037002c00d80db029200a437a891500e23c146828aa5163a11544b2948119da570c99044558ca61bd4b85891512ca169c3b087450e9616c422a42638b4e15cc13140718016006c0a480db0dea5c2c29d8029122a194c4b2886d0b5e518c4af895b14b61d14a4085a70ae61d845918ddf19f201c42e4953b2b190526005801b01b6194c0a4883f1e09194e4b286ef11225b1c6a941498036036c005896510da518ca3a8a5b0a0e021c968905918b615b42b089e51966224490291e70441036e00d800b01b6052432986f5122a1a140ab885d1e0a58244f08d051d461fa43fa8ce3154a2d74b8588750a760d8427d953b0b8e15bca4095c28d0b002c00d8653122a259443286850b721c2c61f93628d0b481434248658016006c329814901b6224c2dc8864922b1bd4b8648658dea462c4b28c3f128e4dea329c14901b6141c9688087031e316c4f28ea319660dc45ae8223094e21920a4c6850036002c4b281490dea14c468e96e119da23343298e050c96245430e41498292002c00d820e907f341458e8daa841f1ce4a2541498d0a002c06d85a70eca2c645918c011bbe33e40c7818b00da052490285b9042e15cc22b883f041e30fa10bc5c9042e0a3a0a4c5a70eca2c8c67c8ddf104605249e789250b0e162c6f593c9254924962d38d452ac6171206dc6850036002c4b280db240a4ba4470cbaf121a1ce422240db80521a142d393d50d0a169c3b28b231bbe006c00580db0b560b0c15288b590ba1d0206dc0291f9a036a449d19b02aa34147518aa516ba576c41496d510ee54ec68d858906c121de2b7856306c121964148507269614f46b283609097242463743619c0e37ac3ca93b506c120ce15d82c104f6151c12683c307f11ef638e8ef90f4f599c6e246858036002ca8b407d80fa26aa0a5c14b0bbb17bc3534485a1263ef4b7a42679bae115c95382670bb901c60c5868500e250421b0c4df10fd061617193e4814f17ac9e4401b8016006c1b0896d014e061433885ad2519061633180a702a61214005836112da006c35e9557010e06146828aa50f4e163c8bf47a78dde4522053c00b06c225b4242801b014e16e433885ad27aa283c4c940a78cc612141b091d9001625b400d86bd014e5324aab47558016261c7e287550ce31af47f84527930a3fc2242c4850b5a4a34005836125150f3e4c38479079e3de2242c00b06c2006c35e89851fe20f3c1b58575260a42e21b0c01b046a0d842d688450cc612149ea85b9132616b411a89e31a0a3a8c6148b1d16ba0b9c3b086970e1d1216338836186c2006c00586ef0a4e12143d2c2e30c2d121611a8155090a062c5af8d050e1e550ca628883154a4ed46e295db28020d7a293c01b0a4e0b8c00586ef0c2d149e00586ef06c208d400d8155108a062c4f18ea31e6e2d7438794c51106214c42c8b3512de1e9c3d08457072a35ec676951d1ee217ec678835d082231641cb8300872b115c2938bfb18b20f1428a92d7072a3dc463a47a18aea0ff22fdc4bb188112166ef8cf9090a17ecaed87278aca15c46f546718b5a08d4005876503620c3458c8b1d185233441e8887f0f4a205c219c7c116690d860148361010e10cc90a878c8867006c1b08029010e0f5c17d800b2e321bbc11a902b031e3a8c5ae870f125210cc30bc7332e4910ce3fa924d156a4ed40148087031e279465989e318523cdc4f0823502aa10cc3bf83f907fa1b1406983770d26101c0f389b0886719b40148569207e37aa1ebc5ad20e50d8611a800b046f211443b40359642294a00dc0350036002c1b0857725a21bd411b8d991e0a278c6828839154a172441686bd0f01)) (q (ReplayFast.packedGroup 6 0x5540c389e313ca30046148cb31c6e598c33d91871cb2410407dcdeb1c0e21ac33980538bd20b9a003c121000e03b4082810302ea014c0ee81f50e7e03ec10394c11652097412f81d703b2121c20683db0f320cfc20841f580a6001c00587fd03ea323c6698b570c3238dc9ce420782ea002c0ee80530a12022c0038103020a04843fe82e30e7e0cd433e8117037e5984119972683bb001c09081dd0016014c04581750ffa07d468b90ed056e57e20fac00b00a6001c31a863f0eca38e49ce41dd8206250a029c00701da002c0ba806b00a604840ee906f0016048400380ed02ea01ac02981dd01e62b643a593bf1339077608181db8aae002a029c175000e002c3fe8089134e2b2c5af8053223d05d600380ed001600a4044817503b614340ee81f52dde127c838868a83eb001c081812112fe077601481db0a1a05d40058089000e040c07f80f30ffa0e1467b89e51a5a32cc1b88e3713e6088c1c8911709563fa20edc175000e040c090810501da002c028846b123a44da0bac0070206048408280ed08b20d7c45b89830e7e0bec80c90951c39014e31f8882800f001c02985090016022c3fe923f2056063c62d856b09be2794751853d06e22d749a5838f07221e5426584a51c0d014e02989a90015014e0ba81db0016014c02887fd155207d442984571ee207462dc91ea82eb076c005805300a204843fe806d01120744163888108ae3dc4429835b02ea339495341d18016022416e8b5f16ba377c65f818b028a36fc3b1874503a1076e029812100161ff40ed8aa910a616e411e8c6283b7002c003820708ae014c3fe806d0112076c2d3876516462c746ef8cd1031622040a2885303ba4a9a0edc00b0112014c09081da814f0b6448488d680a7481402981210016029c2ab80070016063c6828aa524b23a8c5ae87fd2056137c2b585950016063c4f28e370ffa2aa43e5862e814f014c090800b014e155e17a873f0cb25062053c00b00fe001c0538b5f0ffa22045c38acb0aae137c2b580532336278c6828c01154a107492c855b0b2b21ac43b8f908ab7002c039807f1cea1f2c3e486292ae2239c31c90f1050e158c95e40a78016377c67c9415031649640534557800e002c3fe971d110615bc2b18b5f1bbe33e41ca925e80a7001c00587fd1ccd001e0908029000e0b0c428805288bf002c044818f13ca3a8c65983711c6e2d7411181af10fa215c8224053800e014c1708121001600a404487fd03ea25ac86040538242001c161800b005202244858051027e11ac029823d8b4e41ca029c9830479001e005802901121ff40c789e519660dc471b911f0bca001c029812108be25ac003891d0c19117e0908007001600a4044818f13ca38dc88f85e506e232cc3fe873500a7143473682231a660e42003c00b005202240c789e51c6e447c2f387fd0c5e1e5c7518b5d1966117c48593d7207e2664029967906ae137c51e887d000e206440b89e888bf002c014812106be25ac22f844f0ab611ac8608181123a20ec2ab445f801602240c787fd087b3a8c5ae89ae86bf002c01480890ffa04840fa883c86bb00a40058f870b960cac678843d03020e72113c32b087a0e7a090c00b0ffa08d422f835f11062d7c5ab8cad1c6e3b2c09080ed00d6022c284838f044e3fdc8508347101a2ddc8e5422786ba0484076810308be16546ac82e30b72089a2cac00b0ffa08d41af888316ae3b2c22f812101da01ac284932d16be32b40458391071e39dc0498b090dad145612f853e8243002c3fe823506be220c5af8cf91bbe04841ac87dd1a6e49fca48412186be002c3fe823511062d7c6ef851508be08a41ae87530b7204821afc45f046a002c3fe802901120d7c07680510a1a323c0498b5f16ae39dc6568ecb071e0e44916932d0dad0d7e005835f0051117e11a800b0ffa117c014888316be33e492c859501e603fc33890ed0bd6504c2fd4671a4b2002c0398ad91a5a17ee9b38f908b2b117c014800b0ffa08d44418b5f19f249646ef971d072a1c9a22fc23500161ff40448b8b08be1454082835d21da25dc17d81532a3114561af800a88bf002c11a81031629115644f8dea879f002c0448cb31c6e3b2c1118797265a07521e5c6591fe10e56005818b028e4c7a1afc23516290d7611a800b0ffa1eca19ec7571fb9017e16b805f05a90a5e9f18958842330a4aee81e18bde0ffa091c6ef02461cc48694123921a2ebc5db40db851e30bc1e840ab8fea21742f48dc514e229642158daf1e19021e15d8cdf058101f659980871d82342a00dc5c7003634fa038d21d05c235045d74045854a3eccb5a401b954a18d4aa9400b80360114081800b041d01be39f944a808b006c081810501fe03cc076800b008a25b4013807102ae02ac2d6882d00fa01bcb5182dd0d7636a4a7881d9052e49e424c89d712264d14b80855e80fb02ac03e80450036040c0d48754815701f4038804500360414005896d02061af4338812327ee555a03ec04500360414005896d00e2055c013810301fe03cc1b583cf105a01bc37a85311ef501be2d687651a162c8c0378cf91a5a34dc2e3858b1bd501c6005801b020a54dc022c01b0206041407680ab008a01c406d848701be01f416e86bb1b5253c40ec8297081a1d5c93c849905ae0f2c9a2817880fb02ac038801b008a036c2d680f302a6) (q (ReplayFast.packedGroup 6 0x3b407980ff020a051c0d481a10eca342c5918cf90ce205ce4b382d0828f024c081810501fe03cc0768001000e25cc07482d10aca15c40548d811bb627844f284f31afa338c71b94011bd629540e38d2c815300042c78103020a03fc0798153001601cc3388ad91a5a2a7c52b8641142635f467187b71405024e0008153000e024c0d4818b1a0a2a9458e927f13ce1d949c681a08127001c0498029028e02a42ba873f12e6225a0a3c00102a6024c014818b1a0a2a944f28e3713c2338c6be800712e6051c93f817700c600040a9818b1a0a2a944f28e3713c2338c6be858f0aca15c44e08deb147e29540e381730bd23c34a4c8d8f10c20d520b9c1530016062c4f18c290b46179c2f2817302a6002c0c589e11bca1b248ea86a682ef024c000800712e6054c014818b13c235f467189e51c6e051c031800b00fe00040a9818b1a0a2a944f08de513c630a44e086710bde168c2f28623029605ce3a686d0828f001c23780010052163c0a9800b0aee15bc2b190931efe09fc38c8177028e126426093c9018a37ac70389ff147a29540e38173000617345018301aafe0d520e3c0010b1e054c00586090286405c3a686d10bca18aa0b9c0290b1e054c73a8172828f11bc7bf827f121a051c5fe8ebb14e505de003846f005215dc0008f7f04fe1c64849856f0b1e054c005806d00e601fc0a3849909824f2473a89ff02e72f8ca8582b8828f11bc7bf890d17fa4be20a1c005009e280a049c00102a6001c0058089030e27844f28de5196638dc04980a901d2142c2c785610ada088c11081e903ce190470384830b9a1e5c0e38c7b0fd61e5442f872281d30bec72d40a992e615cc2bf84791e52432445287791271024e00580010112001c237809313aa44da049c007000225cc237800b02a602240c389e51966278c60081211e52424c049850b0ac641fc1118e6d0442093414081428127432464e85d90ef24382000c007012600a405485090016200c0458001020a11746c089e506e20e4418886468153001c0008093020a1174032c103020a191c7b9832f2d85000604980290016000404588030a12063c4f28d0506e238dc7658aa5163a0e3c03289e72862239c4cc92592a9d0196003806512ce03a40314065800e024c01480010016022c0c78d05154a21b4401850913ca0dc41c78343072238dc9738e3518b6496422e85710b0a34441808453147e28d40bb803f06ae1e3cabf85cd065100060038c8700021a045918ddf19f2024c014818b00ca063a04ec5cd07a101960a3800b00fe19c2000c093005205cc0aa8d1b0016024c00380e902aa00040c38d05154a27846f289e318523cdc436817305ea00a423185850b12163403288430fc60fe408a8a550752190496b8dd502ee02fc1e187930f221c7440c86030e450196436846300ca02740548a731ee23a3c1e3839718e90006049800701d205540b982f50052002c036807f00ca210c000941503162e8c4f18d051e6e2a941fc8671076a0cd42a28d1a866b27045cb811510861f8c51a89c6863302fc8db4233801601fc03986050296324a0b9c0e901260bd400380290aea019404e8f7280cb118c0b98c590b6a07642928ee319ca019492440e9801603a42d3931501d2002c003846302ea002c07480930052169c3b28b231bbe519458e84e919f22c646558c29180215dc33d96630516093438f855d0466170c1db84f321e237ac03f914c846709342bb800b28ca1634156818700fe2b6473a8b9524ed03a60498029001603a404588030a12063c4f189e51a0a300479b8c2906e238dc5528391046615cc99383150b7e16242c69497005215cc46f8e750c1e4af41424233800e024c01480e90016022c0c78d05154a21b4284880313ca0dc41c78343072238dc4f08d7d08ba08cc2df85850b1a0c042298177007e0cd42e683192afe4cc46884335800e024c01480e90016022c0c78d05154a21b422e88030a1227941b8838f068627846be8e37072208cc2df85850602114c0bb803f089a0ea42c6815513c6300415b84ab050a093418dcc0b0c5d0ade2c68d111cea34b42f789b88467001c22e83430622002c401808b012600a420884090e320f1c09d81770022114c2c28233018a31ac51e878f0bce559c1ab423382aa002c268834b05720b04126874d05b64e720eec52b15421722049c007012603b40828103056e0774119875f2add077600381a90a16040c07f80f3001602243408b23163639dc67c8ecb03ea263c3f581dc856f001c4b9800701260414ab7423388ba3c249394093812614340058803011208cc0c793d713ca32cc1b88e37207e088c1108391273a26640f384ab06ae3fa44f78a3c8553119c91b4233812614340058803011208cc0c793d713ca341465983711c6e2a9481f918723260e440d78acd18d6315a119c00708ce56d474e4093800e002c23180e9012605d632a8f28812708cc00381a90a16002c04486810b5a024c58c8b231636377c73b8cf9030e08840fa81e9056205d40ee8e430aba1fac18d4233800e06a4285800b0112169c3b28b19164630046ef8e77030e08848c982a90bd607a49e4828a840f5a8427041f58b1215942e140e9800e03a20eec00b011232cc765822111d207a444f8cc713da0f3a0bac50b001602247368223185232ac1e8823b1a5504861e6800b0112) (ReplayFast.packedGroup 6 0x1fe420938c8003032c05b807f002600f40008007001616f421a40cb807a002c0348105009e004c05b818f1a0a2c7436a8763154a045493f868113ca3b2c71b8e690ac24e347038af716d61b8437180eb0c5d02de005804f002601a4082818f13ca38dc1b88001005202dc401850d273a4f6467a868d2d22179413f40b7807a002c0278069020a063c6828b1d0d0200040038051027e5392034c04f0026002c03480f31006142405b80cb0c324e745658ddf195a33e40c6838f083e3a12065c06901e614240058803002600f402787651a16538c591841f195d02de03480f3016e1424005880300fe004c027818f18b648fc4f285870b16032a079c013007a013c0008007001601440d080ed20e501fe01e804f00e7040c11e4069802600f4003802908e60894034850d0016200c027803d0eca41cc5918647195a39ba034c001001601440768007002600f4239822520e6013e009803d0002001c0058089011600a4028804f027e03fc6828aa500d210d42e2406980160224014806909e6013c03f80730116004c2de848280d301a4027801300160224014803d01fe27946828ecb154a2c7408a927f0b921d8c36a8561271a381c57b8b6b01e503fe000800b011601440768f05002503ce37188e701d73a2c4714069809e00f40058089005247a4009404f8002002c045805101da004c01e800703424a32009c00b0002013c009810500d2022c401923f0a1215842b68cb718b501a6003846300d200f40ba800a80d3013c009803d0002001c48b4013807a013c0058001000e117403480ed0026022c40185090c8e0c441c88a4d159232fc9ce86190ec902de284800b1006022c01e85ad0d02538c59180b7022e33e49b38e3480d300f4027800b00d2022c401923f0a12063c8398c5b13ca16b42d3853d022e032e1b88d57094a0e42034c00708ba00f400581750002002c028803d0b5a01a47b89073000e00041ad800b00a21174036808919ca51446eb8a1a80d300f43408b231bbe2c6460085ad009e000400385770516092c0348187028a03ac43685b9019503ae2bb803d0d022c8c73b85ad0002142c1878e43044216149084069807a16b40058681163230040278577051e0a2c58e8ae919560004044807300fe01a40d684f301d637bc44e8d31100d03ae00586cf0c0a1d1c0a58d2e80d300f43408b2319f21724027c00b0002001c014808901d6041403490591006279434693d927ae38dc374804f133213448df40eb801600a4044800708ce00f400080eb01da03cc07f81031022419420888d322f6200c18884b30d0214d45918b1d098232b4274831b071903ae003803d001603ac4c08655217504863ef88d481d700a4005803d012702241eb403d8002002c01e808b1006024c08280eb024214240ab921313c227946f283711c6e11040e3939d0c5e179458786c923a90486014812100160004177800712e61d4c14f4121807a143400580eb01260414401808b1086055c0c489e313ca3cdc1b88e371d963f9c09040eb800e000443685b918c600f4003800101260cd428481050016022c07585752536051c01e800b000e000419a8509100621b44b985b90ea64cda19ac97305de0aa2168c8430aea29747fc85c106262a845518f3706e220dc7f3945884ff1ba46734093800e0004049810305c603b44b98ff12c82062e1718771273104861c886a1071d024e0c581210126002c01e808b242634145528e3484671dc444b41c78016200c0458e328317062c0908093001600f4045921313ca3b2c00389730a12200c0e3873f26d224f20e3c03d01261424005808b1006048490989e506e20e441c78ecb1c6e158c350418b807a0484049800b0116200c284921313ca0dc41c783911d9638dc2b286a082ef08042244147954627942e081890b0a05143a995028243001c4b980072add047e3a9886d0b7202be4b0826100bd02a64368ecc812700f400080070052262c17784730bc2024c05490271f7a167425984110812047c1ed8825111d02a6286800b1006022c00081031d7e4f5c4f28345068e32cc1b88e37230e08848c98391035e18bc19486e923e5024e003847300020bbc4c59008807b0004003800b007a00040058051000e262c17780af027e42fa000c00b0126022c000838513ca0dc44f08ce31006054c0548105264e0484014858f0a12352c867838f08821584797885f20c1048600580931006022c000838513ca0dc49938105214238dc65989e31e6e300428687972d2239b411186310fda17946958e7502420a2c31c8e868243159c53e40a98002002c049808b070a341455291630002024c005808b10060e144f283711c6e32cc014850d0f2e18c40d78e6d04460e442f284ab17dd024e00080070016024c05481a908724c1408281a08153024c00080a9020a3f346828aa51dce02a40828007005211e40748eab02423dfc864877921c24432054c00712e6051c0bb80ed05a2024c0c5810301fe03cc000858f02a6002c1ac85c515da2a8454f8aa51afa338c68293771b0234b420389fd0152071c5f1901703fa102c11988610a96477a0e3c74d0da20b6c0fe8603169a4c62054c48b091e02a20c5c0010b1e054c00580890a16352a0bbc001028e024c9824147800e25cc2378029226e4304755810302421de48709234812700040a980070126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac12785670aa1013e0008013007a01340a98007020a002c0148089008a063c6ef897d13c63cdc35c89e119c629ec02783af07ee0c5442f8f2f0856164c1a392b90bda27a2027c007020a002c0148089031e278c79b8a7b2ae6054c4f28371196627846719061009e1fbc67a838b062a01443e585d280a300a4003868d0015013e00580892cce1e52026c86d1f69011683d8eab08f21df4864403d800e113c009800b005202243358ea316ba00f4400887d10a621747da403d800e04142278001046d004e0038105001600a40448001002625c4022803d0b5a06a417082a91cb6204c0c789e313ca341479b8c2919662c7433687e10442154c3ae86e51a5500f6022800112e2004c01482fb218600f42d587531fe22224057403d8002004c02280e9007a0bec8618971000e210c082800b005202245da815313c627946ef8f3719661ae47f3866d009a180c02891d5009e218402b40519e6e210c1d7883710be17a448d881e809f59343ca404d800e0414009804501d2000401e802900160bec8618bb513c63cdc33688431fce279471b8cb3185202241e885e5207e032a022c007020a002c014808907ae00044b8801300160f2c009800105f6430c0038843020a00a40058bb51d462d7464780290016001c082801300020bec8618bb51d462d744f08de513c630a44b888430876054c32c885d135e102c85e87e70e2a194201ec4671ffd004e003813f1086002c1e68105005202242bf8013007a063c4f18c2918020a3c79b83f905ce2074145854b01a2071400089711bbe1ae44f28e37008a096c5088a17016e1d0a022c007020a210c09f80290afe004c01e800b0112063c4f18f3707f20f3461482e718020a2c2a580d1051e0714336800112e2377c35c89e51c6e594c7398155008a03ac27a80ca808b20742a580d11e2203348ea834d136900f60008971000e0414005852d20f601441b18eab08f206a4433886902aa1df480085df062216949324013879a001c2bf8029108604140058089000219ac4f18ea3180232ac5ae8b62800f00a4000803d002625f400382e11f8a42fc7fe85ab00e2383c0768092800f001c2d38103005201149ea84730026000401e8484808b004c01e800700160b0c3b2849f1639004e01e8001002601144c38fc4808b002c0038681163a334411a8c8f046a004c01e800b000e1a0458e800106ce1c2201ec029000e002c0448001035200f402680451002013c07f8f8f13ca34147518e37163a2d74318863f0c3221f46af872e81ff013c0768001009a11642d490352765013e00580070352000401e804d008a20040148089031e27946828cb306e238dc58e903f035e18c43cb85e501fe024c280804f09be18e46af8e7104aa28d41a49546809f054c0058089031e279471b86311d462d744f08d7d10fa013cb528615212d013e027800a8127002c044818f13ca38dc0d7837119662004049845e81ff25f422c8ffd0b524ecc1e2890d0abe0a4425e40f391625ad2026c00b0052022400385ad0eca2c8c6ef83850002065c0a4403d800e06a4014800b0112000408185a7060e03cc276801312fa3ff42ed8ebf2182054c42e858513c627844f28801180235f46718e370c6218bc01e9097009a193a079c029000e0c1c2d381030352002c0448001002625f47fe8ebf2182278c4f28801185232cc1b8845f0e76024e2a984df2089004e08180070052024c0054007801600044c4801305de321423983cb0206001c000801305de5c64014800b1d7e3a8c5ae89e506e232cc4c4808910ba200443e823500d213b42ed873120ed01a626f856b100223b2009c007000200a4009806905f6430c23980f309da14bc00588011f1e3a8c5ae8235135d03ce0058007002601a400082fb218611cc40080291f1e27941b88cb301120e3c1a180f30ad608d426f9481208a1cfc10c943f03ca169428b84ea81e7002c400843d1f1d01a6014800b000e004c7c78ea316ba27944f18c2918020224000810300d203cc1e6867b01d6598c27a85011bd603ec51a87ef0692181c29040f388e62dfc4c492950ef23fb2075c00b1f1e279465980892d42040c71b89e3185230041e69663207e032c0e1857d051d032e005867b1c0e03ec05bc7ef07e101a6b1e800a8027004c27680011bd900f614382130571004e00080131312281a009c00102f6040c4c48459000e002c014808910023afc4f28cb306e20e441888013007a176425f81bf17d2168201ec459000257dc5d740138016040c75f8ea316ba1c5a003c001131214b423590c1016e002c2358001131214b480c80290112040c009876902a6061c4f08ce313c630040038069054a161464e849b116236740df803d0e2a5bb201ec28f050e0934127803d0b0213145458a51140501a600580290112040c0a9818713c2338c4f18c0100020f341db9663007a164c262885d085d001e009846b0002262429690190206002c014808902a6061c4f28cb3000e01a205bd0f716fd01a601482a5193a3c2c6ce4007801602240818153000e061a027c72f10f9004e000846b131214b40099018807b331c541850e802700047fe846b06ba4aa2003c3cd0206002c04489e313ca3004659966304465a8411081c303d207ac53e4001816e032c28480b7007a01a4082804f0026063c6828b1d154a49fc0038001034e) (ReplayFast.packedGroup 6 0x3b4044818f1d462d7411a887f10a60742097c0070016006c0358001130a04c2083c0070016006c03580010aee06044bd827101df00044bd84570036002c104812f1ca101962278c8e8037006c0828065000e4c14000801b000e032e2ba8573041d0196065813501de006c0658065020a002c0458107031d052e2d38c22828f21b4484895a826b006c005808b00ca16b43a586648197019400d81050cc600040658065001625e413540cb80ca006c00386fb019603be000896512123efc45788b12ce5032e032801b020a198a032c00100ca25ec06586f3026a051a065c0ef0036001c065847f0016022c0828fcd1a0a2a944f2837113c2338c2c7815300ca000428385bf0ae6158439f9295100218ec0d140cb80ca000409a81490196076a0a4c73f12f65204a1f851b1212317c3a88c80826b006c08280ef1f9a3414552914b000d03be000806512f603bc37981470002019409a801b01de052427680928293002c045929b000d051e39f8de0826b000407780650a62024a077c00100ca001c00d800b0112044c4f189e51a0a3a8c79b8371154a2d740778507026a16fc2c28333000e0414005844f100212241fc838f10fa0ea4adb41358002019400d80070ae62eca077c0650002032c52d4065800e006c0828575260a0192074c3f905ce1c74077406581d20edc0328007003615d4082800112de301c18f89e315420e546888c8a81d30194003801b0aea041400085c912de2a8418f8c0680cb001c00d857510860414000800b0112040408989e313ca341479b8e37154a01940a9858f1fce352cac084f10a0e0f4a032c065000e006c42181050016044c4f18f370f42341455289e5196602242ba85070cda0c5c2df85890b1a331c24889ed16c22e4409a80e91fd2088a074c00b0036001c08989e3195630a46008575108604141e680e901ff1c7448240e980020f34b88882e80cb006c000800b000e0404945401b81d2000400d8fd901fe051c08180650002002cae38d532401050e53a849113f6294c0a181fc828f006c07f8065000203a47ec800b0caa362c0a395c71aa5051e00580e90116063c03281078e96341458e85a70eb903fe0328001003603a47ec80070016022cab7882d1bb50196000801b01d23f64083810300c6041c0818065000203a400d8fd9180d0196083800701d2002c0458d8113ca32cc4f08d7d02aa141c07f858f00c9041e0008107015e001c074814709f613bc27680ff0002041c379800b011636044f18c2918023a8c00d8fd9180e33b41e69663117e19ec07d87ef0692218430387d4828f001c07f858f0002041c37980e90016022c0aa801b1fb2352c2bb82f50b9d041e00380e927ee03fe00d800108ba21b40748fd9111d01966a585710aca0192074c01b0002002c23780eb000203a4298801b130a1bcc7bd80d081d3006c2378001001603a4075c65516fd01960328f2281d3001c00d80d10b1e00044c2800b01120554237888f08de214c6a98d8f065e43e2068c001130a55ba032c1e903ce140a01ec3cd0aee462200dc00b007a006c04581551b023a8c5ae80d10e96323c31a8e20803700f40818007001603443a580eb01d201942c7885d093e006c5528a291dce405c5f1849d098e15046ab406588ae0192074c0d101d61d2c0aa82350b5a24c40748e21163a004c6de40eba44e002a074c00b093e1fe2068c03d020600044b78c070197000401e8103019601ba066c1e9284d032e003800b011236047518b5d1a0a2a940aa8235298a1c3c876920b10b21fcc6a340718e2e002a01ed205000200f403880ae816f25bc3988f7c815f1bcc4b7822f2e15024e379896f11fa5b84aa44071800200f44b78c07000e08d4000803d00160f342bb815523361f6c68d870d13c616242c687f30fce30a4655823b01f5015e2b7856300a31d0c4358a531bd60f040f4824d057100f6028800100de002c044803d031e3a8c5ae8d05154a01c48158aa909be216402b4071800e002c044818f1a0a2a94905803d0fce01c426f886b0f2a29e467e4071800e002c044818f1d462d7443f88530fce00f40288d05154a279465989e31852015c40c881705ce0fa44f4860f0b9a39cc631821b0b0a0a042e24057800e482c3ca887719f90146003800b0112063c7518b5d1a0a2a9411a888310fe00f490587e700a2351c003800b0112063c6828aa52416279465989e3195630a40008817102a0b9c1f4860300ae13f40838b6b0da222ac0f5892704364d9c0888fe880af002c044818f13ca32cc0038e69044608842b881eb1a5501460c789e31956300400383cd0aee598c734819910d651b2009c0010a620c64009403d801615ac3f9902a8027115c005806d15b20e9c1d2963b065e2f64b1740078002004c4be80070b56014447096f0800f00a401e8013000e002c044866b1a0a2c74611871512121112028c007001600f401480890cd601166828b1d06f900f60008013007a01142d58332809f1b444538728808b0004009804505f61cfc026d43f0b4a145c27b40458002004c01e804d02a6001c082800b00520224022818f1bbe25f44f18f370d72279471b837113c2338c600804f0aaa01443f7834919ea0e3c1c5831507da0f8c21587cb2d6218b431c90f080a3001c082800b005202240c789e519663a8c009879510d62e4c48196670b22)) (q (ReplayFast.packedGroup 6 0x6c401a40898016004c0458103011101f622e8b7e806300d400585a70116040c8394013800e004c005801b00d603b40008f051a0a2c7401880a1041d00c601a80070026002c00d806b01da21c2009c04b000e002c00d806b0b72004c9288f708027115c0008035001619545bf8007003601ac076804b0b4e0224009807d006208d44414089847a00d2018c0350b4e115c000800b0caa2dfc00d85b9000e01ac076804b002601f44408031028a49c203ecdc3006900c6003800b003601ac0008d79238a3674018813a80e71304a1f404b80e6002c003807d020a012c01a800101720f9401a80af0c02002c003807d0226341458e8105009602242b0816710821b449c694af0b16316a05cc00b000e01f40898ea316ba341455289e31e6e04140258089026615842b68130815f00d4005807d141e044a054c739000252044b2801b129e267c6a9833c80fb000405780070152012c01a800b0b3601f2057c0070096037c01a40a9800e012c01a800b0112006c000806b01da063c6828ea3163a2d740508965088e1cdc420963b1ac1028634080348097002c02581131a0a2c7401a80010eca1c542d6944a8097006c2dc8035000e000400580a100962594ab794250eca1d8c38a8745129e434c61f8907025d012e0508007006a002c00085ad1e6a012c22e80ea8143006c2dc803500160224003800100d6115c076818f1a0a2c743b280730e2a16b47b8896523d6253c61f4073806a002c044807280e3125480e406990861e8201ac00100e2006c01a898501421bcc0c28733006b000405086f300360ba43a982c5000e01a400580af011619ac6828aa50ae600d4b0b810513c63004000801b0142491c38a828b1e6e210c3368fe707f605d201ac069020a001c00580af011619ac4f18c010ae6000400d80a1248e1c541458cab18523cdc03889850b7221b405489f1108623fc1fc83d1125a152c2f28689006a03a2038c001014201c2057c0010142006c0348007001601ac09f8733248d0286034801b0016044c4f28cb3015e0b8c06880b90142001c283800b0226341455289e506e2278c79b8089020a210c2ba8fe72c2e02ea050c73f0142255a05cc0d1015e006c00380010016040405c8148820302bc00d800112de3fc432c800a81a302bc03480070002002c08f8101176502ee42188371d0e1fbc0d140af800e01a42b9800b02263414552801b027e53a403540698002041c3798069130a006c1749641020e006c00094df01a204d4003800b0116040c0c78d05154a02bcb0b89e119c6278c6148c010036000408381570de60ba41e6882f051619ec3a981bf049605e427683b7048609241008dfd01765bf400882d70b0a201c06782511b1e109c42f8a7082f3040c003800b0116063c4f18c01079a0a2c1258c290cf620bc6828aa52c2e27941b8801b0b7e16142c382d505ae08040bc80bf02ea12ac0e48391070e29c43f783470aba199a0bac01b19b102be0008107000e15dc057410782ea006c17180d1026a00040ab8107277505d600380d10a0e002c1988069000e0344283800b0116040c75f89e519665a8471b8135000215bc2b18b3302ea4f246f589ff02f638cc57b417b93ca32cc4f08de5000e141c005808b00361fbc3fd886b10be1b242f486a90dc21824ac341758206001c068800b1d7e341455281350b1645fa0aacd8502a708440a7c5cd0bca4af208fc01b05c600044c2811e826b00040349536825f2bbc4b0410793ca32cc050861681df180c36840a180360b8c0038507000255345f44069800201a4038c6f30036002c32c878080d3001c068800b0a0e01c4211807101a2002c00d8001009625ec1e580070a0e002c400808b02063afc2b7856313ca3a8c65983711c6e2d740348cf51c0e0e8a038c0d10036000400580ef05c6028409a800725a601c2050c01b05c6002c00081350097001c283800b1002022c11a807121da40ac5af8cad19f20e3c8bf804b014103be00380d10a0e002c400808b02063afc4f28d0519660dc471b8aa52d420e3c07785bf0996002c719801b04422e8467340ef80162004003808b02063afc4f283710a0e0e3c71b8cb30ade158c56640d18036001c000800b01de041c06880b929bd03460688107800e002c00d806b01de000417484511ee214c437989d3020e053c09a80070016006c03580ed000208d41e6822910fe0664441885321ba004c9538a870cee39a424d84c30a2103be00d80070002002c077815305c605ec0974153800203bc23780070016006c03581810e32054c05c815482a700044c2846f28c64bd430f40ef8016006c00080ef12de0f2a077c0070016006c03580ed020e02240c78ea316ba278c6558c01000206040a980ef029f0e640a74153800e000411a83cd12a1041e003800b003601ac000810705d211447b8857729bd041e00d80070002002c083815305c605d40bdc0b90e7e424c1308fda82eb006c0a982e3000e002c03580ed020e00040ba897b27f905d6003800b0112063c6828aa51a6e15c40984153800e002c00d806b020e00042bb81810e32054c237815592aa3e7a0a9c0070ac615bc005801b00d603b40838131800e002c044818f1d462d7439b83d50b1637ac70390dd09b9041e003800b003601ac0008457020e0b8c7b8812f026204d632c85b28263001c005801b00d6) (q (ReplayFast.packedGroup 6 0xa440b7835c844f069c29696f5044e3e1a21ac3f907ea042c19342bd8bde10d213ac22f0b65094e0f5860501fa37ac320886b01a217a43528ae515da300473b89a304360b0415e81c104ea094c0b090f0877b37ac52a886b077a17a440f447b8c0a07ac5444479982a211a23bc0ed020911d608081aa88e7075c1c24471ae420d740d940fd8bde467c0ad80fc88df034483f8a0909d22e843cb8c1488db17a4b1d446b834e04ac1148f691ee6064c04c811e871b08f41c64469865a064a09ac0b3034e119c0c98135065a4c0418d84d90a65119e05981a7020a0d741cc84d72a3911960cb93b8848f02c427685090dea092412381d7040208dc0e881a1023e12040dc443b8fd621aa21bc8430efe19b489e83d1182e563a012c43707fa0f443d886d9004a10ea231c721071d11860ab8dd5089639fc2728b5888bf08a422d4059835a08f40d981d104023b946eb805888bb16140ef4417908615d43878b55195624bc6148f370e76209c03480e90b9a12b420b445b834e0a4408c81d1035605bc089443d908616b4497810d087a197c3f044598452108a22bc1a7045e055c21c44518166069c276844d0a1617e41eb444d834e06f435b44498bce0c5c35a4447837605d46c6444581f20eb41fc444385fe04cc11b82fb024a040a12dc10d237a0a3c14582e7095e092c2f78cd904b613045088d0f1c1510f60868e4d051d10ee19392670be110e60de80b3022510d60ad86aa884706f400582ff024a064a069c3f905ce034c7884417864e28cc52942f982560be2015c02b1bae04fe195816b249500ae0ab8179073200ac0d583c7027e3752015c15702f201c401592a6818f031c20d440f8412047c0a28237066e0cb447c440d837a02cc08143ddad62093460a400180020f72047c001011d10260008dd0880700046d343fb800224fa1f8c00114590f96000963687b700046ad43d7800231b21eac00120410f3e000931687970004a3d43c38002110a04bc001012d0ed60008f588747000499143998002100a1cbc00125ed0e56000840e871b0004761438b80023bfa116c00104590e16000903086fb0004aa8436780021e6a1b1c00115f50d7e000916486bb000482640e78002039a1acc00126910d3600090e686970004563433f8002165a19ec00117fd0cd600096ba86670004b714331800258e218dc0012cdd0c660009612861f0004a6e4307800252d2181c00129f50bfe000894c85f700047a842f9800246e217bc0011dc10bd600093c485e30004a0342ef80024e82176c001272d0bae000924e85d300049d242e580023e62171c00126250b86000915685bf000479942dd8002514a154c00128910a7e000916c85230004459427f80024032138c001209d09ae0008fc282fb00040be42438002410a11fc00120a1026e000809a82df00040b7423d80020bfa0c8c001032105b6000816c846f0004692422f80020bb2114c00105f104960008124844b00043ac412b800204aa104c00108d907be000845a83b7000423b41d9800233fa04cc001013102c600080b08167000405941d180023bc20e3c001193106f600086be8377000436141b98002222a0cdc001033506de00082e4836b000411f41b3800222320d8c0011b2d06b60008c528357000465041a7800211820d2c00108f5068600081b4833f00040dc4199800211c20cbc0010605065600082ea83270004439418f800206920c6c0011bb1062600082f0830f000416f418580020bda0c0c00108d105ee00090d082f3000423a4175800211f20b8c001188505ae0008b3082d300042324157800205c20a4c0011b9d04fe0008bd6827700042dd4137800231fa09ac00102d504ce0008168826300040cf412f8002065208dc001023504a600081aa824f00040c9411980020462052c0010149047e00081b2822700040dd41078002049a082c001036d040e00081bc820300045f240eb800204ac22d81b310e60cb4070966e81bf179431840d1810601dc60a40bb9f62170a05cc0010256104205ac0010d7e3fc2057c001294102a600082f902561ccc71f40898002116c04440a3891607a42648bd1115502860d6947c811700041e6943c8113000435f800b023604dc826407d80020bdc09584710bc238747de84b3082101ae0f5821c8097000417584712a3e3ab47de832d1b45011600080ed209a00fc3334035846a3322018c0010145006e000830308e22624642401381ee3052005c0010d7e469a003c0010d7e414a000c0130096006c01882dd0d76011400d80070b720002003c0131086001c0828035108a3e5a000c013108600d42d680890002002c035808b014219ac332896d10da278c3a2895f19564152035c0350b5a01f4003800b003601ac025803105ba004c01a806d14e62b1433280d927cd01f600d804b0062022403e8013000e5bcc09481ef074d0226009804b0036001c2ba857305ba1aec022c04503b21d5c93c849904be1c1a03ec007002604140258001001613b498485308063004c00d8007001604fc018806a808b006c02589d88027004c005808b00fa055c0c68ea316ba58f404480a9006a002c0458157008a0632044c013001601f401a808b02ae02d40c6407d806a0004005865500fa0224025801b0d76004c05080af01da105a057c0a10016022c01a8001107e063a050c00b1002) (ReplayFast.packedGroup 6 0x38dc5a98de516be33e44d18e7716aa32ac6148c010aee0f348c7892f1256227c223823d055e170c2798497049e16ec144810901ee37bc3a68df0892f227c1e68e07172e117c0768331028a11962058e9e855f16242c68d111c0e2e5c22f80ed021203dc19892bd1a5a05141448609055e1ab222fc0531209111e11a8577079a24bc44f87fd0a16170c0fa84850f2e163428180f7092d04760de811d087e111c6c6415f8aea14242c785c115423cdc222877f153e338c65583cd021a1ac495b8c39106e3cbc482815f132d111e00d858f037a0f745af8cf92cd245fcaab443f803611642bb8e3515422a9466883dd0a320c7e086831e87bb08d46ca411d837a047419a8d8d1056006a1b5c5751086163c1e6914b021a203cb418aa118721fc43f28f37106e254a19ac01b06d61034b348135954a3344387411d837a006c22f8577112a022e08e823d0a16022c08685c9063e2a82045c01b023a08f42858235037a117c1e685770166048c43c8b5516be2d4c5ae8c01185232ac67c8de5125e191449585c303ea227c2c6808b0e9a3a7a045ce07172e022c08281450d5617a4482408b879a03b404580fb118207ac30886ec824702cc09a832b1d8a05ac21f8104823b06f422f8089227201ee2958b54803700a40cb807b003617b40918665011a0cd40cc81751002113c43e8b5516be2d5c79b8cad1c6e33d406f83dd05fa38cc2d985fb02521cfc08e43dd805202340b28031021a393cab985fa866b25dc232859f175e0cd200dc07b12ee065c01483dd003616ac22385e1108614d40dd81bd011a200443e8b5516be2d5c79b8cad1c6e33d417e8e3301be17ec86181310252047470b87710a2e448a1eec029096606ec0de84b7033205a40ed8031079a0f72259c07b032e00a485e8715096612dc0cc817502d2076c39983dd811a2004421887d16be32b417e8cf516aa30045ab8b53021a15fc3278c3921fa0a2c59e86410c160f722b3c8ef0f5512de03d8197218512ce03d819712ee1bbc72f407b832e25dc25987530a6a01ec332890f037600a425b808d100616ac2868567033204c422782d92cbe26ba2b3c5ab08c912de0de8616896700a40cb807b0cca14344bb8655037606f43fe808d0cb200c40b28e4f2bf612cc0cc844f19e626bc5aa8b5f1e6e39dcb5085fa8967065c03d8665005225dc32a81bb037a196401887fd011a57ec0b2850d066a11942c28c9d21de126c25b84b3069237fc086844f21fa26bc2b38b5d0a060eb412685ef139519960ed90c88cab01ec30bc7310c2d01ee4bb8197005201ec22381bb037a08d43fe887916be2d5c6568e371d9614d42f0850d011a4cb44738e331cb233d45f545e192ee065c0ed88fa8a6b16ac32a44478b561d4c4bb819700523d9c211c7050e060d9e02f895c80f725dc2238977032e01ec0de8367006219621b3c0290ffa08d443c8b571c6e2e843cb8b531bca2d5461483cd0cb205941b3407b846a00a403d87fd10f22d545a98b571852379471b8797174219940188165079a0d9e205830b01ee101c62a82db26321b4203dc19700f600c40b4842280f7185c11a8029079a0d9c28687ff10f22d545af8c01185232b433281652d2214d4086857f23e246f4173871d182a01ea29ac199032e25dc2f082350ffe21e45ab8ecb16be26dc014850d0dfe239c38188bf1912257429a8585096643e4216466592ee198e0cb86598b5219560b48e1c86cf25dc0cb81db218202cc1b38bac8ca31bfc9ee461792ee065c625449d8a0e15cc08685bf15422a7c5518f371afa0dc432785cb011a127424386172585193e0e087d88c8f38e4719463f87560ebc1d690610af21a1a31dc3f507e615542bc857b183d18b63fd87ef06f644fc214461f995a26dc1c383df0851185e3fd87ef193d18564ff811103fd18360ca8199190917ee0868a7b14f917e64be81691a9224e47c393b3078a5b7a2f6c19712fa05a47fd84648bd71d8c71c81ae8ba7178c41345cf8fde288a2e5c3af0aaa0fe22ddc5632cad16d60a2811e8b4b18142d1c5e70c51168632b82f88b3b0c5c5a54477964639dc58c8c010386461c147806d08ed166e09582dc8b2f06e48544595848204ec112459184c20bc22c0c2290ede494a122c12b02f224f471f8245082115762bc8317182e179c57c455b8c1e59ec47445578ac611bc9e44553871e0e240428c6a8aa3113c68c405389be014a2a5c10d1df247c4788452f838622b2290d6a1230e22b2288c7ff0a125762287d1851d6211a2281c46f0c81140666b858084eb06ec13a44f789da474a187c187034a0c3c275c11302da0742221c1870372110a270c187034a3c240958f69046e0f9408f81ab04ba420209bc1bf026d13769e489ff2dce071457b44d782ba0f02268c7372ce1132e0c381bd0885132630785e5104d12fe25f83e4898f33441b044c58256130e08f84bf9ed208da131c0e70052043413144bd91d2276cb7344ab890e464c24e96510ac615bc87a44a582560624081408f811e18ba206c12b041208a4206449f889e0a8a24ec159233912562b58eb6891306ec6c6448782be5552242c0051b05120e0c38dd702ae35d424c825f1bf10e1627682f78312069c17b906b03a20e1223fc8531f3d0e8e8db811b074511f60f3821c81b7036c1fe4469821a5aba148c1a7074211a408242438486)))) (q (q (ReplayFast.packedGroup 6 0xef44b4408f8256047c036822507220f1c7d240018116116402e897312d2006c24b808b08b201744b989690002006a045c05d12e625a400d808b06d659a45528cd107ba023c19a408b803601744b48973046a022c3fe887916be33e471e82ae8117006c02e89690aee25cc045805d087e25a2308c1bb1485182e284875311ce242466245fb8ffa22045af8cf90b0a3a122aec237025e353a225c73109650f660ab85b9035610240e8812b06b647ac225886f07b1154e2848d54893b08a439f8c4a856704342b9849d0b7e2a8454f8aa319f23cdc6718cb30c9e157411082b31e5d0ba639882e88a233eec84d44b3837a312a1e4c01b0b1e144211cc73f045204ac71f81d70ea2064c3c38239023d0da600d873f09650d5e28485c90ae61ffc08f835d007e17ec1e4836908a630fc3cf855306ae1f44473436986860da498d85528bf7112c6ea8343187e1e7c2a942e58e620b920a1c44f0ae659d202ec05d2b8903562f780d4811f006c2c787fd11022d7c67c94e716ae38dc5a98de5136e268c5aa8c292296107492c85c50ac603146f58e07138629540b2808f085a050c36882b90c1e093413b80530781046622d8119032604bc9214119866204640e8835b0896114c437910b07b112ce3fe888116ae3b2c285972c8873102c8ea87250d510ce662c811f06ba0d6c80a42b598b20a440c9832d074e0e846ba853285230e6408f422bab422d7a0c5c1bd299e1dd444b40c19eea2f341488bd90f39017600d80c1045e1d4c02e818b03761e2c3c482b504563fc440187150a1215dc38287030dfa05f4421810d05be16142e082d115422a8c03c8c291d9612ca16fc8d705a908ae11787530f121c543c58ff1000e0b7c3788577108604345508537084632ac93c892f113208320c5c01b07ba2d7c67c92e70672006c1ee8b5f19f20b7c0c5812b0456103e1ee8b571d9638dc5af8cad0ffe14240468f3f0f2e06bc5848ff721420ca45b691ca86731ffc00d83dd16ae3b2c2848b5f19f22d5465582350ea615dc1e685c11256161447f924512b90b7e0de8e3d1fe1062e00d83dd16aa32ac11a8753045e16e40ab82d705b2062c13042318ea608bc2dc815705b2006c1ee8b571d9638dc3ff82350a1205dc0468f3f0f2e525c0d788e7161232c472c832909a628c41ab418b8aee0f3449588ff11ad04e63a9822f037a2f7a02ec0c10ea608bc02e81bb180a1e2c3c48231027206d460287050dfa0b7c0d6818b022504e63a9822f0b72055c09c4231845e06ec0da84390166115c0b6818b867208da02ec0c1003608d40c58575040a103c3378b5516be2d5c6008f37195633e471b8ecb088a2a6424482310b82142c0d6805d04c2074439983e5060e08da118c5850b0e0b3c0d6805d0462074413083e5074e1ccc11b803705390b3e3fe879717422c2416744898aea08d41e6810d104e24bc53d83f900d230bc44f80cf0519103e00d8753045e06f43c587890de211742114205803615d411a8753045e16e40ab845705ae1ff43878b5516be2d5c79b852b19f23b2c02c825d0a1606ac2e08b0911ce198426787cd17a5062e11a80c10ea608bc00d80070ffa21e45aa8b5f16a62d5c6558cf91bca38dc7658489081e062c28584bd0b822c245d088e70f2e2a642c28587117e37ac703895d1a5a23fc0ae85ef12561aac35486e101dd062e095822f047e1d4c0d6818b040912f63fe823510f22d5c765932d1c6e2d7c67c8e770f2e239c2b8927f26ce27fc08881d5132a12f2207c01b018208bc00387fd046a21e45ab8ecb09122d7c67c89b716aa32ac6148577079a24bc49588ff0b9213b428588db035a17ec2c29279081e339402283430c0e2bfa2fdc753045e235c1ac4489845e1d4c2dc815708e20b5c28588e7117e1c444ae40c18182122215ac1bb112904762bb83cd1d66170c25b8aa3021203dc659899a8183006c15a8509023a200c11a887916be2d4c5ab89b719f23794765932d018217ec2c785c102ca102c43a95268183006c11a8803018221e22fdc01b056a0ef408e45ed900608d443c8b571d9638dc5aa8c290bc3200ca4b84b2877b08d4401887916be33e42848b571d964cb44e086d1046a200c43c8b5f19f238d42b8850903ea576c5ab8ecb16a637945aa874d17ee311c47382bd123223041de459f846a21e45af8cad16aa30a4413867b05ce17342f78329182a146603c8390856b0ad42444503925e24ac44e93f4804315d442183cd229604345508c3918023cdc655828f106e01a435892b7047600841938905171228ba15ac01b056a163c11a887f16be33e4a738165003608d443f8b5f136e10b42178343035a33e405d82f587520bd215ac2b5037642e225bc50b0b862a845518c01185232cc76585bb090a12ce22388e6856b047400d82b5092f15d411a87fd10f22d5c71b8b531bca2d7c67c8b5519565a0c68c89c124b23e442c489c5011e03bc81e408f8ffa1814205808f2cd90c7e2ba831e856b006c08e82af000304ac00082b508cb04ac114847301510ad611a87fd10f22d7c67c81f516ae3b2c9968e3716a6379473b8b5518522e84584879711ce23a461e82b508ca170c490849688cb37ac696815b08c9125e0f488c5118608743268d2b0835111e33388c106150ad62c68d110c8234b408882bd03aa0ad410e42af846a006c3fe887916ae) (ReplayFast.packedGroup 6 0x2c3a9822f0036001c0008577079a00742848803006e25cc0dd817903021e24421810d1862227c382870305be16142e082d115422a7c551806d00f2021479b8cab19c63b2c20191911c26239c4618686806f001c00d8001001600744018509079a15dc11a83dd16aa2d7c6558cad19f21914495892f0b82152444f803709022a646f58641146a167c08480f71a5a0ca4a5f40378a5607ba00ec577034a069c10482350ffa21ec5aa8b5f18023cdc6558cf915321222005c01b000e000402e8509001605e40c088430aea163c2e08aa1153e3cdc3d68ce30efe45da005c05d003600041ee8b5f19f20392003c00712d2112c1178001000e25a4225822900360b94285800b003a165c0bc858f0ae616fc5508a9f18023cdc6718165272a21d43b9842d085e0eb431f92b9038611a44e6889909c50076005801b000e25a417280010ffe0f240a181ee8017006c00081a5034e127c1044007837a000400d8007003a08f437880370ea61e2c3c2897305260f745af8cf9195a2d546558c290ffe08d438a80b10a1215dc8c785c1125624bc32285850a92227c00584811532381c6f58ab7146a01a411b80110be20ca41e8841b071203dc2f48a7080d3068416c820106b9002e058815703de19fc0054037803a1bc411e801b000e06f400080d91c7a2a9466883dd02f20604421815e803b006c0038509037a000401b822901e23fc44b982350ffe0f745aa8b5f16a630a465689b719f237940348481025600742e080a1028a107c0d0806d1961028601b81bd01e23fc44b980010036001c034848102560f745af8cf90a121ffc5aa8c29195a26dc5a98de5003a17042c38a9916ae3b2c05088e911ce27ac3738e9e803b01a4b4881bd1fe225cc114801b0aca15c409381a100da0bec7fb8cf5072202fc12e93670542305438a801d063a03ea093c01b028a08dc43a801126ce2c4c60a85ef0d521aac370874e823717c420d40698b72055c03440f1806e08a4003801b000203945508a9f154a3cdc6558ce319a20f744b98179030212cc42185750efe163c0b287152c8903968b192e703dd00de00d80070a6e00042bb83cd1c6a2a845528c01195633441ee897302f20604421810d08d21ac40af892f2e2a23fc1178899098212cc10692790ca1001e00380370de208a40de80d98ea2534201bc001034a04d402e801b0a16001c00082090aea17042c28069024e00da050c0a111ce23a4703889b1d3e23043ca4037816601a411b816d0ea608a40de8261268653340e394c7006e136c920861c80d306f47f887530b02534a02ec01b000208240d2882b034d001e00081a50412069c00d81bd000e1bc4104810d01660694005c64b079a08d42e94007821a0f342ba82350a1617245508aa518023cdc6558cd108d246f42e580690c8a03c443d4001803601744b48973046a000400387fd10f22d7c67c800b01b2039408192e7022e08bc0bb817d0eee1dec2ca41178596075c11b41038a121ff411a887916be33e46568b551e6e103c0468575088a33d488185870b81039606c805d12e6006c0058509000e1ff44b4823510f22d7c67c8cad16aa32ac79b8577079a2a642e0892f0b0e227c32080e52322440c03c971681cb01744b48973046a001c3fe887916aa32ac00d8577079a24bc44f80d916be33e40058a990a1217042c38deb146a191465685ed021203dc19485191a59036602e89730036002c28480070ffa25a411a887916be33e473b8b551e6e00043a9822f0b72055c16c82d703ca0364118825d0aea1dfc2e080e5040208940e8814881cb1ff411a887916ae3b2c284932d1c6e2d7c73b808d161232c410f8999022e075434791ca81b31d4c11781570b720b640f282d70aa60804a0580e5044a14ac171400b800e0004117805d12e625a400d800b01b2040c08d816d046e07440eb81b50eee47d208dc1ad0ea608bc1f28113053e1dec28a41038ffa08d443c8b571d9638dc5af8cf916aa3cdc28581030aea111454c85c10b0e0b3a081c50b0ffa08d443c8b571d9638dc5af8cf9047e04ac25e8a990b82161c16780bf0356157408f40d980ba25cc00d800b000e1ff44b4823510f22d7c67c8b5519563cdc60080010ea608bc2bb8a99091208fc3bd8d190aba0f9405d835d24f214947f140bb835a0f9416c82d70117046c171400b80ba25cc00387fd12d208d443c8b571d9638dc5af8e7716aa30a40008753045e006c2dc8157040a0b5c238850b1742239c005812b04ba06ac204400b8b7211c42858753045e055c16c81e5079a111c11080ed00da1022003c001045e01744b48973046a006c26580070aee0f34086800b01160f745aa8b5f1e6e30a46558cf914f624bc54c84368117132c1178007021a006c1e68577046a1c3c5aa8f37185232ac012892e801706f43a9822f0b72055c00582d70226036417d400180ba25a44b98235003600042c7808b0ffa21e45af8b5316ae26dc67c8de51d9602ec28485c10aca15c40b2840b1b3621d479c8f5a8177006c02e89730002163c04587fd12d208d443c8b5f19f2539c0d689b702ca0cdc6cd82f5068602ea045c05d12e6006c000858f011608a44b481bd05fe1c3c5af8cf929ce1bc405884a5020615d44e984ed0b810006045805d12d225cc11a801b08b21ff443c8b5f19f20004973805d12e6006c000808b08b2)) (q (ReplayFast.packedGroup 6 0x6f41eb80b3079e569c58f82a6809f000406d801b0b1e040c05080e70b1e0594066856b09be013c247848d0ac616fc5508a9f180208146f2820d2025013e06684df0ad60594073858f01fa15bc0938aed15ce2ba44d189b7085a10bc02883510fa2331c703811716c2013a093c4df0ad60594073812702861f9c30386a90bee06d45358e370c5106d621681b5085d050e43581f8824f05945128a69085a10bc0da805081fb05942c785bf15422a7c5518c011afa338c6f28cb3085a10bc20580fd0c0e0d4c35485fd0bea5af207ec4df0ad60144579848b147a12141aa40cd82ca039c2c780cd091e123412785630b7e2a7c5518aa51afa338c6598cd1057221f40f387e7232609ba066c16501ce163c0a18c2901fa26bc5af8b53134626dc67c8de5085a10bc2df840b0ade049c0da8255019a0f441f4860f253e3c32066c10901ee09dc06682b8836b0d443038deb0d52295478641278bd227ac1dd860905b606d207ec0e7028630a40b2858f0fce1fcc07e85bf0ade08645768e77134626dc216842f00a20eec2f4812704f60a0c15c83e90b9a033210cc7f30fce30a410c90dd03f307e45b388a6843317a44f58621036b106c14183e881fb1fcc0b28a9f1546338c6f28cb3085a12148c980fd270e10e4307871281fb059407e414382ca163c5028a2514d22a845728b55085a16fc43e856f0fce1fcc02880fd93d60eec312907e8143006c00080e709e213f406d858f020602842b584df028637ac86e80fc8287059427884fd0b1e093c0a18c01040a181c10686a915da2b9c4d189b71c6e2fcc15c842f18921d340da420d8bfa17d42dd420582ca307c4358b6716ea229c46381f915ce2ba408b872915ed07e660f840b0e4609543078cca828705945128a6915862b940a182b9085e312420581b583ce085416d957e81fb059407384fd0b1e52bc5b58795114e181c0da81f90c1e17f46ae80fc83f313f4278864102ca163c0fc8ae715d238dc39480fc83f3102c3548af70bee332a0daca6915ca0ecc21640a181b6059400d800101ce13c427e858f0142158c9e4887f1bd62d545af8b5314aa30a44db8de5085a102c57b860f0343179420d85e91e19028606d81650036000407384f109fa163c05089af16aa2d7c5a98b571802268c4db8de51c6e10bc20581a101fa1b441278c49134a0ae40f3821505b60c020d0c60f038a2e843cb94328143036c0b2801b0002039c278858f0fce1fcc050824f028630040d082850512042407b860f0c6639cc15c8a29144e2ba465986a90c4a086a0d0c24f0fe61f9c0b281c504260ae45148ae914da1c8c21683b92c75050e5128a69057210b46d781e707722dc2050c7f30fce059427884fd0b1e52bc6f58795147e17a40a18c290342183c05041a18fe61f9ca5787950bd2163c20d85e50141050e5348ae5085e3c9c3544103803608d4ab640db8002040c03780db0002040c09e8143003505de2b9810d07f215141fe879106421b2c68894ab28d5057e79b8c290e3a034a0a1c44f10fe32ec77a40db8002040c276814301b6024a0a1c451003503f627884fd295e1904368874d1c6603f406840db80360004081813d01b61c5442540a189e213f4a5780a10da1036e278810d0ae6113c04e887d16aa300479b8c291df2036a04ec4f109fa04342b9844f0fce1fcc0a18a39295e093c77c9105143a0c9c56e809c828704345bc8795118e1c745708adb1442045c59e413d81ca2fec2d783c5121a157c38290d28207006c08185750e1e2d7c67c85c90286069c22c8103000225bc00d83b7180e1c3c5ab8e3716a637945af8cf916aa3cdc2ba823519fa482c0ef8b9716f21624320813d01de045c3a688c72d6e1f9c0688e32827b1c3c5a98de516aa32ac2ba82351256105c09e857a8287006c0818235063e2d5443f40eb88ea03aa09ec1610c1227ac482413585120aac10c4103818205ac00081a702063d12094d52117f5049e83f862701a211b420d41178e9a11ea081c0c108e903c627680e58182069c06cc475074d0306196832f0656064c61f943a814f38cc5d082db0c6102863a6825280d3086c147828903ce042473a4037834e0302005c1a703220e62003c1a712de1bbc1eb80b3000e01c462c40078ea202cc0de81a70f061c0c0fc895f074221bc30d40018016000411787530c22006c01b8007100622045ab8ecb0002002c4b485fb0c15000600380371006006c284800b12d2000403481bb02f20604174849d011a163c1594069806e0f240008007006e200c00d888116be33e4284800b12d207bc77a8369003900de0058969000200dc3a98069060a04a409e4069806e1d4c1178001034a082422780070ffa21f45ab8e3716be33e44db8b551e6e006c0d3800b12d215cc0868d1923222a6453d82e90262029c2c29279093613241ed403780020694104844f000e1ff443e8b5f19f2006c0d3800b0b1e452ca73801d92d20ba439f82290ea208cc3c3400b8016007401b897303763fc201bc037003a002c00d8007000201a40818481022e04aca664069803a002c3a9805d845e16e40ab9252806f0074005801b000e00040d281a7041208d43fe857510f62d545af8b571e6e33e471b8ecb088a00dc08b875304c21ccc14f829c806f2a643fe850b0f2e170458485871c0e37ac3208b791a5a034460d91ca803b) (q (ReplayFast.packedGroup 6 0x344452980f7049a056c2f781e9077e26fa031c0070ffa006c285800110b2018c2b58847276a17245b38aa1154630046598e371d96464c5d08bf9182a03dc126855b0a5e0a12031cd19000d006e003850b000221740d38235079a15dc00d81bd0246018c44d8c3080c7006c0598577079a08d4285885d034e216442a924d276a2aac55a8b93145e018c68885c315422a7c6008c29195635f48c7892b00de16ec22f406f81da042408285f1028a106c34b936480c715dc1e6850b0936227c0e18467125e064c5d18011064a12c200dc577079a08d428587fd1862226c44f924d276a344408e84b701ee0342003c00112de001c048885d037a09fc00d806300de15d4969806480c7006c4b780070002217413f8091037a08a409581ef00ba1cfc178871118dd0176283808d100208d46478b5f195a4a0a00dc96f000e000442e827f012206f442c88550452013c037857500ba180c00d82c716be2d5c67c8cfd24162de407788c7022d006e2278575003632ac3f990dd0f2a47545c98b6716ea39c467e81eb0e9a2a7c5518a811966231c24780a32d3101762278575003632ac495805d058e2d7c67c8cfd0b8a2e5c2c4890480bb15d4227801b195624ac6148f370fe658ec3a18aab0f2a294c5178cfd15462a946598cd100ba018c04e83f90a9a03a204ec0f90af603448ee4063925e12bc0e7405d89fa52bc2a68434809f03040754007800e545a00dcaa116aa33f444187f30f29001e4b7800110ba001c3318855079a08d42bb94e915422a946008cab19a224bc4958829276a2e4c5b38e4d069e0a22003c00110ba25bc00385a90a5a08b2003c00110ba0f3411a8577000e0c7c5508b550b92220c04e8450800f1d4400d800110ba001c42c885512de214c2bb83cd046a013c44187f30f2a33f45508cab125e24ac44c88ff1af6257c2d78bfa809f15dc1e6823516aa2d7c6558cf91256043c645401b8002217406081a712de214c06c8bfb11de16bc489895a8003006c000896f009e018c117875300ba06ec13a8527288e033485e88430aee0f3437986ef2a1e03f408696530846023428785850b7e2a845518c011e6e32cc145919114f60884b508cd903e207b4368405d80c6000402e92470e66013c00d800100ba039c22780630de61e040de880110fa2d7c67c8b551852491c38a8753045e04341e885e5058a3cdc227810d2ae615cc655852b2c2e24bc53d8cc716c21a2202ec063045e00044b780b727fa02dc031875300ba00044b78063016e02d40278801011a08d400d887f16be32b42838ff7009e02345ab8e3701be38cc5a98de500c6029c0d7815d161e1922031c00100c606ec4b780db047a1bcc72f40db8002018c0dd80cd003602442b9810d009e25bc28381030ca642a4046858f02ca16fc5508a9f15463cdc67183710c9e172c06d87730ff6068a081c0cd0aea210c28383cd021a594c07e858f02ca16fc5508a9f1802338c234828b272a21d473a40fd83022dfa066c17916fd018e03180cd0e66000407e40cd8002018c073801b019a1cc4000806301fb25bc379823d0d650336227887f054601ea031c04f0036000405b80cd00c601ba06dc58f22ed018e227857500c5033605b8229000225bc06d80cd0e7e1aca066c0b7009e006c2838235019a21fc2c6858f16be2d5c0f7845919f238dc400808d29d2037c719952681b7000439996cb009e0004377808d1002006c283823510fe3cfc5af8b571cee38dc5f480df1c6634ca05bc01b009e02dc0009516816f08d42bb8063a5a621fa027c00106be013c11780010036018c07385310de6491c0d6824900a2113c38a8731037e04342b9887f16aa300479b8cab0a560a3453d85cb1b0e1ac2031c00112de036c0318001009e036c05b822f17f616c459c40b7803602dc000804f01b61174117875312de3fc409382611fca56ac0e381312c3d036e05b801b009e000406d80fd0ea608bc5fd890d0b62159c16240fd8002013c05b801b01b608bc2d9896f01fa49e445888fd11ee1dc44a440fd8002013c05b801b01b608bc2d9875312de03f439882c511d624f207ec96f0eda33b206dc573021a113c0ef83cd10fe2d54600852b08d2162cb8a40b7809e1d4c117800112de082406d80b701fa04ac081851b17f616c412f82d7072e017c11b895d065a5a72093c1ab03363b72081c12b045e08fc3a983f1013206ac0cd825d05ae0b4c2db820a816f1d4c11780b717f623cc16240b7816e040c06d8209045e08fc4b783a7073e02647d688f719da22c493c876c82071d4c4b7832f06561e7493c88e481fb00044b7801b009e036c117823f037a1d4c11a8577079a040c43f85850b0e162c5aa8b5f16ae30046558cf91c6e24bc49585c9094623fc6f589f112ba233402f84130496202c14590dd021203dc5d08d2c81b708243a9822f0b72055c16b829104d206aa050c86f1c89013e000804f06bd0246114809080a308a44b78808809f0144027801b01b6163c000896f03be018a028c04f01fa028411a805081fb006c000804f01b6163c03780cdabae1c3a028c0db02ca013c206801b0002039c2c784fd09e20284387805116aa2d7c5a98565280230a44db8de51bd610b42058a550da203bc0d040a1800201ba028ccbd0e1d013e027801b089e0a8c06d404f8036036c2c7800112de0824081804f0dde) (ReplayFast.packedGroup 6 0x6a40058001018205aca978c090cae0e2a051c0010182082461f8657076a05ac056400b800208d42d6824319a616a406087fd001602b41c5407b8002005c2bb850b1dae304200bc0010b5a082400b807b0126163c0478b7f12da1d2c0dc817b02ca2c8c58e89a315d213a424390970d92223c04ec8531aa61ab415e879f05b6181c60f880501a218c2049c1852185023e00085ad0eca2c746688b2319f208d42c7887f1a8a482c39b8d3710b613f46f58e0710d62e5c4829384807b004c01e407b8002005c5f88b2319f259a4000852d12e2082445e807b11ee12ec1d386f9016501ee29689710412233c466926525520cac64e4059825603041048410803b04ac06082090251005e060820902d61042001c905172227442484001800606ec000897323f5001e04091448007000442e80070002214c2dc8c63002e000c00e8059089e01ec7db40038006001c031c5b902ae5bca02cc01d0006005c003805908ae01ec337401d800e1d4c2dc8003047a055c16b8705248d005e0038753000608f42dc815705b20b5c00081ef238a08941714007800221740034011871e0e2400b8328800f000c008800700390146b9782f6800f000c0148051000e113c000857500c614240478fb716aa2d7c6558cf90b8216242c6806b0d064adc30c8848811f01440318003005214240038575089e00043378b5516be32ac3d68cf90b8201ae42a93b500d5018e0038003005215d402880110002069c22c866f16be2d5c67c8ecb070a018c2e040898b1215d44358d11062619b41fa80f91e210146001801100a1006e2bd8c1507620fe2008c0030052001c11e80110112006c18f8aa11dea38f4276844c8113000c0148011000e15cc22780010cde2d545af8f37185233e4a5c8f9102ee4ed2008c003047a25bc3798011037a397a008c0110006001c0148089011e14a428e8c59121a3194360408f8006024a044c31f16aa0192008c0030de6001c11e80290a6206b42268249037e024c2b9810d089e0f3418f828f15422d5450e8ef5297230dc1644007800607bc003801112d208e2008c00301ce00a40f7800708ca142411e80890ffa1c5c5af8cad011e064c0eb80a8800f0004001885910aa039c11e80890ffa00a40038509006e00442b5884710d601745508aa318520dc471b8ecb01232aac5b0949711d2004c04888ad17ce1794314869307fd024624584ad2cf20e2202ec41d1a22171a008c02910aa039c3fe8c8f1a2e2d7c5a98b570b0a16242c68cad19f238dc765841d1a2228fc52a93b5077e179c02e81450326004404880792acd02462c4858d0c82004c15b405d8052039c0f791c5044a0d5a01bce3d19761c5a003c003035a03040f7823d071a0e8cb978525078a0ce40978c7480070004001822f000e25dc42e8534800f000442e8006803725a4225400780061d4c11785b902ae0b5c1308003000e142c3a98157045e16e416b824b0036113c08685731a32172409c8aa112d230041e6828a8037000c3a9822f0b72055c16c800110a607bc22984e527e5001e3a9822f0b72055c16b800110a625bc38889f0800700040018229003600dc00387ff0a16000c114800110ba215442c809129d245fc905858900ba15d42b682c70fc625a42258e0716be2d5c51f808d195a38dc3eb405d806e001c048917f0b12482ca74800110ba1ffc2858003045204ac0f7808900ba02346ab84a709523aba048c00110b2217401b80070ffe142c001822915462a946598e371d96334441482c7276a02245ba808d207e472a01bc00110ba00da037c111021615ec0ea847c806f001c00181a708b21ff401b8b57058e11aa01bc037000e000c0d384590a163b2c5fc889908d615d44b494f4806f000c0d38459000e15440038003034e11640008859006e211c68c4037800e142c01b8aa30b9101ae2c48b931a22227cb4c40378006001c0d384590ffa000442c88550a1608a471b8ecb17421e5c60a815b0bde01ac2e180371542092c0618c29271e0bc2035c4590002214c2c28c6300c730f4584812c806f170c54f8d7d05720afc0f5869d04aa18a2001c0010006065c00dc97710ba1962001c001000e000c286885d10aa216401b80630ac615bc00d858d1a224f2452a93b5077e15ac4148b5516be2d4c6148e77195a01bc048860f050201ac57b409185ce0f4434d8fb90ba201d415b406f84fa004c03a91dc80371ffc68b917f0ad6211c5508a9f154630046be8cb306e2006a031c85910aa217428687ff29d22a8454f8aa3154a30046be8cb306e23344414899d11064ed400d8d110386018c14282ab0439018e31a801300ea04d200dc50d0036004c0318c15049a467c36994b280c702040e0838f0c7a59e2009c1090025006e2868075040d000e003800110ba000c00d8037821a113c42c885510ba142c2b98ef51a322a8454f8aa3154a300479b8c291afa32cc66883fd07f256e44ce81830a962ad452c860f15ee07ac3a68e6d1066005c34d86c48007000442e80030037065c0a8400380022174003801b000625a422580b3037a069c01b835d031606441ad876b08ce252c7748936806f02cc01b4003800e142c000885510ba1ff403185630ade01bc2b580910b1a34442ab888314aa000c00280f702b62d4c1df82b681231ff4115888280df216442a885d249a4ed43a1846f1bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x30a417385ef00a62c8c73b8c0100d21ef40f18b7a8153000401e8971029609fa026c001030a1c542d6804c81272e245b040698002002c01e81db0126169c227852d04ca1ee201ec00b007a142c0348b23163a33e4668920b29ce17242c488b880d33044000403d807a000403487f50fd2002c3a58c1122e22c8c58e85890b1a33e466883610ada53a203dc0010b5a15d479a403d800201a4005803d012a01ea053c5af23150256000844f0b5a15d43b28b19163a32ac668892f097221fc3d1843280d30004005844f058e334cafc8b5f16ba18043a48cf9197e0254368920b00d100f6000800b007a01ee37d820e80d34e3467e403d8002002c22785ad0aea1d94669883516462c743f38cf919a233f434a879480170004005803d00d2143403d81a90ebe05e40c6874b182202344018d2106fe47f45918b1d0bd6181c73b84e9015a088c06f8b6f095e45ba03dc00100d2002c3ff850d007a01ec05385a70eca2c6c76588e911324f4a053c96b033204ac0c2826b1c3a1ce484a4069800200f4005896500d206a40bc8b7f079655bc283874b011a163c0b280a70256104494a83110e2a05ec5918b1d1cee268c6568cf915d213a41118db3070e16fc36481af094e150483040a78002163c2d3875d164639dc4d18cf9095616fa034c001007a002c03d81990126169c3a5875d16322c8c58e8c011cee268c4db8ae919a2029c0b2885d0d922fcc35686ab057a02a44d7856b00d2020403a95de80d300042d3803d0016461481f907f0a0223c41098068815300042d3874b0eba2c8c4d1816517e62c7457486c9001626dc73b8dc501560204b3340a7833216a49d9890d0bf1023e00085a71b8d01ee047800100f6002c283803d0e9630448b88b23163a16242c68e7719f22ba466880a729d220a4b6a8d57094e087411181eb05620204054887f057a11e2054c855249a36ec2ee8c14811f00040059425182101ee000800b0a0e169c6a28f350eca16242c6856f163a334441496d506c100f6000800b0b5a00f40d482350eca2c645918b1d163630a473b8cd11d9601ec28687ff188e239c47480a710f21f2444e808f015249349da8ab516ea02b40408669182a17c406340ad8a1a0a52054c0010b5a1d9458d8ecb245a143458e84e9164639dc04686311cda4d52047c001035208d42d68765163a33443ff887916363b2c28688e70f922c8c73b80a7188e2c646148c01249a215400987952cc60f4433480192ccd01ee000803d035208d40cc80932446000401e800b035216b43b2819912e23fb458e8cd1046a16a403d88792a7e148c1ca8bae80f7000404985ad03521d9458e8cd1164639dc03d80a7011e0a62053c0752d29023e00082350b5a023c00985ef0619023e00085ad0eca2c8c73b8b19185230040098c1500a6598c04087a680f725c4931403d8002002c283807b02f200f43af8681164633e40fa808f031a00043408b1b1d962c742748b231cee0234401903f04464cb43cb922d1a4d023e7a38000807b000403d81790016141c2d68fd916fe06e4013817b0e96023458c8b23163a17ac6008c291cee33e4274903f044608840fa864103d6079c7038deb022200f47f486310fde21ac33985e9083501ee000800b0a0e16b411a8f350eca351466985650ae22c742c687e90fea131a02cc8c100af1ff447388e90f9e2d2c2f28bce808f000458d8ecb0b4e1414b758476802f169c179400b8002005c0058665030a169c0d480590eca2c6c7658b1d15d22c8c73b805712d608240b2874b10ba1ab436482bd00f6029c2c285d909da3024aa5890d008e24d444c88e911c61b9c04740a78002005c0d4800b0cca06142d3805900ae21743a58765163a2ba40b286ad057a01ec35586c91646268c5f98cd11cee2c646148c01212e121c1608c55011e21e42b585f51b760a3c1a087cf042a0dfa047c7f10fca36ea03dc0010eca2c7427487fd0c0e1824746879708f1016602b896b04120a9464e88b1065637fa02bc83d044d005e000800b002e163c02c850b00ae04ac0b991e129ce3b4c3008aa50e922bdc06b40578002169c02c850b002e163c005874b1822015c7218b232a2606e473b89a30955017628d943e80b30824005801700b204ac1bc800102ca163c6088b23136e02bc1d4833680b300043a5801702ca0824005858f0b4e1d745918b1d13462ba42748487212e1b2402b9513037202747cf4057800205943a585a70eba2c7457486c919a22c8c67c89b71346163c42e8ee714560cdc43f88810f8e15ac02b40178412030405c8001001604f428585a7061230445918b1d19f2334400b817f0ffa3b44669805d106a220426f87c910d5005e0598209027e0ad2005c00b00b200c402c812b0016005c104808f00f606e40598105028a0004285858f0b5a1d2c4988e4316462c7458d85650ae2268c5748ecb212e405c36481e90922381c9b38b91014e247c3398d210f86238a053c00112622c64655854315ed01ee00580170002142c2d6876516363b2c59189a30b1e390c2b8856502ca1d2c84b901703d229d45b78e9f01b90166000800b002e01640d4885d000206a45f88b1d19a22ba459189a3163232ac11a85ad1de621e43f281650e961b245f9886b183e2e4c2a1890515ee285484b857d0b2637aa02cc0010b5a15dc2c78e4280170164000801700f6) (ReplayFast.packedGroup 6 0x363402481b90b5a1d9458c8b23180239dc67c80270aee061c095806f023e0fc4038816d17f649e44aa825f00be2582013c00112da006402480270b5a1d14005802b0a362fec01e85b104be061c0e3403d8032002c2768bfb0b8614ec2c58e070079021e000801d0e8e0064005885d012a169c04387650aee158c2b78b1916462c7473b89b719f2334443f8737110215ac04c8b350f8e02742e3858b09b9027627885bd1bd610a42178a5509ad0266000887f0ad6220439b85a72c7613443f38af716ce09540e288a70dbd02560008209030e04ac11f86570166047c6a78236810f000400585a70d8e1d942c3858b16322c8c6008cf90b9213f4a57803d815e5c2200ec00104120064005801d12da36340dc80490b5a1d745918e77007a15dc0c3812b098601be000800b030e01b40d580a504ba0a6c0df8bc10446013e37c8da0807b006400e896d04123634005803d009e05b40cd89ba809f04ac0058187041200ac08f8bfb03560e6cb2c404992da08247018fa7065e37fa01ec01d003200ac00085a70eba2c8c67c8a60805725b41048d8d037241e41c9839f01323eb4034401d8002006442e95eb046a007410780010ec62c746688ae91632300442e95eb0ad6440400585a70ac615bc0158ed30b1621dc9e487c50d4a1ab42fa85ef02c6336460a81c1050d00ae000856f0ac61d8c58e8cd115d22c8c4db885d2bd6137c2b5910109e216f46f5887714aa1f1c3e284291e1a1a9200ec00100322174af5823512ca1d8c58e8cd115d22c8c67c856b22022c64104800b0b92171427684fd09e216142c38deb09220d842688a110f7e1f141da86a50eae1e742fe85f50bde241caee85f28033000400580190e8a00c42d38747003a04342b98765163230046148cab23662bdc5b4843d0056296a018c1a702ae16e40c382d704ba097c1ec402b8002113c2d3810d0e821a5c186401d801600740c3804e803b0004078800b0b72055c0d380a1073200ac00e80c100321d1c2d3876516462c7473b8cf915d213a42e180310002002c32b810500da0884b5084cd19ce39c43048049174227ac86e40198016055c2dc8019019600760d380c101ca2fec00e8399078a31da00cc001003246c2018c0b3074e17fc1338bfa803313b400c80cb01c9006600084ed034e002c0ab80e50ec62c6458e8c2919a24a2c22782c7003257ac04a80b3041e1f0442a86610b4e06741e8401980021d8c58e8cd1164633e458c8f37034e002c0ab85b9089e195caf585c510a60b248f5810d0605002e0008019007a1d7c0d4800b0062142c3a58c111da6460c5918b1d0b12163c2b68e77195a13a42cb8803011a586a01ec001003206a4018850b18222c8c67c806f28aa00f2037c001003206a40188c11164633e473b8b19195630a4285800b0b5a210c2ba8a15125e07d4721889f113a16342488641172203fc0008019035200c4285800b021a01ba01ec019190d00c60008019007a06a43a580310b1e45c202ec5bf15423cdc222877f1a5900f60008019034a002c043803d10862dfc04e817b0e2a017204ec0010016021c01e8843003206947cf8555006205943a581a90b1e2c8c58e89a315d213a424390970139021e00c81a512da063201ec001006200643a5803d0e2a16b402ec5a729020174034c00112da3f0201ec00102ca00640d4800b0b1e1d7458c8b231852268c4db8cf90582121c84b958103d20c2c07c810b2d2e38448b44031803225b400c886d0302223a00cc00b007a00640188001089e169c1324019800201a401e800b089e02a40c280190ffe334c2d6896b0cb1006601e80a9030a199400c80010016113c3d94019800201a401e80a9030a19943408b231cee2c646558c290b5a002c22787fd0fe21f94059809f10421d0c55a8b910a86021c18687e10c9a17c40f580190046086a043c0011b0a1d2c3408b231346002c07c857b02c2079c043409f80021a0458c8c290b5a00f4054818502d2002c42a85e90e3a027c07685b481530004034800b01521ffc39e40a98002002c08685a7089e01a43b28b1918520f446008ef908d22c6c7658b1d19a22c8c4d1830d007a02a43a580530bde02ac43c869b015a00649b2814d06fe23a426787af117502b6000803d0152002c22780690b4e04341868765163a334458c8c2900a617bc05588790d3621643a583d118023be42348b23134639dc83f8ca9029a381c9b285d10f2902ae000800b021a169c22780690eca2c6461483d118023be42348b231cee1fc43f2882110d62ad46f584f903d241fc10e801920ad02a6000800b021a169c22780690eca2c6461483d118023be42348b1b1d962c746688b231cee32ac01e87fd0b9a3a3432e8853080215fc35891f1120a2e442488b2709f21212034c03d015200c400080a9001601a422785a7021a217461c80ad0eba2c8c58e8e7719a221f405583ad075e2dec6e281e32ccd02be0e286d0815b1d2c00040ab8002002c2d3810d187239dc53289b707ee0ddc1c083830856056483f40a9800200f44b8827f0b4e002c227810d01522c6461482e718023be42348b1d19a22c8c4d18e771e6e16a40b480690e96014c055968f10fa214c42c869b015a1b6c1d494032b5902b6000800b021a169c227879501a6381c27a81e904e652c2055c001007a25c413f85a70016113c08680a91632)) (q (ReplayFast.packedGroup 6 0x1c94696848d075a057407c8070813300ac00580190a0e1b4450096e71a6608841c3834719cd025600c85070b922a8c1b8802b011a200c380842480970004027802b0016012c2d68087a9021d5c04380f324f1021e4b6940c8107105431d407780320234015850700161854320405f801616e40ab886d030237542298c5d1d2239fc2728df880b30004027800b0056061c02c805f0e2a16b4037c9670489017e000800b0056061c027834d00320164401808d0a0e390c3b28ed116462c7458d84cf1cee13a476582231cb218c447484af080a472a02cc0010056014c2d6804a80a705e439c9294809f000400c94e9154a2a9c6688cbf2daa20a4420884724d1012e0008f35003100ae00085a700321d945918cf9005615cca74402b8002169c025876516363b2c58e84e9164639dc01580190a0e05e402785770ac615bc4b3818d100602342a98ed111d206bc26a964b0a41013e00085a71db6012e000802b0b4e0064283800b0eca2c8c58e8e77195a33e457484e9009617242e385770ae6158c2b7858b079637ac0469193146a06bcb50822106520e1c210834915c6107c3a38648809700ac01ac181253100ae00085a70032141c3b28f351a8a2c645918b1d284a158c2b78c291cee3344b6a882906c21334110821d010201d40e2827d00a62aac3ca8aad080e17c40f0401d800216b449786451256227c44e8af7172a28dc19383f50756597200cc001001600640ca866503b600ac2d6801d16ba32fc3ad87450b56175c604851304be071a00ec00b003206543328e5b046a364400e402b800200740058019032a19940ed85ab005615fc1b288fb17e225d458e885d046a334443c8ef3009600043f28bf1163230a460082350b5a002c076835d00a60c341e8803f104217bc3348d85005d00ae000800b0032065433285ad03b616ac01589752182177c086884318122fc429d830d142a2c642f785e91802241414594d7172900ae000801d001600640ca866510ba00d200ec01903b6002c2d5819502ae00740188539128a114c1fd851f090500760058019009e0654332801d0afe00aa027c1db032a25d447d402b8002002c00c81950cca1a0458c8cab185230040ab85ad0b5608d450a892f003a0434145854f04b500760ca81570b562d1c051823e803300ac00e80190a16002c02c805f034a110c0278b1916462c7473b8cf909d201bc2b0856d24fe4e346c289ff022207fc03b80d1010615ec708815d0bde01c612b89bc80df013c5918e7700be002c02c81870032142c095806f00da06ac111825d241901be0c3812b034a130a027c00100be069402c802b00162104340876509c2259c7848715271a1304027405f801601640c3802b003a0064285805f016601a45918b1d19f233442e389a104121312034c0010a16002c42087630daa26743a386d116be2d5c5008e7719f23b2c93f85c70b0e160a02fc00110ba1ff432b95d9110208fc2c58b5d13924e3202cc0010056007400c850b0016169c2b985770eca082458c8b23163a2c6c6148e7719f22ba46688ecb007a544c0b989671e123dfc0dc80ed06ba49e48c9803f0092130424c88d5121a43ca024c0010ade158c2bb85730b4e03149e48deb198e2dbc60a8b2f16c205742f782e707fe17942f388ad109e238c06e86e30d9100f642e8495110249fc3f288768057000400e80190a16002c015803d034a460c2e4874715422a8c55380491e6e32cc7658cbf0886210434087650daa2da45bb89671e121c543688a0113ee013c26080dd2dce12bc5f38c1702160752027c00b030e35dc24c403d80020064285801d0056002c01e84e11dae1a0201ec001007a0062023c6ad0d923faa015c0010b922a945538cd1197e21044d9401d8016007401585730eae00c201ec5a71db60002015c0010032002c76d91830b4e1d14018401d8002002c015803d0cae0004060801d020206ac00c802b001600f43fe81a702ae16e4285823f05f204142d385770ac615bc076835d020e063c3b28ed10cb647ac1338b1d163630fc24c84e91d961e7c2608deb00b221aa00ec0190056002c01e81a7003900f60d385b902ae21b4953839924950076000800b02ae00742d0402b834e002c2dc81570142030400c80b3074e0c6c1cc84d906b62f64299879d096a53b4080800e803b00042d3876516363b2c58e84e916323004721800b02ae142c3fe865717423b4402384cf17a6151c14580ed002604145bb806d293d00660008019003a00ac3a2803d0ae615d4034844f10ba21fc5af8b5d19f232fc420927b271900f60158745003a0064005804f034a017c221803d00d30694005844312da3c24a40927900d225744868bfa807b000402785ad0eca2c645918cab19f200f42e4405f8002006400e802b0e8e0126000810d0b4e1d9458c8b23180233e423491b30b92171457b8048809f0004227885d10fe2d7c5ae8cf9197e172495285c51082012627891788057007406580010032007401381a5001600ac221876316322c8c6558cf90b9213b401e948100d100f6000896d0b5a210c4978899009d00ae000801d021a169c3ae8b1918020a3c2348b1d09d22ba45918cf91e6e0064013800b042e17242e284f10b0e1244b8a8a1103b208441e985f7185e10641f940278002113caf6401d800200640058209003a1d143a3808712da) (q (ReplayFast.packedGroup 6 0x6400d874110ba16e442a885910a61bd42b985a7089e1fd46e2802912ca2454b85895f0a761d140af8cd480530004005810d227615cc2d3852b154258b42e484ef0702381c2a39104803700ac00040198016000400380e70df606dc0d685310032069c00786570dea092419d94f68033001c00080e7089e217443f8b5516be300467c8262801f001c0d681b702ae069c089400b8052001e005800f0b560654003897502ea3872003c0190096143400787ff005a113c4418b571d9623a444c801b12d6487c0008019005a012c28687ff089e220c5af8cad001e002c00d82c32d2225ac5ab8ecb11ce22fc474800716ba32fc5aa8c291e6e16ac3ad87450e8e3f4c4ae890708261efc0178407075a03e436d8668805f1b4436c88a1083617a43ca401b8002006c02580190a1a1ffc016844f11062d5c76588e916be32b40038b5d197e2d5461485ad188e22743ad87470da239c43d48ab301f217c4203841b00ea118a00dc04b003214343ff802d089e220c5ab8ecb11d2239c5af8cad000e38dc5aa8f37011a38cc72c8ba101be11041c782fd09a6232c5b78b7715e229d44568569003500b6000804b00321ffc017850d001e002c03e896b0b5a08d4016865700a621744d7806116be2d5c3a38cad1d96239c474922d188e2274008c6d115ee28e45bb914f002100b600781990256002c0ca82f904e200b411b402f8016003c2d5802f02ea0654917402f8002169c025800f0032002c3ff8765163a334449982c311a20004026804b003214343ff85a70eca2c6c76588e9001e2c746688675163230a4600800b0b5606540ab82c3046a311c44e8879276a47149268a1305f62ad408f80ed061a0f442f7802f0be10136000800f009600643ff85a70eca2c74668867509d22c64614800b032a023432b8e33011e396406f81af02ae0b0c326819f046a03b4173404b8016003c2d5819512e2012c1a5805b009a09fc42e8059121201843a285db00be145c0e3405980b6002c3ab805880c30004652870e80b3003c4b8805900bf002c130405b8002003c4b8804b0696002c30688b5001e002c4b881950cb1012e007800b12e2012c1ea40598016003c2d5819506cd012e00c808d001e002c4b8860d089e2004025804d04fe26bc5aa8b57185238dc31786310f2e2e840d78e330c0e19a4027c0f905b5012e00080190057200439e400f800200ac00c85070096013c00785750ada016402d858b24fe47848b88aa3154e18043a38cb31d9632fc368806113ee01c202dc00100b2012c007856100560064005938d1b0a2104591825700b6020403a89910af630540ae80d480b7000402d800f00964e343008af7009e210458d8ecb164632b473b85610ada381c5b580190aea141c11084410dd609b202dc001001e012c9c68841164626dc58c8c291e6e15b42b08deb00b2006402d808100ea26442bd8c150e3a1b6c0ae906110d62184215405b8002013c007804b271a21045918cad1cee2c6461481110ac215b47038059003200ac283822308821fb47f487950bd21cb202cc0590032003c025856d0ac2013c005802b030e141c0ab837d089e1ffc1638d1716ae2f4c267933480b3000400c800f009615b42b0804f011a200c02c860100b6017c320927f1492428202fc0011082191c57b405b801e012c2b685610aea013c005802b030e16e40ab807710da06044b3805f08a6139c090400f809e002c01581870032003c02d834d00d221748af405b8002013c02580190a0e0234401805b04463abc5048cb3095213a458d81af01be38cc3408b4a80b70004015812b009e012c0058187037e129c71f871523c214f402c400f800200ac095804f0096002c0c380190b72055c0f78053023e386405e886d08a6016c016800e809f012c01580190a0e002c02785750ac215b403d8087089e217404a887f0c822d7c2c594a6812b0004227885d1b6e210203dc0010096013c2ba8095098250fc38a8765199a000404a804f009615d403d83c3089e00642838d450eca334c2668b19163a1fa43fa822118523344040807510fe19a42bd924c812b0004025804f0ada158400c850700164e345e98d3d108101ee025804f0ada15842ba80190a0e023403d8095013228245748a4b14da13a40d7809b0b160d1467a83870fde0c541ef8427085205740b1885f193d026e0008019011a06bc300804b0ada15849c68e0715ee1d1c3028e330c561fbc31b879510be1a9204cc02b012a1c5400581870032141c0468223037e3c1a04ac04b009e15842b6805980020064046850700b101ee4b2800b0056061c03b948100bd01de0008019011a141c00580652c022d7c5e98e771ac9013e005802b030e013c38a859080a7002c2dc8052809f0004005802b030e0064283804f069a35143b28585163a3344029885d0e1e083a029c12b0016061c00c815703de047c17d809b078e0974230404f8002012c01580190a0e023402780530aca15c402cc76516462c7473b8cf909d2088403b84cd0b8d013e0008019284a1d92025c0010056006428380590096460c79a85c900f61d1c3008aa3154e1b446598ecb197e27dc027848b00c201c626a91510441013e000801900b2012c03d804f12ce460c3a38f350c0202542cb86d1142e27dc50085070b922a8c1b88cb31ce22a84015800b2dce0264040807503aa) (ReplayFast.packedGroup 6 0xc0bf800b000e039c71e800710da05e406080e52e5e16bc1e2841125ae0d72001c007000200442d685a705d600040058017089e000c3a5801f13ce2c8c58e8cf919a257ac92c81150031007e0058017000626745af8cf924b20454320938d19b9005e003800b000200442d381890e2a005c058800302560bc471f824b03ae00ac3a5801d1b6628a46be8cd1162e279c4ce401d83de064c08f4011800e007c01482eb0016009c42e8011089e21fc5af8cf9136e32b45aa8cab18523cdc00b80030aea24bc2228a99113e007428487ff0b82161c3438437068e058c1f08388803b002c0008011089e15d4013885d10fe2d54655892f002e3cdc61480250216000c0308747003900a60058001004e2174008844f10fe2d7465f8b5f19f2000c2b9884123c5009e003801f0b72055cb79800b0002007c008844f000604340208884803f002c008844f000600bc5918b1d19f2334492c811510fe00660c195b91c0e4ed42b08f908023001c008801905d600040058007003e000c01781650b1e5a8c5918b1d09da14244db8cd104124bba00fc007003204ac0c48017016207bc08f819302de075c76a884c8033000400580170006006400f802716be2d7467c8cbf24fe210419140278002002c42e8003133a125444088410fca2c8c67c841d24fe00f49578360803f001c058801b8eae009a00cc00b002e000c0178b23163a33e4668801f0032006a00fc00b00061424b6a9259105221dc2e4401b800e02c400380c102d6556a008c00700160004001801b003e005c058859b10ba1c3c5af80290ffe14245ab8ecb195a311c4748061245a239c44e8747002100a6003812b041212fa00fc00b0006248c017401b800e000400580170162000c2bb801b003e1d844208745004e03248f14027800e06dc2dc815705ba07bc154808b05b1007e0058235002e000c5918b1d19f2334471e8d91000e08240db80b10b72055c148401b846a00bc58e8cd1003e006c43c401f801600040018577046a00bc58c8cab125e227c3228b2319f230044c6885910aa01ac3ca85c309e6206c703401b8016000c2bb8235005e2c64655892f113e19148c78b1b1d962c8c67c8c29002e1f9446e88d90b8607d42c68d1101f64afc55981090bd2046a00bc0070016000432b80170312006c013802b003e00a438a85ad0276089401b848109d606c201bc007005604ec1128189066631849a3972e80530004003801f089e005c00d802b00061ff4013885d11022d7465f8b571c6e2d546558c291e6e06243ad802d0e8a1d1c01481ad0b9a00dc1998ee518c249e4b97825f05a900de00585750039007e0038017003600ac0c4812b1dbe001c000800b00061ff4013885d11022d5c765801b0cae005c0c4823f0a12239c5fb812b16ba32fc71b8b5f136e32b43ad87450e8e007c01b856b09be01140a2887523820d2402b84ad0711011600381891e76038a01bc00b0002000c3fe802710ba22045ae8cbf0eb61d1c5ab8ecb0a12239c5fb8e37292e2d4c6f28b551852178401485e50bce0b6c3218af7169605743548b770916181c465401f800e002c00080030ffa009c42e888116ba32fc3ad874716ae38dc00d8657002e062411f94970a123b2c5a98de516be32b45aa8c29046a48b49968c3d0bda00a4738801f05b6190c51a815d0d520ca43118390804f001c00d801700c5006e00080070016005c0c480030ffa195c3a586cd0ec604ac58e932b06c5005e000800700061ff432b85a70eca2c74668866f002e05f449981ee802f000400580030b4e1d9458e8cd1164633e400b8019807a3b9a00bc00b00021d2c00185a70eca2c74668866f16363b2c2748b23195a2c6461487fd0cae07bc00c80170ad6137c00d850928b65b54048899c8037001c0f781ad04860304aad819106ba0d6c672839d18b25cd200bc001002e000a00cc001000e002c3a580030b4e1d9458e8cd10cde2c8c67c89a3163232ac61487fd0cae00dc2bb8235035a191443c885910aa01ac02285c3020a13cc0a28fd08007000400380e70032012c00185ad009a1d2c01380070dea5c2c003891512ca16bc385872a8007001c005800100961bd4058801b0032039c227804f005e016402d885d090221fc5aa8b5f1e6e30a46558cf900be1d1c001405f8eb6000202dc00700c501660038189066600ac12040038016001c0c48247016215d4495892f2c2e17042c384370cc208dc0eb800300a717a41d7841b0bc62ec2027c0070096006c00c80e7089e2c645918b1d1e6e33e4668887f27e25b54429885d10aa018c00386f501ce013c053970a809f002c3ca80892c59012e00380010016006c00c80e700ca2d7c5ae8cf9197e012c300804d2bb6059c57b938d0b92171427d85890c81013600080070b5a0baa025c00701ce006c0328b5d197e2d5c71b8b5518522004227802c807703b40e8803f061500be6118000805b0004a4b875b0e8e00a4027830a8037001c00080190312039c22781ad0a62006c37a824900561d2caf680070312069c239906b03a1006e003800100320624073844f0cae116c42e801b0b5a0bac3a595ea8057001c0eb8757046e3cea014c6290d22106a00dc001000e039c22780190312195c6e6845a8033001c00080e7089e169c086874100320b1c38d8b550d2e00ea00cc00b000e000407386fb021a)))) (q (q (ReplayFast.packedGroup 6 0x4c006801b0fde418401480110ae6169c2df8a9f15462a9c6718371197e4f3401e838910ea4e5418a945e808700040058007002204342b985a700663004147801313e6284c10885e50046074a019c007001a000c4b68033008306e448a95c08067002c0008009005200442b98aa10b7e161c0018013001a006cb0b8b19148e00d408685a7279a00e40198a19143a30dc01e831307e60eb420a8389070e1fbc03c8085193d00f66f58a7520c221ac5b787ef10c2181c4648afc8067000400580391632169c9e68009006a000c009800d003600440868573051e00cc0e6803d0692288a01ec00b0002004408685730b4e0a3c01981cd0006004c004800d00360c4c01c8b19279a291c01a80290b9e0e22019c00b0072002401480110ae62a842df8587006a000c009800d0036418401940398002002c00180130012003400d8011021a15cc2d38579089100ce00080330072169c58c93cd0016001c000800d0a3a24342d380110ae60434145800900522a842df85870006004c00d9617163229a44b6875d2c1e033c3a2815d052e214c21540398016001c0008013036e00a4008857300122a842df85850b4e0434145824b051e06fc2c38003001a006cb0b8a69006a25b4630820104061d5c48480cf12be0c644298d5308561e7c83040358002002c008810d0ae6169c38e90050b9500ce000800b000e2c642d393cd001200a40088573154216fc2c380030026003400d9617148e04340368225017e440c3f78033143a2b7461b871d290e0d1c1bb8082806700040058007044a02fc2c385a72c1d006e0038531003500a60058007000200340088009002606dc08685730b4e000c276801b09de13ec014803301ea00746008f3718520a2c1478c13019e201c1f9858704a200d2019c00712da1bd40dc96e1049200e432540298016001c00080030026002400684ed003613ec008810d0ae6169c03680b1044a02fc0148587075600cc6008f3718520a3c1f98315006b0e041b980351d9e191c9e640358002001c008810d0b4e179471483ff159626dca4c40338002001c0058009002200a41d58587044a02fc0018013001a13b400d810d0ae6169c5348033143a2b7461b871d07e61b6c18a8373289900ce0058001000e02c42d38b19279a0024014858700da000c009800d09da006c27d8011021a15cc14795110016000458c8ac314d213ec27780110b4e1d74318862b0d3a18b2014c0010016001c05880030026002400684ed003613ec2778011021a15cc2d386411b0a00746008211029e0a3a00ec0010b4e50b200dc007036e25b40d681a51e120e941ac92790eae38c4100820306dd00360058001000e004400480130ae6169c41c942c8013001c009800312da00440c0886d0b72055c229801b003a051c46788cd22660db40a48009001a050200ec00b002215cc00e81dc8037001c298801a803b000400580111086004c2dc800310da06040ab8dd5075204342b985a709da0edc00d84ef0a560fe45508a630b8a287c96a8bd28037001c2dc886d0302055c6ea81ad036647ac1d380331e2d004e0008007001600442b980030026005c0b2858f039606b429881a5074a0d0c00d85bf153e338c23f842e80370004003800b002204342b985a7002e072c00181a50026006c147858f0e960594844824f094211fc13c401b80021d2c2d3950c802f000c01a40138002002c008810d0ae6169c4218931163230046148cab051e16ec3f0871d0d6224bc11d86dd0cbe241404988aa8023001c000800301ce004438a85ad0b4e001c0c4806e802300040038011002600ac0958003036e0d340bc80e70536097411282e30dee0902009c0070002002c0018011002e039c0db834d0eca2c645918b1d163630a467c8ae909d23b2c00d85091006525c93f85c9279203140098b6f00920214013401b800e000c00d8011036e05e40be909324f20de409787570175006e005800100221d945918cf90aee172400080070016039c0db8765164633e400d857716323004276801d01da0d741478201026d007600381ad036e0fc200dce3d0015005e003817910da16e40ab8dd5078e089400d40118016001c073800302f200bc5918cf9002204ac00b9163035a12940dc81730016001c000802f1646268c3a5901702ca062458d8ecb163a13a4574801d0aca15c40128c3d003e37ac26a81f72576238a00ec00b000e00040178b2319f2458c0d689a30e96405c0f2858f09ee170a00bc0010016001c008812b0312039c0178b1b1d961d2c001886d06c606e400b85091006239c45f90cd0052089400e4029800e00043af8189067e34ec3888f0e804f2c6c7658b1d09d2527a00bc007035a001c0c481790256047c06080e10635004600380010016039c0178b1b1d962c742748ae9164633e44d1874b000605e400881650b1e36cc80b916317e61b2400b909312ce063401285c302e60d7401f80270982135424c88e3121a226449a40278016001c2b793c91bd639d44ff80190b9a32d40fe40258016001c36484ff09e637ac32089ff0032007c2f386310c52010c30281fc803f1b249d6804680331fdc21d4017800e0004005874b01ce00bc59189a30022163c8cf8b1d15d205943648bf319f226dc58c8cab0aee19142e184ff09e637ac52a886b0782218421887d30d5900460178b2319f2) (ReplayFast.packedGroup 6 0x2b742e58053046e198200ec00b0b16343454c40178002002c00680090eb62c8c67c8ee7002e006e39c8036802f002c000801300221d6c5918cf915322c745748b1919564adc497801f08a900360058011002e15d400640178002001c0048013003600843ad8b1b1d962c745748b191956007400b8605001a00a4013853b00a100a62f491530d49009e005892f1256227c4828b911726124400c84f32051005e000800b000e006c010875b1646268c58c8c29003a06b40048189004606cc1988473028a005c29d85892e5e0b040f28c608047002401d40218002001c00181a50012062400887150b5a259c7848c590231005e00e801b002d007600180111086321a00dc00100121d143a58030802f001c000800b00261d6c59189a3163232ac0048017007e07440d981f3207a003200bc001000e1d6c59189a3163230a40048011061603b407c810b0366324c69694b128f20aea009c00b002e00240088013009a006c01080230aea0072011c00b0002001c004800312da004c010801b0056004400b818901621bd40dc82470482092417686af040214a428e874503a2187493c825f05de21a464a83068043001c175401d80020044421801d0e8e008479b8c29088a008c0b1869905b6106a011c0010016004400e874700423cdc6558843125e009c4958c290046161c1d589011c82218434b82550835009e42185591146536a011c00100163b640058001000e004442180211e6e111400e874701ea13bc34386410c120d1c4ff876503f601545914021a85a000200ec0010016004442186af0ec20edc2778b1916462c7479b8cab19f22ba4222892b1a6e1a1c7038163172e1b24482401b800e002401586bb002e000c4b68189035a14c40d28c61074a1d5c100836f1c62074416683e48027002c0038017000625b400481890022004c2ba9481004e00040058011002615d400d856d0ac2005c2c781650e96007438a8601004201cc00b80111c0e37ac5b588a90052007c57689b72456217c9d640218002002c008856d0ac2163c0b2874b001228945348ae5202e36cc01186050041008e00086012bce353484f401d8002002c00880130ac2005c0b2874b001200746af860516462c744d18ae9202e36cc010c6a703ee17bc033938c803b002c0008017002600442ba801b003a30a401181650e96008403c80850e4a1cb43118de70eb90086000800b002e004c0088575003615b4010801d1852008c2c781650e9639c46758af716c24e3445483450052007c576861f10be218451140298af21fec18b87b48047000400580110ada15840b2874b001217943ae872d16462c742f789a315d213a46d982591422284c976801f010a06ba010c00b002215d400d856d0ac203d4277802f00462c72009c001000e1d2c00b800312da00240c4801329020084013c0b10dea06e447a82e1012e0a9a010c0010016005c008874b0026006c0b280210c02009c79b8029153e2a8c5528d7d19c6379471b90171b6600cc01a8605081607dc35388610bfa18cc74340358002002c2c781650e9600440048e711a9a007c6b6857900b900ce00580070036005c2c78165002203d427784fb004642741d58e3306f6109a014c00b1dce005a013c00b15423b9a010c0010016005c008874b0026006c2c78165003a3cdc0178b23163a26dc67c96170b7e562c07a802307560084b724023800213a4574801b002e05943a58deb035e007a010cd6d084e21841b9863a803b37cc000401b800e000c004948112da14c40d28c5f1f41004e000800b0b5a374c3b0400f800e018c004c00b000200442d385730012003c6a18014801f002c003801d0022003c0018013037200242b98171004220e2007c00b0026002400885730006003c00a8aa10a56259c2cb400f8002001c0058003002606e40048011021a15cc2d38171001e210c498874b16322c8c6008c291956268c14791f10b761c743f086b104761c7c011890502c24bb45c840138002002c0038009002204342b985a70eca2c645918c0119f20a3c00a8013229649fc20e91e30b8a36142c38152802b38d400540138002002c008810d0ae6169c3b28b1918020a2c65580130a9e1ac400640138002002c2d38011021a00243b28b1918521c742b98c01051e0a2c58d8ecb163a2ba45918cf90006004c24584ff039a12bc2e188e90fee1fac00c8af3183e2a5c5a7859910c60ab439140138002002c00385a7002215cc086876516323004145824b164633e400985c30b0a00540db815726d50056000800b000e00242d38765164633e400885730b86043458c8c290e3a30041478b1b1d9616346888a7500322dbc2ad8027002a4af2009c0010016004408685a718521c74655800909e6381c5cb800d120a1ac2006c003190d0026003800312da0034020800b0002001c008810d0ae6169c0198c01051e0a2c6148f37001200d40018013001a006c0148039007a123c2468587075609442df8c1314e22a7c5538ce3197e52649e6951107fd00f600580010072004408685730b4e00cc600828f1e6e002401a80030026003400d8029007a122c18981c907e60eb45388043149a32fc9e6960e80870e241c387ef00f2327a01ec0010016001c008810d0ae6169c0198c01051e0024009803d0b160554320403d8002002c00480350072010c43588610006)) (q (ReplayFast.packedGroup 5 0x1400e40218002001c005801f0e8e1d1400d800f002600344018509002200240118333005215542bc8005153e2a8c67183711c6e3b2c47388e91ace179431486070d3a1a7c43a91c0800b001c00580110af2155400d800f0026003440185090012062454c85c10b0a0b6416a8145049600145658aed170e239c8e088610c0e1aa42fb8628800b002c0078013001a200c2848011195a008400280248043002c6568a65001e004c00688030a12004401083ef07c6035495c4029804e33e400e402780260034401801115962b84016401d8016004400680130a1217040078a99100629946568445003a009603c87ba80470004005801f0e8e003c009800d10061424008884318623a7c54c8aa1154630a471b802c803f0004005800f00260034401850900221d6c58c8b23163a3cdc6568cf915d213a454c85c1292e00742bc802106264ae46f5815d003d00861c483490105007622292b907ea10541c440198016004c0068803163a13a4a4b8011001e2c8c67c8a9916363b2c58c8f37108648b42228686801f002c00380090022003c2b0801b00c5003e000800b002600344018509002200642ba856d001e1d2c00e87631da6180458e8b1b0b1a13a4765938d1c0e23a457b8b6b0b4a22b200ec0010016000c008857512ce21b40c08013001a200c284874b005e3b4c58c8b23163a2c6c2c2858d185232b42748ecb271a525c473857b117e111ca04851107da4b8200cc001000e000c43681810012062400880190b5a006c2dc81570666375473f8e910f323e8200dc0010016004c1ba800c80330004005800310da0604009800d1006142400880170b72055c229834300321d143ad8b23163632b467c8ecb071217044738313162100660038157000621b40c085b908a637540048189002250a416b82d909263a4410085d4802f0004005949d0025003600580010022003400b8561214a000400380170a7606b400980090dee14fa00bc0010016003400e80110026002400b857500361d2c2c787631da62c8c58e89a315d213a40129016802f002c000800d0012005c38a85ad214a00da00bc0010016003400e80110012005c42189df0035005e00080190e8e005a00ec007000606940d68009031205140b283e50056074409282011dca318493c972f04be0cf200cc001000e000c0d280090312005c3a580191e120ccca774019800e000400580170e96003400181a5035a004c00e850317462e7c5ce8cf915ba3b2c54c80231d3e008447480dd00322dd2010c00b000e000400181a507ca04cc004802b0026062437b8a84803b002401580110026217c1d7801d1d3e24bc5d18b9f14ca) (q (ReplayFast.packedGroup 4 0x210c497892b0b82111444f88ff0eae09842c285870d0e0b5416f8e9f0c260794443874712c622fc540400f800e000c00281b9001206240c0845b002e110a006c00700120baa002c00b0002004c008800d0a12200c00780050ac215b400e80190aaa15e41f683e720c20e245228a4d19c632fc3ad801b084e1a8c214401d803a2a8c58d801e803b002c0008601002200142b68575001e004c00688030a120dc476588e711d200741a288c50b3a0e2200ec0010016004c006850910063b2c4748e370c020044002856d0ac215d49c68e07003a2bda00fc00b00260034284801b0b8d00765b586050b462f9a00dc00b0002001400780110b1601fa00cc00b000a003c009800d10061424008801516322c8c58e8b1b185232b42748ecb292e17841f5857b07120d149c640158eca0002002c019000200143008013001a200c00885550af218e48ea8629159633e400a4019801600040028601001e004c00688030a12004400c8aa115463cdc71b8ecb0efe1114a4b88e71a5a39c430288c1118a18a430c8e868033004c00a800c800b002c000800f0026003440185090022001424785870b822a8c5538cf906e238dc7658cbf004e239c474875b108615542bc87471ace47042f2925a800b0004003801b0012007c3a2874700422c8c00c8cf90666) (ReplayFast.packedGroup 2 0x2002c0018013000a06e400385ad12ce05c400690a90a125afa003c00b000600140dc8013002200545918cf9000e15d44b38171001a458c85440078016001c0008015164633e458c8cab1e6e2c5c0018005037202c40098009031200440078ee71532110c187800d048e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697826 : (runProg 6 (evenMask 217) (s697826,get4 s697826 0) p697826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h39 h40 h44 h63 h64 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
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
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s697826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z543,Z3430,Z543,Z543⟩,Z1124,(R (R Z1763 u97 97) u106 106)⟩,⟨⟨Z155,(R (R (R Z2865 u24 24) u40 40) u64 64),Z155,Z155⟩,⟨Z690,Z3570,Z690,Z690⟩,Z1249,Z1965⟩,⟨⟨Z261,Z3114,Z261,Z261⟩,⟨Z822,Z3716,Z822,Z822⟩,Z1408,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z353,Z3305,Z353,Z353⟩,⟨Z1004,Z3861,Z1004,Z1004⟩,Z1522,Z2481⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2718 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z590 u16 16) u44 44),Z3458,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1166,Z1821⟩,⟨⟨Z177,Z2960,Z177,Z177⟩,⟨(R Z721 u94 94),Z3615,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u25 Z1291 25),(R u39 Z1996 39)⟩,⟨⟨Z282,Z3177,Z282,Z282⟩,⟨Z901,Z3763,Z901,Z901⟩,Z1432,Z2345⟩,⟨⟨Z390,Z3326,Z390,Z390⟩,⟨(R Z1038 u116 116),Z3878,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1584,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2748,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z613,Z3505,Z613,Z613⟩,Z1187,(R Z1865 u116 116)⟩,⟨⟨(R u1 Z195 1),Z3007,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z749 u16 16),Z3652,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1341,Z2075⟩,⟨⟨Z298,(R u127 Z3240 127),Z298,Z298⟩,⟨(R Z934 u81 81),Z3795,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u25 Z1453 25),Z2375⟩,⟨⟨Z470,Z3351,Z470,Z470⟩,⟨(R Z1067 u17 17),Z3915,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R Z1628 u24 24) u64 64),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u39 Z2806 39),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u109 Z648 109),Z3531,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1233,Z1930⟩,⟨⟨(R u65 Z232 65),(R Z3074 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z806,Z3679,Z806,Z806⟩,(R u89 Z1379 89),(R u41 Z2181 41)⟩,⟨⟨(R u39 Z318 39),(R u127 Z3262 127),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z971,Z3842,Z971,Z971⟩,Z1502,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3392,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1101,(R Z1658 u94 94),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z561 u73 73) u107 107),Z3436,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,(R (R Z1143 u94 94) u118 118),(R u39 Z1772 39)⟩,⟨⟨Z159,Z2876,Z159,Z159⟩,⟨(R Z694 u16 16),Z3595,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1253,(R Z1973 u118 118)⟩,⟨⟨Z265,(R u127 (R u109 Z3134 109) 127),Z265,Z265⟩,⟨Z826,Z3742,Z826,Z826⟩,Z1412,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3309,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1011 u24 24),Z3865,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1556,Z2485⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2725 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z594,Z3464,Z594,Z594⟩,(R Z1170 u24 24),(R (R Z1839 u40 40) u44 44)⟩,⟨⟨Z181,(R Z2969 u57 57),Z181,Z181⟩,⟨Z735,Z3619,Z735,Z735⟩,(R u25 Z1295 25),(R (R u39 Z2000 39) u40 40)⟩,⟨⟨Z286,(R Z3181 u64 64),Z286,Z286⟩,⟨(R Z908 u17 17),Z3769,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1436,Z2349⟩,⟨⟨Z394,Z3331,Z394,Z394⟩,⟨Z1042,Z3896,Z1042,Z1042⟩,(R u127 Z1588 127),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2752,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z617,Z3510,Z617,Z617⟩,Z1193,(R Z1869 u116 116)⟩,⟨⟨(R u1 Z205 1),(R (R Z3022 u57 57) u63 63),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z762,Z3658,Z762,Z762⟩,(R u25 Z1345 25),(R Z2079 u103 103)⟩,⟨⟨Z303,(R u127 Z3250 127),Z303,Z303⟩,⟨Z943,Z3810,Z943,Z943⟩,(R u25 Z1460 25),Z2389⟩,⟨⟨Z476,Z3359,Z476,Z476⟩,Z1072,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z2818 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u109 Z659 109),Z3538,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1237,Z1934⟩,⟨⟨(R u65 Z239 65),(R (R Z3078 u44 44) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z810,Z3684,Z810,Z810⟩,(R u89 Z1383 89),(R u41 Z2185 41)⟩,⟨⟨Z328,(R u127 Z3293 127),Z328,Z328⟩,⟨Z981,Z3848,Z981,Z981⟩,Z1509,Z2464⟩,⟨⟨Z518,Z3397,Z518,Z518⟩,Z1105,Z1725,Z2635⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2687 49),Z35,Z35⟩,⟨Z567,Z3445,Z567,Z567⟩,(R (R Z1147 u94 94) u118 118),(R u39 Z1782 39)⟩,⟨⟨Z163,(R (R Z2889 u116 116) u118 118),Z163,Z163⟩,⟨Z699,Z3604,Z699,Z699⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u39 Z1988 39)⟩,⟨⟨Z269,(R u127 Z3146 127),Z269,Z269⟩,⟨Z883,Z3753,Z883,Z883⟩,Z1418,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z381,Z3318,Z381,Z381⟩,⟨(R Z1015 u24 24),Z3869,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1567,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z601,Z3489,Z601,Z601⟩,Z1174,(R (R Z1844 u40 40) u44 44)⟩,⟨⟨Z185,Z2985,Z185,Z185⟩,⟨Z741,Z3635,Z741,Z741⟩,Z1314,Z2067⟩,⟨⟨Z290,Z3190,Z290,Z290⟩,⟨Z923,Z3776,Z923,Z923⟩,Z1440,(R u109 Z2358 109)⟩,⟨⟨Z398,Z3336,Z398,Z398⟩,⟨Z1050,Z3902,Z1050,Z1050⟩,(R u127 Z1595 127),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z626,Z3517,Z626,Z626⟩,Z1198,(R u39 Z1875 39)⟩,⟨⟨(R u1 Z212 1),Z3034,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z771,Z3666,Z771,Z771⟩,(R u25 Z1355 25),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨(R u39 Z307 39),(R u127 Z3254 127),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z954,Z3823,Z954,Z954⟩,Z1471,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨(R Z481 u9 9),Z3368,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1082,Z1650,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z147,(R u127 Z2831 127),Z147,Z147⟩,⟨Z676,Z3543,Z676,Z676⟩,Z1241,Z1944⟩,⟨⟨Z250,Z3090,Z250,Z250⟩,⟨Z814,Z3699,Z814,Z814⟩,Z1400,Z2267⟩,⟨⟨Z334,(R u127 Z3297 127),Z334,Z334⟩,⟨Z989,Z3853,Z989,Z989⟩,Z1513,Z2472⟩,⟨⟨Z522,Z3415,Z522,Z522⟩,Z1115,(R Z1736 u33 33),Z2639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2694 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z586 u16 16),Z3451,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1162,Z1801⟩,⟨⟨Z173,Z2946,Z173,Z173⟩,⟨Z715,Z3611,Z715,Z715⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u39 Z1992 39)⟩,⟨⟨Z275,Z3165,Z275,Z275⟩,⟨Z897,Z3759,Z897,Z897⟩,Z1428,Z2341⟩,⟨⟨Z385,Z3322,Z385,Z385⟩,⟨Z1026,Z3874,Z1026,Z1026⟩,(R Z1579 u63 63),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z606,Z3496,Z606,Z606⟩,Z1180,Z1851⟩,⟨⟨Z189,(R (R Z2995 u106 106) u121 121),Z189,Z189⟩,⟨(R Z745 u16 16),Z3644,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1322 89),Z2071⟩,⟨⟨Z294,(R (R Z3208 u94 94) u118 118),Z294,Z294⟩,⟨Z927,Z3787,Z927,Z927⟩,Z1446,(R u109 Z2365 109)⟩,⟨⟨Z403,Z3340,Z403,Z403⟩,⟨Z1057,Z3908,Z1057,Z1057⟩,(R u127 Z1599 127),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u39 Z2793 39),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z643 u9 9) u45 45),Z3525,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,Z1229,(R u109 Z1906 109)⟩,⟨⟨(R u65 Z225 65),Z3054,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z775,Z3672,Z775,Z775⟩,(R u89 Z1369 89),(R u41 Z2125 41)⟩,⟨⟨Z314,(R u127 Z3258 127),Z314,Z314⟩,⟨Z967,Z3829,Z967,Z967⟩,(R u89 Z1490 89),Z2435⟩,⟨⟨Z497,Z3376,Z497,Z497⟩,(R Z1093 u81 81),(R Z1654 u94 94),(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z151,(R (R Z2861 u40 40) u64 64),Z151,Z151⟩,⟨Z680,Z3559,Z680,Z680⟩,Z1245,(R Z1948 u40 40)⟩,⟨⟨Z257,Z3101,Z257,Z257⟩,⟨Z818,Z3706,Z818,Z818⟩,Z1404,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨(R Z349 u103 103),Z3301,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z997,Z3857,Z997,Z997⟩,Z1517,Z2476⟩,⟨⟨(R Z533 u9 9),Z3422,(R Z533 u9 9),(R Z533 u9 9)⟩,(R Z1119 u24 24),Z1754,Z2643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2648,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z544,Z3432,Z544,Z544⟩,Z1127,Z1765⟩,⟨⟨Z156,(R (R (R Z2866 u24 24) u40 40) u64 64),Z156,Z156⟩,⟨Z691,Z3581,Z691,Z691⟩,Z1250,Z1968⟩,⟨⟨Z262,(R (R (R Z3126 u45 45) u57 57) u63 63),Z262,Z262⟩,⟨Z823,Z3718,Z823,Z823⟩,Z1409,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z354,Z3306,Z354,Z354⟩,⟨Z1005,Z3862,Z1005,Z1005⟩,Z1525,Z2482⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2719 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z591 u16 16) u44 44),Z3460,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1167,Z1822⟩,⟨⟨Z178,Z2965,Z178,Z178⟩,⟨(R Z722 u94 94),Z3616,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u25 Z1292 25),(R u39 Z1997 39)⟩,⟨⟨Z283,Z3178,Z283,Z283⟩,⟨Z902,Z3764,Z902,Z902⟩,Z1433,Z2346⟩,⟨⟨Z391,Z3327,Z391,Z391⟩,⟨(R Z1039 u116 116),Z3879,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1585,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2749,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z614,Z3506,Z614,Z614⟩,Z1189,Z1866⟩,⟨⟨(R u1 Z199 1),Z3008,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z752,Z3653,Z752,Z752⟩,(R u25 Z1342 25),Z2076⟩,⟨⟨Z299,(R u127 Z3244 127),Z299,Z299⟩,⟨Z936,Z3801,Z936,Z936⟩,(R u25 Z1454 25),(R Z2381 u106 106)⟩,⟨⟨Z471,Z3352,Z471,Z471⟩,(R Z1068 u17 17),(R (R Z1629 u16 16) u64 64),(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2809 u63 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u109 Z653 109),Z3533,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1234,Z1931⟩,⟨⟨(R u65 Z233 65),(R (R Z3075 u44 44) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z807,Z3680,Z807,Z807⟩,(R u89 Z1380 89),(R u41 Z2182 41)⟩,⟨⟨(R u39 Z319 39),(R u127 Z3263 127),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z972,Z3843,Z972,Z972⟩,Z1503,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3393,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1102,Z1712,(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2681,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z562 u73 73) u107 107),Z3437,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R Z1144 u118 118),Z1773⟩,⟨⟨Z160,Z2886,Z160,Z160⟩,⟨(R Z695 u16 16),Z3598,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1256 25),(R Z1974 u118 118)⟩,⟨⟨Z266,(R u127 Z3135 127),Z266,Z266⟩,⟨Z827,Z3745,Z827,Z827⟩,Z1413,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3310,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1012 u24 24),Z3866,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1558,Z2486⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2726 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z595,Z3465,Z595,Z595⟩,(R Z1171 u24 24),(R (R Z1840 u40 40) u44 44)⟩,⟨⟨Z182,(R Z2970 u57 57),Z182,Z182⟩,⟨Z736,Z3620,Z736,Z736⟩,(R u25 Z1296 25),(R (R u39 Z2001 39) u40 40)⟩,⟨⟨Z287,(R Z3182 u64 64),Z287,Z287⟩,⟨Z920,Z3771,Z920,Z920⟩,Z1437,(R Z2351 u45 45)⟩,⟨⟨Z395,Z3332,Z395,Z395⟩,⟨Z1044,Z3897,Z1044,Z1044⟩,(R u127 Z1589 127),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2753,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z618,Z3512,Z618,Z618⟩,Z1195,(R Z1870 u116 116)⟩,⟨⟨(R u1 Z206 1),(R (R Z3025 u57 57) u63 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z764,Z3660,Z764,Z764⟩,(R u25 Z1352 25),(R Z2080 u103 103)⟩,⟨⟨(R u39 Z304 39),(R u127 Z3251 127),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z944,Z3813,Z944,Z944⟩,(R u25 Z1464 25),(R u39 Z2391 39)⟩,⟨⟨Z477,Z3361,Z477,Z477⟩,Z1076,Z1638,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z139,Z2820,Z139,Z139⟩,⟨(R u109 Z660 109),Z3539,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1238,Z1941⟩,⟨⟨Z244,Z3081,Z244,Z244⟩,⟨Z811,Z3686,Z811,Z811⟩,Z1392,(R u41 Z2186 41)⟩,⟨⟨Z329,(R u127 Z3294 127),Z329,Z329⟩,⟨(R Z984 u81 81),Z3849,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1510,Z2465⟩,⟨⟨Z519,Z3399,Z519,Z519⟩,Z1112,Z1727,Z2636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2688 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z568,Z3446,Z568,Z568⟩,Z1148,(R u39 Z1783 39)⟩,⟨⟨Z164,(R Z2890 u118 118),Z164,Z164⟩,⟨Z701,Z3608,Z701,Z701⟩,(R u89 Z1272 89),(R u39 Z1989 39)⟩,⟨⟨Z270,(R u127 (R u109 Z3147 109) 127),Z270,Z270⟩,⟨Z894,Z3755,Z894,Z894⟩,Z1425,(R u109 Z2326 109)⟩,⟨⟨Z382,Z3319,Z382,Z382⟩,⟨Z1016,Z3870,Z1016,Z1016⟩,Z1570,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z602,Z3491,Z602,Z602⟩,Z1176,Z1845⟩,⟨⟨Z186,Z2987,Z186,Z186⟩,⟨Z742,Z3637,Z742,Z742⟩,(R u89 Z1316 89),Z2068⟩,⟨⟨Z291,(R Z3205 u118 118),Z291,Z291⟩,⟨Z924,Z3783,Z924,Z924⟩,Z1443,(R u109 Z2359 109)⟩,⟨⟨Z400,Z3337,Z400,Z400⟩,⟨Z1051,Z3903,Z1051,Z1051⟩,Z1596,(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2787,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z639 u9 9),Z3521,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1199,Z1881⟩,⟨⟨(R u1 Z213 1),(R u127 Z3043 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z772,Z3668,Z772,Z772⟩,(R u25 Z1356 25),(R u41 Z2122 41)⟩,⟨⟨Z308,(R u127 Z3255 127),Z308,Z308⟩,⟨Z955,Z3826,Z955,Z955⟩,(R u89 Z1484 89),(R u109 Z2412 109)⟩,⟨⟨(R Z483 u9 9),Z3370,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1083,Z1651,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z148,(R Z2836 u103 103),Z148,Z148⟩,⟨Z677,Z3553,Z677,Z677⟩,Z1242,(R Z1945 u40 40)⟩,⟨⟨Z251,Z3094,Z251,Z251⟩,⟨Z815,Z3701,Z815,Z815⟩,Z1401,Z2268⟩,⟨⟨Z340,(R u127 Z3298 127),Z340,Z340⟩,⟨Z991,Z3854,Z991,Z991⟩,Z1514,Z2473⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,(R Z1116 u24 24),(R Z1737 u33 33),Z2640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2699 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z587 u16 16) u44 44),Z3452,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1163,(R (R (R Z1812 u97 97) u103 103) u107 107)⟩,⟨⟨Z174,Z2957,Z174,Z174⟩,⟨(R Z718 u94 94),Z3612,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1288,(R u39 Z1993 39)⟩,⟨⟨Z276,Z3168,Z276,Z276⟩,⟨Z898,Z3760,Z898,Z898⟩,Z1429,Z2342⟩,⟨⟨Z386,Z3323,Z386,Z386⟩,⟨Z1029,Z3875,Z1029,Z1029⟩,Z1581,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z608,Z3498,Z608,Z608⟩,Z1184,Z1855⟩,⟨⟨Z190,(R (R Z2996 u106 106) u121 121),Z190,Z190⟩,⟨(R Z746 u16 16),Z3647,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1323 89),Z2072⟩,⟨⟨Z295,(R (R Z3209 u94 94) u118 118),Z295,Z295⟩,⟨Z928,Z3791,Z928,Z928⟩,Z1447,Z2369⟩,⟨⟨Z404,Z3341,Z404,Z404⟩,⟨Z1058,Z3910,Z1058,Z1058⟩,Z1606,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z644 u9 9) u45 45),Z3527,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,Z1230,Z1907⟩,⟨⟨(R u65 Z226 65),Z3056,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z776,Z3674,Z776,Z776⟩,(R u89 Z1370 89),(R u41 Z2126 41)⟩,⟨⟨(R u39 Z315 39),(R u127 Z3259 127),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z968,Z3830,Z968,Z968⟩,(R u89 Z1491 89),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z499,Z3378,Z499,Z499⟩,(R Z1094 u81 81),(R Z1655 u94 94),(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z152,(R (R Z2862 u24 24) u64 64),Z152,Z152⟩,⟨Z681,Z3560,Z681,Z681⟩,Z1246,(R Z1950 u40 40)⟩,⟨⟨Z258,(R Z3103 u116 116),Z258,Z258⟩,⟨Z819,Z3708,Z819,Z819⟩,Z1405,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R Z350 u103 103),Z3302,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z998,Z3858,Z998,Z998⟩,Z1518,Z2478⟩,⟨⟨(R Z535 u9 9),Z3424,(R Z535 u9 9),(R Z535 u9 9)⟩,Z1120,Z1757,Z2644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2650,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z546,Z3433,Z546,Z546⟩,Z1133,(R u39 Z1770 39)⟩,⟨⟨Z157,Z2874,Z157,Z157⟩,⟨(R Z692 u16 16),Z3582,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1251,(R Z1971 u118 118)⟩,⟨⟨Z263,(R (R (R Z3131 u45 45) u57 57) u63 63),Z263,Z263⟩,⟨Z824,Z3719,Z824,Z824⟩,Z1410,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3307,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1009,Z3863,Z1009,Z1009⟩,Z1553,Z2483⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2720 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z592,Z3462,Z592,Z592⟩,Z1168,Z1828⟩,⟨⟨Z179,Z2966,Z179,Z179⟩,⟨(R Z723 u94 94),Z3617,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u25 Z1293 25),(R (R u39 Z1998 39) u40 40)⟩,⟨⟨Z284,(R Z3179 u64 64),Z284,Z284⟩,⟨(R Z906 u17 17),Z3765,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1434,Z2347⟩,⟨⟨Z392,Z3328,Z392,Z392⟩,⟨(R Z1040 u116 116),Z3881,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u127 Z1586 127),(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2750,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z615,Z3508,Z615,Z615⟩,Z1190,(R Z1867 u116 116)⟩,⟨⟨(R u1 Z200 1),Z3009,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z759,Z3654,Z759,Z759⟩,(R u25 Z1343 25),(R Z2077 u103 103)⟩,⟨⟨Z300,(R u127 Z3245 127),Z300,Z300⟩,⟨Z941,Z3803,Z941,Z941⟩,(R u25 Z1458 25),Z2382⟩,⟨⟨Z472,Z3355,Z472,Z472⟩,Z1070,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z2815 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u109 Z654 109),Z3534,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1235,Z1932⟩,⟨⟨(R u65 Z237 65),(R Z3076 u44 44),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z808,Z3682,Z808,Z808⟩,(R u89 Z1381 89),(R u41 Z2183 41)⟩,⟨⟨(R u39 Z320 39),(R u127 Z3291 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z979,Z3845,Z979,Z979⟩,Z1504,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z512,Z3394,Z512,Z512⟩,Z1103,Z1723,Z2633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2682 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z564 u73 73) u107 107),Z3439,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R (R Z1145 u94 94) u118 118),Z1774⟩,⟨⟨Z161,(R (R Z2887 u116 116) u118 118),Z161,Z161⟩,⟨Z696,Z3601,Z696,Z696⟩,(R u25 Z1257 25),(R Z1975 u118 118)⟩,⟨⟨Z267,(R u109 Z3141 109),Z267,Z267⟩,⟨Z828,Z3746,Z828,Z828⟩,Z1414,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3316,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1013,Z3867,Z1013,Z1013⟩,Z1559,Z2487⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2731 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z599,Z3467,Z599,Z599⟩,(R Z1172 u24 24),(R Z1841 u40 40)⟩,⟨⟨Z183,(R Z2971 u57 57),Z183,Z183⟩,⟨Z738,Z3632,Z738,Z738⟩,(R u25 Z1297 25),(R (R u39 Z2002 39) u40 40)⟩,⟨⟨Z288,Z3183,Z288,Z288⟩,⟨Z921,Z3773,Z921,Z921⟩,Z1438,(R Z2354 u45 45)⟩,⟨⟨Z396,Z3333,Z396,Z396⟩,⟨Z1045,Z3898,Z1045,Z1045⟩,Z1593,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z620,Z3514,Z620,Z620⟩,Z1196,Z1871⟩,⟨⟨(R u1 Z207 1),(R u127 Z3030 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z767,Z3661,Z767,Z767⟩,(R u25 Z1353 25),(R Z2081 u103 103)⟩,⟨⟨Z305,(R u127 Z3252 127),Z305,Z305⟩,⟨Z946,Z3814,Z946,Z946⟩,(R u25 Z1465 25),(R u39 Z2400 39)⟩,⟨⟨Z478,Z3363,Z478,Z478⟩,Z1077,Z1640,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z141,(R u127 Z2822 127),Z141,Z141⟩,⟨(R u109 Z664 109),Z3540,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1239,Z1942⟩,⟨⟨Z247,Z3082,Z247,Z247⟩,⟨Z812,Z3688,Z812,Z812⟩,Z1394,(R Z2195 u44 44)⟩,⟨⟨Z331,(R u127 Z3295 127),Z331,Z331⟩,⟨(R Z986 u81 81),Z3850,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1511,Z2466⟩,⟨⟨Z520,Z3412,Z520,Z520⟩,Z1113,Z1728,Z2637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2692 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z573,Z3447,Z573,Z573⟩,Z1159,(R u39 Z1784 39)⟩,⟨⟨Z165,(R Z2891 u116 116),Z165,Z165⟩,⟨Z702,Z3609,Z702,Z702⟩,(R u89 Z1273 89),(R u39 Z1990 39)⟩,⟨⟨Z272,Z3158,Z272,Z272⟩,⟨Z895,Z3756,Z895,Z895⟩,Z1426,Z2329⟩,⟨⟨Z383,Z3320,Z383,Z383⟩,⟨Z1017,Z3871,Z1017,Z1017⟩,(R Z1575 u63 63),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z603,Z3493,Z603,Z603⟩,Z1177,Z1846⟩,⟨⟨Z187,Z2990,Z187,Z187⟩,⟨Z743,Z3639,Z743,Z743⟩,(R u89 Z1317 89),Z2069⟩,⟨⟨Z292,(R (R Z3206 u94 94) u118 118),Z292,Z292⟩,⟨Z925,Z3784,Z925,Z925⟩,Z1444,(R u109 Z2363 109)⟩,⟨⟨Z401,Z3338,Z401,Z401⟩,⟨Z1052,Z3904,Z1052,Z1052⟩,(R u127 Z1597 127),Z2548⟩⟩,⟨⟨⟨Z113,(R u39 Z2790 39),Z113,Z113⟩,⟨(R (R Z640 u9 9) u45 45),Z3522,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,Z1200,(R (R Z1896 u33 33) u45 45)⟩,⟨⟨Z218,(R (R Z3049 u107 107) u121 121),Z218,Z218⟩,⟨Z773,Z3670,Z773,Z773⟩,(R u25 Z1357 25),(R u41 Z2123 41)⟩,⟨⟨(R u39 Z309 39),(R u127 Z3256 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z960 u17 17),Z3827,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1485 89),(R u127 Z2418 127)⟩,⟨⟨(R Z484 u9 9),Z3372,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1084,Z1652,Z2600⟩⟩,⟨⟨⟨Z149,Z2840,Z149,Z149⟩,⟨Z678,Z3555,Z678,Z678⟩,Z1243,(R Z1946 u40 40)⟩,⟨⟨Z255,(R Z3099 u116 116),Z255,Z255⟩,⟨Z816,Z3703,Z816,Z816⟩,Z1402,Z2269⟩,⟨⟨Z343,(R u127 Z3299 127),Z343,Z343⟩,⟨Z992,Z3855,Z992,Z992⟩,Z1515,Z2474⟩,⟨⟨Z530,Z3418,Z530,Z530⟩,(R Z1117 u24 24),Z1750,Z2641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2700 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z588 u16 16) u44 44),Z3455,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1164,(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,⟨⟨Z175,Z2958,Z175,Z175⟩,⟨Z719,Z3613,Z719,Z719⟩,(R u25 Z1289 25),(R u39 Z1994 39)⟩,⟨⟨Z277,Z3175,Z277,Z277⟩,⟨Z899,Z3761,Z899,Z899⟩,Z1430,Z2343⟩,⟨⟨Z387,Z3324,Z387,Z387⟩,⟨Z1036,Z3876,Z1036,Z1036⟩,Z1582,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z87,Z2746,Z87,Z87⟩,⟨Z609,Z3500,Z609,Z609⟩,Z1185,Z1857⟩,⟨⟨Z191,(R (R Z2997 u106 106) u121 121),Z191,Z191⟩,⟨(R Z747 u16 16),Z3649,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1324 89),Z2073⟩,⟨⟨Z296,(R (R Z3210 u94 94) u118 118),Z296,Z296⟩,⟨(R Z932 u81 81),Z3793,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u25 Z1448 25),Z2370⟩,⟨⟨Z405,Z3343,Z405,Z405⟩,⟨(R Z1063 u17 17),Z3911,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1607,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u39 Z2797 39),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z646,Z3528,Z646,Z646⟩,Z1231,Z1924⟩,⟨⟨(R u65 Z227 65),Z3067,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z804,Z3675,Z804,Z804⟩,(R u89 Z1371 89),(R u41 Z2127 41)⟩,⟨⟨(R u39 Z316 39),(R u127 Z3260 127),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z969,Z3831,Z969,Z969⟩,(R u89 Z1492 89),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z502,Z3380,Z502,Z502⟩,Z1095,(R Z1656 u94 94),(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z153,(R (R Z2863 u24 24) u40 40),Z153,Z153⟩,⟨Z688,Z3561,Z688,Z688⟩,Z1247,Z1951⟩,⟨⟨Z259,(R Z3104 u116 116),Z259,Z259⟩,⟨Z820,Z3710,Z820,Z820⟩,Z1406,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨(R Z351 u103 103),Z3303,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z999,Z3859,Z999,Z999⟩,Z1519,Z2479⟩,⟨⟨(R Z536 u9 9),Z3427,(R Z536 u9 9),(R Z536 u9 9)⟩,(R Z1121 u24 24),(R (R Z1760 u97 97) u106 106),Z2645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2651,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z555,Z3434,Z555,Z555⟩,(R Z1142 u94 94),(R u39 Z1771 39)⟩,⟨⟨Z158,Z2875,Z158,Z158⟩,⟨(R Z693 u16 16),Z3585,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1252,Z1972⟩,⟨⟨Z264,(R u127 Z3133 127),Z264,Z264⟩,⟨Z825,Z3722,Z825,Z825⟩,Z1411,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3308,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1010 u24 24),Z3864,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1555,Z2484⟩⟩,⟨⟨⟨Z61,(R u113 Z2724 113),Z61,Z61⟩,⟨Z593,Z3463,Z593,Z593⟩,(R Z1169 u24 24),Z1834⟩,⟨⟨Z180,(R Z2968 u57 57),Z180,Z180⟩,⟨Z724,Z3618,Z724,Z724⟩,(R u25 Z1294 25),(R (R u39 Z1999 39) u40 40)⟩,⟨⟨Z285,(R Z3180 u64 64),Z285,Z285⟩,⟨(R Z907 u17 17),Z3767,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1435,Z2348⟩,⟨⟨Z393,Z3330,Z393,Z393⟩,⟨(R Z1041 u116 116),Z3893,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1587,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2751,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z616,Z3509,Z616,Z616⟩,Z1192,(R Z1868 u116 116)⟩,⟨⟨(R u1 Z201 1),(R (R Z3021 u57 57) u63 63),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z761,Z3656,Z761,Z761⟩,(R u25 Z1344 25),(R Z2078 u103 103)⟩,⟨⟨Z302,(R u127 Z3248 127),Z302,Z302⟩,⟨Z942,Z3809,Z942,Z942⟩,(R u25 Z1459 25),(R u39 Z2387 39)⟩,⟨⟨Z474,Z3357,Z474,Z474⟩,Z1071,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z658,Z3536,Z658,Z658⟩,Z1236,Z1933⟩,⟨⟨(R u65 Z238 65),(R (R Z3077 u44 44) u64 64),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z809,Z3683,Z809,Z809⟩,(R u89 Z1382 89),(R u41 Z2184 41)⟩,⟨⟨Z321,(R u127 Z3292 127),Z321,Z321⟩,⟨Z980,Z3847,Z980,Z980⟩,Z1508,Z2463⟩,⟨⟨Z517,Z3395,Z517,Z517⟩,Z1104,Z1724,Z2634⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2686 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z565,Z3441,Z565,Z565⟩,(R (R Z1146 u94 94) u118 118),Z1775⟩,⟨⟨Z162,(R (R Z2888 u116 116) u118 118),Z162,Z162⟩,⟨(R Z697 u16 16),Z3603,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u25 Z1261 25),(R Z1976 u118 118)⟩,⟨⟨Z268,(R u127 (R u109 Z3145 109) 127),Z268,Z268⟩,⟨Z829,Z3752,Z829,Z829⟩,Z1416,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3317,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1014 u24 24),Z3868,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1561,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2736,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z600,Z3488,Z600,Z600⟩,(R Z1173 u24 24),(R (R Z1843 u40 40) u44 44)⟩,⟨⟨Z184,Z2983,Z184,Z184⟩,⟨Z740,Z3633,Z740,Z740⟩,(R u25 Z1298 25),(R u39 Z2003 39)⟩,⟨⟨Z289,(R Z3184 u64 64),Z289,Z289⟩,⟨Z922,Z3774,Z922,Z922⟩,Z1439,(R u109 Z2357 109)⟩,⟨⟨Z397,Z3335,Z397,Z397⟩,⟨Z1046,Z3901,Z1046,Z1046⟩,(R u127 Z1594 127),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z621,Z3515,Z621,Z621⟩,Z1197,(R u39 Z1874 39)⟩,⟨⟨(R u1 Z211 1),(R u127 Z3032 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z768,Z3665,Z768,Z768⟩,(R u25 Z1354 25),(R u41 Z2085 41)⟩,⟨⟨Z306,(R u127 Z3253 127),Z306,Z306⟩,⟨Z953,Z3820,Z953,Z953⟩,(R u25 Z1466 25),(R (R Z2405 u45 45) u63 63)⟩,⟨⟨(R Z480 u9 9),Z3366,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1078,Z1642,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z146,(R u127 Z2828 127),Z146,Z146⟩,⟨Z671,Z3542,Z671,Z671⟩,Z1240,Z1943⟩,⟨⟨Z249,Z3088,Z249,Z249⟩,⟨Z813,Z3697,Z813,Z813⟩,Z1399,Z2266⟩,⟨⟨Z332,(R u127 Z3296 127),Z332,Z332⟩,⟨(R Z988 u81 81),Z3852,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1512,Z2467⟩,⟨⟨Z521,Z3413,Z521,Z521⟩,Z1114,Z1731,Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2693 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z579,Z3449,Z579,Z579⟩,Z1160,(R Z1789 u33 33)⟩,⟨⟨Z172,(R (R Z2892 u116 116) u118 118),Z172,Z172⟩,⟨Z704,Z3610,Z704,Z704⟩,(R u89 Z1277 89),(R u39 Z1991 39)⟩,⟨⟨Z273,Z3164,Z273,Z273⟩,⟨Z896,Z3758,Z896,Z896⟩,Z1427,Z2340⟩,⟨⟨Z384,Z3321,Z384,Z384⟩,⟨Z1018,Z3872,Z1018,Z1018⟩,(R Z1576 u63 63),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z604,Z3495,Z604,Z604⟩,Z1178,Z1848⟩,⟨⟨Z188,(R (R Z2993 u106 106) u121 121),Z188,Z188⟩,⟨Z744,Z3641,Z744,Z744⟩,(R u89 Z1318 89),Z2070⟩,⟨⟨Z293,(R Z3207 u94 94),Z293,Z293⟩,⟨Z926,Z3786,Z926,Z926⟩,Z1445,(R u109 Z2364 109)⟩,⟨⟨Z402,Z3339,Z402,Z402⟩,⟨Z1056,Z3907,Z1056,Z1056⟩,(R u127 Z1598 127),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2791,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z641 u9 9) u45 45),Z3524,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,Z1228,(R u109 Z1905 109)⟩,⟨⟨(R u65 Z221 65),Z3052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z774,Z3671,Z774,Z774⟩,(R u89 Z1368 89),(R u41 Z2124 41)⟩,⟨⟨(R u39 Z310 39),(R u127 Z3257 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z962 u17 17),Z3828,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1486 89),(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z496,Z3375,Z496,Z496⟩,(R Z1091 u81 81),(R Z1653 u94 94),(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z150,Z2841,Z150,Z150⟩,⟨Z679,Z3557,Z679,Z679⟩,Z1244,(R Z1947 u40 40)⟩,⟨⟨Z256,(R Z3100 u116 116),Z256,Z256⟩,⟨Z817,Z3704,Z817,Z817⟩,Z1403,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨(R Z348 u103 103),(R u127 Z3300 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z993,Z3856,Z993,Z993⟩,Z1516,Z2475⟩,⟨⟨Z531,Z3420,Z531,Z531⟩,(R Z1118 u24 24),Z1751,Z2642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2705,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z589 u44 44),Z3456,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1165,Z1818⟩,⟨⟨Z176,Z2959,Z176,Z176⟩,⟨(R Z720 u94 94),Z3614,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u25 Z1290 25),(R u39 Z1995 39)⟩,⟨⟨Z281,Z3176,Z281,Z281⟩,⟨Z900,Z3762,Z900,Z900⟩,Z1431,Z2344⟩,⟨⟨Z389,Z3325,Z389,Z389⟩,⟨(R Z1037 u116 116),Z3877,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u127 Z1583 127),Z2522⟩⟩,⟨⟨⟨Z88,Z2747,Z88,Z88⟩,⟨Z612,Z3503,Z612,Z612⟩,Z1186,Z1859⟩,⟨⟨Z194,Z2999,Z194,Z194⟩,⟨(R Z748 u16 16),Z3651,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1340 u94 94),Z2074⟩,⟨⟨Z297,(R u127 Z3239 127),Z297,Z297⟩,⟨(R Z933 u81 81),Z3794,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u25 Z1452 25),Z2371⟩,⟨⟨Z459,Z3349,Z459,Z459⟩,⟨(R Z1064 u17 17),Z3914,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R (R Z1627 u16 16) u24 24),Z2575⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u39 Z2803 39),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z647,Z3530,Z647,Z647⟩,Z1232,Z1929⟩,⟨⟨(R u65 Z231 65),(R (R Z3073 u44 44) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z805,Z3677,Z805,Z805⟩,(R u89 Z1378 89),(R Z2143 u44 44)⟩,⟨⟨Z317,(R u127 Z3261 127),Z317,Z317⟩,⟨Z970,Z3832,Z970,Z970⟩,(R Z1497 u94 94),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3384,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,Z1100,Z1657,(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z154,(R (R (R Z2864 u24 24) u40 40) u64 64),Z154,Z154⟩,⟨Z689,Z3564,Z689,Z689⟩,Z1248,Z1963⟩,⟨⟨Z260,Z3105,Z260,Z260⟩,⟨Z821,Z3712,Z821,Z821⟩,Z1407,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨(R Z352 u103 103),Z3304,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1003,Z3860,Z1003,Z1003⟩,Z1520,Z2480⟩,⟨⟨(R Z538 u9 9),Z3428,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1122,(R (R Z1762 u97 97) u106 106),Z2646⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697826 ok697826)
