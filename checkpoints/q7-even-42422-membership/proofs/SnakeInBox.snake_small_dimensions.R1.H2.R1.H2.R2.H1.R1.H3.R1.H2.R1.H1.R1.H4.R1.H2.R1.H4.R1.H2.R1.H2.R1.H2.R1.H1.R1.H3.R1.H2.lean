import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s700261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528037642341) (lf 57349) (lf 57349)) (node (lf 31337759285257) (lf 3219847) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781442908838841073806) (lf 3408255) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7047159881)) (node (node (lf 22541666230281) (lf 140203907735787) (lf 22541666230281) (lf 22541666230281)) (node (lf 86441664369572614550798350) (lf 3326235) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12416622741) (lf 1071978770998050958)) (node (node (lf 42334217674757) (lf 140204444672231) (lf 42334217674757) (lf 42334217674757)) (node (lf 55528088969221) (lf 3408193) (lf 55528088969221) (lf 55528088969221)) (lf 4094124059) (lf 66526963769369)) (node (node (lf 7600842271574581174406) (lf 69827243663423) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 828759099802173576) (lf 3342691) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371810785588751548574) (lf 17114587295))) (node (node (node (lf 4630814725) (lf 8255299691) (lf 4630814725) (lf 4630814725)) (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 26941055115281) (lf 1835104) (lf 26941055115281) (lf 26941055115281)) (lf 1486246156249423882)) (node (node (lf 92919001325701) (lf 9372026984762366017710) (lf 92919001325701) (lf 92919001325701)) (node (lf 18144022470681) (lf 3309861) (lf 18144022470681) (lf 18144022470681)) (lf 12819292327) (lf 7584096333)) (node (node (lf 112710479126669) (lf 113643749955258445950812216) (lf 112710479126669) (lf 112710479126669)) (node (lf 810742502202318980) (lf 3342663) (lf 810742502202318980) (lf 810742502202318980)) (lf 68723570860077) (lf 1826971)) (node (node (lf 97317584773257) (lf 9445881521099197104318) (lf 97317584773257) (lf 97317584773257)) (node (lf 129204227498123) (lf 3244397) (lf 129204227498123) (lf 129204227498123)) (lf 141300197630113) (lf 9445746397716005191840))) (node (node (node (lf 4764803079) (lf 59930564993069) (lf 4764803079) (lf 4764803079)) (node (lf 10671579275) (lf 3326221) (lf 10671579275) (lf 10671579275)) (lf 132504104607919) (lf 7315628109)) (node (node (lf 2885804043) (lf 2007157) (lf 2885804043) (lf 2885804043)) (node (lf 35736342700049) (lf 3440941) (lf 35736342700049) (lf 35736342700049)) (lf 66524816023605) (lf 5973385237)) (node (node (lf 25839664226311) (lf 140204713140459) (lf 25839664226311) (lf 25839664226311)) (node (lf 100617059377319) (lf 3162451) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 12839366271999003951132)) (node (node (lf 46732801122309) (lf 70926889590849) (lf 46732801122309) (lf 46732801122309)) (node (lf 90673421238059478307651596) (lf 3309941) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 11953940565910847266820) (lf 7047258149))) (node (node (node (lf 13355901063) (lf 62129856929871) (lf 13355901063) (lf 13355901063)) (node (lf 8117288054694580748428) (lf 3211543) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 483381) (lf 5302181903)) (node (node (lf 7453250302387237781643) (lf 138555110105268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863938201) (lf 3326259) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184565) (lf 103367511432038939215052822)) (node (node (lf 113809185431691) (lf 114852675792889672658419772) (lf 113809185431691) (lf 113809185431691)) (node (lf 31338833174537) (lf 3211615) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117051) (lf 53332689936415)) (node (node (lf 30238650327047) (lf 141304224751857) (lf 30238650327047) (lf 30238650327047)) (node (lf 34637770711055) (lf 3187075) (lf 34637770711055) (lf 34637770711055)) (lf 12027664488512367419398) (lf 7047274535)))) (node (node (node (node (lf 1106053) (lf 57731139051561) (lf 1106053) (lf 1106053)) (node (lf 84628054144109948558278664) (lf 3285391) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1450033) (lf 3539327) (lf 1450033) (lf 1450033)) (lf 119310502125765)) (node (node (lf 79791760533807327459983364) (lf 132507192058063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105014166282383) (lf 3473693) (lf 105014166282383) (lf 105014166282383)) (lf 1098979476296204436) (lf 6510207053)) (node (node (lf 81000834017446539126980612) (lf 136356019617974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773348923201055662084) (lf 3522881) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 8254873643) (lf 136904298930377)) (node (node (lf 1140973577) (lf 115457138711704186634747998) (lf 1140973577) (lf 1140973577)) (node (lf 25841543503883) (lf 3457381) (lf 25841543503883) (lf 25841543503883)) (lf 96716463925156082222497824) (lf 6510338137))) (node (node (node (lf 11074084997) (lf 109412288176133265261412394) (lf 11074084997) (lf 11074084997)) (node (lf 1269787) (lf 3457287) (lf 1269787) (lf 1269787)) (node (lf 35737416572945) (lf 2080894) (lf 35737416572945) (lf 35737416572945)) (lf 113813212455051)) (node (node (lf 110511187435657) (lf 7584211049) (lf 110511187435657) (lf 110511187435657)) (node (lf 18144022437905) (lf 3309863) (lf 18144022437905) (lf 18144022437905)) (lf 16577388711) (lf 6510157841)) (node (node (lf 112711552835717) (lf 141303956054201) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 3195211) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 1126021967398912154)) (node (node (lf 792721505079378056) (lf 70927023841401) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1053937981860438154) (lf 3309935) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1153027620231053472) (lf 843877))) (node (node (node (lf 2617434119) (lf 68727060930637) (lf 2617434119) (lf 2617434119)) (node (lf 33537051025429) (lf 3326223) (lf 33537051025429) (lf 33537051025429)) (lf 132503030833321) (lf 100344827939107644646129676)) (node (node (lf 5033517067) (lf 66528306045013) (lf 5033517067) (lf 5033517067)) (node (lf 88521357631641) (lf 3359023) (lf 88521357631641) (lf 88521357631641)) (lf 35737953443865) (lf 7852433429)) (node (node (lf 43433863553039) (lf 2072701) (lf 43433863553039) (lf 43433863553039)) (node (lf 127004935774343) (lf 3293523) (lf 127004935774343) (lf 127004935774343)) (lf 35738356146207) (lf 16980353229)) (node (node (lf 99516339658901) (lf 70926621089889) (lf 99516339658901) (lf 99516339658901)) (node (lf 96768634470564) (lf 3252619) (lf 96768634470564) (lf 96768634470564)) (lf 125907571875973) (lf 7852564549))) (node (node (node (lf 13745036271623) (lf 62129856897071) (lf 13745036271623) (lf 13745036271623)) (node (lf 990879889489035404) (lf 3326231) (lf 990879889489035404) (lf 990879889489035404)) (lf 1532085) (lf 52232104501263)) (node (node (lf 42332338626571) (lf 69827109511271) (lf 42332338626571) (lf 42332338626571)) (node (lf 106113677861009) (lf 3473717) (lf 106113677861009) (lf 106113677861009)) (lf 106115288604825) (lf 53332287348761)) (node (node (lf 96217938927759) (lf 140754468946164) (lf 96217938927759) (lf 96217938927759)) (node (lf 57727112224777) (lf 3375457) (lf 57727112224777) (lf 57727112224777)) (lf 106115691307167) (lf 69825364418591)) (node (node (lf 10256777044239291965446) (lf 141304224686273) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 91277957880799342247591950) (lf 3277179) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 127007486189767) (lf 16577847527)))) (node (node (node (node (lf 1089541) (lf 66527500509225) (lf 1089541) (lf 1089541)) (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688749) (lf 1294366) (lf 62125695688749) (lf 62125695688749)) (lf 118760746303684)) (node (node (lf 92918464454791) (lf 132507191861423) (lf 92918464454791) (lf 92918464454791)) (node (lf 122608365592727) (lf 3440927) (lf 122608365592727) (lf 122608365592727)) (lf 3691307031) (lf 7583948873)) (node (node (lf 112709673787531) (lf 66528440393817) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119098552453) (lf 3227973) (lf 95119098552453) (lf 95119098552453)) (lf 12819325083) (lf 136354476007576)) (node (node (lf 88520417992845) (lf 115457138711701987074490430) (lf 88520417992845) (lf 88520417992845)) (node (lf 58827831894059) (lf 3424615) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268019740704) (lf 141302345490649))) (node (node (node (lf 13221601413) (lf 16846250155) (lf 13221601413) (lf 13221601413)) (node (lf 1270046982634954762) (lf 3227913) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 97318524526761) (lf 13893197963)) (node (node (lf 7379382255801213173892) (lf 7584161841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 53328528793617) (lf 3457321) (lf 53328528793617) (lf 53328528793617)) (lf 35737953558569) (lf 12396716463577138528272)) (node (node (lf 7527046286980976582794) (lf 1153058410315055288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 30239321546759) (lf 3342667) (lf 30239321546759) (lf 30239321546759)) (lf 33538661785629) (lf 53332555767837)) (node (node (lf 29139004497941) (lf 70927023808625) (lf 29139004497941) (lf 29139004497941)) (node (lf 24741897609229) (lf 3457393) (lf 24741897609229) (lf 24741897609229)) (lf 42336097181701) (lf 1892581))) (node (node (node (lf 9597689991) (lf 68726792429613) (lf 9597689991) (lf 9597689991)) (node (lf 85837127537679366701088780) (lf 3457297) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106114751733905) (lf 121509793800333)) (node (node (lf 11476770955) (lf 68727329300533) (lf 11476770955) (lf 11476770955)) (node (lf 88521357598865) (lf 3506479) (lf 88521357598865) (lf 88521357598865)) (lf 106115288719529) (lf 7986683991)) (node (node (lf 25840603750407) (lf 68727732019293) (lf 25840603750407) (lf 25840603750407)) (node (lf 1035923583082487942) (lf 3490133) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216705583) (lf 123709890863261)) (node (node (lf 98966248267908) (lf 141304359002361) (lf 98966248267908) (lf 98966248267908)) (node (lf 96768634421388) (lf 3375481) (lf 96768634421388) (lf 96768634421388)) (lf 125358017388676) (lf 16443547845))) (node (node (node (lf 40133852209159) (lf 69826438324303) (lf 40133852209159) (lf 40133852209159)) (node (lf 34636696870935) (lf 3473689) (lf 34636696870935) (lf 34636696870935)) (lf 4094107701) (lf 131406606491851)) (node (node (lf 15944059559941) (lf 66528440148023) (lf 15944059559941) (lf 15944059559941)) (node (lf 7084274890716363292816) (lf 3473719) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084382990303170461848) (lf 53332287332425)) (node (node (lf 113810124955787) (lf 140754468896988) (lf 113810124955787) (lf 113810124955787)) (node (lf 89464347790445215167578120) (lf 3490145) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866543) (lf 15101321423)) (node (node (lf 100065759912070) (lf 141303956119745) (lf 100065759912070) (lf 100065759912070)) (node (lf 97318524510351) (lf 3391869) (lf 97318524510351) (lf 97318524510351)) (lf 126457260597382) (lf 16577781927)))) (node (node (node (node (lf 4630585349) (lf 1925227) (lf 4630585349) (lf 4630585349)) (node (lf 119309428007063) (lf 3449251) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416622097) (lf 1572928) (lf 35737416622097) (lf 35737416622097)) (lf 118760746287240)) (node (node (lf 110512261111943) (lf 140203773452495) (lf 110512261111943) (lf 110512261111943)) (node (lf 8191210140627843104910) (lf 3178789) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12819308727) (lf 7583948817)) (node (node (lf 86321394720901) (lf 66528440164409) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517413499013) (lf 3211591) (lf 99517413499013) (lf 99517413499013)) (lf 35738222026797) (lf 2056413)) (node (node (lf 97317584773263) (lf 140204578889967) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816082665643) (lf 3309929) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 141302345474209))) (node (node (node (lf 7231862348606289805445) (lf 62129722712141) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10671595675) (lf 3178765) (lf 10671595675) (lf 10671595675)) (lf 106114751783081) (lf 5167996941)) (node (node (lf 1812045835) (lf 16175186096) (lf 1812045835) (lf 1812045835)) (node (lf 53328528777241) (lf 3260715) (lf 53328528777241) (lf 53328528777241)) (lf 66524279136297) (lf 22683500628)) (node (node (lf 17043571204107) (lf 69827377979451) (lf 17043571204107) (lf 17043571204107)) (node (lf 56628540203047) (lf 3211601) (lf 56628540203047) (lf 56628540203047)) (lf 95509714816837451367415836) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 70927023743041) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926403915789) (lf 3178869) (lf 59926403915789) (lf 59926403915789)) (lf 55531042021381) (lf 1876069))) (node (node (node (lf 10134610055) (lf 110016382146554406048989228) (lf 10134610055) (lf 10134610055)) (node (lf 85837127663781805736230924) (lf 3195157) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7084346957107568115856) (lf 120960038027404)) (node (node (lf 13624270987) (lf 139104933028069) (lf 13624270987) (lf 13624270987)) (node (lf 123705863954577) (lf 3195187) (lf 123705863954577) (lf 123705863954577)) (lf 136901614297257) (lf 6376054807)) (node (node (lf 81605370651179753903570950) (lf 68727329366077) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31338833174565) (lf 3178841) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 141304358969569) (lf 30238650343447) (lf 30238650343447)) (node (lf 61026049810471) (lf 3473785) (lf 61026049810471) (lf 61026049810471)) (lf 56630687899719) (lf 1892455))) (node (node (node (lf 40133315338245) (lf 69826438291503) (lf 40133315338245) (lf 40133315338245)) (node (lf 52228882882575) (lf 3195163) (lf 52228882882575) (lf 52228882882575)) (lf 7852171301) (lf 131405532684431)) (node (node (lf 42333143965709) (lf 65427854778423) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140078370853) (lf 3506491) (lf 29140078370853) (lf 29140078370853)) (lf 9150449853405433495704) (lf 48933972287513)) (node (node (lf 113811198697607) (lf 69827243729007) (lf 113811198697607) (lf 113811198697607)) (node (lf 6789194545579406164104) (lf 3195235) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 123710025097375)) (node (node (lf 31337759301653) (lf 9482770504547611443392) (lf 31337759301653) (lf 31337759301653)) (node (lf 131404458746027) (lf 3506557) (lf 131404458746027) (lf 131404458746027)) (lf 4899528713) (lf 62129454243881))))) (node (node (node (node (node (lf 90117) (lf 62129454227497) (lf 90117) (lf 90117)) (node (lf 48929945329673) (lf 3227907) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959783715651726) (lf 3441023) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 5973286921)) (node (node (lf 40133852274697) (lf 132507192090831) (lf 40133852274697) (lf 40133852274697)) (node (lf 86441664369572614550765582) (lf 3375389) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16443187381) (lf 1071978770998018190)) (node (node (lf 42334217805837) (lf 140204444672183) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 3440961) (lf 55528894341157) (lf 55528894341157)) (lf 4228341787) (lf 66526426767385)) (node (node (lf 7600842271574514024582) (lf 69827243532351) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828759099802157192) (lf 3375461) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371806279240076607646) (lf 140202699514015))) (node (node (node (lf 78582687194285503361908741) (lf 7449960491) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7969822186296669536392) (lf 3358983) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62125695672361) (lf 1966192) (lf 62125695672361) (lf 62125695672361)) (lf 1486246156383641610)) (node (node (lf 110511187370117) (lf 9372022478413690945710) (lf 110511187370117) (lf 110511187370117)) (node (lf 18144022470673) (lf 3326245) (lf 18144022470673) (lf 18144022470673)) (lf 12819292311) (lf 6510190609)) (node (node (lf 112711552868493) (lf 113643749955258445145505848) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026915284316102788) (lf 3424585) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 68723570860061) (lf 2056395)) (node (node (lf 720655664502898824) (lf 9445881518900173848766) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816082649227) (lf 3309933) (lf 102816082649227) (lf 102816082649227)) (lf 869299194036617376) (lf 1153045214564941984))) (node (node (node (lf 1543626759) (lf 68727060930661) (lf 1543626759) (lf 1543626759)) (node (lf 12550660251) (lf 3244303) (lf 12550660251) (lf 12550660251)) (lf 132503030849681) (lf 6241755149)) (node (node (lf 5033287691) (lf 68727597867109) (lf 5033287691) (lf 5033287691)) (node (lf 53328528744465) (lf 3457325) (lf 53328528744465) (lf 53328528744465)) (lf 31339638497305) (lf 7852499029)) (node (node (lf 43431850270727) (lf 17114833147) (lf 43431850270727) (lf 43431850270727)) (node (lf 96218610196615) (lf 3195219) (lf 96218610196615) (lf 96218610196615)) (lf 35738356211759) (lf 15101305037)) (node (node (lf 10182981059645284720644) (lf 70926889525345) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 90673421238059478307602444) (lf 3342709) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 11953940565911115702276) (lf 7852630117))) (node (node (node (lf 13356032135) (lf 62129856929839) (lf 13356032135) (lf 13356032135)) (node (lf 990879889489084564) (lf 3227927) (lf 990879889489084564) (lf 990879889489084564)) (lf 483383) (lf 7449862223)) (node (node (lf 1155085) (lf 136355885383860) (lf 1155085) (lf 1155085)) (node (lf 106113677893777) (lf 3375413) (lf 106113677893777) (lf 106113677893777)) (lf 101716973658265) (lf 1777753)) (node (node (lf 87420906365063) (lf 114852675792889672658288700) (lf 87420906365063) (lf 87420906365063)) (node (lf 57728185999399) (lf 3244383) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372719) (lf 69825498701855)) (node (node (lf 47830836371463) (lf 141304224751841) (lf 47830836371463) (lf 47830836371463)) (node (lf 61027123585063) (lf 3195259) (lf 61027123585063) (lf 61027123585063)) (lf 12027736546106405347334) (lf 7986864231)))) (node (node (node (node (lf 1138821) (lf 66528037642313) (lf 1138821) (lf 1138821)) (node (lf 84628054252200188107210772) (lf 3293443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 26941189365801) (lf 1179664) (lf 26941189365801) (lf 26941189365801)) (lf 110514274869385)) (node (node (lf 79791760605864921497911300) (lf 132507192058031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 122608365609119) (lf 3490077) (lf 122608365609119) (lf 122608365609119)) (lf 1499191) (lf 7583948877)) (node (node (lf 81000834017453136196747268) (lf 139654554501302) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348927599102173188) (lf 3547567) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254873627) (lf 123709622395033)) (node (node (lf 2214731791) (lf 115457138711704186634747966) (lf 2214731791) (lf 2214731791)) (node (lf 58827026571307) (lf 3506533) (lf 58827026571307) (lf 58827026571307)) (lf 96718788228421268288241712) (lf 6510321753))) (node (node (node (lf 13221568645) (lf 16846282987) (lf 13221568645) (lf 13221568645)) (node (lf 17044376608779) (lf 3490055) (lf 17044376608779) (lf 17044376608779)) (lf 62126769446953) (lf 15772262603)) (node (node (lf 110512261177481) (lf 7584210993) (lf 110512261177481) (lf 110512261177481)) (node (lf 35736342749209) (lf 3326247) (lf 35736342749209) (lf 35736342749209)) (lf 16577388695) (lf 7583899665)) (node (node (lf 112711552966797) (lf 1153058410315284696) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239724216359) (lf 3244363) (lf 30239724216359) (lf 30239724216359)) (lf 35738221912093) (lf 1810525)) (node (node (lf 792721505079361672) (lf 70927023841393) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1053944578930204810) (lf 3375473) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1153027619828400288) (lf 876645))) (node (node (node (lf 4764917767) (lf 68727060930605) (lf 4764917767) (lf 4764917767)) (node (lf 51129237069845) (lf 3375377) (lf 51129237069845) (lf 51129237069845)) (lf 106114751766673) (lf 121509793849541)) (node (node (lf 80396297311661228071944203) (lf 66528306044981) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 88521357631633) (lf 3408175) (lf 88521357631633) (lf 88521357631633)) (lf 66524816023593) (lf 102762974726248130400518164)) (node (node (lf 25840603750411) (lf 68727732084845) (lf 25840603750411) (lf 25840603750411)) (node (lf 127005875364007) (lf 3342675) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956079) (lf 14832738461)) (node (node (lf 99516071190661) (lf 70926621089857) (lf 99516071190661) (lf 99516071190661)) (node (lf 792728653582860428) (lf 3277175) (lf 792728653582860428) (lf 792728653582860428)) (lf 125907840311429) (lf 7852564517))) (node (node (node (lf 22541129293831) (lf 69826572574799) (lf 22541129293831) (lf 22541129293831)) (node (lf 1302559) (lf 3375385) (lf 1302559) (lf 1302559)) (lf 1532087) (lf 100949364644899552838074382)) (node (node (lf 24740957888523) (lf 69827109511255) (lf 24740957888523) (lf 24740957888523)) (node (lf 123705863905425) (lf 3522869) (lf 123705863905425) (lf 123705863905425)) (lf 136902151184553) (lf 66526426882121)) (node (node (lf 113810124972175) (lf 1153060609606975708) (lf 113810124972175) (lf 113810124972175)) (node (lf 57728185999369) (lf 3408225) (lf 57728185999369) (lf 57728185999369)) (lf 140200686117039) (lf 69825364353055)) (node (node (lf 87421443301511) (lf 141304224555201) (lf 87421443301511) (lf 87421443301511)) (node (lf 91277957943850287122169870) (lf 3309947) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 113812943986823) (lf 16040911047)))) (node (node (node (node (lf 872488965) (lf 108807751488355205487820872) (lf 872488965) (lf 872488965)) (node (lf 119307280507029) (lf 3391749) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622121) (lf 1376296) (lf 35737416622121) (lf 35737416622121)) (lf 110514207752328)) (node (node (lf 110510650499207) (lf 140203773485263) (lf 110510650499207) (lf 110510650499207)) (node (lf 7010483411371519295630) (lf 3473695) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7986405415) (lf 5302198289)) (node (node (lf 95118293049483) (lf 66528440393785) (lf 95118293049483) (lf 95118293049483)) (node (lf 125905692598437) (lf 3260741) (lf 125905692598437) (lf 125905692598437)) (lf 12550758555) (lf 136354006106264)) (node (node (lf 97316511015053) (lf 141304358887647) (lf 97316511015053) (lf 97316511015053)) (node (lf 58827026554891) (lf 3539303) (lf 58827026554891) (lf 58827026554891)) (lf 96718788228420168508112928) (lf 141302345490593))) (node (node (node (lf 11074183301) (lf 15772246187) (lf 11074183301) (lf 11074183301)) (node (lf 1270046982769172490) (lf 3260681) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 106114751783085) (lf 129206509461643)) (node (node (lf 7379454317793297612932) (lf 111225898279995991999184944) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 53330676293663) (lf 3522857) (lf 53330676293663) (lf 53330676293663)) (lf 35737953558553) (lf 12396716473472877395984)) (node (node (lf 7527046286980775231620) (lf 1153058410180837560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56628540153895) (lf 3391821) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810925) (lf 68725987057741)) (node (node (lf 46731190542357) (lf 70927023808609) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403964965) (lf 3482023) (lf 59926403964965) (lf 59926403964965)) (lf 55531042054213) (lf 1925349))) (node (node (node (lf 10134560903) (lf 59930162339885) (lf 10134560903) (lf 10134560903)) (node (lf 85837127663781805736280084) (lf 3490065) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 132504104607913) (lf 120960038027460)) (node (node (lf 13624254603) (lf 64328208916533) (lf 13624254603) (lf 13624254603)) (node (lf 106113677910169) (lf 3522863) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719513) (lf 5973401623)) (node (node (lf 43432789794823) (lf 68727732019261) (lf 43432789794823) (lf 43432789794823)) (node (lf 1035927981128999046) (lf 3359063) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216705567) (lf 139103322218653)) (node (node (lf 98966516703364) (lf 141304359002353) (lf 98966516703364) (lf 98966516703364)) (node (lf 1433647) (lf 3408249) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 16443547813))) (node (node (node (lf 40134925950983) (lf 69826438324271) (lf 40134925950983) (lf 40134925950983)) (node (lf 52228882915351) (lf 3490073) (lf 52228882915351) (lf 52228882915351)) (lf 3825639461) (lf 131405532717199)) (node (node (lf 24740152582149) (lf 69826975162455) (lf 24740152582149) (lf 24740152582149)) (node (lf 8265006124671624773784) (lf 3522871) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9150449853405433594024) (lf 66526963769429)) (node (node (lf 113811198697611) (lf 2089087) (lf 113811198697611) (lf 113811198697611)) (node (lf 89464347826477860678582280) (lf 3514795) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866527) (lf 17114603743)) (node (node (lf 100066162565254) (lf 141303419248833) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015240155279) (lf 3416479) (lf 105015240155279) (lf 105015240155279)) (lf 126457663250566) (lf 15503777959)))) (node (node (node (node (lf 1409392645) (lf 8255283307) (lf 1409392645) (lf 1409392645)) (node (lf 119309428072601) (lf 3482023) (lf 119309428072601) (lf 119309428072601)) (node (lf 62126769446959) (lf 1638472) (lf 62126769446959) (lf 62126769446959)) (lf 1663051)) (node (node (lf 84122371432581) (lf 140203773452463) (lf 84122371432581) (lf 84122371432581)) (node (lf 8191210140627843072142) (lf 3195173) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12416639143) (lf 6510190665)) (node (node (lf 95117487743109) (lf 66528306077785) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229502117) (lf 3227975) (lf 125906229502117) (lf 125906229502117)) (lf 35738222026781) (lf 1810587)) (node (node (lf 88520417976457) (lf 140204578889951) (lf 88520417976457) (lf 88520417976457)) (node (lf 96218878664843) (lf 3391851) (lf 96218878664843) (lf 96218878664843)) (lf 106115288670369) (lf 141302345441441))) (node (node (node (lf 1105927) (lf 62129722712109) (lf 1105927) (lf 1105927)) (node (lf 10537361547) (lf 3244301) (lf 10537361547) (lf 10537361547)) (lf 97318524493969) (lf 6241755205)) (node (node (lf 2885787659) (lf 140753663541424) (lf 2885787659) (lf 2885787659)) (node (lf 35736342732817) (lf 3309867) (lf 35736342732817) (lf 35736342732817)) (lf 66524279136281) (lf 6241853525)) (node (node (lf 25839664226315) (lf 68727732002875) (lf 25839664226315) (lf 25839664226315)) (node (lf 56628003266567) (lf 3244369) (lf 56628003266567) (lf 56628003266567)) (lf 1564735) (lf 51132995575837)) (node (node (lf 29139004465157) (lf 70927023611969) (lf 29139004465157) (lf 29139004465157)) (node (lf 90671650296583557193433100) (lf 3195253) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 11953940565911115726917) (lf 7315726437))) (node (node (node (lf 11208351879) (lf 110016824868412175078228012) (lf 11208351879) (lf 11208351879)) (node (lf 86322065875085) (lf 3277077) (lf 86322065875085) (lf 86322065875085)) (lf 8855301943827497320616) (lf 120960037978252)) (node (node (lf 11476885643) (lf 139104933028021) (lf 11476885643) (lf 11476885643)) (node (lf 123708011454623) (lf 3227955) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297241) (lf 7986667591)) (node (node (lf 81605370723237347941498886) (lf 68727329235005) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 22542605918217) (lf 3211609) (lf 22542605918217) (lf 22542605918217)) (lf 69823216607263) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 141304358904033) (lf 47830836387863) (lf 47830836387863)) (node (lf 34637770743823) (lf 3506553) (lf 34637770743823) (lf 34637770743823)) (lf 47833655336967) (lf 7449944167))) (node (node (node (lf 22541666164741) (lf 61029808201775) (lf 22541666164741) (lf 22541666164741)) (node (lf 86440483642843358226989070) (lf 3244315) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 7852171285) (lf 1071978770998051014)) (node (node (lf 42334217707533) (lf 13798732086666477748310) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741763391493) (lf 3178813) (lf 24741763391493) (lf 24741763391493)) (lf 9150449853405299277976) (lf 66526426865689)) (node (node (lf 113811198828687) (lf 69827243728991) (lf 113811198828687) (lf 113811198828687)) (node (lf 828759099802173604) (lf 3228003) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551768223) (lf 140202833862815)) (node (node (lf 48929945346069) (lf 3162371) (lf 48929945346069) (lf 48929945346069)) (node (lf 131403384938639) (lf 3539325) (lf 131403384938639) (lf 131403384938639)) (lf 48933166964745) (lf 66527500755017))))) (node (node (node (node (node (lf 90119) (lf 66527500738633) (lf 90119) (lf 90119)) (node (lf 48932092846101) (lf 3252619) (lf 48932092846101) (lf 48932092846101)) (node (lf 8781505959783715618958) (lf 3473791) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7047028745)) (node (node (lf 40134926016521) (lf 132507192090799) (lf 40134926016521) (lf 40134926016521)) (node (lf 105014166282391) (lf 3391773) (lf 105014166282391) (lf 105014166282391)) (lf 16443154597) (lf 8781650092016033906830)) (node (node (lf 80999653353768227677749252) (lf 139654621749478) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528357404677) (lf 3473729) (lf 55528357404677) (lf 55528357404677)) (lf 8254906427) (lf 103971162662587912732344344)) (node (node (lf 1187857) (lf 69826975227999) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3391845) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 1843297))) (node (node (node (lf 9463472261) (lf 8255266859) (lf 9463472261) (lf 9463472261)) (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737416605713) (lf 2031736) (lf 35737416605713) (lf 35737416605713)) (lf 13893214411)) (node (node (lf 110512261111941) (lf 1974385) (lf 110512261111941) (lf 110512261111941)) (node (lf 35736342749213) (lf 3211559) (lf 35736342749213) (lf 35736342749213)) (lf 16577454263) (lf 7583932433)) (node (node (lf 95118293049477) (lf 113643749955257345633878072) (lf 95118293049477) (lf 95118293049477)) (node (lf 1026919682362613892) (lf 3457353) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738221977645) (lf 1663131)) (node (node (lf 792713258540826760) (lf 9408965512754617893054) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 837765199746654346) (lf 3260783) (lf 837765199746654346) (lf 837765199746654346)) (lf 1153027620231119024) (lf 1153045214564909216))) (node (node (node (lf 2617368583) (lf 62129722662989) (lf 2617368583) (lf 2617368583)) (node (lf 1286173) (lf 3260687) (lf 1286173) (lf 1286173)) (lf 106114751766697) (lf 7315496973)) (node (node (lf 2885902347) (lf 68727597867093) (lf 2885902347) (lf 2885902347)) (node (lf 53330676293657) (lf 3506477) (lf 53330676293657) (lf 53330676293657)) (lf 66524279119913) (lf 6241820693)) (node (node (lf 25840603766799) (lf 140204713140411) (lf 25840603766799) (lf 25840603766799)) (node (lf 127005338443943) (lf 3227987) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211743) (lf 16980386013)) (node (node (lf 10182981059645553156100) (lf 70926889525313) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 95119232770189) (lf 3211639) (lf 95119232770189) (lf 95119232770189)) (lf 125907840344261) (lf 7315693637))) (node (node (node (lf 7305658333200028598407) (lf 69826572574823) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 990879889489084556) (lf 3277079) (lf 990879889489084556) (lf 990879889489084556)) (lf 168229171806260) (lf 6375989263)) (node (node (lf 15944059559947) (lf 138554908639412) (lf 15944059559947) (lf 15944059559947)) (node (lf 123705863938193) (lf 3391797) (lf 123705863938193) (lf 123705863938193)) (lf 136901614280873) (lf 53332287348809)) (node (node (lf 96216999387271) (lf 114852675792889672121417788) (lf 96216999387271) (lf 96216999387271)) (node (lf 57727112241161) (lf 3293535) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372703) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 141304224751809) (lf 47832447049751) (lf 47832447049751)) (node (lf 91276186993368266130636814) (lf 3219847) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 12027736550504451858438) (lf 7986798631)))) (node (node (node (node (lf 1138823) (lf 66528037642281) (lf 1138823) (lf 1138823)) (node (lf 84628054252200188107210760) (lf 3318163) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737416622125) (lf 1245208) (lf 35737416622125) (lf 35737416622125)) (lf 119310502125705)) (node (node (lf 79791760605869319544422404) (lf 140203907735759) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105014031999119) (lf 3522845) (lf 105014031999119) (lf 105014031999119)) (lf 3825655847) (lf 5302231057)) (node (node (lf 86321394720907) (lf 2039929) (lf 86321394720907) (lf 86321394720907)) (node (lf 10773348927599370608644) (lf 3178821) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 94905178124558541550600218) (lf 136904298930329)) (node (node (lf 1140957193) (lf 115457138711704186634616894) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 3539301) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241696) (lf 106390194929471084095537184))) (node (node (node (lf 10000375941) (lf 16040943819) (lf 10000375941) (lf 10000375941)) (node (lf 32437673631771) (lf 3178761) (lf 32437673631771) (lf 32437673631771)) (lf 62126769446929) (lf 13758980235)) (node (node (lf 110512261243017) (lf 7584194665) (lf 110512261243017) (lf 110512261243017)) (node (lf 53328528793625) (lf 3408169) (lf 53328528793625) (lf 53328528793625)) (lf 9076653869361651826838) (lf 7584096273)) (node (node (lf 6346382602072256233604) (lf 1153058410315284664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841275035655) (lf 3260747) (lf 25841275035655) (lf 25841275035655)) (lf 68723839311917) (lf 53332555767885)) (node (node (lf 1220629) (lf 70927023841377) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422538) (lf 3408241) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1613893) (lf 876647))) (node (node (node (lf 4765048839) (lf 62129722466349) (lf 4765048839) (lf 4765048839)) (node (lf 51131384569883) (lf 3408145) (lf 51131384569883) (lf 51131384569883)) (lf 132504104607917) (lf 112713566560397)) (node (node (lf 9597722763) (lf 66528305913909) (lf 9597722763) (lf 9597722763)) (node (lf 106113677910173) (lf 3440943) (lf 106113677910173) (lf 106113677910173)) (lf 66524816023577) (lf 6376071255)) (node (node (lf 43432789794827) (lf 68727732084829) (lf 43432789794827) (lf 43432789794827)) (node (lf 127005338427527) (lf 3391829) (lf 127005338427527) (lf 127005338427527)) (lf 69823350956063) (lf 16980353181)) (node (node (lf 85772108734596) (lf 70926620958785) (lf 85772108734596) (lf 85772108734596)) (node (lf 96768634470540) (lf 3309943) (lf 96768634470540) (lf 96768634470540)) (lf 112163609419908) (lf 6778560549))) (node (node (node (lf 40133315338247) (lf 69826572574767) (lf 40133315338247) (lf 40133315338247)) (node (lf 52229017165851) (lf 3408153) (lf 52229017165851) (lf 52229017165851)) (lf 12483739828) (lf 131405532717255)) (node (node (lf 42333143932939) (lf 69827109511223) (lf 42333143932939) (lf 42333143932939)) (node (lf 123708011454617) (lf 3359031) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184537) (lf 48934106505241)) (node (node (lf 113811198713999) (lf 140754468946140) (lf 113811198713999) (lf 113811198713999)) (node (lf 89462576903014139050622984) (lf 3440993) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117023) (lf 12913288357932668993614)) (node (node (lf 100615985504407) (lf 141303956250849) (lf 100615985504407) (lf 100615985504407)) (node (lf 91277957943850287122137102) (lf 3342715) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 127007083520135) (lf 16040911015)))) (node (node (node (node (lf 1409359877) (lf 108807456308923179341512744) (lf 1409359877) (lf 1409359877)) (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (node (lf 26941189333009) (lf 1409068) (lf 26941189333009) (lf 26941189333009)) (lf 972888033719779464)) (node (node (lf 92919001325703) (lf 140203773485231) (lf 92919001325703) (lf 92919001325703)) (node (lf 8191075032088930599054) (lf 3490079) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7986405399) (lf 7584096335)) (node (node (lf 112710479093899) (lf 66528440295513) (lf 112710479093899) (lf 112710479093899)) (node (lf 125906229469349) (lf 3293509) (lf 125906229469349) (lf 125906229469349)) (lf 16845856939) (lf 1827037)) (node (node (lf 88520417992841) (lf 141304358887615) (lf 88520417992841) (lf 88520417992841)) (node (lf 10994736881380184383498) (lf 3178857) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 106115691323553) (lf 141302345474265))) (node (node (node (lf 13221666949) (lf 1126030764498567338) (lf 13221666949) (lf 13221666949)) (node (lf 87421711769739) (lf 3326217) (lf 87421711769739) (lf 87421711769739)) (lf 97318524526737) (lf 1679437)) (node (node (lf 1138699) (lf 141303419363505) (lf 1138699) (lf 1138699)) (node (lf 18143888220177) (lf 3195179) (lf 18143888220177) (lf 18143888220177)) (lf 66524816023607) (lf 12396716473472743178256)) (node (node (lf 7527046286980976582788) (lf 2056315) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 56627600613383) (lf 3359055) (lf 56627600613383) (lf 56627600613383)) (lf 68723570810909) (lf 53332555702301)) (node (node (lf 29138736029701) (lf 70927023808577) (lf 29138736029701) (lf 29138736029701)) (node (lf 59927477723179) (lf 3506545) (lf 59927477723179) (lf 59927477723179)) (lf 46734143692805) (lf 1925351))) (node (node (node (lf 11208302727) (lf 68726792233005) (lf 11208302727) (lf 11208302727)) (node (lf 85837127663781805736280076) (lf 3522833) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 132503030800529) (lf 990904631520952460)) (node (node (lf 10403045515) (lf 13724918087123332661300) (lf 10403045515) (lf 10403045515)) (node (lf 123705863954585) (lf 3260721) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184567) (lf 6376054855)) (node (node (lf 43433863536647) (lf 68727731888189) (lf 43433863536647) (lf 43433863536647)) (node (lf 1035927981531652230) (lf 3424599) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 34638307647519) (lf 139103053652125)) (node (node (lf 1237015) (lf 141304359002337) (lf 1237015) (lf 1237015)) (node (lf 34637770743847) (lf 3424633) (lf 34637770743847) (lf 34637770743847)) (lf 47834058006599) (lf 15369543845))) (node (node (node (lf 13745036271621) (lf 61030076637231) (lf 13745036271621) (lf 13745036271621)) (node (lf 52228882915343) (lf 3522841) (lf 52228882915343) (lf 52228882915343)) (lf 3825639445) (lf 131406606491847)) (node (node (lf 42332338626565) (lf 69826975162423) (lf 42332338626565) (lf 42332338626565)) (node (lf 8265006124671624773776) (lf 3359035) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9150449853405433594008) (lf 53332287332377)) (node (node (lf 96217938911367) (lf 70927023726687) (lf 96217938911367) (lf 96217938911367)) (node (lf 89464347826477860678565896) (lf 3539297) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015642808479) (lf 15101321375)) (node (node (lf 1253401) (lf 9482770506747171700928) (lf 1253401) (lf 1253401)) (node (lf 131404458762415) (lf 3441021) (lf 131404458762415) (lf 131404458762415)) (lf 1646665) (lf 1108016365720617126)))) (node (node (node (node (lf 2483134469) (lf 7315742795) (lf 2483134469) (lf 2483134469)) (node (lf 6789122479188201341064) (lf 3490053) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695688721) (lf 1671244) (lf 62125695688721) (lf 62125695688721)) (lf 1486246156383649867)) (node (node (lf 92918464454789) (lf 131407143362735) (lf 92918464454789) (lf 92918464454789)) (node (lf 8191210140077751713934) (lf 3227941) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12416639127) (lf 7583932489)) (node (node (lf 112709673787525) (lf 113643749955258445950943320) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692565637) (lf 3260743) (lf 125905692565637) (lf 125905692565637)) (lf 68723839311931) (lf 1827019)) (node (node (lf 97316510998665) (lf 9445881521099734106334) (lf 97316510998665) (lf 97316510998665)) (node (lf 129204361732267) (lf 3457387) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695665) (lf 1153045214564942040))) (node (node (node (lf 1543577607) (lf 68726792478797) (lf 1543577607) (lf 1543577607)) (node (lf 12550643867) (lf 3260685) (lf 12550643867) (lf 12550643867)) (lf 132503030849705) (lf 7315497029)) (node (node (lf 5033271307) (lf 140753663541424) (lf 5033271307) (lf 5033271307)) (node (lf 53328528777233) (lf 3326251) (lf 53328528777233) (lf 53328528777233)) (lf 35737953542185) (lf 5973385285)) (node (node (lf 43431850270731) (lf 1702428837122228282) (lf 43431850270731) (lf 43431850270731)) (node (lf 10847144912192706764806) (lf 3260753) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356244527) (lf 68725718556701)) (node (node (lf 46731190509573) (lf 70926889590897) (lf 46731190509573) (lf 46731190509573)) (node (lf 90673421238059478307651620) (lf 3228021) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11953868503918762827780) (lf 7852597349))) (node (node (node (lf 13355835527) (lf 1957999) (lf 13355835527) (lf 13355835527)) (node (lf 121506572181645) (lf 3293461) (lf 121506572181645) (lf 121506572181645)) (lf 8855301943827497320592) (lf 1695823)) (node (node (lf 13624369291) (lf 139104664461493) (lf 13624369291) (lf 13624369291)) (node (lf 88521223381137) (lf 3277107) (lf 88521223381137) (lf 88521223381137)) (lf 106115288703145) (lf 5839052823)) (node (node (lf 87420906365067) (lf 68726792364093) (lf 87420906365067) (lf 87420906365067)) (node (lf 57727112241189) (lf 3293529) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 53332690001951)) (node (node (lf 30238247673863) (lf 141304358904001) (lf 30238247673863) (lf 30238247673863)) (node (lf 61027123585067) (lf 3539321) (lf 61027123585067) (lf 61027123585067)) (lf 56630151012359) (lf 7986815079))) (node (node (node (lf 40133852209157) (lf 69826438094895) (lf 40133852209157) (lf 40133852209157)) (node (lf 86441664234464075638292494) (lf 3277083) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 93091568025198314593222676) (lf 999912930287337614)) (node (node (lf 24740957888517) (lf 13798705064517816729654) (lf 24740957888517) (lf 24740957888517)) (node (lf 55528357437477) (lf 3350935) (lf 55528357437477) (lf 55528357437477)) (lf 1531963) (lf 66526963769417)) (node (node (lf 6420178585566483398790) (lf 69827243728959) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 792726454291169416) (lf 3260771) (lf 792726454291169416) (lf 792726454291169416)) (lf 7084410014100092207262) (lf 17114587343)) (node (node (lf 31337759301641) (lf 3187075) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010555477762724118670) (lf 3359103) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57729259986953) (lf 66527500754985))))) (node (node (node (node (node (lf 141837671120900) (lf 66527500738601) (lf 141837671120900) (lf 141837671120900)) (node (lf 84626873552489231146975240) (lf 3260675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781505959233624260750) (lf 3506559) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 99135754527523827993837576)) (node (node (lf 40134926082057) (lf 140203907735783) (lf 40134926082057) (lf 40134926082057)) (node (lf 122606352326807) (lf 3440925) (lf 122606352326807) (lf 122606352326807)) (lf 16443154581) (lf 5302231113)) (node (node (lf 81000833945388945089052676) (lf 139654621749430) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275589) (lf 3506497) (lf 55528894275589) (lf 55528894275589)) (lf 3959775259) (lf 103972048106303450790821912)) (node (node (lf 1140973581) (lf 69826438225983) (lf 1140973581) (lf 1140973581)) (node (lf 32438747504683) (lf 3424613) (lf 32438747504683) (lf 32438747504683)) (lf 35738356228145) (lf 6510338141))) (node (node (node (lf 10000343173) (lf 7181262891) (lf 10000343173) (lf 10000343173)) (node (lf 7969822190145161560200) (lf 3424519) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 62126769446957) (lf 2064508) (lf 62126769446957) (lf 62126769446957)) (lf 129206509478091)) (node (node (lf 92919001391241) (lf 7584211053) (lf 92919001391241) (lf 92919001391241)) (node (lf 53328528793629) (lf 3260711) (lf 53328528793629) (lf 53328528793629)) (lf 12282290327) (lf 7584096329)) (node (node (lf 112710479093893) (lf 141303956283609) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026919682631049348) (lf 3162443) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738221977629) (lf 2056347)) (node (node (lf 792721505079378060) (lf 2105473) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1053944579064430763) (lf 3285391) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1153027620231119008) (lf 1153045214430691488))) (node (node (node (lf 4764852231) (lf 62129722662957) (lf 4764852231) (lf 4764852231)) (node (lf 15944730714125) (lf 3293455) (lf 15944730714125) (lf 15944730714125)) (lf 97318390276241) (lf 59928551661581)) (node (node (lf 5033385995) (lf 68727597867061) (lf 5033385995) (lf 5033385995)) (node (lf 53330676293649) (lf 3522861) (lf 53330676293649) (lf 53330676293649)) (lf 66524279119897) (lf 7852433477)) (node (node (lf 43432789811215) (lf 16980599019) (lf 43432789811215) (lf 43432789811215)) (node (lf 100616656707719) (lf 3277139) (lf 100616656707719) (lf 100616656707719)) (lf 69823350956087) (lf 15101304989)) (node (node (lf 86321931657349) (lf 70926889394241) (lf 86321931657349) (lf 86321931657349)) (node (lf 792728653582860428) (lf 3228023) (lf 792728653582860428) (lf 792728653582860428)) (lf 112713432342661) (lf 7315693605))) (node (node (node (lf 1122313) (lf 62129856897103) (lf 1122313) (lf 1122313)) (node (lf 990878240020267148) (lf 3293463) (lf 990878240020267148) (lf 990878240020267148)) (lf 1499317) (lf 7449731087)) (node (node (lf 24740152582155) (lf 2023543) (lf 24740152582155) (lf 24740152582155)) (node (lf 123708011454621) (lf 3424565) (lf 123708011454621) (lf 123708011454621)) (lf 136901614280857) (lf 66526963769431)) (node (node (lf 113809185431687) (lf 114852675792886373586534460) (lf 113809185431687) (lf 113809185431687)) (node (lf 31338833158153) (lf 3318163) (lf 31338833158153) (lf 31338833158153)) (lf 140200686117047) (lf 52232641437727)) (node (node (lf 10256777044238889312262) (lf 141304224686305) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 91277957943850287122169894) (lf 3244411) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12027736550504854511622) (lf 108203214782563847118569510)))) (node (node (node (node (lf 9262121092) (lf 62129453998121) (lf 9262121092) (lf 9262121092)) (node (lf 84628054252200188107194376) (lf 3326211) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 26941189365777) (lf 1277980) (lf 26941189365777) (lf 26941189365777)) (lf 119310502109321)) (node (node (lf 84122371432583) (lf 140203907735727) (lf 84122371432583) (lf 84122371432583)) (node (lf 122606218043535) (lf 3359007) (lf 122606218043535) (lf 122606218043535)) (lf 7986421815) (lf 6510207049)) (node (node (lf 95117487743115) (lf 66528440393833) (lf 95117487743115) (lf 95117487743115)) (node (lf 99517413531813) (lf 3195205) (lf 99517413531813) (lf 99517413531813)) (lf 12819325099) (lf 136903761928345)) (node (node (lf 82208726765350394861289480) (lf 115457138711704186097745982) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 32438747488267) (lf 3359079) (lf 32438747488267) (lf 32438747488267)) (lf 96718788228421268288176160) (lf 123710025212121))) (node (node (node (lf 11074117765) (lf 16040943787) (lf 11074117765) (lf 11074117765)) (node (lf 32437539397643) (lf 3211529) (lf 32437539397643) (lf 32437539397643)) (lf 91882494649641645356941328) (lf 15772278987)) (node (node (lf 6198790635083801870468) (lf 7584194609) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35736342749201) (lf 3424553) (lf 35736342749201) (lf 35736342749201)) (lf 1515577) (lf 12396716473472877428808)) (node (node (lf 7526974222789667537028) (lf 1121531563521802424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628003282983) (lf 3293515) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 68725987057749)) (node (node (lf 15944596496389) (lf 70927023841345) (lf 15944596496389) (lf 15944596496389)) (node (lf 1417261) (lf 3441009) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 194620672491620))) (node (node (node (lf 79187223900077411688054791) (lf 68726792429645) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 85835946946058649289785356) (lf 3440913) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 132503030833297) (lf 121509793849485)) (node (node (lf 10403029131) (lf 68727329300565) (lf 10403029131) (lf 10403029131)) (node (lf 123705863954589) (lf 3457327) (lf 123705863954589) (lf 123705863954589)) (lf 66524279021593) (lf 5973401671)) (node (node (lf 43433863536651) (lf 68727732084797) (lf 43433863536651) (lf 43433863536651)) (node (lf 1035927981531660455) (lf 3424597) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 34638576082975) (lf 139103322218701)) (node (node (lf 98966516727957) (lf 70926084087873) (lf 98966516727957) (lf 98966516727957)) (node (lf 95119165653132) (lf 3342711) (lf 95119165653132) (lf 95119165653132)) (lf 125357748953220) (lf 107598678076773038304034852))) (node (node (node (lf 22541666164743) (lf 62129856700463) (lf 22541666164743) (lf 22541666164743)) (node (lf 17044242358287) (lf 3424537) (lf 17044242358287) (lf 17044242358287)) (lf 1482805) (lf 113813078204559)) (node (node (lf 42334217674763) (lf 66528440279095) (lf 42334217674763) (lf 42334217674763)) (node (lf 123708011454609) (lf 3424567) (lf 123708011454609) (lf 123708011454609)) (lf 136901614182553) (lf 66526426882073)) (node (node (lf 96217938911371) (lf 139105000128732) (lf 96217938911371) (lf 96217938911371)) (node (lf 89464347826477860678582308) (lf 3473761) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911243935) (lf 12913288357382309134366)) (node (node (lf 100066162573463) (lf 141303956250817) (lf 100066162573463) (lf 100066162573463)) (node (lf 91277957943849737030778894) (lf 3375485) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 127007486173319) (lf 16577781959)))) (node (node (node (node (lf 2483101701) (lf 108807751456828358694338600) (lf 2483101701) (lf 2483101701)) (node (lf 119307280507017) (lf 3424517) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695688745) (lf 1425454) (lf 62125695688745) (lf 62125695688745)) (lf 118760746303624)) (node (node (lf 110511187370119) (lf 131407411798191) (lf 110511187370119) (lf 110511187370119)) (node (lf 8191210140627843104918) (lf 3522847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 93696104730989123407757334) (lf 6510206993)) (node (node (lf 112711552835723) (lf 66528440295481) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905424130181) (lf 3342661) (lf 125905424130181) (lf 125905424130181)) (lf 1126004372998013082) (lf 1810635)) (node (node (lf 97316511015049) (lf 141304358756543) (lf 97316511015049) (lf 97316511015049)) (node (lf 10994736881380318601226) (lf 3211625) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 141300197744817) (lf 123709890961569))) (node (node (node (lf 13221798021) (lf 68727060930667) (lf 13221798021) (lf 13221798021)) (node (lf 102815008792731) (lf 3391755) (lf 102815008792731) (lf 102815008792731)) (lf 132503030849709) (lf 6241755211)) (node (node (lf 1006739467) (lf 17181843694) (lf 1006739467) (lf 1006739467)) (node (lf 35736342732825) (lf 3244331) (lf 35736342732825) (lf 35736342732825)) (lf 31339772715033) (lf 712789)) (node (node (lf 1171471) (lf 69827377979499) (lf 1171471) (lf 1171471)) (node (lf 30239724199943) (lf 3178833) (lf 30239724199943) (lf 30239724199943)) (lf 68723570745373) (lf 68725987057693)) (node (node (lf 46730922074117) (lf 70927023743073) (lf 46730922074117) (lf 46730922074117)) (node (lf 59926403964941) (lf 3539313) (lf 59926403964941) (lf 59926403964941)) (lf 55530505150469) (lf 15705358564))) (node (node (node (lf 13355786375) (lf 110016824881924623630630988) (lf 13355786375) (lf 13355786375)) (node (lf 85837127663780156267462668) (lf 3178773) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 132504104607889) (lf 112713499443340)) (node (node (lf 11476787339) (lf 13724936101521842143284) (lf 11476787339) (lf 11476787339)) (node (lf 106113677910161) (lf 3162419) (lf 106113677910161) (lf 106113677910161)) (lf 101717107875993) (lf 7986733143)) (node (node (lf 43433863667727) (lf 68727329366109) (lf 43433863667727) (lf 43433863667727)) (node (lf 1384489) (lf 3539287) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 1826911)) (node (node (lf 17044108140551) (lf 141304358969585) (lf 17044108140551) (lf 17044108140551)) (node (lf 25841409253391) (lf 3449251) (lf 25841409253391) (lf 25841409253391)) (lf 56630151028807) (lf 134155788124324))) (node (node (node (lf 22541129293829) (lf 69826438291535) (lf 22541129293829) (lf 22541129293829)) (node (lf 52231030431771) (lf 3162395) (lf 52231030431771) (lf 52231030431771)) (lf 3557072917) (lf 122609439662223)) (node (node (lf 24740957921293) (lf 69826975031351) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351717) (lf 3391803) (lf 1351717) (lf 1351717)) (lf 9150418326558640242840) (lf 66526426865737)) (node (node (lf 113810124955783) (lf 70927023726655) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716705222793) (lf 3162467) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833775) (lf 140202833862863)) (node (node (lf 13745439023113) (lf 9482770506747171569856) (lf 13745439023113) (lf 13745439023113)) (node (lf 131403384971431) (lf 3473789) (lf 131403384971431) (lf 131403384971431)) (lf 5973286983) (lf 66528037642343)))) (node (node (node (node (lf 2483200005) (lf 7315742763) (lf 2483200005) (lf 2483200005)) (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737416605737) (lf 1687630) (lf 35737416605737) (lf 35737416605737)) (lf 1486230763086635018)) (node (node (lf 110510650499205) (lf 140203773255855) (lf 110510650499205) (lf 110510650499205)) (node (lf 1318945) (lf 3260709) (lf 1318945) (lf 1318945)) (lf 16577405111) (lf 5167980561)) (node (node (lf 95118293082253) (lf 113643749955258445950943288) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436549) (lf 3293511) (lf 125906229436549) (lf 125906229436549)) (lf 33539064438813) (lf 2056415)) (node (node (lf 97317584773261) (lf 9445881521099733975230) (lf 97317584773261) (lf 97317584773261)) (node (lf 102815948431499) (lf 3539307) (lf 102815948431499) (lf 102815948431499)) (lf 141300197695649) (lf 1013431976714764448))) (node (node (node (lf 2617319431) (lf 68726792478765) (lf 2617319431) (lf 2617319431)) (node (lf 102815008776331) (lf 3293453) (lf 102815008776331) (lf 102815008776331)) (lf 106114751783057) (lf 5167947789)) (node (node (lf 1812062219) (lf 17181843632) (lf 1812062219) (lf 1812062219)) (node (lf 53330676293661) (lf 3391789) (lf 53330676293661) (lf 53330676293661)) (lf 35737953542169) (lf 7852466261)) (node (node (lf 17043571204103) (lf 1702429936633856058) (lf 17043571204103) (lf 17043571204103)) (node (lf 10847144912193109417990) (lf 3293521) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356244511) (lf 68725718491165)) (node (node (lf 46732801187861) (lf 70926889590881) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421184014633310388236) (lf 3277173) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 11953940561512800755716) (lf 7047258181))) (node (node (node (lf 11208417415) (lf 69826572574827) (lf 11208417415) (lf 11208417415)) (node (lf 720662262378037388) (lf 3326229) (lf 720662262378037388) (lf 720662262378037388)) (lf 450613) (lf 6375989319)) (node (node (lf 13624500363) (lf 138555110105316) (lf 13624500363) (lf 13624500363)) (node (lf 106113677893785) (lf 3309875) (lf 106113677893785) (lf 106113677893785)) (lf 106115288703129) (lf 7986667543)) (node (node (lf 96216999387275) (lf 114852675792889672658419804) (lf 96216999387275) (lf 96216999387275)) (node (lf 26940786663433) (lf 3277149) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 69825498701903)) (node (node (lf 47832447000599) (lf 141304358772929) (lf 47832447000599) (lf 47832447000599)) (node (lf 61026049810447) (lf 3162491) (lf 61026049810447) (lf 61026049810447)) (lf 12027736550504854519879) (lf 7047274567))) (node (node (node (lf 40134925950981) (lf 110621361578709332567834702) (lf 40134925950981) (lf 40134925950981)) (node (lf 86441664369572614550798358) (lf 3293467) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12416622757) (lf 1071970524325265550)) (node (node (lf 42333143932933) (lf 13798732086115580952630) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528894308389) (lf 3375425) (lf 55528894308389) (lf 55528894308389)) (lf 4094124075) (lf 53332287234073)) (node (node (lf 7600842271574581174410) (lf 69827243663455) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 828755251310133384) (lf 3309923) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371810785588751548590) (lf 14966972575)) (node (node (lf 48929945346057) (lf 3195139) (lf 48929945346057) (lf 48929945346057)) (node (lf 8781505959783715651750) (lf 3383707) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259970569) (lf 57731273269289))))))
set_option maxRecDepth 524288 in
private def p700261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a065088a80943f303c11481ad0e96099a083c247181e08a40d680e3020e099a4ebc6250cb122c63808c2513c222fa457c23108c20712083cd15048e303c60582e31832308408389c71a61161e043820c88eb221c6854107848e303c68a8c0b05c630640838d2d1a61041e6108d15048e303c60582dd181a0b8c60c82cb182211d469884090e56337c12380b900362d042c388af184a275c3c68b6b16da2dc40838a151432287c23d8bf117aa2c1c492892112c61634458897d0a9227f66118c29182e223c45c49d78812302c071876104e609dc60f858d16062864537820d00ce06940b6816102ce305c007840d082609c660a8cab1825041e60580b901c62db45b88a19143e29bc583858d0a0609c42a2854908ca083460b8ad700ce27f40d28a3902da342408348af8812302c66f82470036038c4eb878d1a062dac5b8847b142a287c5f88b0712ce1634457854d0a92308c6148cc5182d275e204876104e609dc4eb8c1f0b1a304c58184131432305c537816d041a019c0d24d0381721e345b88a1f160e1634281854d0a8a11946148ad71a0634d22c3c01b0172091c66f8c0b168210243958c0f01c613340fc84c90b0e309460989d70f1a2da45128a8f050604dc0d280ab18361a6c3a58c1c93af10243b187611852307c69d89d7184534ee204841b0d4e305c60d816d015606925a0cb4108c234e668e82311a6f2d14699cbc914f5340e35086891846307c4ebc9d7117b223445e4475984234541238c0f18160b7460682e318320b2c608872b08ea34c25efc4cd0992309460989e1190511d666f82470172006c6818593160228545f884750dd22d0422f846108f6259c4b1864510362814083893f147229de5f08bde88eb337c2c98b07143e2dc412380b900361e3413b8d33046211d453b86451a6b27f451c810696831bd40e28a5713fa2d0468e4d03896612fc1028d031a67142c281858f16022c1c50a8a1f17e22dc44b1878d0eba34aa698c74d184d34be56b84649a5b091c05c801b0a5a14740828a3913fa29dc1184d15848e303c11481ad1a2934ae23d86c91a460712694ca5b1a4f31740034a95943e2a52692c54503c20a0a691c6b914ae2f845a04d21843e12741134885911622143db4d1f97c229da056c0ad1825347637486f50d71346e673858e9a3307541064d1797662942673cce714a13456071825e9a2728845844d1180de0cb4106837314e22ac65d98ab09a1f24c46124d0d93fa2d0435c4d0b91021eda67ec75719fa308a684c689183d341e5b48d0597fe2b2204ec09d001d340e11884651a0329ec5e48ada998b275c63f44758b1a11d45808a1517e233144b34cff97662ec267ec7630ec230a460f888d134133ee60f888d184533e623d896688eb11d423d858d19ef332c4b34cf58442089c02981f299e7275c6124cf18b1a33be3c68b0719db2dcc5b84ceb8b1e33a65d88ce797662c12672c20d19c72c0c670cbd714dd337e1238c0f045206b4071829f04bd2ace5108ab299bb2ffc5fe4a05927208c453d8a0515b62d1423281b90d71336e0548c1a99b32fcc5f84cd78d1e06ac04fc09f183533564cf8c2899a71d5c3af829902d6307a668c56503da1c5414b4ccf8136003a666c98d131e1f8c47e4ccb97e22fcc5804cc9814e304a663c96312ca1f0c46a4a3d941228f2662c6c904620714661ca7719832f8452b4cbf8a7615346088169053532f62e3861899772714297858e9973127c24c899e996f11a423584f0996b27143a28c26996716a42d5855f0aca13842364cb18eea32be3a287a2995b1c6c3d14cab86220f42654c777113e05b434143c7878e305264ac85d10d632542014ca785d608922bbc5710aed32864a18ca0987f1d4c1728c3e994b1c2430b4ca38eee227c4d04ca18ee6268264fc7770f3932760ea81ad03ee087610e8c0c8aef15dc2364c9b91b225c264cc1af0366317e0038c5f0d71325e352868b181632560b68c1e99271dcc3d14c6d8d3a1a2c60d8c1f0eee227c6364c918a4e146c2324c8f82ca057c0074c8d826e05b4140876b183d322e2328ad915b628045028aa5156e322c1f383eb067a09e43f2899099170e543d68825067a263c13c83ec9913052c1f54c87810232166098449117d320e22a88be99030bf41b4835b0fce1eba44ac89511361eda63fc88f117931f6461892498f72a2463ccbb3158531de30c86170b8a171c3db85ed001d31ce4b3892518e62fc263ac5f30ee21d143ce4c7397e62f4a2b5c56b182d31c65f98b3298df05b40d24c6d8bd61a0a635c8bb184531a65bf87ae98cf0e1c1f54c498e6e31246208b4117c22ee2632c7c30f960f0a631caa118c3001c5068a0a98bf2d1c62ecba7140d316e4738c59933a30a226ec4d109ba11b262bc887117931564428c1698a72fcc5424c51911e30a226cc4e509b211b2625c80b1895313e4e5880d1249313631586589897272c4924c498e621ae2623c9cf084e164a622c2d9181522ae45388ab0781310e384870d18363034043820e98831b0c46b4c3f8e12278c3d343cb821e0e6c1e54c3d8956242261dc48711c530e62668c33015a30321a2cc13068a305a61bc5c70cf630d6314800e986712bc265837f86fe304a618cc13182a0c4c1e84c2f8b8a196a616c3cf07a20fc41d64c2b8d2a307c0b58682891f249448e848f11fd) (q (ReplayFast.packedGroup 6 0x2f52252c9a1094a26723aacc270eaa307221ccc130872305a724c0850102306c385c70b1819391e38487a49c8b0bb438587450f4d390e3be86250d01390623b81c29c7f1d3c38582ed0f4d38f60a48c3c89c3138426a846c9b9323ac47485e50d72372458c4e3b918a230c6dd4caf93ce32ba539c8c503661bec5394e39950a2fcc5364a73841e29cc4924e378d7237e45a383351a4d2b4e197832d18a119f6314867c944328845694e358d8638ce0d982589c631534717c1470ed60a0a716c18f04b202040d6821f843e3032529cb7314a538ae712891f123a131c37d8ae09c5325944b38e279272389646288c715c136be0668dae9c471d0c3d14e21835604746aa81a89c3f0954128853503662b8657084649c3b014406b800e9c370f041e1838707160be417e8d729c33194c305867e9c2f132c2c84d9789a6365a66dc6a30d36336c605456f8a76152427dc293182108fe0b7823f0ade0a6227cc4fb08ce13e270aca2114e9384e116822b18b938460ed8df09c1f2d1c35c4e0d9bf2259214ac29518210a5e14b8c109c1727cc16d87a49c1326a46de4cc199822c9a703c54d1bc5381617b83749c0313f47004e03885210646098c1702e63772700cd01046606ec6554a15942a08a45428254815b02b460642d985b205740d34dff83b61bbc1064dcf909e373a6b5cd6b182130d66d78c349bfb32ac11940a7856e0aec60680a7181537ee25287f49bf324dc6b84d0188ca3404119478f93821e3a699c7af046634cc5bd4df78a96263a6fac6b91b922a926dac6b9072a36d45a24df39ad22c0a6f8c6b9168e2e9c0eb8a07000d196e091865a8b5316ac26f85670b5125ae4b58c269bdf14bc6f6c9c10996164a6f5c65b183937a6069800e880b101460b4de793f6001a592cb2507d502ce005800d01653796673818e9bc714bc4d7858e8aeb305c2b785749bc316a460c4ddf89b6139c2364db9855e36e252aca2114a937760528099001d376e233846b09320d041d644018802305a6ecc2c10832152c6ea4933926630926ebc9f313da30642668c249bab1c0c4da820f19c61642203c407182d367e08f8d9e998b0a0c6628280995732ac0034dd39792280a6e8c1d903ae31726e7c8c312cd371e41688b89b3f113c6e34a099412367a6e1cdc30b1537360f48dcb8d7229846e4cbe5168531463d78c51000d371e17281a69b8b26d42c68dc39aca36f26e0c7570ed61e7c1678c10955712141924a1194222aaa6dfcad917ca29826dec98f132224dc6ddc8eb11d235c26dcc549050136de232839515b636d65e48ab6886f10dc6114db3867e36c62328aa517ca2b62110c221044e014c6d7c025001d028604a80a1001d36b61108c0c8ef30b543bc879e9ae31ae43d78d71168d36ae4f6892a9b531dec4d04da7934230a26d2c9af133f14bc2c943d187a230523c7cc0b0f1e267a6d1c8550a660f0a6cdc32b0aae0fb261ec3870aa20faa4cfcc1118320b6c3ba87a28f1f366c3c78c1118320b6c60e8c231b4630943a28c27135230a42b687190e3626844cf8297110e30f26d1c7090d3e306a6cdcc1118320b6c6cd8c1c9b4316ac2d4855f09b9367e5be87ae9b3b2dec3d74d9b8d1a1e946ccc779183d365e26f846c9b2b157c11b82969b270ca43fa4d918abe169a6c7c1a70356057404e4d8d8ec615341404a5d812e028c0074a0d941a29726c2cd85184d362e6138c29128625b245dc145028e307c60b8891086e22ea570cae10d7228445a54d89912222ea6c3cadd08c9361646d89709b0710f463f4d81983e30d632d8659005630d24d1c9a31851317662e846498df10ec6374d7f861e12226bec16b034935ee11f85169aab05746aa4d7994422a5a507c0071422283a6bbc1f10525226644c8c289403280458c4d758fda1eda2bac57508d935ce23287af15ba35c65d38b7c9ab305ac3bf8680964b35645644a1b94362c925d2ca09174935be1658d6e98bb001c62e8adc8807100c60b4d6f846a0982628ca0b16ce2dfa134c269181d24c62a6854918a1088e38789310c2e088c25585eb03e535b6168816b0345320e6418c129ad70b446a64d6997ae2c8a1a0c431080a100c1a0839908d9356e0038d5b161931466288c168e9b1d346074d678ebe26426b2ccdd15fd34a669481c29ac305a41a083431ac1358e2328a1115c135860f8829c9abf1b043738d239a46070a59acbff166922f622788bc9abb042451cc0071472356e5f089fa9ab32ffc57f4d4d9a9a023c0d5439d873a305a6abc67d183d333e0478cce9aab058c007409d812202726a9ccdd16d135461c280e09a9f267c4d087e9187935360d381ab02ba333a6a5c409087e115c2288c171846304c43688b7901a22ca446c68d183e223445b42479a0a292a083c107048e303c11481ad01c61d1c1334d49881210b445fc8bf18452a3e45b8c2294e72f6c512cb7314e528660ed858d15fe2c0c5128a19151e29bc1418d478d9a08326a2cbeb1a872d9c53f4d418dc61e9269fcaff1a7b2ffc5474d3b826e055c0d38443182d34de5e288fc9a6b08c4698cd370d7134b66098341182d345619683e49a1712ac0f84d099406001a2b3c5610ace11b2681c30f07a1337e4f488be998b075c0038231195734cc5014b41940600ec0034a1f910622243db4107848e041c61080e3143e1a8c60e4ad78462) (ReplayFast.packedGroup 6 0x308c61289e1184d27466148c2513a2309a4f2cc25184e279460c49d3984630a44e98c2693cf308c61389e9183127766118c2913ba30624edcc231852276c61049df984630844f38c268f371e6c61049499832309c4f58c208b3f167c60c490b983230844f98c22920b306461089df185116862d08c1891bf243461d4713921a25cc48243af9292243446f4327921a17d40fa871286430d5c1d78320848b0ebc1934135875e09140c28635026904be1228635030a04ba452cc17191e302a098c245075e18d40c2813085eb09143c2826b030a161417a48a1992e305a32ec973121517c62fa85f08be719742f943d387a622944b988a0912b30a444a8c1691cb252447248e3921a238a33fc67f183d32866138c29194230821ffc3ff182d31de60d8c771839228e1e9865d12e6228a4d2c9a51851328e6148c17183e328c61042f38f0a09140fa858504d60bca133c267181d098e1318c0e84bf097c607426184c2303a132c265181d0eae1d783aa874f0f4c1d783a6873b0e7460a43f987f2305a1f8c3f1182d0e861d08c14873730541cd8c1687470e8c60b439f873e30521d2c3d3075e0e921d4c3d3075e0ea21d6c3d3075925be4b78c2692d325a461343fb87f6305a1fbc3f7182d0d0e60b834318250d4e1ab8352869b0d3460b43498692304a1aac3d306a90d2e1a58c16868f0d1c609435187a60d5c1a8458387a609ac4b98582869f0d5c1e9834e9213243448441f384d607ca0f7c1f504d607ba0f8c1f503e1073e0fa8245039d15de6148577182d13c60fa858506ae13c2470c949121a238227ac90d03ea161427a44f7921a0d5c0fa84f689e724341ab858509e50e6660b8399182908f611e8c0e8487090c6084571985215c460b45818b0a25cc13585808ac330642b08c2887e70fcc60b455d982e157460c45639832158c60b429185223042142c28518210a261448c10932b2654614428d851a30422ccc5991831165e2cb8c188b2b165460c457f87a616144b9857e8afb0f4c2c2826b0af915ee6148c110af6305a2b9cc290ae630422b6cc19182215b4614456b983215ac6144569983230442b48c168acb30642b28c108abf30642af8c1085e309142c281f5030a09ac178467b8cf6307a341c683183d1a163428c1e995330846148c0b182e32a460f4c2b981630ac60845cb8b9630722e2cc1d0b8a306a61bcc1d183e30dc60d45c7983a171c60d45c98b92306a2e6c6350bea17324fcc90d114a1e144b9858513f132366058c8d182d32566058c95182d0e0e1c18c12844f089c6064225844a3032653cc0d1842329c60545a38b463062497c92f184924b64968c24925724ac61246158c2a306a309c6131835186630c8c1a8c2f185c60d4ca5984a306c6528c208c23184460d4c39983630e46094c2d985a30521e4c3c918290f3e1e78c1492e325c4613496d92da309a1e6c3cd1829326e6128c9b184d16ae2d58c188b4f169c60c45a58b4a3062305c60b1835026660d8099182502ae60d8c0b0156304a051cc1b0146303210bc217181902a660d8c0b0152303204fc09f1815026e605809b1819029660d80a5182506760ce8c0a832b065460540ad815a306a048cc0b0122304a0d0c1a1181502be1ab81f5030a02ba058c18503ea17d4058445b86ae16141e983af114a116a192c35706490c8e1ab83af064513e61ab8585121a07d427c4c439842310c612464b8c963072326c64d183918ce3198c1e8c5b18b460e462b8c563072318c631183d18a660e8629183d04ce1d782450c6a04ca096c245075e0614096417d87a609ac0c2817c82ff0f4c13581850cba05fa14cc29918210a7614e8c1085370a6c60841a38346302a0d4c1a918151a063408c1e8ba318d42e841d3848a074a0e8c1f503a1073612281f50399173e2fa85ce824b30540928c0e823f047c6074123983a302c0918c14888f30546098447181510c660b8c150862304a226cc1518321134611444b9832302c2258c148867305460c8433182d04a660a81291839046e605811b182910d660a8c0b086a305a0c1c3d30cba09ac0c1418187a609ac32e8185030111761e988a50b0a06141d7845c88b30f4c2c28357030a0ebc22c41a7834e302a0d2c1a5181506ae0d58c0a996730946088cb31831049e60e8127181d045e60e81171829044660e81111815047660e811d18151d563aa8c0e8c9f193c60e46518ca230723a9cc0f184e1d4c6104745984e1d146104749983a1d246134743983a1d0c610474f983a30843a78c268e9b1d34613474b983a1d2c6074751983a303c3a88c208f331e64610477398521dcc610477f98221dfc60f4783983e30a43c18c108f0330a43c08c10932f265c614428b85163042147c28f18211e4e3c98c208ef73084614877b182136666108d9918211dd6608877518411e9e3d38c208f3f1e7c610479d8f3a30823d2c7a518410f2e60b8c0b0796305245cc8b9184527d64a4890d0b0a25cc45289f493ef25244b985850f0a24344fb4cb19822309c6588c208883305c60c8441184510e621c8c18887f3064605843f182d0b6e60c8c1105b630824f8cc19184a27c461044539832308c2298c1288af308c605845718310bbe6058c2105de306244bc897113a1eda149c29b0e420a4a725c429083e047e605811f182926864b38965118e24e4232499d97ae))) (q (ReplayFast.packedGroup 6 0x30a211fcc17047e304216ccc2118220b646054d6f983230446d08c1294bb306c52e8c0c9adb30646c88c109ad7304460e8e211815336e6068d971831028660680a1182516a660c8c290b5230323bccc21182230343bc8c1e8beb336c60640b386ae17d40fa80b29ac3371c6114d59983a388c6104d03982a340c6094341982a305c1a08c129aab361461248bb982a22ec61149319262308a6a7cd8118390276605809d1825333e6058ccf1819275e60e89d7183d35366088c0f1ade302a6a5cc0d181635346084d419816304c6c78c10921b30a44868d4e9a77307c6088d7d181534866118c171b12307a685cc0b1822356460f4cfb981a35ac6054cf583ea342a637cc1f1826302c6378c1699e7308c60b8c291b06304a66fcc0d183e302c6b68c1099af302c60b8c11182607d46b04cd39832352c605426b981635546084223984a307c60d826b0446303245ecc29183e308c60588bd18293346606826b19e933266118d3b18152f7e6118c0b17be309a65fcc11181a334460c4cbd983a32f460d45679832159c6144cb99a82308263fcc29182e31fc6114cb79a423032458cc231162309a65acc23184e337c60c488d984622346144cad99ae302a64fccb9185116161ab81f50b0a32da64bcc17197e302a649cc0b19a63042647ccb51841321e6118c871829226644c8c1e913b307c44e8c16913730a444d8c16910f308c4438c289117308c4458c169127307c4498c2898ab31546114883983e220c6114881985222046114947928e309a4a0cc27128230a24ccc9991851266e4cd8c28920330a44808c24846f303c11b8c108473303c11c8c1091bb237461348d9984a236461343fd87fa305a481cc25120630a246dcc2511b6309a0e3cc0d038e303a0e4cc0f039230320e5c1cb181907ae60681eb182107b660681ed1821135e60984d7181919e633c8c1e8ceb19d460f45e9983617a460f49439852250c613489f983e305c44f8c28928b30a44a28c268af330a42bc8c1089a730642698c0c89d3303460c84e91825136e61284db1819139661284e51825137e60684df1831138e60684e31825139e61284e7181913be6128c1309de303210ac2151819135661284d5183108461088c0c8433086460644ed984a30342768c18987f309460d8c27181e302c61f8c208e1f306c612870f18190c7618e8c14862730541898c12862f0c5c609431b8636305218ac31518250c6618c8c1486f70dec609437d86fa304a1bcc37918250c3e609830f18290c4660a831118250e061c08c1289a330642688c1289bb304c26e8c1889b3309426c8c12990730346648c0a89d7309460984eb1831315e6118c57185131b66118c831815195e32b8c1c8bdb17b460d45ef8bde307a4b9cc21185231b460b40939836024c60540979836025c6064095981a0254609408f981a023c60542418482304211acc0f046a3042337c66f183d19de33b8c1e82bf305c0af8c0a82cb305c0b28c0a82cf307c0b38c0a82c3307c0b08c0a82f3307c0bc8c1682e7305c0b98c1e82bb302c0ae8c1082df305c0b78c1082eb305c0ba8c1082c7302c0b18c1082ef307c0bb8c1082e330440b88c1e82d3304460b816918150a1e1438c10920f24344b989068eef30846148777183d18be3178c1e8c4f307c3138c1c8cdb19b460f46718ce2307a339c673183d17ae60d85eb183d05b660f8c1702da302a444cc1f1112308a63accfb1851224660f8c231122305a0bdcc1f182e05ec608416b983e302c0b58c10911f30a460b888f18450fd61fa8c1686ef0ddc60941998332302a0cbc197181510ee60b8c130876302a227cc151816113c6114445982a30642228c12886f305421b8c16887b305c611843d182511566118c1308aa302a45ac8b51845110e60b8c230886302a228cc19181611446094449982a308c2248c128b3b167460c459b8b3630623a3cc210e8e303a626cc4d1839189660e8625183d31166108c75184d1df6614877d183d1dc660f8771184108ee11d8c0e8cb3196460e46538ca6307232ac655183930be60d8c2f183930ee6108c29193e307a4f9cc29192630823d0c7a118411e8e6568c208f0b1e8c610470b98361c2c61042138426303210dc21b1819183e3078c1a8c1b183460d470d984a30843868c0c8c13182460d4709983630843848c248e2307d43c2890d0e21249e4938c24925324a4612412b981e30740958c148243303c60e812118150f161e28c14822730540898c0e821f30540878c0a84bb0974607425b84b6303a08ccc0f0232302a0c9c1931815067e0cf8c0a821b303c0868c0a822b307408a8c0e859b306460882cd181d0b5e6088c0b05ae3062169cc1918220b4c60642d59822303416a8c2085a3304460582d118190b3e6088c0f059e3082165cc0f18220b2c60542c9981e30441648c0c8f2f1e5c61042e7981e30641738c2085bf303c60682df18310b8e6078c0b05c63062174cc0b181a0ba460c42ed981a30641768c2093df30846228c108337066c60541918322302a170cc0f181a0b8461042dd981e303416e8c0a85d7308460682eb18150b966108c0f05ca302a3c8c79118411e563ca8c209327264c61449ed984633cc61449d9984a30844ec8c2893c7309461389e3184127566148c2113aa309a4f5cc25184627bc60c49e9984630944f68c2093c3) (q (ReplayFast.packedGroup 6 0x27bc168870105ae27340cd819f1cc61324058829f16f604bc73ac9d3117d2dee17b80e3024622fc295832313a6164c3dc8b0116062fcc5eb8abf17aa0f0c1dd881f10ae2e845e48b7b0f5e23a46eec7fd124504be731846708d239ac46e812f0fae0c6c18f813502660b44135869b0d1200340678613112219d42bf81f1053904be46e80310faa04bc16884f9039a1222097c1351bba04ba739c6e30dfa186272cc29f058e0afc1598e59035539c615287749a970a7c16382bf058a0acc0478d4a9cdf1b8c38182eb0f4d39b638689329cd71a2431a4d4b9c9a352a731c3fb117e277c3518e629cd317ac733c7110c2d398e45f88b907f6277c73386a91cc5399e34b86349ccb0ca41f64e6391ba0c54730c5c50fad397e11482809cbb049c0074e5594423022725c30f1c950fee1fd8c6c964727bc14d43fb87f602ac4ef89d311722c8c2a58e549cb714ac2c94b2387f6320c4ef82c50156278438184cd134e027404880b10b222c1c5b98b7116461e34395869b0d1e04446a74b2387f6320c03389df058a02ac4f08703099a02c44d3859116062f5c537820d03aa2c8c57f8bff1592274c6ea88b910ba027405a846708d21d5c3af87630eb6224431a816b0afe1ee446e83150fae0a6c14e85ad03360b2c06e8d03035e06cc6ab86b90ba62d245a3860716ce2e9c3fd8b7f140e1ebc003838b0092010c1f743fb87f6303a72cc1a9023209aa72bc7570ebe1d8c0b5868087f731b423389df07f602ac04888b90fda0d5472ac68f1121394e3af876302d622c26cfc6e30dfa185a1fdc3fb117122c63ab875f0d050fee4e983fb0a96277c4f089a7065202c4233885d0fda0d54004800d00b6018c0d281a9053e367c090811f05960b743b188b1099a164457f8b0717fe2dcc5648bfd16e20fb41f389910f1a055c1c5872d0c6a1ee46dd4d9f83520a7c0d289d30a96277c4f089a70162367c242830f062a14ac09987b70c6a163c415875f160e25bc5b9872b0ca22dc430986fd0f19367e0d4829f034a21744e9854b13be269c0588383095e120c271859111622bfc5838bff16e62b245b883e7070a0f240998d9f0f6e18d4415875f12de3946395878c9b3f1ecc3eb88a30ca219346ab871f12dd0fee4ef83431172367c1fd8885034a06a418a8e4d07060bcc2714e4f91821222726c10d0232003a725c39d0791367e0b489df034a22e44488c55110a237418a8d9f0d1204426fbc87d1bed3926241848506f1391e2a4858e9c8b072410e4e4384be1c6c1344e2389063642705c72b04d1309e11a8298981f0df423f83808b9b046c45240b18812309c2e680b1085a10ac20d830f07a20f2c08d809d001e0d0c1bc40b1981e173461384091c160c3c1e883c901a2388c1c1837b0162365a711cc270b9a382c187840907a20f240688419013a0e0a058c02501420d0c0584e0b8812382c710c9df117d382e2148413181e309c2048e0a9c330b2c0d34e0b8d3638826ebc2d10351303e2e68c270812382c70c8e23181e38fc6eb89de9c7f102445f4e23861e377c1e88ddd81a20f22607c4090826303c6ee4e199c16102470c8413085238860918ddc9c330c3c6ef811707a1382e204842d085602ac701c30f0705375e2e68c270812375c46e848507a20f240688ddf0826376a6efcc130705375e2e68c270812375c1878d7f07a20f24016838301a204bc0554ddd87a20c6c6edc8851171375e20984091b8f1a246e0c891117136fe2f586828b9b309c204847f07a2173421584130852048c45c88bf11221a244ef4dab8e561cd44ef89709b53235c6868bb89b431ebc5d08bc916f533ce4da88e913211736613840908fe0f241e880d10b9a10b420d8d9699232f545eb8c02920f2b7464845cd984e102423f83c907a2034423485cd075a20bc45c45cd88d2120c23f83c907a2034467984e508ce0e746cb8d9f06fa0094609800f00ae36844b789070fae17343284907910a1edc48387f49b431c644b886a913bd367e1a283430f6e003c01887d69b2f046c04e8d95801e0d0c1be4cf393a625a44a083ad19e5309e2138409184e22e2657c7fb1245309e613847f090632bc6c8c9690e3225c2657c40d084e22143eb889113be32bc34485c4995f103421388910d1e277a613c41f084e10942068409117e277c613888511220c541c1868f01552b665f28ad908c930a60f38dbf08c9309e2048427117130964428c6a98431a843448c1f8c6a2a3a60bc48703a130466f085ab0aba137244bcc1f112e305a149c2931821303e7258c0e894b12946144c1b9c92308260ccc21184a391c60d4c0d981a309c60d8c211c8a306260ecc1d1852390c60f4c23983a309c60c8c21181a38fc60d44e1984a138460c4aab984630846578c268cfb307433e8c1e86af0d5c5554d8f9846375c61048859846221460b4d89981a377c6124d85984630646088e0b1841304e60d8ddd1825029e0538c129b07303c6e08c20982b303c60c8d951821302e6108c0f182a302c6cf8c22986b306c7018c1e943f307461a8c1e8f1f306c60e8e19183d18d660f8a1f184506160c286350f1e308223acc2908ea308a6bbcc21184636ac6124221844230320fac1f51aee30422bac575182135fe6098d7f182935ee6bd8c10990b308c6428c148cb73074605865b1829360660a8ddb182535f66088c211b52) (ReplayFast.packedGroup 6 0x2fcc5428abf04b209540d786a102460444425800f078200ec5bd40b185ae0b441a48205033e27bc0cd80e3053e11bc058852f0bde1eec4fe89f7025e38fc6f6412f8a5e1cdc5808b03160e2fcc5eb8b73150a2fc45ea8b7104b206b409749fd8a5e1cdc4e384c904d6038c4fe8b09001e02d4087841f1d2221542c98e6b16021ee45f98a85157e2fc412c82550782259c0d9850711aa08cc599cd1f17712c262978737138e132401d8dc70826152c2c98b0115fe2c1c5f98bff16e62a145998ac916e2096412a878d035e06cc34d86890eae1d6c73d85eb0d7221747358d570c262d245a387b90c3616b45b38ba70c922dfc503883d0f5e001c19780bf07d91f2642787c912cd27f639b89c70dc61ba437f86f50c2e27f4087800f0d1217aa4fec52f0992038c20f813310aa164c05a8b0115fe2c0c5f98bff17ae2a1455f8bf115da2abc12c825507860f044b281af03f6080c17e85071c6e0dcc6fc8d010fba151c24b47bb8bde1ac42978737138e09ac38087bb021e003c73a8b7516162c246f6841313f939d63c6869b0d121d5c2f58e8c8f7704cc06986890f0631d434045ef8a5e1cdc4e384c901c6048c088841f001e164c01d8b0116062c1c5f98bd716e62a145378bd516e209640d681b30bde1ac427c870109121e344608e891242249436b8369041a12546e646b193da22fa2f7c7370a5e13244e3841f0b262c045f98a8504b206b412a8b0716e62dc45818bd717aa2abc57f8bff17fa2b245f8803b08de04bc2f786e30dfe31dc30b85eb11721d7c42e8c551bee347449c8b4516922f245b38a7b15be08cc23280bf1b3517be39b8a8504b206cc5f8878d0ebe1d6c74486b905fa2d0c5a48be516ce2ce456f8bc10d62331c04389391bf2119419987ff06e504be4e384c909f21c04244878d118224844bd896281630b5c1688349099208140cf89ef01c60a7c05883fb1cea17bc4f08701025e048c088852b001e164c01d8b0317ae29bc5ea8e99117202c42958593160e2dcc5b88b0317ae2f5457f8bff17fa2c045f98abf13c221747308635110a1d7c6fb854b0f1a2644679873111da386c40d8dbb18ca1eec4924e6191ba398274cc701010e2044106820f1246125436f81b31b9904be4f785ef13c20b5c0cd819f1cea04bc45c4e918e6a14ac099859301a62c1c72b8e7d96e62dc43c645ef833e22fa1fdc9a7117d0d260cf89ef05ae0d244d389cf117d0d260cf89ef05ae17bc5ba8b0b16120d24297852b1cfa0fea733c5d10c2517be234819b13de0b440cf82051cce09ac14f8e910f1a1d5c2f786a10d2a1a9c088800f1d2f17ac62445ef833e066c14f82d713de11a416882051cce3a443c68c0f0eae09ac731852f06922c0457f8b0317e62ffc5eb8a85157e2b245378bd50bde0d0c007811101a61a2444886809d23066c4f782d1033e081416b829f0e6a048c088852b001e0d245808aff16062fcc5ff8bd7150a2afc5648a6f17aa17bc1a18c0e9ccf1c0456145ef84d6038c2338469181e0ca42f78e630e6e09541148ac30e021e343ab8e6700c6017c14e853b0afe3a3433186890cca0fb420681229d1b31d43414e67801e0d5408880d30d121fcc6ab45ef88de11a42f78ac389b20e0a2f7cac3001e018c2f7880b1ccd17be38084cd1246249401d841b0bde1e3435386a10d2a1d5c624cd57168319343094ac38d4204422f7c0e30e6e1cd4398812318ca235c6248bbb0dbe2f94105820d145e06bc353808a869308140cf89ef03360b5c14f826b0692303c1c184af0b26163429d85ef081a0d0c007811101a2100c34488908bdf09ac0878d970246003c2a580630d12140e63a87830d050d261c184af0b26311c20d810f1b2d08160cf826b05a227bc0cd82d701c60a7c23782f70692271c39b852f16820c3c2f7884b084e0f0c55f8ac317e62ecc5808b6b1512311c2c7825904aa12cc29d8503040a08a43c68d010d421a543ab80b50c4a0a7400780611aad17be0cd89ef05a2067c23f8485053e0b5c1a48b411d1a0c54187852f0e6e271c17b85ef0f1a2dd45858b091d223a5623a88b89d271e0c3404e91862a0c3c16b829f1d1e22140cf88b89d1f10342a5858e9d1b119c37187010dfe22fc607892f0c2e27b43f9865c8bdf09ac3ab85ef0d1204cc31a8e8b81a61a022f7c26b01c604440078e8b081a22141a185ef0af61012745c03b1d122fcc58085930b1e13346368c0f13da152c1a14e89950a2afc12c8255077606bc5bdc507018a37f25a0c52f0e6e271c242847f05ee09ac071846709923a245bd8e8b16022c1c5f98b73150a2afc5b8825904aa1e340d787571d1a3a3c1dd83c30a0e031442a8233022229ec0078bc916813a3e087831b0246003c34d86890c6a36fa746c413083e043c18d8123001e221434d86891b7d3a2e2c9858d0826107c29d831b078a22142014b7b8dc61c0437f8933125e3a2c4f687ef0cb90d264f7819b16f63a241a44e8b8c261f5419185d102453a2635386a10d2a048c0888323001e1f542f5861286932dec0cf89ef03361a841a44e878e46355a2f7c75f1cae394c31385ef0f6d3a161e18b6b1d072fcc55f43498222003c18a8485181e0d243a487b7128e25ba740c8ad078539fe1c48ad29cfb1a840914b7b833e2dec45c4e7b8ebe17ac7294e7993c231aa5bdc19f16f639de4f088be96f7)))) (q (q (ReplayFast.packedGroup 6 0xdd2795c1db0eba0a0a794c8eb13213c9e122837c9ba7001c6e98be6956b2f9455a4dbd9b76248a54bc9a91e0e36f2542c6e30dfa1e9230ac5f30c2929d61508f1f0f1a08b41158b6b16ea2fcc5858a85152e29d4792c259050607dc78c4f239d062f4a6dec9a91b7636f464889229e4301ec17d8eae9e3f09541408d3d150526862ad89a905421e344d08b6911d221e45fecbff17f93c76393896a9e3706bc12c4f198542083410781d903ae06c40d78c5c9c5326a47144f17918a34a278ac8ed12452ff65fe899097e32dc408e8111114a2df666781a896e306ac0d3815f199d2b7619387a6934326a415087010ec61cdc3c68b6b16ea2da45b88bf316162ffc5b98bf114ea2bcc5a98bdb12ce259446188c5126e37e46dd87af03b62ddc5be86e117c22e9c5ca8add134212ec2ac8dff1246125c1b285fd10293a16742878c9e271c2c75e4a639792298a660ccc10c452c9e5f08b269e231d1c3c24f0f82e6003a786c0951e170d0c1c04f0991860bf440383c30f9e2b045eb8b869e0f0e2c49b8873131e39541f54f0591d62c22781c5c70c253c06474892294031ebc2f28a0116f13bfe58f8b6715513bf63f087af102a2ddc5f08b9496270cbc1958d728ac7158c1a94ac9974e2c4a55fc40f084229345258bf317fe2afc5648efb9b36386a77cc61306fa303c2e382449def189433d4eb99d72188a6c9c8e71b253bd64628df89de306a477881aa9de7024c04f826b001e043c0d34ee79a823b9c778c11b04d53ba67768ccf03523ba40d54eef8236003a776c10f02c2069a5a4cb490d713bae3bb86828b07126427b84690b053ba608d8167001d3b9e0d481a7021e0272772c1d904193b8e0e3825e9dc31d1c131455d8b56157466d4edf89d20e024d0c9a10a4614d42324edd9b3205dc3414e9f900e31f24fdc20d1bfe083c0ec81d7000e27ec4ff8be117ca295c5e288ff1242231c46281c499670b5c65947cd8f9a3a7a2aec55d1bc13b6e6298a4c9db31a246904a7f84660e5c53f8b67157510862108081031d3b5e210818e958f2c2c5634ed585fa20247574ed3865e0dca768c1ab03520334099800903053b3e02881829d5f3abc1e14e7f9cfe0faa766c7471d971dd43c24ec98e8e3b1e3b887849d8b1d1c3d34ec38e121862760c5211d7f0e1c1e04da385f2368a56fcadf08c93af6308861900ae17ca75dc16102ce003c72681ab004e097a75cca0f166108f63a5823d1d6f0994131802d03a13ad611e82649d6706c40d988d49d6300940994eaf86ea2afc5f98aac9d5b059c2f84d2f97c234ba64ec0671939379e5f08de69cff0fb41c58e7e9d5736b40e98225004e36b2754c2ed0f4d1fbe3878e9d0fde343a753c1710d013a9638687a69d43157c7504ea38eae19ea750c56508d93a763088e9d0c2d3a7e3df83749d3b00ac2e84e9b8ec6156c0a28280982f0994131802d182d3a5e5818aaf97ae2aba748c6170c321fac3ea87b69d1337ac45c86351cf71f541e84e758cb237ac41980df075a144c13383d100663742567cbb3159d39ae31a88b89cc30bdc1e34e378c4e20d270ec18f00ce1aa430c4dfb80ce020c26b83809ba31f542e74dcb8e661cdc09547bb82560f321fcc39d06860e641fc84dd06f60c3c189846d0f761eda6e3c4850fa609126c0c55d1b0136be341871d0cfd36062b1846c8a1f1004202850f075534760898c9581ae0f32418c8310a2a0eb2640c39d079931260898125001d0de61cc83c509ba0de2138c12504e1311e4758ae0985701446d74bd581be19624fec1d304391fd61a188850f6e27f4028805d0702127c3fa49fd880236044fe83c506f52ec6471896e96ff045c1cd83cc96f704a413843578fa60d5c01b87230ca92d1e39282669613372c0f349fd87a20f34187831106260e641ce839b08da003c3db8d2d070227f402b8dfa94df25344904a51847a099a503c409117127f61ff8e1d0809229e028800e8f771fa41c0805309590d26033808501020a1a145c2a9031e29345288bf317662a14549825904aa0a0c0d881af04563742143c70f0c2d04be2bd8406816327bc05886a1025d08161028c9a850b17ac30b42058e3225a2097c46f053e0b5c4f782d106921324058842b025e08140cf826b0336038c09181110a56311c0078b0115fe2c0c5828bf317fe2f5c5d98abf159229bc5578bb10f761e2c4fe86950d4e17ac503828b00f60a141b788a7050d0a2e4f7869505ae273c1e088b3070a2174615828b0f06282e4368c94914f1a9c34a8467114e0ecc505877f1856398444b4a0b8d2a10ac1a783e70fda152c3c18c2a850f27bc35386950bd6066c032828718910a16194835b00ca0f0c1dd82851076211c1c28e7f07f9281e106837303aa280e194806493fb203c34a88ab8bd618943bf8d568f7714ac2648c4716062f5c5578b0117e62afc542803b139e10ac071825904aa06bc3dd883b108e22ac1178a03040634745a48b6716fe2b7c3d784650ff227f2501c52b0992311c4e78b0716e62dc43c686950d4e1d5c74b48ab96022fcc5428259036606bc12a8b0716e62dc45818bd714de2bfc5ff8b8f157e001c5018a0714162f245d38b6714f62d1c5bf82331a3a1ae4283878d0dae1b5436c88ab0776320410649fd86660dca3ddc03b01c62dec1e045ef94f608ca097c9cf01c61cdc29785931602) (q (ReplayFast.packedGroup 6 0x1a3c4ed4fa1854a14ac723c40d1c8d3e7e20f8dec9f3b39fc03f8f9b85f60dd27ccc9dd117d137e10f84df03a53e5e5648d869f2b1dcc3ce4f93920a0bb44f94f91965e2aea7c7ca0f166218822eecb830bba2e027c6c71d0f093e2e3158c769f130d141be4f6380a23d8a7c3c8d90b9d3e16434886318d13e0e39886b8988f249448e84bb188d3e062e286528f1f2974069878e9eff05e45c94f7d801200340964f7b823a044400748939132224c3db4f7996922f3447e4f77855a1e345ba8d791eeb0a041418f73845608b40ec8c5c9ee30fb41b98aaf15992d0e42382fd16853dbe0b38161001d3db63a489d69ed71dc47b4c6251aad3d9e3a187a69ecb069c0d5867302ce058432b8f638056003a7b0c09f0126065400786290cae182c7afc7151aad3d760d381ab02ce05847adc09f001d3d663148673013a06927abc1a70356058404e4f399aea37aa1bdcdeb1a9e1f5402a837a9ba319b432980310b8a374276dc70913e21e7271ece251c562d245ee8adf098e14d40d8847c9bb326f442188c3168722cc5a18bae9ba31fac2f587b7001e20ac06787289b3b19b45a04d9781e206bc0c78edb04b129b653682089aeb0e0c1c087d51ae93426275838298471dc461186250e86196432980cd0062003a611c05d1ded2ffe31287710d012ba6116852312722ba25f9c6ef17cb23ac49143019692383c63483011a4d2f8e3a1865897c31dc434186810bd618a4007874317af171c6f54bc98b8e2f1e3128656977b045c094800e97772d0433f4bb3806e37425d3c6250cae19642e385c50e2a1c6433d805d0bd2003c3db80d71c6d2e7e2e28612973b19645cdc7150d012df61748b7c972717ac5c8c6250cfd2e3e1748ee8971b0274007880f013d2e2e0bc840500c61a0a5c4c62906971d2c32c4319869a0d2c007831908d91fd622487f487f310cc1fc4b87899a3762446c9ed11192e162078e3c96cf043c6cb4185937a061257ec949184525ce350897294932bf45244a4195fa290251acafd1469297e57e8a5e95472bf45514abd95fa2af2534cafd14d12d265b38b4896cb2d9c5b24b5d96ce2d7259fcb67167d2cbe5b38b2e963f2d9c58f4b1596ce2c52523cb67148d28fe5b38a3e94cf2d9c5334b3d974e2cf2596cba716592c765d38b1c95ab2e9c56a4a9f974e2a7a522cba7148928ce5d38a3295732e9c55c4aa7974e2a9a5c1cbc91b392bb65e48aec88cb2f242324b81979234225bccbc9178d2dde5e48bbc96372f2458d4b1197922c4254ecbc9153928c65e48a3095f32f9457c4aeb97ca2baa003cbe5000d2dce5f28be296532f945dd4b0f97ca2ca2585cbe5161d2a6e5f28a9a94f32f9453c4a5997ca296257bcbe115ed125e585849688fb2c2c23e4a8d96162a32578cb7315e1013e5b9804e942f2dcc50b4a8b96e62a2a5abcbb316ad2d2e5d98b4a94472ecc5114b5397ae2d4a5a1cbd716852bd65eb8af495df2f5c5774ae397ae2b8a513cbd7144d28765eb8a1c93ff2f5c4ff482997e620a23e7cbf30f9d1b2e5f986ca8a1b2fcc2864a3797e628da065cbf30195008e5f9802296a32ffc5a84af397fe2bca573cbff15cd2b6e5ff8ada94272ffc5094829973620a25abcb9d10512d565cf88288fcf2e4c3f34b5397221f9a5a8cb8f0fcd1f3e5c287ce969f2e2c3e74b4d97061f3a5a5cb890f9d2d165c687ce96872e1c3e747af97021eba57ccb790f5d2bde5bb87ae8dc32d5c3704af596aa1b82579cb530dc11b2e5a686ca95e32d443654aef969e1b2a35ccb4b0d712bb65a286b895d72d0c35c450d95ee1432574caf90a192b9e57a850c892f2bcc24b4ae595e2125a571caef092d2b6e576849688fb2bac23e4a3795ca11f2515cae308f928a6574847c944f2b9c23e446595b61192065ca370195013e515804e944728a40274a1d944e013a509ca23009d008e5098022942f287401149ff942e008a003c9ff000d060667d810f05a2333c778417f830200340bf4c8b8ab6322a6e1c9af1b851fd600687f48fdf1ec43f74dd5899a375250cc2ab14313c264288f08915705dc4554dd98106376270dc40b1c3508f6234823c9c7b21f471e4d978876365a0c2c9a703093236646816898871b8c6214f2b855a3caa779cef31de13b663508ed89d370ac474d4dfb810a37ea649c7631925392e2188e4a92e722844b94e31855e38c261cc4cb1871081646c82049cdf1bf47374cc9828e3322656c697195936ae39f8daa992f152c64b4db9828a36e26c1c75f1b05381e1528e069abf1c046af4d8d8566363265fc2d3197d32e63808cb8989f132c6274c1192923ce22aec43918210b7e16f855c9dcf111c7734ecd859e3b327aac9e3196130364a48c0c9c7f27644f94c15885638fa166c2cd182932864ea8ca0989b1d246264f53886e22fa7a8c43d117d31b64e98c6c9e9f27846364d4d821a353272cc44d19690f2e21a83ca9a97352c72c4e41803e3902647c9cf191d073601a81cc9e9b15a42014f4b99f6044466744d384720982256c4d30aca12b27a4c1ad04c13d1e6fc89889e8b05dc0074e5d822a3972256c1ed09593d0e0e382609e8309a413281c7046a003a79fc171001d3cf61958dcc9e77231c4904f398e8a3cc279bc3d906dd3cd619583729e671d0c798c2ed1d8d37c66ff8df104193afe28f8ebe9e5f0e1c56f4f2d85f2) (ReplayFast.packedGroup 6 0x1bf46e08ff793263fa465a89a18ab626cc15387630e6e14dc4d0878d107e21445b58b6918a6337412c8255035e06cc1158ff5941e382443c87ae9fdf1a3c6e08fef1cee09c40908123132626ec7d08b0719da2bfc66e8b011d061034295854d054e038c3b186fd0f1a1cc434788b910ba18d44c8898f0f7236ec1c58ff190360f027f7c2710242048c4c98f7b0076038c7f18fed8d1e37027f1c7370a5626ec2a682a70ec610347d08b0115fe2c1c6298e8319b23374676825904aa1e34116822b0dfa1bfc37286f11a1a383c35c8a571772349c72081bb0786358c66388511bf221e47f0c8f513213efe2638ed38362083a695c991131e38244768939036634ac6c342718d1e09c253ac8bf0e6e2782138cdc114ea32d44c9855b14ea3fa437e89b304e2069c17182e9053e069403387630e6e1e345ba8b691c2a337445c885d0c6a26444c787b911da23a449b89391c121ebc0d98d631a57131c1074a759b82264c4dd8271034e0a7c0d28a751cee1bf46958b751a263f0c641809105e61d546a74d2b94ea264c4dd8271034e0a7c0d287630f1a1cac7698d4f0826024253aca7504e2069c14f81a513261d8c7f08b0719da34ac7df4fe1932615340d3829f034a3f8464182dd0826378a7f0c993137615340d3829f117218d47f88c309f7f264c4dd878d0e563a2253aca751f7e1bf473b4fbf84e2069c4c9854d137629d47df8b0719da103414f81a50ec63b4c3c64fbf881a0a7c7d0859117be0b72769c9930a9a019c3958deb117e353c2d689e10076023c04884cd1baa20447e18b0319c22abc6b4899d1bfe0dcc1ba8607124a0cbc3e584770bce31045948b1894eb09c40d381a514ea34ae37f8ccf011e026c3148d4f0cae173c38a87b10be2355a53ac993053e26ec2968e8f160e33b45818aaf19c22bfc66e840d0a9a019c3b18a750f1a1cac3978d4f012222e4264885d0c6a08344c8898f0f72076c6fc87dd1da529d64dd829f19060b7420f873719de378a138c68f1a5604dc4c98f6f02ce05b4008855b1f7e06ac14f8271171e0b8c37f8a7513ce31ac7bbc3d1063a18d253ac9931fd226cc5c787631fc61e345ba8d7905020a0c11581d71eee2e0426385351476042453a42719a563dbc0b68fbf035604dc7f78fed1cee1cac4c989bb053e00443b1827115fe2c1c69e8d0519da1e3437f82dd1fc2104c18884ef070509c64dd829f0ab609c416e852f1c0e163420984af1fe70c441c14271853e0bcc1388ff1882613242c84fef932626ec6958f6f02da3efc0d5829f0ec61bf47f6872b0f1a2dd46898fc316f53fb632c867311713fae6898fc29fcf002400581829f470b741324d2b8d1e3e8c65a8fa31fd205847f382ad1ede00440b68167026e264c7f18d2a9fd327ac45f4fe785d2333c0d54d2b8ab61d8c4d686fd0f1a2dd46bc8b6d133a38547958fe505c606ac7ab80671022133c1078d2b12493f962ad8763135a1e345ba8d79050607640eb8f2b050214dc4d0822d1eee389426381b108fa0ee453a4fe38e561cdc6a782e303553e8e7d18e7702da10346a589931376156c0b087630dfa3f9466781ab05ba3f8c7d04fe58dfa352c26685911fc72c1c676878d0e56275a7d1c16d081a352c4c989bb1ede00440b081370a5a391c5808aff160e3a0c69e8d0519da36347d18fd91fc3264c2ad8d4b0ec60a0c6c689bb0e6e08ac3c686e50de2383c693804907da3f7e42e88b89f47156c3b18f070dfe3cac7d1878d07123a543978e0f07d6214443c8a089fbb264c7edc9f7117d3f666678fd785ba06aa7d1c2830dfe3cac0eb878d1a4e1cbc7074e95871202e41e049938d623e8c45f89db1d2a264c08e81111ef609ac04981a905a222e44408fa58e2231da6dfcc750f0636fa74acfa31f321ac46a58993024204740918f7b012622fc4e987371fae3f643b08e951f493f6663a8b929faf14ac07189cd032222947b780591c8e1d845808b0718a633b412c878d035a1b8c380821e9d2b171474a4faf85f60f0a4c9cfa3132630bc74a48758a9221d47d74fd58a923cac7078a0910eb0e2c43a83ea9e4f303c7934fd383b23f460e2820a9f9f1dec3c24fcd8b8e3eca4c9c993024622e423a8e7b1f653f2e0158fb29f9315242098281050608ac1168e0f15720e5468a83e506562c227e3c9db117d3f1629f85451ac62f3c47f4fc38a92104c70b4fbf80520f427d3c16b1d25264e3588f991f4e3eec7dc872b1f7e22fc4d389db1a9622e444784751326265420685c50b262c046298fb301c6048408e8f7b04aa09ac0498229053a3f0603086129f7f3eb434787429f7b08a414a4fbb899a132c1688c831ad53ee6296852b0ea93ede38080a91ce53e9e7d18fa7117211d47dac5c51f671c5c32b4fb18b8a11d27d7c52d1f3e2bfc6828d3d1602336420f8549050208b47078aed17ce24fc4b2896310a23894504832b10f60fb27d1cfa31f5b31d445c4fab881a14b42658e9f1246249473f88c510fe2e94707487f8fc621fc41f882112c9057e0d581a702be02727d3c72b1f321ac4090811d1ef6193c3288fa7012622fc4ed8fa50eae1d8463a8f6f0d013e9645f89db134e0a9445c8e73111e3e943c64fa9854a14ac7cf8b0719da39cc3c64fa7854a3e8c63a8f6f18d61a0433f89a713b61d5c4cb80630dfa1e342028fa596ea344c7d04fa3917e))) (q (ReplayFast.packedGroup 6 0x13a40de88511343102c73f45ff869605347bd803b0242048c07187011fed0d2e03e814d1ef6024c01d8121054e048c08e80e3132626cc1a5859f1fb63d622cfcf7b012604747b785eb17220fbe5cf8634869726cc7d08b0719da2bfc66e8d051a7a1034153855b0ec60bcc38081a913421e3409b8f6f0e623634795887d1bee2d2411683eb17d60e2c49e414d80fa05341a582e906bf02a40d5434b8696264c03e814d0bfe21f40ab8cb50e020a9c2ad89b30ec61cdc3c68b75144235e470a8281045a08ac58e88bf06be06ac03380ab099e3c621afc59f079a0e141f583ef06520d7c055838086bf133c1af8f18963b156c153876313661c0439b878d16ea35e414181d71e562dac6298fe501fa3fea1a5c07d029a17fc17181ab034e024c0c180d9069517fe7ae89d71ec206945e48f6e829b264c2ad89b30ec601f46a5814d02ae21f42ff8b1d015206ac0d28fdb1eb23ce42098fc315fe3e1c69e8d0519ba1b9c37983eb1bee20947e44f8790fa156c4d9876315fe3e1c66e8f289e731d2445c865901b2358463b821b1e713e1e43e81570ab626cc3b18aff160e34f459a8cdd19da0a0c4c8878d11da1cac39886591612186c025c04b0cd53d6643e81570ab61d8c2068fa115fe34f46828cdd05060fac1f68c3d1bee264436f80490716124449e81e714d22fb258ecd4b05e61c040d581a7012602ac0c18fc301b22c1c32c8ced1ca117fe03e85ff01523f5a2ffc14d1fba1d5432c861b00fa37ac2e38d4b132617fc1e680df001e024c3888f8a8bff133443e81570ab626cc3b1840d0b222bfc69e8d05166a33746c682831e560fac1f68c3d0cd633cc024838904e308c42f28b1d14f905364c988bf13ee3db203ec271169609c42fc807d04e2264c0a680e3024204740918f7b114a40547c38e210ed614ac4da82a50a9a13342c68b030e063fbc4ce8b0118a64044803414d932626d42a6807d04e23d641528fff0ed6403c26687031c4214bc2c68aff16062c1c69e8ce1133a3fbc802814d05020a0c2ff8af0829b04dc0a9814d034a349c033820f0366383a578c281050608ac11681d703b2283c78c8e250d7207dc57845ff845608b40ec8f191c4a17fc4924af18e7a2bc2807c2eb16e1401e3b582a5136a153426687030b1a2c0457f8b0319b234f46708fef20021ae4803900b829a402611582809fff09c45f1c62517c53e1e03e8dc09eb30b943a8815f17e206ac0d380b31ec637aa792c72504c133163a78f8680fb09c403e8b4b93d222fa03ec27100fa17e648588be8b6b3c7c116822b16022bfc5818c531a7a3384792407d84e201f414f82a5055604843a881ab034e333c06c865880fb264c7ac887d02ae1dac4da855b04e201f438186eb0dee0bac2da81ab0242048c7bd8fa1081a00ec57f8d3d1a0a0a0c1f68491161116d643e81570ed626d42ad80671906204426584131f863dc457f832d065634f4584828280fb264c7ac887d02ae1dac4da855b00fa038c09081231ef614ac7d0840d00762c0457f8b051d0634f46828cdd05020a0c1f58c3d07da37dc679899104561b7c1c584910bf22c240f38a6116e6001c57c893d0b6a20141828c650cb721445a545f9936a3e845818ce1099a404c8028dd3127901f67ac8271132601f432d8e210bf20bac0d581a7199e036406b8cc50cad17e64da84cd10fa055c3b5855b0a5e163457f8b031a7a2cd466e8ce105020a0c6fb9005045a08ac0eb89371f1e3c642fc866a8cb71d4432d8f659cea33165d983c680fb21f40ab89b50ab6103403e82eb0356019c641881109963f0c57f8b031a0a2abc1ba82fb05fa39fa03ec40d10fa055c3b589b50ab613342c88aff160634f46828cdd19c20a0c1f58c3d07da33cc0eb81d9071201f48028f1918c2021c554833c80fb26d4266859115fe34f4140822905ca1d44662826100fa06b46ea4f5984e23d9415587031eb13d96804811d1ef63dbc80a4f5984e23d948078993136a09c47ac80e3024204747bd8fa11ede2c0c689901519c22674266901703b623ac5f985fd8bfa37fa7acc2711c42264c4da855b081a09c480484cd0b222c0c6708fff200a2abc57f8d05201e3d644da855b081a13342c88b0319c24014295899d160233647418d132002400c8058df103b623ac5f985fd8bfa1b82807c271201e3d92573c769136a156c297858d15fe2c0c4ce8925124623b44bd8e3b1c4a08b41c88ae69ecb048c45f88b91eca18d43cc8e7b1bd5403e7ff89930ed209c480780e3023a3dec7b79015202f404c710501585d6023c0d45013936a3e84581899d1602314c29584cd2016404641f8851195e06cc39e8258995f2d246dd8caf18d1403e1388e211ffe264c4da8fa1160633841389009099a40145578aff1a0a10343b4900b1eb320fc4288f58a01b249471d89229eb309c480489930ab622e445f885d1eca1e6432c8f591022021c1b98e7f02962b4a805cfa1160633845808cd91d06103429590012006401c35c500985d606ac0d3809b1edd401e2669005141e01c46f85005835e01f41075003871203ac1e05001918a1cf44b34fff84e2048417287510356069c0288d4e9ffb2c545e04ffb854e1cdc29b8ff984aa09641158c989fdf076c2ea88eb15e909c634782709f0f25ac7c3865284e33fbc1388f7b007604840918111023a038c7b78fe916fa) (q (ReplayFast.packedGroup 6 0x53603e814d05ae35ac2e181690ad2069c08881231ef60154029840507fa13ec62a86dd8a260eaa2e1c14d00fa0b5c65681230d1e264c03e8f0b029a0b5c6b58067136632b407181211856044404e8f7b0076015c20588b10c6a1ee442e84cf10220ae437f8d4f150e2b046018d9117ba2f645598e1514360dcc802820d1f7e083c19581b31b9a1d6c47586dd1322181c2a88f970b85364626789b3124624945f988c11d3214dc4f38d909d3323a4476840b057233ec70d8dbb16920e2c41f8bc107760be446b4d4f899e0ae44d98e989163133c40882b913661bfc63588b113ce1cdc539878d16ea2db45598e15133a0dcc106892317e6124c6e64cad834e09ac656816a829b264c4d9807d1e163eec6a5814d1a9e04840918f7b0a5600ec7a5841f0b262c0c74ccce1133a3a627a5c07d02d23dec0918111023a0484785809d068635ac0588575080a0ff462a83ab08d63ca627a83809e170b447a58d6a9a9f264c0a68121024614ac4d98d4b1d1e2c0c4ce8ce11ef600ec03e8fbb1d32352c0a680e30242048c295899313663a3c5808c5319f61bf403e8fbb16063384802899d15fe33746828e83081a1a3c2a58f7b007622e442e86350f72353c3fd8f0b0eb63ca2785cb49195e2de4550838b08be0c2c1dd4d4f92462fcc47688e916f133ee0d9873104b12de66578b4907162aa419e83e6829b1a3c6e088bf132601f45bc868f0dfa05341658d4b136627dc45c807d1a76019c4c9854b19f63eec31a87b91862104c6a78b031c2d353e4088ce1155e26747df9005041e06cc49288d717860dd4551830c96f301f44c986fd1f760534165854b19f6352c4d9840d0b221a3c57f8b03160e34ec6828cdd19c226746768067041a3efc6ea81b311723f6c37e89b310ba18d43dc8b790f1a264439588ed11d6353c01d8dcc96f31bf44d9875b169232bc5548bc10f5a0e2c46b83eb07ce248449280430926204419e414d834e1a3c0b5407d932601f40a68fe90a9a2de4071812102463dec152852b0076024c45f88b9134e27a44f0885d1fde3e846f1858d083e12bc7854fef8e6e1d8c5808aff160e314c66e8ced04b226443c686c10da22bac7fd8fe596b61c1a5bcc14d1fd22d2c03e8b790bfe3fbc7f280a89fdf053403e8b790bfe2c3c3878fe585e61d2c1a54b7980fa05345bc80a90e1e0a1c0d28cbd00ba3dbc45c8f398fd617ca5bccd4b132626ec2a68763029a01f45bc82f31eba06ac0d38cc910fa3f9c03380930156003c20984c9016a164457f8b031a7a341466e8ce11b1a3cac1f68d9b132208b43f28f790dea3c625bccd4b132626ec2a6876300fa053445f88b913c2217479c8067012602ac04f800f0826132405a859115fe2c0c69e8d0519ba33844c789391fba055c6c68f2b1b362de27eec6290c6a171432b4f3990ba352c4dd854d0ec6069409b8f3903de32540c1805b00ba185c30986e3125217143a583810cb2104c264882d0b221edc57f8b070fb234f46828cdd19da3cac6cd89910f1a1cbc7bc41ef937615343b1840d0a5a163c57f8d3d1a0a33746c68f2b050630f41f683eb132207643f2838903dd3ce67b786791e052de65028d39041d07be11888fd16f229ea0a6c14d03de17e258ec74f12d907be0a6807d03de22fc58e811d02223dec452809303521e6c7b0487790ee33ca58ec14d00fa07bc45f85ff0f320d2a587c1a514d332f445241ef932626d42a6814d00fa07bc09081231ef60a94206852b1f4200ec57f8b031a7a341459a8cdd163a1dac0ab887d05060a044c88cf307da0fac61e86df04560e2c58785e51b92280458c8b211192001c53483051e7212440f34f39899a07640d98a2715b12c3e33586b50c422c3c59c4b1d9ef6024c08e88bf1ede0d7e2f581a90f36185a0f7c14d00fa07bc175835e83df01f40a681ef1c4214bc1528993136a15342668b1d0b1a019c04980ab013e2bfc581800f082634f466e8ce1155e02d46ff88b910ba3ce43b5815705060a046fb899119e6075c11689371e321bec48a830106e93ce645f80931eba1e646a74b1d80fa05340d281ab117e1e643cd8af58cb2280e06c8f8a83df0b943a88f5d0356069c049818301aa09920a6c07d13261d8c4d9814d117e2c744f38f3901c6048408e811102463dec1538737114a14dc01d809316fa1c043c68b6b16da314c12c82551ff606bc0d8822d0456076c4758c6115be2bd424584bb0ab22b8c2e981ef14053ce658e807d029a22fc4f3899313661d8c1a585ff0e560a7c17482e30e021e345ba8b691c2a337479c8067012602ac04f800f099e22e405a8f1910ba154c7ebc939131d3ce60d28fcd11492c7603e814d13261d8c2a68b1d01c6048408e811102463dec452809303520bcc79c86e31ec13e1e19484009ec322e462a8c769e73024c29589931a9626cc45c885d18aa221463b87b904363c34265841f0b1a2c0457f8b071d0633746768991131e1e343988bc99b7620947f84b1d932601f40a688bf13ee1d241a545ff8356167e0d384df813e22921a5cc2f1bb5053603e8993029a038c090811d0222048c7bd803b01260d2c2ff82e916fa167c09b805910fa137c3718cb5054e26cc3b18737163a1e3226fc4df04492c7615385370ab61d8c39b89b316d62dd45b48c5319b228846bc8cdd04b20a0c4c881ad0dbe23b410e8b091c52) (ReplayFast.packedGroup 6 0x3c0678599852a166414e504599f6170c62f5043868e06bc10445658c6a17147ee8657182619b430943158036051409b88b9015a13a416983ef062a159472e50418b8a3e046f58d9d9b3a40fe3148c12a07b15d41a0503b8a8e164281cc3cd206f0e141f550359cba3d02819c54115bd40c646c902f8e9225c2816c35d077540ae5768d0d1742295c720902987760f0c1c58856a04f29840f3502596122d247978d149da7130c769502395022cc2810c57502de100a80fc82b12d9407664d8884a037156c1f65019861608cc80bc3890775404e1e2837c96ff299c0f34b7b926a258a3fac3cd07a215e41ce8399061e0c4c3fa457996f62dfc00745738ae615e423647f58fea11b251cca390215404649c8962a00f155c2a88d86868f283c69386b914ca06cc1a34fff896a15142c84ff78b26163c26084b50a7e361a7a0c2c91e813fc647389229fdb08e414c4fdb859209927e5c1f304393ece4638fb29f7706b41334f839ac63e0a64ecc9d05053ece26289249f4b0e2c5044f978d52006a7b1c1eb001d3d3e66d85a29ae70f5c1dd83bf0a4220fc6b94f4b918e3ce649c89371ae53c5e74183c29b231ecc3d888a28ce31cbc35c431589d222e418a88831aea19cc32b45659efa22e41c18381111200bc0968355019e159425384fa868f083c25d81e904110c5627482d311720e0c1c086350faa0c5c18a86570ce218a400781eb068e0a6c2af846c9adf279c6b74d6b8e9637aa6a7c34302ea101269dc4c11b0d33be14d8511052932ce7d98dea94eb001c552499392c6231c78b434b90a240020a6c8b9070601f61898634809731e4582401b80fa053450d89ef00fa053450d82d705960a7c78589930096006c071811d0222048c7bd819b016200ec45588bf1172278442e80c71ec2221449389290b8a1f5c309832100c60e02063c7370ebe14ac4dd854b1d1e2c0457f8b0718a62cd466e8ced0b8633ec12a89910f1a1b443718e0f0c2e349c2e9814f018e19aa00dc14d003622e41a58fb51109006e0a6804b132601f450d82d713760b2c14f8f0b0a9622fc53a88b913c221742978cb3034a024c055809f001e104c26480b51fba16443af8b0115fe2c1c6298d0519ba33b46fb89910f1a24e437a86d116922bb47078a7b04660954129801b0362349c56f81551b3532ce135816b02c606542e38f390c25012e03e814d14360b5c785804b196604440cd88b918aa3e925e4c98f17922642659c99300fa053450d82d7009605a47dd8f0b0e0226ec165829f034a0d2c04980ab013e1cac00788b916fe3f74295841f0ebe33bc2c94a1b9ad6024c04f8f7b04d6069a025c9931366053403e8fbb1a96152c50d8123009616442098b7b015609ac0d24a1b9326152c6a5807d1f763c2c38089b3081a16445808aff16062c1c6298e8319ba3384676804b01c604847bd852b19f6286c659875f10fa1e346fb8cf313221cdc47688eb1c362d2440d8beb127a36ec1c382fd077532ce0a68093195b0fbc45c4a1b829a024c01d8993136601f47858701117221741f7875f132223b44758aeb1b9a28bc106820b002a022a1f7c5eb07dd012e0a6807d00960b2c6b581a7013e09aa025cb0719da2c0c6708aff19ba2cd44c9854b1a9601f47dd8f0b0e0226cc0a68a1b00ce024c04f820d041e003c0d988b910ba3f743af878d13221cac47688eb0cb2373430d81550095286e03e8f0b0e02264c4d9814d034a34ec135875f0b8e1e343958dea829b01f40a689ef143627a4594c7431d95286e0a68a1b0bf128fe3a88dea943701f47858703029a28fc4f78d6b00ce264c4da8fbb143605a40d381211ef63d2c15b852b0076204420f859316063384557899d041a0dcc4918bf3092223a40f4833f154e299251fc07d13de35ac09182d9034e09ac7b18fcb1bd5286e4c9854b00fa3eec4da8f0b0e0605342068a3f056e04847108a1b0a5a162a51fc40d1326152c03e8fbb136a3c2c381814d13de35ac03385911baa2c045818e8319c22abc4ce820d1436038c09081111ef614ac7df81b3013a00ec408892306ea24945f988ed11d20bf40f48e1b14c22ca457c883f11ad286e581899d15fe341420689930a9601f47dd89b513de069c7108d41026e09ac0b58e9f002219f643e8e7e829b05347f645c381fa3c6a0a6c14d00fa170c4f58cb28b8719f4091814d00fa3c2c4c989bb1a96152c65682cb0b86104c26485911cee2c0457f8b03160e14bc66c8d0519c233b445845c380fa264c33e8123137632b4165854b1a9605347858f4f0b861cdc2978b6b16ea2da46298d1319ba163425784b3097e286c3af8df712722b7c51f8d4f013a02d4680825504a6006c0844d4f834a0e0c188826a943722e40918c310c6919f60a68fe9029a01f478589931376352c2a5840d0cfa1324347859102d622fc5808aff16062c1c4f08cd91a0a3384676852d1162048470c48b1810e1bfc107820d0e6e40140d881b30f1a1d6c5a48e0f1782331c4bf893915be07746cd832b1a4e03041f3467d881a264c2a58d4b1376053403e8f0b0dfe3d3c2968e8f16022bfc5838c531a0a33b42e180e302423dec67d873700761e3412c82550eb606bc7078d2711720e2405f885d07d5170e0a68f4f1a96264c4dd807d1e161bfc6a082cb0e6e1e343ab875f02d634ec04e80910c523a9c33e88890be1))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc5688acf19da301482b506197f62fbc510905f99ba0fac4c78385126a20d282ecbfb17ea28844ce8e9f1cfd416e3ad87630a6e1cdc4d98a4d1496314c66c8d0504b2095448c900710f225fc5048963118a383a82cc2fb05f23172829c9b30a6e246415e813b0282051420790531c12300462981890f9a0962829c87907be31a41dd8aad85f631823e6c9b30a6e1f3448cc8c310a2259a3e6c5370f9a26cc5e48c09180e2acc676878d0dce1c0482986b90376283a3e6c9b3155a2dac600878d1322382448c87cd1e1132ae2078e95031e3b041e1803d0462005c6554d9387da364c4c84f3d826e0514698c77f0d05062e0c5801b081e3e5c45f88b9134e27ac4f082c70a9614b42c786970acb2c1c6768b051a2e2bfc66e8d05160233647418c5310ba18d42e28d311e7a2f1c2b2901901c6108279ec40f15fe34141f5838907da2c1c6768b051a2e33745808cd91d06314c07b8737031e387401f86e31fde3cf43c64d318c6a171442e8137028a1dfc69890191cba3da62f58f68a0331d2c4eb45658aca411c72e4d31827605040a2840f01ee1cdc12c82551e7a26444c7878d12721b043688d3104653cf639b825504b21d6c822870f0c3202b43c38a7b046624e41c38ebf1316258c1f383bb107e1f9436483008f0f2bb40de8b808317006c7cb88bf1172062c4f386970a960b1c42e89b3081e18d42e288570c26184403386e30f0e1d545e390411bd6133470b80e31cba2bfc5818b05160e00ec66e8ce1155e267468b8ced041a083c0c7814502763cf44c8878d11da23ac3628dcc9e7b26cc3ad8f3d141e349c35c8a650d9240623c3c6350b8a215c3098067058e26cc20780f70a561e1c6f28e8e90af19b43a48f808f0f26cc163852b1d1e2bfc66e8b011d0603dc31a87b90a96217482a878719e626444c788ed1c36206c5c18ba110ad415631a874920811e1e09d814113660b1c2958e8f1606267457f8d0516023a0c62980f70a96103c265875b13661e1c3c48259208a40ac36481bf037a24944908d2711da361c816c387205a0f9a683c3ed0bdf2b3c54945bb936629345258d171d0633745b78bc90de61e321b3c5c50efe0a640bb81710cf219cc0078613004a195a0c5c01b0d2e062c7cb88bf13ee22e442e89b30036103c31a87b90b8a35ac2f7806700d6020403b8e730c262f1c33c867501ee1cdc0c483670ec6156c3c68d071cfd0d9e03385370e6e39cc4d985bb0a763a8473f846f15962b345688c531d0633644ce8ced04aa09643c6875b1a464044462838912c60eec4bd8367124135ae16182bd178d17be7cb88b90c6a17143dc818b117e27dc42e89b30036103c6b580f70e6e14dc2f78ed7149a292c68b8c5319b2341466e8b6f04aa096482a87630ab6415e3c686f31c11415639b885d1366401c3c686e30de6184470486790cea14ec38085baa00f366c61e85370e6e26cc3ad8e2512c6260c73f8003037634022f7c5370e6e03dc42e89b3081e05140a0813b0bde1c046a9878d16d62dd45b48c531c2a33748034d538e0214dc39b89b30eb6406c54390448bdf04ec0a08145026e03dc42e840f0bde300c3bf85ba98071cdc4d9853b1d4211bc60186b70dce354a601c7371366300c3798e0918023024559905298071cdc4d9878d18062dac55790528bdf04ec0a08145026e1cdc07b89b3081e1d5c3ad85bb0f120d622ddc2d30b4616ec14d43598a763a8423783588b77086410a861886b314dc1ac8a8715822fd412a825920220bec0de83bb15da0e1c2f743598a6e2abc4ce9053159630042dd8a0f1a4e2cc435c861f118a0d6449088e912f61ebc4b1838b107e2d5c5fb43598972361c49c838712c60f9c5fd83591ae72b1c1dd45bb955e14dc17d85bb037a09645448c791ae60eec25c838707160f5c797cd630f5e1ff41b845bb85f62abc29b8aed1a1a29ec58685bb13fe3cbc5628c7915162fdc12a823308c624e4714898b12c620fc71d50538a6e314c7418cd904aa096479790119a4e348c53e88c5202208ca797c53705f606f46b983bb169212e479750519a0a337473f81b71c11413e2078acd149e39fc079818e9ad718d42e28bc71ad6413631a85c51cba17ac825c7110c21300e4d98c0316da3824824c72f0f19354e7048d530f1935ce1ba836d0ffa0cac6b950438ffa37e280dc4cf19c22abc4ce820f041a3cf45078d270d722994462901983d223b44904f3d85f606dc79e836c978f18d42e283151cba2f1a18ac09707dd062e45f89f70036062c03386971f2e22e442e801b081e222431a8565208e17148208e5d0c320af4388871b09d20c54821838116ea0ca41aa8a21203632fa0c5c01b0d2e3e5c45f89f71172006c31a90410aca038c0c590471cba14dc15e872b0c6a1ee442e89b30036103c0c78a4d1496293c68b8c531d0634146708b6f187a410c380878d0ec61d6c7df8d9719f609545768d0d14f62a6480c504781320fba821c72b1f2e18d42e28889136602b4274838107de39cc30983550f1a19e433a84a1094e1d8c38d829c831726cc7cb88bf13ee22e42b28d9d01c618d4820872b0f72217400d8137028a062c0a0813b062a1c04821878d16d62dd45b48c531c2a33743a58537200f3efc67d85c31c12349c80350438e02038c39589f70eae1d6c6ab85eb0e9614dc8228a8719c20d1c821801103aa) (q (ReplayFast.packedGroup 6 0x3c01d8a0f0f5e20a61c5883f126e20a25bcd095134e062c4ef8635112214b47478b051a2e429400d8425031e04dc0a28d990e862de485587d50c4a42be32c8d571cba015c031837ca15718943294b798316091484a89df0a5a269c4488e8f003610945828d17031e04dc0a28743111242b21bdc6252155061e84a89a70316277c29688911d1e2c1468b8b03133a35a457f8d050a9618d43dc885d13d2429400d8425048a0dec5bc80e301ee039c0798a3f0ea21f542e586590c52003c01d8a0f030e0fac1f6838b06521ebc1be88e9012a1c0c4914b79a14a42544d3818b13be14b44488e8f160635a45828d1706f6267457f8d050a9618d43dc885d13d2006c2128245031e04dc0a281411b321d0c85782cf0f3e1b8c491892511d223b447588c516f142be0c58889048a006c856c6251b3242ae32c8d571efa17c2854c01b0ca637ac3148f7d143e003c18b90a786fa0e0c24d835486f722444418635212a062c00d8425048a12bc6c790a701c603dc51f875106f635d2853c18f026e05143a187790dc618947b586530ba616b430350a58316388445f824500361a4c122818b13d2204400d9095084a132c2968ded16062abc57f8d051602428e00d8425048a02141ba82fd05f60dcc6e088b90a960cb442e8e7f02760f5c5079069166220fc49b861f1051428619e8a111661427e49b8964a13b05142ad818f209e292c6708d05200a39fa122c18b00364254122909b855e0aec160875121331c2c786c2d51d793be61678ebd8eea1e7a75bc6e30e161e6c10787251e911abe16786e30e161e4432dc20d04724262122c6af00364254212818b117222fc4d389e913b6277c296865b048a221444585c5147e3be42c98b051a2e3af403386130c321c2c3cd87950be637ac3298f7d06861c946078eb69d7b3af40c74ef9895e363c786907a9d7b04dc0a38d190c32304c3a18deb01a6194a68cc9a70dc61c2c3c8879b0f2a133432985930e4a2c0c14a8ce11a31091642e84250a963a3c0a48d9115fe2c146828b3519ba345c1f683eb06520e2475e818f00ce3be4607837d0fd6091400485f29d7b0ca46c8814910ba038c07b80f3147e1d4432c861b105a228c3ec87eb1df2183c6c189910cd623b40268a7594ea0cf232dd095031622fc4ef852d13b627a445c885d0d5e006c21284cb1bda2c0c5828ce11a2e196c442888b0b8a28fc84d8ebc947f038c07b8a3e9d7b3b5c09b81470e86194c3ba87251d7a1b8c385879b041a42660ea82948cb714b42128ded160a345c5818aaf15fe3414265854b02922e141f683eb1b360cb41c490592132019c60d807706ca186473f85ad1186196a84cc18f06ea03cc4038e7e8d5f42540c5801b0d5e0a7c15782bb058236643a8870b0f3d308e6118bfe8d5f062c45c86350d5e1d0c82046af8036062c45c90990c6a17146e086af2137019c60d8618a133038c07b8b398ea2275a357c18b117e27a484a84cb134e277c29689db1d1e2c1468b8b03155e2c04741801b084a063c0a0813b0d5e2ce400382fb0776425e1eb836ca12b062c2fc5093853e0a8c154875121231c2c3d3508f98360204846c7431d5130a62ad876b0292103c76b8a4b149e34f46828cdd155e38bc5c283ed1b360fac4c886df00920e2482c8375098a133c614508b85b62ca2844c21f196e07ca843c137028a3a4a0c5c18b117142165768b62a107184c52e86290efa19ea0c5c01b03161a5c63a508189420d4a1ffc40300b60ffa83fc7110c3141d62e38f0f82f23c3a0c5d075031541f653e8232a0f702b4825c5f30c253e5e25c8d869ad736ec48f418b9b82006c34b8d6b1f2e062c45f904b13c141de25789229ad735ac83ac6970035411e2a8850d9272143276fc0ad1dbd35ae83a818b1f2e006c45c86351ad6171483b8fe90832152c65980e302562ef46f185eb208e2c141a490799a2e063a83bcf970316412e45c86250c6a171432b8bbd0bd6412c18a50758036051409b8f97031622e4838c6350b8a1dfc3129070a0e738e410750718cae355c2f58bbca0c7246483189351bf220d4197838507d141be2ad8990a0db282483681e51b0d41b65048df91b0e23b44c64e559cfe3954704505f9a0a417a834c37506e60bf4569506794420eec1ad83e49e472a5460343d99366292c68b8cdd16de1e3437386f31bf20f644c64a8d8aae15442ad85370e6e0af407b89b3081e41a40c7842100ee01ac1698a8d14ae1b9c3798e291e462a0c5438cdd133a419a791c6f30dce1b8c4d987370a6e24640338259035a089c2578dbb1c4a4184791891e94af1cdc4d9878d16d62db4629899d04b241ac46388c5038734bc52b81c2a0d7258c4be891c951b26cc5465069936629345258a4f1a2e336466e899d16de1e3437386f31c52419e831897d12961ae448f9065898a358a831c98907b324444b143718a6e1cdc15e80f713662064207905710f22a3448c8a0918d2296c1b8807700d60204630838907b20eec5628ced17f31e3437386f31c1d0f661ad83e515962b446298ced04b21e343798e4086e30af407b840f031e29345278d1718a63a0c5578b6f04b21e3438086f31c820eec1ec8370951b14dc39b82bd01ee103c5fd8bf9151a2b1c52a8ced04b2063c3c6807700d6418637986e71abe1ae417c9017141d415e4d9840f20c224642dd818f00ee) (ReplayFast.packedGroup 6 0x5fc3fa87510cb2186c12281470ed60abc2a689e9134e22e46b088a30fb2216465684cd0b222bfc69e8d05166a38c41f6866b03b2075c0ed833d0d26368677f85e4995b006c03689a70316242c4f4824513b615340bf816f0fea1d446f5865910fa22e442c8d6111461fac7b28a638e1602b430b48598832051c1578e1715fe341481c47f5803601b44d3818b121627a44ed89df048a05bc0c3817f11721fd400d806d134e062c48589e913b6277c122816f030e22143dc885d0a5e1dac157854d0852132c70b8dc316022bfc462873d19b233744b1896710ee24dc6d08858830f14bc0a3876b055e153420c887d1bc62bfc69e8d0519ba38c414083eb07da37dc4c88049092208b4115893711d60e5455b8a6317022bb40f380750e7a365a0b7c17f02de275a0bfc01b02fe1a4c0c34b878b9e194a2dac7990f2a087c112848103a5061e6e0817f0316242c4ef806d025614bc071801b048a0abc4ed854d134e10640a2858f15fe2c146828d17031e019c0428693030d1266030821e830f22e442e863507da0c4c0c3417f8036091424c81470316276c3b5817f1216277c036812b0a5e038c157854d13d2269c45c885d110a1ee42e28e890dc61c2c266858d1b8a1cf42da44999b8205fe0c5890b13be01b4095852f177a038c00d8245055e276c2a689a7083205142c78aff160a34f46828b3519ba345c0c78067195a21f43b5817f1c620fb41f582811bee0754194822d045624dc03283950ba62aec3358b2f0c4109160c589e9048a05bc5c3849900da04ac0c58deb1bb60c9c77c4499970e05bc00d84991bd6376c3498dc08933062c48589df0a5e006c24c8693170e370224ccb8700da2ef40ba8245031627a4485801b1cea019c04083430702303c80983fd093213d273acb87031639d43cd8ddb1d1301b45de81171ec2015c3084e7582de062c75e8b8700da2ef40ba811702de062c485801b048a0b044f487911bb6194c68c872508520a546098fc09bb717146ed4b8782de062c48589e9048a133400d82c113b6269c03684190a96164457f8d05170e04ac73a8e88a15f0b3c0e884d29d1301b47444b8780da05bc0c58b871216006c20c89e9048a133416089a713b6152c2c88aff1a0a275c73ac14910fa40e25c3c18b1216277c297801b083227a412284cd0582269c4ed854b0b222c1468b8b03133a2bfc6828b0118a601b40718bbd007642d4857879b170e052443e83ed031e0fac19480670106020403a8c0f0702185c27a806100ba122c24c829d0452093c0d8820321652e1e0c580e3216a42bc3cd806d177a00ec48589df003610644f48245099a0b044d389db0a9616445828d171606338457f8cdd1cea020c3818b87200a063c10681b30276349c76e88b910ba18d43dc8d2a9dbb1b647074e758bd639d476e50b583161dd2857c06d177a00ec071818b1216277c297801b083227a412284cd0582269c4ed854b0b222c1468b8b03133a2bfc6828b0118a605bc3cf86e3215e052443e83ed031e0fac1948067183601d4607838109ea122c24c849d052e08a412781b1216742c4552833d11d21f8449150b1800e0e3c56c50af82ee3dac19385ea9e8724dc40f89649ceb18d42e28610848b062c3ba82450036062c3a190af05aa1e7c16fc6930e1509160c5806d048a1d4409590991cea0f32122c18b1216276c2a5801b0832277c4f4806d0576378c5818d6902de091434982de9bf71d5c3cf42df83164262122c2d51b321de4371870b0c4a194c32c85ad17662ef40bb81eb05360a547b582430ba6018c02b857f1bf60df4408860682df062c3a1406d8316006c036816f048a276c85582df05460aa43a88f9285bf062c036816f048a276c7a1416f80da062c00d816f215642c415182a905bd42c60c5806d02de3d0e14f8b2882df01b414f818b0036242c15782bb05821d447868751216208e40b78175001e39747a150b18ea21e4411c8295042607ac72e8260a15f05ec4488d99215b189434050ab853e0abc15d87511d95091612288bea1470a7c79982b505521d447e3cd990f0919f67418aca848b22e40c5824500da006c48582af057619f4349818b0ea218d46cc86250cb2194c72e87d502ee42ba33ec18b003601b448582bb0ea2277c296854b05820abc4f489a7081e091404288110996162c57f8b031a0a2abc4ce837506e60bec17e832b1f8e428c0a4867ca147103c3bc86e31246249431288eb1c76389483b887318793f1e122818b13d2204400d840f010a242c26589a70a96277c296858b16062abc1ba82fd05f62bfc6828b0110ba39fc0a490a280db062c7e3806d117d077650781dd1ac531f64028c7c80db091400d869300d942a618b838280db01b445c50a5884a3a3c5828d17212b063c83bc137028a2de66cc8680947f0fb40c3c32906f901b6122801b030e01e4036808300ce42544d3818b13be14b44488e8f1606267457f8d050a9618d43dc888910ba27a485284250e8628fc5bc83eb07da1814301838907160ca450787af070223a483b4b7985c204dc0a28d991ed608e42f88061052928fe44888830c6a222442e82450316006c85487d51aea0df426b832906aa0fb402d81452159061e84a89a70316277c29688911d1e2c0431a87b910ba27a4122801b030e1fec5bc80e301ee039c0798a3f0ea2172c32c861b0c52))) (q (ReplayFast.packedGroup 6 0x3a6c7fd878d195607bc397885110f235c21f0c6250bd617a472e83e1025a034406686810e2a1c7c7c084ad9c6e1eda1f0c6250b8e32f40178653124e24a43eb837f0e321edc1948e37070a0f921d4c01b116a08840a281370c4a0ea2122c16f0a5a006c4d380e3081227dc12286fd0d52064c22a819f02423dec26588110e6e0afc2c98b0115fe2c0c5838c531d063364682899d19da09541ea8919124624943c682290dae23143ab8e0f15da3a345d28a0916c6018443f832f0ede15bc13a83ec848b05bc4fb801b116a09143be8ef6848b05bc4fb801b116a08841f08245058e14b44d380e3081217ac2f486251cba1cdc25682f50a923e845808aff160a2c1c6298d3d1a2e33b412c8283031e1e340d681d500ce07dc371821e895b397439b82c70a5a1e0c7498ea7185604b42e3802f0ca639cc38c878d16ea344c2c785930a7630e44d284a906a90f8600d88b504421894843424582de006c45a8221058e11644fb89a701c610243ab8ef70bd617a472e87370c4a421c34080cd185605f409680110b8e32f401786530e321c44122853b134a242426b84a906fd09163ab8ef70bd214b42c78b0115fe2c146298e8319b2341468b825904aa063c12283d507b2001401f83e5070a0e1c71b82330f6e350c3eb8beb118224fc4b143d9811a28bc52c80071c82405a1eac38b107e0f02122c6b7118a40043b78963107e2d842858b73127d08860c9819d1ef617ac5dd416f8036115c354816e831721cc414416f82de397400d85a108ae114c2ce89eb13ba279c45a89a701c6102411082b10ec605140c587010102133c2108a4b149e345c69e8ce116de3a6c107878d045206b43958262831705143b1855b1e0e0ac42f5803b01c6025c5c98d9f0c2601642d6821d035a0f6439784ad031e01dc0c585330a4225744ad895507aa201c17e8b4d0f9e34f466e82450506263425c8f0487ab3c1c72a8dbb10f20f545048f968317156c7838f091caa36ec43c8af9170631a43d78b1916562d2463085e30c3a0e241f08bdd18121b844c6818b03ca24e483244ad8ab63c1c5268a4b1d0634f466e8283095a25544c688ed1e0912b62ad8f09179236ec43c898d1bf225440f28e1a87b3156c0a2876305621e345b58b7516d233b45108d7914aa3374141818f00ee0f6c299852107ba0f644618851100e0bf45a743d98ab63c1c1ec8e7e87bb231436543db8ec6156c3c68b751af20a0c5b48cdd14422dac66c8f0712320f841908e7f070e231c46283d990f241b2110c16f1cba17ac00d88b502ee34c20c5c18b04410f564c68c9112410dc643c8c5086cb0bf41e1424597a6300474f82219b7629bc4c6418b8f5621cc1c58937107e38245ab8c0482df006c2d0845708a616744f589dd13ce269c071840903161aa40b7418b8a6e1cdc15e8763028a156c7838f1f02fe08ac0c7806b00ee349c5fc8b6b16ea314c6bc8c9d04b105be4f385370e6e006c22b82bd0b2e168422989eb13ba269c071840902de1c0404084cf031610845268a4f1a2e314c6708b6f04aa08343c6822903aa1d5c14b418b81021c0429b8737057a050409d818b1aa61e345b58c531d06336467d82590f9a21cc829416f8036115c7be82bd0b2e1684229859d13d627744f388b5134e038c20482450ba617a41a88713095a05bc40c862707b60d94110806700d601dc1b883d50dc632f4096877f1d4d0f562ab85510a6e1cdc3c68b6b1d06336448c8a570ffa0da463483bb074b0e24630437186ca155c2a883db0c4e14dc39b80e30eae1d6c7538e25025a1e242e383d50ca60e1438c8e368443155c2a888190a6e1cdc15e80e31dae29345258d1720b6314c7418cd91a0a33745b782590f1a06b437186e70de6418c6d6822107ba0f8c0ea80b50776284c82c436587b6189c40c85370e6e0af4071817f031e01ac03b83a520ae0dc443c880706d20d946348c6107120eec33e83e4874b038c1ed82bd103205fc0c7807700d6189c29b87370eae1d6c3c48ea7025a171c32987191c6e0e141d284fd07c22f745fd891907b2231471d8e251c1e12e46ee8a0887c32b1c833417f8a6e1cdc526905b19b224640bf43db8c4e04dc1d4c77f0d0105be29b8737057a038c3db87b90b8a05bc033806b00ee39cc3bf86251d4e3e0434083a9025a1c6438d81370a2e00bc23687d708de230419085510aae2b7c630838907aa1e345b58b6d1d0633644ce83bb06d241aa1eac98713060f541f4896306b635cc5fd432187b21e345b58b7516da3364510899d12c639fc4bc832087b30f5473f887910e626144bf8c6912c631845fa8389133a0f9448e836312410f565658acd19b226744b1897b064324741b58920848b006c45a877f186e1a0c615861282df14dc39b82bd01c61ee42e2816f0aa2155c0c58ed7149a293c68b8e8319b22abc5b782450fae23044b38963107e260c4c0878d151a1b9c3799042848b038c17b802f06420eec237838b07aa3cba0c5c5570aa20af40a0813b07c20f6c82c83bb15822b145578a8b06da09542628d0082df1ee429b8737057a038c0b78ed7149a292c6298cd91a0a096412a817f20b621cc803417f949a33642dd887907b105be312813717363e0200dc01b117d01b63bd82d51ab1006e036818b02fe1fd43a88deb003622e473d88848037062c4ed816f10fa006c485841900da) (q (ReplayFast.packedGroup 6 0x20427c83f3093102be01280ae89333df465e8619025a17140e680d1019e1dd41d78323091215d4203829d0fe6129c1a943f38c1234621f0c01b012a110c34b8128869314b46f28f9e825304a424c42df8dd62f920b7c8c50dee2492094c01b012a110c21b88b502521aa41f0816f1cba05e45c8416f8036025421b812908861aa41f088b51efa05bc33f817318563c0c096416f8036025421b812908861aa41f0864f0c9a18a450f86128253006c04a84430d5204a44f6801b012a110c22082c7086e269c204816f02f205cc0bd8c2b1cba04b43b18e070e6e32f458386e31cf905be00d88b502de2e4c72e416f803602542218437087a22d47be816f004a02bc16f8a5c82df189433f86810bd205bc30487150ca505be30c8cbd0b8a04b43db80d10e3e38da094c01b012a110421b852d08860b1c21e88b5134e038c20489f709963e7c5808b03160a314c4ce8d170d5205bc210818f1efe019c03580771cba1cdc12a812902e605ec1f9812d0456171c69390831f5239cc31286770eba194c7078719118a269447389208253006c04a812908810b7e3148b9b0f1d05be00d8095088204dc094c9f7116a307204ac01b134e038c20480950892048c226812b02522ef415d816f02920d244f489db13be061c2658da5160a1a4c68b818f00ce020416f4349812a048c34b816f803622d461180950246006c226812b05762ef422488b5134e038c204816f13a627842a586a91c2e17ac5828d170692063c03380810c262e4c328864d0b8a05dc02c867b0e3e0bd44b788df11c6120c10e43498bd6006c45a8f3c82df0254091801b089a04ac15d8bbd089222d44d380e30812372c297816f13da1aa46f685eb160a2c1c68b8ced0692063c0338d9f0c261e343268ea2869304dc0a28dbe82df006c45a89a7081227dc2a5858f160a345c35485eb02de0d240c7416f8bd63cf204ac01b116a269c071840902de242c4f489db13be152c29685bb10fa025422a819d033e048408e8f7b099600ec2c58b0115fe2c0c7418d0507aa16d46cd83ed07d630f4197838920b23bec4288e7f1412361c46381bb144d16d6071852d134e152c265858b16023a0c1ea8b03155e2bfc01d887d029e19a4408862705f60bf46308ad318d2175c2da47ab8eae1e7c3718925118a1f32334c14f02ae038c29689a70a96132c2c58b011d060f5457f8cdd18a62c0c01d887d05be0adc3a1866910ee37dc4c888ed1c3621444a887ab04b119a60a78157133a21f43ab87650cd21e7c3718e9f203601ec6308ad318d21ff42dac8e916a10b7e0f585b52131025643e852d134e038c204814908b20d2c3a88e5d022a00ec16f8859012a1a4c40d4859829221f42a582c10b1e2bfc5828d0519ba345c1f683eb10ee26440c7838911da20a603a8a749037152c385861918ee193484c905f055e2bfc72342df80760d2c3a8814910fa269c3b28d830dc61fd416f43a5874a2b7a3fac52d0a960b04266858f15fe2c0c5828d05133a345c1f683eb031e0e2403a8c611a4e2aa470788c5124223a4476833c8697052443e852d0a96269c15d858f16022bfc5828c531d0633646828cdd1a2e0f545c283ed07d6063c01f83890d261fd443b899111da23ac19e8aa515d60d2c57c47f585761dac3b287f500ea349c53e8e0f04661cf412a47f58ed61d5c3a1870b05aa1e7a3e6cc7d1b791eae0d981af1fe91dbe704871390f231a22ddc16f0933006c45a8c22844306cc0d78d271db905be00d89a701c610240b7822108ae064c22a819d033e04847bd852b057e12644e989e10a961d7c43e8e8f09962c0457f8b03160e314c7418d0519ba2abc676898f132221dc47688eb1c36206c2dd8c3d0cfa1cc45a486cb97d624f233ec52b057e3a3c5838ced1602314c3af82590f1a06b437187011eb216822ddc75f10fa263c4c888ed1c36206c475803b029e16ec3988bc90602201c313c3bb07ae0dba24cc03b057e14ac4d387370b0e27b42a5875f10fa378c5808b0718a633b412c878d035a1b8c3478617018e12622c3c737057e14ac2658f9f16022bfc5818b0718a63a0c6828ce119da09640d685bb0b0e1e3437187010932367a2c3c2550452096401d87570ec2161c14a829900060e240ea81eb0a7641841f283bb06b608322ddc259035a055c0a785870f1a1b8c38085a183d6087a2c3c255045200ec3ab8759052a41140f542218d2e05ba0f7c80705fa1f3a0b7c01b116a269c071840902de07bc4e989e10a96088437e86a90326115409084cb102214ac15f859316022bfc5818b071d0633744ce8ced124a248c63282450eae42b2122c78d0e6236ec4398bc8844307bc4f0816f003622d4110845907c23bdc12280cd1856185c30986510b8e1714388800f0e3e016c5d884e312de371c1bf43e1803622d411085eb0bd2189472e87490ca63e042e387b7025a251c0688e36848b2eec81f867e83df05bc4d380e300361024296824513da152c0f786a9032611540ce819f02423dec39b82bf1bc600ec5808b03160e3f8c6298ce119da096412a81ad04520ea40ea81eb0dfe13242c343a9852a1d5c3c686e30dfe087a0f7c16f048a27b42a5852d003622d44d380e30812088422c82c71d1e2c0457f8b05160e314c7418d3d1a0a345c67683d50752063c03383e11dee0a1c30b87570efe3cac03486e30506) (ReplayFast.packedGroup 6 0x1cdc00d8457138e09147bd803b089e14ac15f819f033a11540c9844301c610242a582f516022bfc5818b0718a633646828ce119da095412c8229035a031c7f183a903d6161e26488b0818f006c08a844f08ae048429582bf0e6e038c22182f51602314c12c81ad0a96271c1228f7b0076067c0ce8095151e21741f78fef018e1c3c2d042458b0e006c204811508ae048415f844f0a56273422a84cb0b262bfc59a8f7b033e06740c98443012a2a3c1228c750d1e2a3c23a8c7510ba171430985d300c21d24329861b0e3a1c9414a81570ec219aa122c5870036102408a845702420afc227852b139a11542658593160e33b4581899d15fe33745808e8318a63dec0cf81930886038c2a585b50dfa204416f8923124a319474c82450eae1d8c0f582950452093c12a86c5205516d600d81150886115c2c380950812048415f844f0a56273422a84cb0b262bfc66e8f7b033e067407184990ebe37dc33e89350e5625b22c3c5b50036045422b89cd1ef604840cf819d08aa064c221844f012a038c204858707c116d600d8115089e102422b8121057e14ac4e684550996164c5808cd90e6e246407184431d060f54581899d0b6a045400d819d1ef6115c4e68121033e11540c98443089e025407184090b0e0fbc54745b58dfa204416f816f195d15d680e8a8e822b1a5c08a88910629096e12d821c822b1aa408a4189a06211d208ac115012a006c0c4812b1cba116404c8a8f0d2e0fba2b2c93512d9062634b818885eb26ec74742c78506075c7ba4189822a0b1c1ac89bb0a960bd42ba8095151e415408a8095058e0d644dd854b05ea15d4642852b1d1e2c0462980e3151e18d4820872b04b21ee442e8cfb160a345c00d84090aca06242668dc300ce304c3ad818f016a050464c4575812a038c00d840908b213240408591160a345c0c78137117641c4547435998ea0c5604a8a8e85eb045404a82f5190a14ac16380ad09321cdc07189bb1d1e2c04629825904aa2c1c6768b051a2e2bfc6828cd91d06152c00d8409151e217431a85650b8a39cc3c687630eb60c540c783ed07d6005401f838907b206fc8084315828204ec3c38a7b046611841c39011003e0eea17ac1150a96025400d840908b2045c5de8a5d06b20c5445d876305ea016424c89bb058e038c6e5852f1bc62c045828b0718a6345c6768e2d0dc61e3226acfb1151d126654786350b8a215c30943f38e92362a1edc4b91e69045634b81150d52025454786350e920f6a08ac6a902290f8663a8a8e86cf0b4c2d342c3819a05f215ec77f04720a5208ac11505620b0c15e8e5d0d2e0d660bb8314822b1a5c08a417f812e0a1a08ac17f028a045404a8a8f10ba006c229844d01c6102463a8635135a1d8c2ad85c506b202041b3874b07b718947c043678a6e1cdc78f822d05150d66276870f1a1e38744738bfd149505fe34b817e86430cbc1b6417f822a0254547801b08a611344448c750c6a1dfc0bf8e5d02ee3da20bfc77f0b8a1ee44d6885d01c6102429b8f7d0e6e05fc04080af0c4a18643098f810dc6174c33c871b053a07540f88cf509aa24b44608321031e365c5268a4b1a2e33646828b6f12c639fc4c1878c86431cdc29b89ad028204ec190875b0f1a2dac5b48c531d062bcc2e183d511e63142190d04519322a1c6708208853b0a742ca829482ff1dfc2e284ed0e1e343c30886190cba374452e80cf197d045634b8115028a26fc00d8453089a0254071840902fe1c0404084cf0842292c5278ce1133a083c74f8a8f10ba31d43b1855b20a105fe0bf8095178e2a3a0bfc7370036113429b8115028a26fc229809501c610245478c750c6a156c2e2817f1dae387403580770dc60f6a08ac697022a39740bb8315012a41345474315862a2e4a08ac697003611347be8453022a02bc0c441c9933a248a0c4c095151e18d42e2907e822b0454169801b08a6113404a80e308122a3c63a86350b8a1dfc0c48e1d0c2218640bf867914ba14ec0678298831317143dc885d05a61cdc29b89bf0dc61894329871b06ce14ec750846f02fe3b5c0358077064239fc4628acb1caa314c3ad8d2304b105fe29b89bf149a05fc094ce8307a9045609d814105a6006c2268453012a038c2048a8f10ba31d431a87b90b8a04a430c806714ba033c1b38c030f120452094c5c50f72217409d814105a61b8c31286530e360d9c0c481158e6e26fc601875b06b1025600d8095088604a434983e10036025422184412136006c04a8441086e0f844ef852d087a27a426589db0252110c45a89a701c610246f68b0115fe2c0c5828e831a7a33744ce8d1707e61d4472e8115007612640a3876b0a9a38c41a4842110ee07540338c1b05c2087c30c8c770f3e08940e485ad0c9a20642798f0914121c7c2458a65106a079c1c288eb0da60f04490894b1319126600d8409116a0254220843d086e110c09483e113d2276c4ef83f31cba1d442968ded160633842658175213202043578ef887e714b46f68aff19ba34f44d380e307e6051c3b5854d1c620d241408877007a019c60d80770456186463085ad1e1231a449b8871131d0fce2968ded160a345c07183f3026e10843a1909887e73df42968ded1606338426587432132020405783f30c2e184c37187910f36171c106812d03aa033c14a43f39efa14b43a19099015e)))) (q (q (ReplayFast.packedGroup 6 0x6c063807906b2221c23a85c5012a1dcc6ac812d1382223c0a4829f0f72220442e80e3081214b422c84c1001a3df404c8751059e0b8463b86130ca624c472384cd0dc6174c30d8b0115fe2c0c7418d05166a26741ea83eb07da19ac77e83870ece248c49284931c49130683d904b099a019c6f28592825b114c1768651098101e60638095003604b403c819f0c0919f649a88c112d501e604a80c7025a1d3c00d867d215601e43c786930ded1e3e4da80e30812112421b854b029225b470b893515fe2c1466e8d171bee063c3ab8c1b0f391bde04a80c7025a01e433e8a8f0e9e006c37b88850b8a194c3c3c72312d91bde30290ab136a10242a584590dee3a3c2c8852b099a0b8237bc14910ba1d3c0718aff160a341466e8d1707d60fb40c78389007e25b449a871f13161e7447488ed10521c2a302c74f0b771e1438f896c80f3031c04a867d215626d40968a8f10ba1d3c071801b0812224431a85bb0bae152c3dc860500f2112426588111c2e25b44b88aff160624d44608cdd133a263c49287570dc61e72302c2cf05c2051426680831bca164203cc54b018e025485589b501c6006c204852b0b1e2c0457f8b03160a3a0c6828ce1133a345c37b82d5028a30f41f583ed031e18143018389071600fc03c8c611a4e31a447483391a76248a37bc52b0036116420484cd0e06020c802818f1f7e050409d8c6115422e8c18590288cfb0254063812d151e2174071801b0812113422984410cfa1a4c362c14915fa422c84784cf21261dac2ad818f1496293c69e8d05166a33845578e2f05020fac5c28d9b07da37fc0eb80c507160cbc82c8375100e2e0c5008b2b0c4219aa33ec01b0882114c2268095018e04b4547885d0e9e038c20486351e62428c3dc84cf010216ec38185d705ce427416d45d78e9e3b1a2ddc095018e2a3c31a83ef022904b604a812d151d1686296829f10fa175c1d9412d818e0254071801b081221740968457089e110c22a819f024235640dec52b1352152c265858b16023a0c1ea8aff19ba314c3ab899119e623b470d88511ce216d2096c85d025a16842dd8693037916ee4d480c7012a038c00d8409053e19442dd8437025605242a581871bc60b545828c8720f116ee328829f007626a407184091efa14b416782e10bae051c2a6858f160a345c2108859087906f62d0812d10ba26a40638095003635640de85bb086e04ac0c387748b77031c04a885d037a42ac6ac87570076006c4d480e308123df429687510f4e1c2c26687750e3a164c0a38653160a171468b8885084221620dec0c7012a35643ab89a901c6006c204844d08a61104845908f037a0524849855b18521d4476b88070f4e292c52786e30e1633842679051041d1686096885d1352031c04a80e30036102444886350f720fbc2dd829f0ca2152c33484490256132c04288111c2e14bc5818b0519c2267468b816f031e371445d85a105a919a614f80e31efa14b474782cf05c22c140a2808320f119462268f7d05cd16ee063809503110fbe06383ef0bd630ac7b5412d825a1a4c2dd464f85f213141ba45bb825a39745de853710ba031c071801b081216ec14f81bd0bae0ecc21e888b110a17148258067015e0d240a382d48baf0a7c4d484090ed61d9416a84cd0b262bfc5828d051a2e175c21e86650841175e4d484090292152c22c83eb07da063c1c4803f00ea1fd450786fb0d7106f6063809521161dac0de45bb825a39745de885d018e0254071801b1ab21d5c0de90ab076610f444588850b8a3c4c260c0af20950ece29b89a9081205242a584591d1e3c1c5808aff160a314c66c8d0519ba345c1f6899119e616d40c788ed11d6214401f833d200237d20dec5371352031c04a80e30036102422984412116423c0a482a30ab630a476b8f070ffa201c5268a4b0f5e3a0c69e8d0519ba38bc5c28d9b07d60fb477d8e7f1c12264436f8e251ac60ecc1b181bd146d04b672e8bbd0a6e006c42e89a9018e02540718409112218d43dc8115025a42ac2a58e8f16022bfc6298e8319ba0f542da8757098235622dac9a91c12263c4c88cf30e7a24e447687af04b206fc6b144c18a6e26a47478b051a2e2c0c6708aff1a0a152c2d082d5028a063c61e83eb07da01e4302803f0c060e245738d27098212d46c345a18a96020c3818dd5099a4014106818f03663b74122c1410276349a096c0c7003618d408a87b9112239745de885d1352025420490a31e66114c0418703099e2044539812d048a0b6c0c44245899e05142ad8a9683131dc46ac412d9cba428c79984cf010626a44088a730f722ef429b80e30eae04b416d8d58825b133c3818083135205142ad87690842413c526899d1d060f5465741159cba2ef42e28115004a04b431487431f01045630986750e863742063c0c7048a025454781150311126646c83a98e92250c4b54115818e02545478245022a1a3c1028634822b006c08a844308ae048415f844f0a560bd457f8cdd1376031c04a819d09321d7c6fb87490ac9031e04a80c707522a3c2b7c68f18e90ea6063811502421cdc00d8457138e0914227852b057e3dec088819f033a11540c98443012a038c2048a8f10ba0fbc23a88810f72171463b86130dc61c3c03084c90b262c0457f8b0718a6341467682550b861e3411486650ade39fa063c1150242) (q (ReplayFast.packedGroup 6 0x3ee44dd84090b162c0c4ce804510ae204437e892311da0b7c5808cd90e5605bc714883f0f99215e54780790c6a3f742e286570cda184c40dc0931eb5144614d82950a2215fa378c49f0cb917de35485f68dcb248477a898a8bef01142fb8a8e8c572cbc63445f780f23ed431a404580f2006c45a804508861a5c35480c793ae1c5c32b9075173901162fb868f00f201146f580c713d617dc34b85c70c560a7c15982c504d602a40d1462b803601e40228deb0b8e10244d380c713d627842fb8697185e1964227852d10fa1d7c2a588b51d1e2bfc5838d0519ba33b437287370c5a003c1bd80930c1218ac3db8d93026e055c16581a28dcb171c3af878d0dc618b41bdc00f01263e2a022c5f70d1e01120a7c2bf0e95011600d8079134e031c4f589e10bee1a5c22a844f116a011414f82b3058a02a4387881a808b1cac29684090d2e1d7c2a58e8f16022bfc5838e8319ba33b46fb878d126a24dc43e875f19ba264436886e30b36341469e871b0e2e195c2e385c506f6003c0498c7720be20d40a7838500890dee36880b5008a0e1441a80e10f6e04dc0ae87d907da366c1418f7911fa012437a8b7f179901161f383eb008a0cac197905911fa0dec1de45f780f2215c4eb41158a5a152c15f87371bc6161c57f8b05160e333c69e8d0519da337c3b1878d0dca1bc430085f70c061ae44458001000a05441968d25009e045425e902490b3075410f4857818e27ac4f0801b10b2215c2a588b5134e01e4204874b057e378c5838ced1101222e7f180eb110f03f45074587857e152c6f18b0719da2c0c6708aff1a0a2c0466c858691031cac38a86251a161a0472b8657032e3dbc0b381990f1a00d437186ff211121c6257859090b31aa442bc07913ae006c45a8079095a17b438a8ef68bdb01e42f58fcd001d12b631486570b8a1c545ce87190cf6035c2f484ac818f006c03c80c713ee17b422186971ed91e463168ccf034609ac01a8f248bdb17b434780c713ee01e47b645ed818e27dc00d88b5134e01e420487911bd619642e385c513ae1a5c22a887d0ebe152c626871d0c5a1c943db800f0bda024c30b871110520acc7e1815715fe341466e8d92905309ac0f582d10529206e0d187f5997a09aa3c8c0c713ee1d22334c7010152367a063c01b08ae1a5c06346518e4a0992063c07913ae006c22b86a9018d15464748a088a1b15441c385210a19189e49c8ae083df230c42881ee8b3715447eb4575922a3d1a272c37506e60cb482c43ef918a257a08acab120d221cc1c58937107e2d5a063c01b08ae22d403c86970e2e2e9c5ce40af8dc63fc204ac22d0a9e0a02042c53707aa35c203cc095151e02bc03c80c7012a006c04283ef022a067a1f7c74f1f1a1e1432980310e3e3312042c085015e006c1f78693033d0fbe042885d00f2031c04a80e30036102459483150ed6045422b844f088611540908f7b135e14b42a68e0702ae0a9401d8f0716022bfc7418d3d1a0a33741418281187a366c1f689910456416419786df078623f41bdc85114122f2a18ac7431c7d04560428693015d021603c80c7012a18d4042874f1935021600d8095018e01e40c4819f053e224463a885d015e038c2048115089211340958bbd010a152c4d78de300762bfc5818b0519ba338468b818f117604ec3a182d51b3213243ce8c430dc606bc0d9820d1a4e3b7464c86df1321045600d8095018e01e40c4819f053e18d43dc8891111231d442e80af01c6102408a854b135e19a4296858f1cba2c1468b8743062a020c178818f1b3204dc1bd43158e1a04b63b8879c822b0a7c204845305ce0b6c17680850a6e156c0a2818f149a292c68b8c531d0634141ea8c3d1b360fb473f832f05f606bc2e18abf0f5e255c6b184c3145102be03c80c7012a006c3848115025a067c54780af062a0fbc3a785750f3a1394095811712da20ac63b877505e22972272c74f033e1c2422c84e5001a026480f8c7689cb1c243a7879d1cba1394178877489cb1c2405682870fd6311218ac095018e01e43848773062a1e721f7c01b00f204b40cf829f022a031c384809501c6102442e80af07de112421b812b022e2ef40a4854b0076378c57f8b051a7a2cd468b818f00ce321c03b861718ee0b542e988190ed60a04335822b1f1d0fbe06380790e12025418a879d07de22142e2871d0ca50fbe063809500f21c2418a879d0eae006c08a812d015e14b44d7885d033e0a7c6c8854b08b23a3c57f8cdd1322239c6bb8d0f06b313944724315818e1d0a057c19f0e12114c176859b0ca2343c05787e90be6185a096c0c70e1202547b34115818e0c5431a83ef022a3dea03cc095018e01e4096874f1b1504b603c80c7012a006c09687f508ae04841ac806d0c4e2a3a036c2b7054a01b2313c4750f72217400d84551022115c265844f0a5a067c22180c7012a038c204879116022bfc5818e831a0a2abc1ea8627103624c47ce481b8ef63562313c157029e189c03682fb010e41a23fac12d00f21a4c1ac4791938214b47238593099a01b2096c095025a2a3a3c7cc6117d631a437bc93f11862582260c7731ab104b603c80c7012a006c3b98d59033e031c04a807906b2221c23a85c50ee6356414f8881111e038c00d8409029204b44e084c1089204ac08b84cb0a5e164c5828d17031e019c60d8c768983) (ReplayFast.packedGroup 6 0x51c1a480670c5a3e2a09ec0f70a5e0aec6f68b051a2e2c0c5578aff19ba132c0408421027a050c3338665030e1bec3778dc30a8e150482c83750ffa15d20c3c52f1bda2c0c67084cb1da6083c0d981af1b8631842a3903281cb102429782bb1bda2c1468b8b03133a338457f8cdd1a0a132c0a4854b10fa061c0638155213202040c780e501e2349c3a486fb0dde383a3a4ca651d3e083469586d903d11cbe42e8a8e8d8b05dc79f4187938211640c3434b887a112407b834a8b2b1a3c36285cb0d26006403c890b1bd6196400d84c10b8a16543b9872308ea369a36fc2db1f9d1b163478019121601e432c86c505ce3e32362c01900f21a3c36f8deb0b5a196430d801b08821aa4229890b089a102434982a301ee156c3b5814910fa423c3628ed7135214dc7848a4b1e0e30a46828b3519ba1ff40aa866b13221b6c50046df8032242c84546a98d1e172a34bc2db1f8d1a3e00c87428c5302044d480f70a6e156c0a28d97084229345258c531d0633646828259123206cc73f8879010917b60d181c71edd15be1b98375065e0bf463444ad8d9211ec6914495845209921f9c9d31b15031e2a1832b07d9006600c80c713a60fca247c7d10751031e0638019091e12b454789ed0d1e006c22b801900f2125415982c50bd9125600d845708aa132c06388110dfa113c29689c7088600642048ded16022c0c7418ce1155e2674492816f1d3e248c463856f010e083c106837306ea125436f832d065e0bec47f8bc514b22be400381c501d60f522b7c01b08ae271c063845509962044204844f0a5a37b4581899d02de1bf4221801900f217b42b78b8905ba333c0d18f6f038e09a400d84090032031c37e8811138e132c2968ded160626740b7856f0e9517b63148fa68adf132c4e3852d1bda2c0c4ce8923160e33b439b878d0dae3a7c57f8d05160233647418c530a922d247078ba910fe15bc7d583ed01fa0cbc042456f8296054413a8d2701fa0952256c6a9018d123e06380190add0736462848e818f006c0e68019111e110c03c8697018d073600c81cd0e910ebe38e8946864702a43878618839b22c44e3801b0bda115422784ad003201e420481cd06462a3c4f684cb075e19646f585c70eb20acc0ab85490ec23f0c57f8b03160e34f4682899d19da0a043c887010f1a3a7c3978fd510f60cbc1f6479184523e8a3acc2cb04d6068c049800f01ba09921d7c1cd0e950c8e0e6801900f211d43a58c2e839b22c400d85ed089e14b44e38455095a006403c84090e6e0afc3c88a8f13da37b45808aff1606314c66c8d05133a246443a87570ec21d644ae8c2f1bd6171c1d7832312ae13e40e685c30912198c332895b0ae639fc473853d0a8626947128b7a92bb10244ae8875857e14b46f68b0719da2bfc6828737138e1e347db86e70e021bcc2e3895702ae21d24abc26b12ad25763b087570e6e271c29682bf1bda2c0466c89191606267457f8d0518a61c6438b86570b8e17141358323075e255c27c81cd0b8612242b989a511ce256e3ac84cb138e1e2433186651cfe14f42a18e251241255e05482d103451e4600c80790f211d264e98748928f1c8c62c45ed8d2e12b603c89d700321df403c801918ea12b42f649318fae23842348c2c8bdb006463a85ed0e2e19ea3a4c079151e11d42e287491bd522c600c89dd10a301e4547879188ea1714659414f8472099205ec5c5110a2a3a022c891151d006600d801908861a5c00c8891008a2a3a00cc079003622c422b814f017a1a3c3c880791162214432c80190036115c2a589bb017a1d7c0228409151e20b445187eb050e2f7c4988590850f02a4143493195fe24b666e85651bed21463c8874882ab055419683ec8f2322c400d845700f221440a7c29f05660b1415f8791003622c40a7845690a302f43478851003202f443e875f003622c422b89bb0a96113c2968e8f15fe33744c888e7160e33b45818ce1166a341422a804500f210245478c2f0cb237ac41688a30c36171c3ec892d0dc6343c495848311c924b64dd887d0ebe1e3439b872f125a19ac6cd86db1ef124b609b81570596068c03380930152003c264820f035a3532428c019017a21f43af801b1162115c4dd854b089e14b47478aff19ba26444738b0719da0114395878d0dc6343c495848311ca36445474019817a1a3c00c47918cb21e446f54019803622c422a844f08ae02f4022807908120064428829f05660b1415f80a90eaa22ee0d18deb0b8e09aa428c0190a9626ec3af8e1715fe33746fb893512da1d2400cc4cb0a9626ec43e875f0a5a162c5808aff16062c1c6828cdd155e26746768df70b3621dc4c8893711da38ec00c88071176370c3d7829f058a358c05482f9144e068c0e087cf826e39fa00cc99111d624943798e0f1c122b2442882fd0f9e0dd400c85bc9177132c4dd8807122a41246e248b18d2e02f2445c1b115c1220628c8ade90af25b43918658907f35ec23647cd838e08a4130462999be18a466745f785ba068a05ec0bd0b9701e44eb40bd817a1d222c3c2fd06e902f60228a8f0f9a01142fb88570036115c227845500f2102444480bd0c69045611a8294817b3ee44dd874b0b0e189438d87150cae172c7b78d570be2003401d8829022a3f8c44580bd1662187a3e6c5f70036115c2a587490036115422b84cb089e))) (q (q (ReplayFast.packedGroup 6 0xfe635682da873b1aa46f0431b873a0e6c1cc8791086615a418d83f908d91aa6356894887f30fdc2d1849d05250c6e3db831b07a20fdc6f089490d5a046c00783f91bc2252435681a887f3014c14983f785b61ab416b43798f2210cc2b4837907ee0e6c00783f91a9d0fde1bc84330ad20ff47a68d2d068a0d0c00783f70f6e20ac725883e87ef0c4c1e4437988660c441e4856906221f3c01283791a5a1eac0168399073a0fdc23687b711ba1aa21bcc43306f20ff23e7c43307a11eae1a2843306f91e460b4878f8d3205ea3c3c2d31e9d1d664a48de08d6b0b6c6f045a589c227942d246a9a07a13746bf4693936a153470b468f8df60712300c1d903ae36ca2e5c75b1691168621b88b8822b05c408a45959c2e164422480ad095e0532272c3db09c9125e19584968a831a8c00c44b98bd6026430b40bd89720cac4768ae280f31c6c14c401b8e123e5200cc019017a27a454780190b4202f44f4868f0a8215d400d84550b2a021c0a784430b96055c03c8deb0b5a113c22b8e3f05ca14ac204829f0a9213242c48aff1a0a2c1c42e847502aa0fac06387b907120e1c73f905901fa06bc50b45418a82006405e86928a83006405e89e90b42053c00d84430d52055c43e868f09aa115c2a48455089e01e420486591f1a1504416829f03420b9426488a30a5616243f58aff1606329469e8d0519c22abc0438281012a366c1158f190c021392349c9e9151d197e26483748b431aa43498595803202f44f4868f0e121e7403c828b8e3a1962138c0810a6e03dc2ad82b51dae0a2c529838715d105260788f1a828f3d0c56940bd803201e400d8409017a115c227844308aa132c0a3881104e21a3c73786a9029215d40438deb0b5a27cc14f89ef05ca15240ab852b0b122bfc5818d3d19c235a47699005041a181c0eb865f1ee915d617589f282931aa41388147003202f4347801b08aa204422b84cb0886113c03c8409136a152c43e84d50cb215040438add053e27bc17281491baa055c57f81b1035e3dc469e832d1ee915061758f8c89ab1d5c3b589ef0f090ece1758ec684e3006c05e8455028e204422b84cb0886113c00c80790812269c4ed89df0a9614b42c58b01160626740b7868f0cb237ac30d85ad031607bc354887d1b861dac4f787aa828f02f400c8079028e1a3c13882e506f71e14390826484e3006c05e84570032051c34781bd056e113c29584550996110c03c8409185e196430d814f0a92162457f8d05166a337409e868f0b96006c05e844302ae115c2a48455003210244da887d0ed605544c888770cd623ac35a85e516362cea0dec2eb212103ae075822b04a9053e4f78b28828f006c05e845708aa132c221844f003201e420489a7116a276c4ef854b0a5a162c5808aff1a0a2cd466e814f05ca1d4432c8deb0c36051c2d685c7031607bc138887d19921dac0aa899110ee19ac4758a00829f006c05e8457088600644ed854b134e102422a84cb089e277c296858b15fe2cd46828b01116a01e434786591bd6186c2d685c7029e09c443e837b03de0adc0de806700f61f3c0d1437b90fa06844f7879b0c2e1dac0ab85d30cd506f600d80bd088600644ed8079116a1a3c6f585c704e221f40a789df08ae152c4d3840908aa132c227852d0b162c0432c861b031616b45818aaf19c22bfc66e8d3d160e0ecc3cf837b0eae06f43ba80b5132203f46648a1915e2245483443b3803602f4221801913b601e445a868f1bd6171c138887d029e115c2a589a708121154265844f13be14b42c58b03133a338457f8d050dc6183c1078e9f034606bc3e742719ede2f820a7c01900f2196417580a90e16280c0d140bd8d521a4c05e41498a563e842c984cd05a9039e4da8e8e817b006c20485950d52006407390ab017a10f4224814f0d1e03940a1814910a1061e1ea8ec107820e243c74149899a15240a489b510fa1dac2c88aff1a7a341466e8e31050230f41f683eb10ee075c0ec8389067a08c46a18aa8829f053c0738850829f02f4073868f00f2215c00d843d0d5221f422480f70032165407390ab0d1e16841d987570f09050e170909081cb0b3c76540bd81ca039c05e868f00f237aa072c0190b2a039c85586a90d1e01e400d84090cb2186c0c389b50a96039470b8143029e2bfc3b5892c830f01e426a8dea827b11d454740e5936a03943c340e781ce1a4c35440e7803201e4347801b0cb2186c6f589df13b6269c3548595081204f4073843d089205242a5887d0a5a051c1578e470ed62bfc69e8d05166a337471883ed0cd621dc4c8804909220cf436d8da0828f171c84c8775215e0b3c23484670afe08e43168297053203ce02c800e81cf04f400c80790d1e006c32c861b13be276c4d386a90b2a132c0a784370a5a061c15781470a9a1dac7cf8aff16062c1469e8ce11a2e38c41408271010237fc21081d701e6039c0838d27041e0d2e37d8e0e84e31dac0a382af0a9a14b47cf8aff1a7a0a0411482e104c9061e29684cb21323be416080811f3e338c75b414f881205242a5887d02860abc7e1876b15fe34f46828b3519ba36e40aa83eb0cd626442cd8877018a1b6c1384143859e053a09ec01913be276c3548595003610241a5801913be165429782bb00f21a3c00d8deb0b5a19644ed89a70d521024072843701ee3c2409e90990e16) (ReplayFast.packedGroup 6 0x1ccc3df82b313da1d8c4d3894f160e33b434d86890f1a2c0466c8e8318a6150425884bd099217d419182870bd62aa42d48443089e05440a5885512ca24e456acadf20b2318408083c28b5306a40d282dd01c600c412a8259001e08b4360810f15be215450685a8955314bc29682dd1313113c774494f93da1efc2a6801913c215044d382b31c0e16442c784c90a5a0b742278ac8922722442208c6a910b12dc7724805818a141c69a47bf8a8207e224ec13f09391aa65758fe48c2b0e1441a45a99c820f0a064c0c90d51147e116851e8ab30944139820880e301c478c455390ba263a217c7d311c507e65748a590c2a2aa45a782a70f7e006439a89b30b5215642578af315ce2dac5ba8b6d18a635e4510899d16a212ec263842f151a358c11685530a46094c0fc827e885f006466c84bb16ae131c26784af08ae2bc42918d631b0e2b542178885100a257c4898988900b148c49b894f100a1eba442c0ab117205341c0838310ba0ca418988850ab6055c1f64805900a16bc62381b307b92d4600c861514b22aa44d98b4f054e1efc2ac84af15e62b9c5b58cd90b52115c174869b16a12d5e42a853715e12d4600c8735136602a40d581a916a20024016811b1f96215429b848b15e12d463448f6e95e7115c37187010dfa0ba40548abf835625f60d480f3844e0894066802d01e51efe00c87351366301c66e8ced0f1a1c0437386fd15e5156652c86150b522aa45a78019054e26cc22b85590dc61c0437386fd05d202a457981ab035234f4344813705d22afc7b78283005a21622acc0190e6a0a9c4d98ae716d62dd45b68cd91af226742ac87b91b9e230c4278535124224944af88b911d623b43df897d0c4e221431a83dd02ae0924140455999b2314c00c8b510ab22d5c49088ed117221744c78e091272358c29a81bf15e2096432383dc96af23147ef8e0896a3336400c8a8d0f5e24dc4af88c50d7223ac4c4cfdf131115662ac85531ac614d4463896312fa24825a7c45705c6006434d868916612d360d481a701263932598cf5d1c9a024c0b381a8963721cc7044af19b9e25947a5896695bb26cc5b58b6919b233744b38e3b13212b1e42e8c6a9553115c7cc461588ae1d8c36e89dd18d516a655482e914b2115c30a88e90b51185655482e908ae16a455482e90fb2296422b89b3158e1b8c37386fd015206a40d58af1054e2bcc66e8add02da22940b280310c292bce1748457015206ac07181a9196a2fbc54180190e661a247748f6f10aa14dc0088967095a0962578c6fd1c9a01743344ac794b226cc55482e908ae00645638b6915ce2b2634d86890bea2b22574c45719692b9e15387350f192b7643c906e95933d740d481191edd2b1e66e8a5913662aa4174845700322ac455f899110f205b42fa81a8957f0ba422b853b0ab605b44488b71080603445be4ab18d120062554ca5908ae006438082ad152e269c4f389dd0e661d8c3c68b690d12337447488b910ba41bc4484a9788ae22fa546c84f107a1eba537c2e909da16aa28fc51f04a9296622b8fe894af055c4d04a29889a22fa2d4c9dd0b51287e0b581a8943305ac7b7816703963f2a50bcc611f09280e6838282938f119c25189fc935b1dd414c46eb93063aa22eac6eb0baa23ac57949a580960f0a4c3c70d13d222c44c1c7150f49260670982a504a525764f1895b8e8a3a924a3c7431e19249e1528926925b278c3a78ea4924f09ec69f8cba916327a43d348a38e8e099243fc12104c921ee3c08573053121d64e88d8a90af043c777485192da249c4b7483f82d60a62416cfdb1c9a0464414482b8d4e00621d2c38707491f3e46c896a8f6b141c0628c5c8f57047c13247918a92055c140478f92ca31e45fb469b8d4e1a6c00c478795162c1a36ec7630ec231d235ac9d513e51aa641386231f220e5a27bc9cd1c2d13864e68fc2893b04e469344399a26391a1bcc37900321aac356870a86f31a8c34f870a86372eb474183c0847f1c9c4b741f590da21ac0bd417589c21dd40ba81f5087e138416d85690f1e0a6a0bac4e105b615a44a485a7093a05d4004877503e208641bc417583ea10fc27081750d3236620bac4e105b615a44a485a7093a07d421c831b02ea003411f81f119b505d624e800f02ea07ac14c84f70e8a120c78e45138eea0a6a270c1f50d5a10fa268c05f03e10fe625487f10cb90eae60b896a873b0b6c6cc8298863727940fa843f0ad20c6c27083f90b4d0c6e0fa843f07f20c6c2b4839d0efe0e8e1218298873b07d434c843e86f31d143d0431b83ea1e3c21f41f58ad20c6c35681f486a723644b4434d99aa369c3f4890886331e0c6d342158bd6003a0fac56902d20b5c2d182150526134427484dd05ae05a42b481f50a260ff41a181f083eb05a40fa8053035108562b482d71bc227942d1816906320de410a8405105e0e7427d849d069a0eac3c3800d03e90d3624e816908d20e8c27b8b7c842b0de42b482d70632168c0b4849b069a0d4c3da839d03ea13ec10a81a8873b036c36e43798ad20b5c2d1816907fa3d3424d87ed06a60d3602f8292863315a4219879106f20c641fe8f4d0fda0c6c35682d70b46126c1a9805503510c6e4a486b4863310cc2b4839d063615a4219839907361e4416b8de112920c64202869511390c661a68319001e046c1e8439d873a)) (q (ReplayFast.packedGroup 6 0x22d43df801905ba17d435481a31c9a1b4e2f58dae8d530b7409b81931ede1f346c645ed8dc61c0437e866905ba16a605485eb211239342f643219ede068a019c0190d121efc01082b303c2274c2a684f7160e33b457f8cdd1a7a2c047418c530ec615044d3801900660ccc190813702c2059c6c682831c9a3f643808f2b03b21e3432086430e5a14064028b49078214042928ade86671d8c3df854d0566006439a8ae70a56040c28f87010de61b9c12c825504562d2435c8e0f1576297c72083c30776214c4208bc9141221e41cb43218a82006419082dd15910c8601987bf00420acc0f089d30a9a13dc5838ced160633845808e830ec6132c2a089a700321c043c6869b0c82190c396832104e7027c1394321834a09f67348e4c84e7019c0498dff110a083c0078b49016a37c417d81b507860efc27f8ade806715043df8021056607844e9854d09ee2c1c6768b0319c21d8c26589a7006609cc08f81a7034a0f441e682dd00ce00a4380820f0f1a1a6c0d6872b0126099c06d800e84e71d8c4d3801915ce1c0437e85f5034a043c08d800f0bd619a2019c1e10a821efc01082b313a6153427b8b0719da2bfc6828d3d0ec6269c00c813702da3dbc6c68283002208a40198ae704561c0437986e71f921ae44398a0f00920fb2019cf6f02360f4475d803305ba099c3808e5083c31efc2a081e10a5a09cc3df81e10a3a14a4297802113ee006439984cb134e0acc13e87010f1a2dd45b68e151a26267470b854515be28341908e25124a24843fe8fc486431adc6ff81db00f63f4213ec5410f7e078400c86891551078600c87330f7e00842658541134e0acc2c98b0116062c1c6298cd9155e33b46e781e112c62594462883d10aa113c13e878d0d12191438086e71dd20b7412a8259169208b42568c691c4a007c00a833306d909f62a08019134e1efc15980210996164c5808cd90e6607844b2885504e7113c36e88b883c3006439987bf056600844d384cb0b262c0466c8dcf160626745578ce11d0627dc2a081e10eba1b7413e832112ce09cc08288c516922fac35c85a918d224fc3fe850912460f043f2810101de0dcc0378a0e8b53231435c8a5f118e209449d83c11c4a040c0808fd286630dcc1b7807b061909ce4d385410f7e008415980190e66078436e827d06421d843ae89f70bea09ca190c321003109ce00c84cb0b262c0466c8dcf160626745578aff1a0a3a0c6298967118a231c5a48beb154216a4712893f0a8a20844128331121e09cc1958443117109ce57183e704e6110c0b686a88663248c24983308b532a84265853f1276142463487fd12461f8c3f2833187ce0dcc1b7816d002e0c3457483c084fb1e240f0c0190e661efc1598021134e132c2c98b0719da2c0466c8aff1a7a314c4fb85410f1a1a6c34487010de61b9c2fa85a912ce246c48881e104fa142c35c8e251492151456d828306620cac05f815a84fb09f413f81370a92110c354c1a9034a0b74071825483c32c0c5578aff1a7a132c35c8a350d52389424881e106e60dbc00b80888d53118c29f850b1612010c14045a98032191441e8855089e3ba416e8255045a030e5a48beb127d00862a089a70f7e0acc00c89e113da1ccc2a68763129e2c0457f8b03160e3a0c66c8d3d1a0a33745578ced0f1a1a6c34480211b1a0a0c36980c30aa624dc49c85a9089e1aa44b388b910ba22441f583ed018a0cbc1ca8abd15191aa649b86d30d7e2d245758b5b0e0e13240ec81ff0c4e234423c8c6906da1f841ba45a980321ccc42a89670d7e2d4435445538032263c4b2885d06432154082c44f1171030e36987630f7e1534294851d15521bd40ec8d630c4e2f3c66640218032278439987bf056627b43b189a7129e2c1c676869b0f1a1a2457f8cdd1a7a15342a08137004214bc294851d0a5a2aa408f844f0dea1ba40d2809f0126003c05a80c30c4e34e40ec827e8187154c45c4021934e1efc15989ed0ec600644f08733129e2c1c676878d15fe34f45808cd91d06150457986f50dd22d4422789a70f7e0acc4f6876300322784399894f160e33b43c68af30dd21bd42d4869b0dc61a245818aaf15fe33745808cd918e215342a081050042213c45c885d1122263c4c88151029637e43ee87e50d720dbc1b98017141d00863998d0d161a008400180c30c921f242e040219a1a2c345768b2b0d7229244b289370c4619242d687c90c3217046fc806700020084190815a820b269c4f089ed129e2c047418cd915fe34f457987bf05661d8c00c8733160e33b43c686f50dd22d442d481370d121a6c5818aaf0a9a150407180b70c8a3d740d2896512ce0bcc033893916921ae469c8b991482292413f810503b2075c00e8adf02b60db41ba88d1065e204a5a8c7630f7e153400c8733056621544b2896712722d2435c8bc115022d3c081810101de08c450781d704fd2d3e6d18c6511a92bce09b801913c21ccc3df82b313da1d8c4d3894f160e33b434d86890f1a2c0466c8c711d06314c2a085f506460a1c2d685eb15e606a40d282dd01c600c412a8259001e08ac360810f10aa25941e18649126e33047204af38a8200644f0873313da269c4a7869b064616b42fa81370d122c0466c8c711d06110c2278151029621544b2893715d20f0c32482fb1d712ba607181030bed16a609b801913c2) (ReplayFast.packedGroup 6 0xb044108137003224c4488c0fb0691098601985ed0ee21c2c384891108521b8c00580090032217463a88910c6a1ee42e4861300ce304c04f8029082a133c4cf89a9140e28d4160854b1c2e2c0c5828ce11a2e083c10682211d921d1c75b82611aae05f411c4a35882a1dc4008800b0012006448587851d921c5c38d82b501f2355c09b817d031e292c5278d0519c208340ea82970a7639fc5144a079352133c20a87b90dc6004400c879b0f2e281c16d82e70ab605143eb88bf0e7e2304226885520ba14dc4b34a07853e26a426784150ee2002c004854b1c2e2c0c5828ce11a2e083c1068221059e05f450342218a9603e429781b3031e37140a0813b0441267e26784150ee2006455589df0e8a0a7c3eb88c1133e26d42a58e1716062c14670899d1a2e083c106892111d623b451a82cf01f206cc0c781411b9928d6005800902fa0bc4503cb471aad267e3b8800b00120b6c0be8e8712d900ce00c80330c6a172430986a3013d1f3e4f087ce929f1efc2a481fa806715040198dae922300d401386128067008404f816b0c2617243db88b9151e00cc22a46dd8b9218bc3db4429804a00c430940a3887a22e2010c01908521a8c2f688890852028c3098031006e00843888cdf0dba06ac635821b03c20e0a36ec4290042028c30980310bda22243888cdf0dba1152010c0a30c2617b44448429006e002c010877f0efa1efc488854d03f61152010c0a30c2617b44448429006e002c341867b02da05ac3df85491222102422a802103f624041d7491198d607844948dde8853028c3098031006a00dc2d688890bda1c2438587710d0619ec30d87170e4a213c266842902d60aac48881ab0f3631aa488c0190812113c0cc82610f0a040c43844298e161c24444884f099a002c0048019058210a40408911083205f43b080f91172112454788718032277c457873f10aa2c0463886488853222442782c1099a002c004842910e205f4488c43d1f1121c6444884f026e00640bd876108322442214c889109e0b04266813708520062051c8890bda002c00c80670146304c04f8027004a150438484cf0ee21a0c33d81370e2e1c9442782c1085310a44388761122303e40c78d17160a2a3c457c9a7133e277a438c429026e0064547879b13be276c1308e0701f23792427c90b151d20864ef8a8e8ec30b3c1304707934e2a3a36ec1e1151d17b630b802b0c2112564ce8b028667274c1f0413d83c21efc159813d16ea35e45108d130bda12542c8858f096212f42a080110f9214ac3b0844f02360a0419983cd1c260e1468a449583c210240fd84950f7d17b609e8b751a2607ec0f087bf056613242c88409092b104c63f413d83c21efc60a80190d461b740f087bf056607ec2f684c9092a1bfc371809f0c32172409e449580321efc159884f1606338457f8d3d00220024573878d0d461a6c72686410c86027c4098495026e069422181510296349c52d8a7d1c1e076c13f88af0415125657f8d3d16023a0c159849505011b763df82b303c217b457f8d3d0012006435185f50dba2b9c3c685f70e5604dc72f87068f9b07841f045ed803217b460a859109921f320fdc1e10f7e0acc4dd81fb1a7a2bfc41084c9182a1642410c7bf056607844dd876303f634f457f8b690bda00643e6c6a3038e002c0048ccf1c9a0b74705878d0dc6305443882268bdb00643518c1510261406295858e83f71d8c3df89bb03c20acc00c85ed05061a8c60a88130f9a040c39a852b0b1e2c045838c5319da096457386e303f614023e6c0190f7e17b46c686a30452002472687cd00321efc159801113761d8c2f68d8d05061a8c410844303c2204c60a84c91e56075c2c88b0115fe2c1c7418d0519da213c35c8805141e0f941f580b9065e21cc24a88531ae1208600c87bf056626ec3b185ed0d46002472681e10d361a2404f8c15001606947ec816d0992164457f8b071a0a33b4410884f8e5a1bd43c648218f7e3cac6c68805158e0faa409c44f117d1f360e382dd04bd1c1e0048e4d038e0b7413045ed8bda1c1a3e4c1c70012393416e8e428ec304dc008800b0a56146c6c3849d199e113c08d81a48e0f04dc3b187bf137600240f082b300321a8c34d85f5182a17dc36e8ae716ea344c27b870f0a011b7637181e10a0117de72685f68a0300642fa869b0a0117b63df82b3137613240f0869b182a16445838ced0dba07843df84c90d360acc4dd8c150b222c0c6708b0719da1d8c13f82290ec61efc4dd80090566006435185ed15ce1e341058e4d0e563eea36ec1370ec61efc4dd801100120acc00c804303b61a8c04f85ed15ce1e34726872d034a1ae422186a98296283a2f6c0190d46027c37185018c321724610433387a20c74612427d83b2076c56c8d3680671efc01984130812315445c4273823e0f320f0cab10f7e00cc2098891140d00ce2a089a70f7e0acc00c8021099607844e9854d0ec613dc5808aff16062c1c6298e831a7a33746708aaf19da00cc221844f06662ac42f6878d0e561cb434d86410c861aa4139827d033e14046c6827f0086052c0ed86b9141e0bec03d9097077d140615987630a9a13dc5838ced0f1a1cac5818ce115fe34f45808e83099608a424a826f1f76082a24ac2b305063cac0ec850084fb1efc13e8137032612546c6427d8346067413e46a98d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe600c80f9020a18d42e480210cea224463a85e90022098c39f803300720c743eb88c1063e242c514431f882a020415a852f135e13246d28b01160a314c66c8d1704aa258c0c7850b028204ec6fe4039804217a40828c75112218d433a8263006600e44f487091b0a0a2622c88be807300842f4810518ea224431a867504c614dc0058019026200cc040873f056a03e42e486790022133c144890b1b0a0b6c34b860d0e3600e414c831f1d410a2642a8537082a1cfc07c80e712222c040a0813b18a63a0c69382551d8241f201cc61900721b8c0d6907304b100ce08286350b92002c00c8c13062e3b0c144813100650a26224814d0fae120c4704263803203e42e4800b00122aac4ef82db188a352445f860d0e12098c22483170262073e3eb803911ba073a131c2b50a9613344da8591160a345c581899d19c21b8c0088c1b08b208340c7831d008604ec3eb8347118223ac490422f8e8a1e720bec8c119ed04164278771020a098c01085e910420044005800900320a2452e86190b5a172401a80310f6e20643178681026e05f43bc82d50c1205ec3958719044e087c65b87a501f214bc15d8419095e07544d389db13d222bc2a58b0115fe2c0c6298cd91a0a09546e783f1117220d4224838509e602f41f583e508de21e45698a09045e361a1f8c8af16023a0c297801910aa3afc4388e950466408c311417d8ee218bc3408821003205f484482e10a5e1cfc2d08855084a22e41f88a8f106a269c4ed89351c0e1d8666589648693285458042898ee2041413180210bd22084005800900320b0414488b9151e10242248437134e276c4f48d8f0102152c70b8b051a2e0d240be81450d02063c31787250e2e038c07c87b70b920984013826686930b042a58e17160a345c04083490c32172401a80310f6e182431780f921290d26160854b1c2e2c1468b8b03133a2c0466c8c7118a602040088027004a182407c852f0e7e095412c818f1b9e02fc83b81410692186c5078c990c922fcc3fe8a8c8c131d1c11c87608693063c31e9077028204ec39287171bce1d84586852f20021702144c10505821dc413180210bd22084008800b0012006442a852d084a03ec51a80671826009c01284c90c120d2414486810c5e1c9438b87b70ec21e743dc873f115e269c4f48b0118a63a0c66c8255078240040628507046617045888a7a8693006407d84250a5a21541608a4113820d247cf8145027204fc580863b18c23a0c66c896515760f044128509072d29063b889e9183229043ce4609803203ec212852d10aa0b043b88a4915521a0409b817d1dae244452689e918a63a0c638879d0c120f02554c4c9003203ec212852d10aa0b0430d87170f3a269c4f4859306922c045818139027e31c46708a0f0c9237fc39c86b89493132400c80fb084a0b043b882890d02186c39287170ec221c43ce4289884a0b043b88019026e19bc488828913d21e7251ac105003203ec01085e9104221543b88263002218642e487b70c5e1a0451a817b05121e7477c89db0e7e2922144c7710d0205ec00c80fb10aa1cac3a387191492276c6be82890f492926212852d0582152c4d78de3214a2c040348c531d06095476090031bf928d63b8862f0d02002c004817d146a1e743d28a4185e21d1a51ac7710c5e1a0409b801901f6109416089a713b6363c2a68591160a345c21080a28c131cac3a386490a3e0322082c263004217a441085d30022002404f86190b5a172401a87b70c5e1dc43408d0b146a041430a86091215185617590888c1318bc68582ab0ee21a040b68549146a269c206852d0b1e2c0457f8b071a0a22e4741801910aa27a44ed87710c5e1a040b68455033207bc3cf86090e3218541e04a3598d606643d243af8e460ebc2528908940f102416084cd138214b42c98b051a2e2c0c4ce8b011d0611641ea8389028a40340c787c100d2318c1854931803203ec204820b041e00f4040843d07aa0e248068c610f8224c24d2c429214d098e38587090042183437188210ba60044004801911722a3c20489a712161e6c6c789db04c6113c22184550a5a152c2c58b0115fe2c0c5838e831a0a33844ce8e9f0c1210a415b82ab133f39340b581a28c13006407180ef034604dc0b58e7f10f221cc3d78ad3141e075c037804e88533a7c42a8da307aa0f0476083c3201a0e243fe83690f5e07741064263951e276c3858d8f1216269c45c84090e120084304860d0dc617a4410801100320b04131843d0892152c07d88550a5a16445808b031d0626741ea83c1078640341c487c1085201a46308931954231a418588e91e7510a63858d8f12160b044d389db0a9616445828d1716063384296801901f61e6c3b886e309a642940c7866f028a1aba131ca8f12160b043ca89db1b1e1e6c45c84090ee21b8c4108009183610a4071802d09a631241a481370d021c9413144d392160b046c780190a5e1cfc4578b0116062c146298ce11a2e0954106818f045209bc0ea8137052910a61608a8f134e22e4204800b0012006413087b70c5e1a0409b8911086e05f42a58e1716062c146708d17041e063c0d680f909a5098601982f7063a03ec42a852d134a164a019c0390fae121c4704021801617b4010842900661c24385877104c236bc33d862f0f6e213c2e4861300ce304c04f8029186a) (q (ReplayFast.packedGroup 6 0xb040408c450f3a1e944d7872b0e8e164407c852f05e22c0457f8b03160a314c66e8ce1133a345c12a82590292063c18f81411932349c53e8bbf04663acc23186ef0e91013e2d0844d0992113c1608409004200643838a8f13be276c4f4854b0b222c045818b05160e33646708d170c52174c2f5800f016a02043b886311d4e41dc3408dff009e063c06a86430c8a03e407a87471a4e1ca4707893507dd18a6204844d0992113c16085a10e0e2a3c4ed854b0b222c1468b8b0319c2020401080190ee236bc79e867b01b2063c38b800f01c603e40288eb70c2d182601080190f6217a43b88daf0ba219ec06c88a70c2517264f68a8e8b43150422743ad8622429a010c02100660eb42a0811a89e722442d043ad804200cc00c83ad0d46113a1d6cf77117109c633a867904e104162648592804300cc09280210a82041218ec52511010c5e266859084e30a54251829883f30a5414c81cf894607c2082c009013e0b2c4cf4021824a00cc010800b00121efc0e789bb0ec6153409e8c13020a393422a81f90349028e44880a2839f00cc00c86a3024a073c0058033001239347ec87cd08a9073e0198125004217a4005800900320f840f089ed18261a8c726845518de429c01b907e809f075c037832d02a2013a092c033004217a4082809f024a09c43df82f3039e110c18b845484e30c7463a8271151d0c76082809f02d612b42958033024a0ae400c810313760eb445f8443063a3a3c3c38cfa863b041404f80210bd205ac18e8619006604941d68711095a26ec29586e30572006408187350022102422184551d1e152c2648b0115fe2c0c5838c531d0634145578ced04aa1e343ad85cb1c1e1ae45228a81081e2154429884118421cbc46c8c690fae39fc19782f7017e0564037836c875b041404f816b004217a418e8619024a0eb401944ad88ae0b5c0d44483899a14ac15c81030e6a10347478b0116062c1c6298e83133a33b412a82590f1a06c43ad85cb0d722f04540840f10a6210446b8dbb1241103e8018ebf04650eb64d386e30572006408187350e2227844f589290a6e21541d688910c6a3a3c3dc8350875b006442a85370efe05ac15c809f02061cd400586810c5e1c943db87b906a23a3c221850f034a0eb401784c91bbd0eb629b8e8f1b4a163420f853b19ad0d4615c8b01160e314c66c8ced19f609644b3878d0b962f04759431d8b9218d43db877f0c5e1a02138c033024a041404f80210bd231d44f68fa70e221b7430c4125820a027c00c810300661cd401085e900220024092852b057e09c4204844308aa0d4418e816b19be0b44018802f005a18641918c330dc627342c9877f16022bfc5818b0718a63a0c66c8d0519da095412c878d04520a5414c81d503da0864207887b075a274c42a8e4f12cd103e29d899d139a1d6c2bf80bd095a13f4490892511d226144038e1b1cfe210405f8d32875b1dfc63a83af1a150c76082827108aa110c0198317929e1f32138c033020a027c01085e9001605f40e781f9034a00c401786190436377c0f08c6b18ea253c44841f98cf222e20e7c009035206ac33c816d005e31ac0f090a682fb05ac6eb412583f2115c1748a1e820b150401940398b962f045a740338042002c00c810518ea224431a86750f72172413180390ab605f41548145024a0c5c761831d081e04c40e7873f006618a43b48270839f277c3a281ce863b04940be80390016041431a85c904c6008433a831d15560bc472c431d820a18d418e85c900421f5c44888830cea1ee40058263007231d42ad817d024a0c5c761801901f2051415488e1006611a40408415099e0eb41e4818f089a345c5828da4862f006407c814505522174008800b00ce304c01480250c1a10540c78a4b1a0a39fc1e888b5089a0bc43d24125820a224401c817d028a002c31a85c904c60aa463a855b0f72008433a885d002200640928c13005200943068415062e03ec73f824708410c5e1e888b504c31d1c3ce4125820a224401c817d028a002c31a85c904c60aa463a855b10ba186476186e304c21e6c1738d49099a26d42c88aff16062c14682899d1a2e0fac1f68385024a0c5c18e83ce862f21741f683eb0b921ee40088e7f07160c5c24141258b921ee4071802f024a10841c584839dfa249446087d684c3041431a85c90c321b8c761800b04c600e40be82a9112231d42ad80210cea17a4008800900322aac76489a9121622d46c7841904c21644071802f024a2c04581852d1d0633844ce89a482fb008408286790012027c0be82e51c9a068a0bec1050c6a172404f86190dc63b0c01c800b04c6008433c8675112231d42f48019054205f43cd879705de204c266840d136a14ac073810316022c0c7418ce1133a120c45f819f039f073c3e989708907004400480190852115418b89a482fb006455581a3035226a439f811b005e115c7d0853710aa05f201cc00b020a18d42e48263004219e433a889118ea002400c8039013e27bc7618aab034606a44d48e4d023600bc22b82b70e7e14dc42a80e702fb05f43eb40398016041431a85c904c6008433a889118ea17a40088009003200e41678aab1d92269c48589e9116a363c160854b083216445808b031d0633844ce83f10dc6183413080e3005e049429689a487e30b3c1a3c7470f3d098e52e870b0c31) (ReplayFast.packedGroup 6 0x33644b284db0206095401c8ebf07aa24fc6a2840e807314b44d3840b0992164c5808c530032040c67d873310aa33644b38e8313ee00e40b844db801a0b2c0e7c115039e0e7a01cc10319f600e2089c00d03c2269c00c845713ce27ac4ee82d7044205fc0d38113019e324c0e7859881d303a4226c02103c21b144488d31004217ac007889103c21824214c1e10efd0d7e1e0804b0b2503a601081e10d8a0b64006854101d2115c16282bf015217da16cc1e1012e008400c82d9116a150440d81a5035204cc16542d980421b4c0074221815205f20bfce4d1c3105c600c873303c2269c20581030a6e044c4f584c91b4a2c046298e8319b209544b3840f16662d3a089c53702061ccc2058701099e1e345b58b7516da314c7418e15133a170c21440e9853e06a459882b90151025e0278fad009e22fc00c80971216078435182d71de5025e02788bf003203a40b8804f012e22e4074817f117e152c4d384130b2a2c0c089806715fe34145808cd918a6217401080190e16277c0a38617001a02d433a86790c52088439f852f00ce152c209807700d603e46938c6104aa096453e8abb035a0b6416a8145045a0fac7a1839485b308a48448cb704660a6427e857e82ff0a7c6a58ee90e160aec133411381d2013c010817f0e16051c089822185d63ba20a3c00f14ba0a12089c04f117e05fc4ef80971172152c07489a7082616545828d171602314c00c80b5028e038c08980d3019a033c0c7852f0e7e05040a2825504b2366416a8d57052a0a6413881d50afe02f47004147917e277c38580190ee218c431480f90a5e1cfc0c78255026e05141148d5705aa051c070417f809e22fc074844c82e307840bf40e9809e025c45c854b082622fc4d38021044205c470b8aff01d22c0a0b8c06701023dbc0d2810f001e39a40b84221853e0adc1608b3081d3341442e80970996152c209804f117e269c010801919c22abc074822103c2352c3808ef31c2e0b2c583873519da168405a800f103639a2110c0211ede18d43dc804f117e217404b84cb0a96104c00c89df18160adc2978de30e7e2c046298cd902e202d408782d90c6637fc1958e29107a2b4c07f8f1a82e33dbc007881b06bd03a631a87b910ba025c265854b0826013c45f89a70042006416080e91c2e2c045828c531a2e15044ef8171001e05dc26d82c101f214bc39f8221031e02fc12a4171809e22fc4d380970a9615044ef84130582385c5828d171602314c00c86350f72217407484cb016a05c426d82218e7e0b0407c818f028214bc0a4825903660884507820d0dde1ae226dc2cf0d5e099a04bc04f117e269c010801913d627a44f08d4b0826152c0f0873309b613242c88aff16062c1c6828ce1155e33b404b85eb001e05c445c885d0d4602d4779810f0596069403385a10dea1ba4319832d065632646e682068c670f9c1b683851cc116863c6820f041a1d6c64c832d00860fb204bc04f117e27ac20989a713d2352c2a584db099216445838ced15fe34145808c530032278439981e10042025c371878d0efe1a8c3ad8e5302d63bcc42e8d57059618c4297800f103600ec0d280e304aa096464c80c5017e0faa04bc04f117e27a400c81e10c2e184474e80190faa1dfc351881b02d63bcc0cd809689b7013c45f89e9089b078400c817f8d46060204bcd5701be0f1a027c02100321024227844d009e025c38785c90a9605fc42e8635111222d43dc85a101ea0abc0a284db0bd619d40078c4518321e7405a89af05c21cac07c852f1bc62c0457f8b0519b2341468b83eb07da063c7a1807715a5136e38786110fa239b46bb84db0cb905fe04b804f00422a3c4f481e102fe17ac007877f0c1318c4753417f804205fc00781711a61172663a85c8812f025c2d08c7513b62a3a1d0c1771b7d0e7e0b88c26812f113c00c86a3012d051e14c839f04e215fa04bc44d136a132c027844f0812008400c870b028e2a3c31780f9057622bc5828d17074218242f580970c2d18263b8870b001e18c483b8681031e035c06680670c321f541e743a1889a1824410804f0c5e14bc227801901f21cfc15d84cb151e10244578b0118a609645828d1719b21c2c01087b7063e17ac00780b5074218cc83b8835031e24d403b806b132518be385862985c2099a18fce9d0031099e3b88346828f013c45a8147040b0b847644147889e013c38588b501ea051431a87b91112217422689b50a961024010801901f20aec2ca8b0115fe2c1466c8d051a2e063c1f583ed00ce01dc30b85eb188a003c297873f016a051a07acd9905aa1e92027c44d089e1024010801901020b0426485a1009e217463a8635111222d42a587b904ce03d407c82050b2203a457f8b03160a366466e8d17031e04dc6ab831f0dc61c2467080f9031e04ec107820d07de18a218fc7170f3908164d789b5040903d63dc8ec9059e03a44d789b511b21d4c4b840e9828a152c26482c10102164457f8b03160a341466e8d171b360fac1f6818f065a0cbc32180f501d218fc6938ad317960e444128d87131e262c3b488fd1c1e1bec46681b915dd099e3dc854b10ba13241608081081217ac33a800f016a0c7c3718709136a385c57f8b03160a33746708d17041e08340d683ef0c521d1c624823b04cd18a607c8c990282063a1f7c8eb0db2264218fc54b0992))) (q (ReplayFast.packedGroup 6 0x163c2c88fff09fe11c456f499f8fc2075c0ec8c6114ea264e4018c68911706cc44549078e1204b2012c6ad0d561a941b287430e12275c012861712c6308a012cc2b004a0854326860b120d0856329861101a6085240bcaf9172e205a483c7711aad1f163848bbd0a7317ac30b86110ee230ac3268d568a3b0fb41f58a0f0fbe0124283827a876b278c09640f181f20a8c000886d083a156c0a289b90a56391c5808aff160a3a0c6828d1707d60fb40c7838b071200fc45782d915a5000600082a305522aa2001c3650c51000635680f1000201d452e400181e21f144dc86a510da10742ad8145076a000c0c78a4b1a2e2c142c7852d0001000e35280f10d5a1d4448340018a3a14a44dc800310da156c69e8d0519ba0fac1f685390b222c1467f800114fa361c2488951846209ea000c00300022a9c55c83950f5a20943c7898f13161da42498d63067a2f3c40688fc8a73000c000848d1ac6361c5e78aa715720e543d68825067a263c4c584cb0ed223f21dac001083a05141da8755031d0ed65258d1714a634145828bb507d60fb42c8858f091a11c427f8d871a5e2a9c57d8539076a22cc3f08363067903c63e289b90d4a0d9435580030d5a21b420e855b028a03c44a8899f1326063c5258d1714a634145828bb507d60fb42c8858f1f4222cc24684710a36207c6db4a3595720e524c9c6ad0d4a25441b286ab0e9e264a4cfc74f01e200044cf8993031d267e5258d171a0a2c141f685910b1e1f84246836308e2146c6d8833c932701dc03a8c2313ae298c4b1c7711ba1254607887c513721a941b286ab00060044356886d083a156c0a2852f1c0e2c0457f8b0518a63a0c6828cdd1a2e33fc1f5818f00ea005c00a8379049e0964283873d12a222b40a383c3022e2f8a4a8c8b30f1e212c4a88395131e2adc3b48aec8f8b1ab43e282ed06f21a941b287288b4b0ca4355832f0b491f165248a3501e21ab44b189f11292269c436841d0ab6051403a87d3035e063c5258a4f14a6341466e8ce1155e26745da83eb07da1f144c9899f0fca262c2848e2a949328d407886ad12c627c44d386a506ca0004436841d0ab605143fb8801158e1d0c3468a4905d92b1e356896313e220043fb8a3501e2269c355800110da10742ad81450e16292603a87d3035e063c5258a4f1a0a337467083eb122e0fb251ac6ad0d4a0d94355886d083a156c0a282e70ea228d41f68ad114a6099c3858075149128d635683650d4a1d44436841d0ab605145548075146a0fac5688a5314912aa63568a5d86ca0de43144a358d5a0d9435289631292287c3a889f1134e21b420e855b028a01d43e98a3511662edc52a8a49831e291607189d6946b1d444eb88010fc201d4000886d083a038c095818f0716292c5278a0919ba338470781b7122d287e3a8884b142b04ac4eb4917933e203419e8aa515f22bac41286fb1316245c107496386ca1ab44b189a585ce3b224b1c3650d5a1a9479980750d5621b420e855b028a03c40c78a4b149e294c6828cdd176a0fac1f68963133a2abc67081af10da156c4d887d30f8a26c40d7899f10da264c3f087e51322262c3ab89350a1238ac3a7879d12d61b8c460891c8f8b200445987c50f8e27fa3e9c8eb0fa5264e0d7899f000600044c9880d099e22cc1078375103e1bec180499f891a12441034993867a2a9457c8aeb07221bec7df8ad892c71ab43b88520929f081c10786fb1c21252e24288e28eab03e43aa890781c623861b289d691bb27643a1801a8c5718ac31048af9bce28b4046462d9bd619642e3862d001d229e3a789d69103006440088b310863db22a2c53f0a8a361a43dcfff120e3fda438c73d169120d625d84c715bd20c604180691ab616fa411c2091f7e075c70947e783ae0a0a3efc3eb07da0e5455b8b8306762e023ebc019106e210c436855b13561f7c70887d68fbf2f746048b491b762a844c58309129624e471e84bb123d1f5e2ad8d79144209ec1f5822d1b691f4e3b481db13223c8c14147cda00238322d2c4451dbd0d5e3a789490b4a0d5a3dac70b0e511e3e41b885f11651d265f98e0e8e531dc428a46dd8e161452357c30d0d332a8c3d7468d8ee21e7a217cdff16910f3e38489f121190d5e21783cf06ad18fe683827a8a431d0c76d40f981c603e4290836517c518ce176844509d2168c01d80190d561c2c0568225094607ca304c8e90fcd14563a1879e88670f941f6882307290f3e3a7894912e225b428a846d090a0f441e784328b4b25b41ab83cf97aa20c21abc9490e9e25b44b883cd079e0d5c222446b8a4614d456f442f88ce3604219846b0e9e25242d283d1085e25c22d0c51b0a4e2b7a2ccc7df008231422cac837213d15e62188d028933274424c455991b224aa290c0f90d5a006226dc4310af112b65d3868089070fb41f5832b065a1ed4858902704f511360d986fb0ab110a6447843718d50e9e26584c90e190d9634c868d00310b664238364848304745eb417180321a8c34485f502d612b2089c9390a421e3c76040e98efe18c4120868101c2220c1d340398a8210a401081e10d8a113416c80970816269c00c80e9022605c426484db0072040c29589e113a6164c3808b010906314c67d41718d8a255c054817d01a622d43404039822614b400c88550e66102c0f089a70992164c5808c531d06) (q (ReplayFast.packedGroup 6 0x1d3c0c789d71496293c72e8d3d19c2169413d4107906a31a442388b3176e295470a8d79020e063a184c10b01060e2c1c381450ab621b401281e700021074630883506720d941844339941e31844d887d314ea31a4476884711661ae45d786fb03910c26085808307160e1c352802513621ab4436841d0f521f94184884b067222cc67f8bd8861320d45f589b110da156c1848cdd071f24f44c543098e9e2bfc5e8831712462524371812c8217020c1c5838703ce00944d8800110da10742ad814507da2b446828acf14a62eac602810b1166212c1db8847031e01a46308beb18d224f4128c8e91315042e4368145083a156c1f68ad1152a2b3401289b10fa6000440587f710022be46348b1918c201a40eb8e2f0bbe2872041c1450ab621b401289b10fa6079c1c286a500021ab420e8251071e042c033808300d202046308a0f088a2c841848acb159a2b446828acf14423364670899d152a2eac602836508e21784611839307921fdc40088ad0c2631a440c88251aea262c26e88ed121e258423582e704790f264d888b30f1e210c3048c68872711c42228c610ab621b44d887d307260f24459430983ce0004085806918c22aec1c78081088a1ab4352808300ce09440a2855b10da00944d887d3083a0fb41848a25152a0d9423883c9089a2eac5d78cdd133a14d453a846311da0e54412898a8a6b1ea43d687e5067214244c5444d90da156c1f68385136222cc3c7884307261f7c6348bd10a121f9466e898a87930ca45c08a7b0fee185c1c08a750dc612bc2318491041609ec64c823086130ca41c7810b010211140f3800100d2318435686a50106019c12881450ab621b401289b10fa60e1420e8bb5180e2f6c1b28471072622cc3fb88010c2e0e0453a86e3095e0c221c9c4450ab621b44d887d3115a20dc42187bb0fae31a437d88c50fca2472085c38f03ce1a9400086ad10da10742ad814507262b441f6836502150e4e5298a95031e038c07c875105ce28e413281d70725042e35686a5071e05142ad886d004a26c43e981e7000210741e48a4b14d6063c07180f90ea2042c1738a39147609a40248aed035a1bec10443c9871e09440a2855b10da00944d887d303ce1a9400086ad083a34f466e83c9031e29345278a5318a6338429a8bb5089914d611485070a6a1d4409582e704c914d629a83370b4b222c4a78823106a159637d8b488a6b318464c8835129d11364d887d304f60a040eb8a0f0d7214d439e844c8a6b26c43a8812b05ce287c4408269116606b43fb89168793038c07c875105ce28e41328049072708a413d438f84a2009435286ad06ca0e3a083c27b020e081a1c7c9f503120bc41abc75114290c2647686e484a305142ad886d004a26c43e981e70d4a0004356841d0e9e1d5412884cd062e2bfc5818b051a0a338468b8cff07da063c1b280690102275c630812b0ee22e8c178879f19321b8c105849114ea1ea43d687e110b622ca128c0250d4a1d5435586ad0e9e079c1c2894906ae25b45de812b126a00ec1288365040109460a2855b10da00944d887d3000210740c78a4b149e341466e8ce107da262c64c87e50926253c2678a7484031d3c2df808118461114820894b0791079e352802513620004356886d083a156c0a280b507120e4c062838f0176079c1f68acb159a2b446828acf133a294c54a8aff180a063c1b2827b0d560fbc23882010aca0c5c0ff81fd124a403446089528403019c23887f7101a20043098af718d2282453185c70b8a2a645a4831703b207dc0fe87431ed6003c18484451b0e016c1be8381181e23344a584dd03a228dc2df8535025629420f3c0bb07260e2400286a5004a26c4356886d083a156c0a281e7149629ac5e8818f0d560d94033847104021fdc40688010c2e2be45048a630dc62a943e9833d1c1e23b4246849112421b2410542018d5a1a941c4841d017605140f38a4b0d560d940c7847117a22bfc5d58a83071e03141c98385004a26c4436855b1166308c2b287d3062e020422287bb04021d3c4a490410792252c4b8420190860ce4438825104aa0804101895912490ce641a8c6906721f9456f88c7123d159605d818f00ce1aac1bc861688e317ac5de8be283cf02ec1c780c507260e2400280b5070a1a9401289b100021ab4436841d0ab6051469e8cdd04f60d941f784910aca42c457588cd0b4a2be4400895503ce29945338aa7067a131417f84711bb216b42d9826288e302ec0628c1108e22c045818c53133a249436086bb04a229724aac46f0f72238c40088cd098e1bec4928bdd17b2344c67f83171166210c4a9c74f0b7f25244b845a5800200140a2855b018a34f413d84910d5a0094352838507120e4c1c780bb19ba1594858886d13620fbc5758b7315362c2c20e87a90fc20cbc3f28309131624f42df81e714ca299c51987c71a2e2c1423885a48f8f063c355808c8b7f233435584c70df606e471585bf17a60f744aa8a368acb124443689b107de10745308aa503ce15940c7808103fe07dc0fe833d0fc21f944c58923126a2f4c5ee8bd918a6344c67f8317116611143dd824f12a6252458e4565936221b420e8a4f1a2e294c557899d160a2ed418b8565067a0204267880d06ea22cc3e38b8318d21ebc5d08b491ac6216c37d8fb28acb1f843f28e2b13161d3c4a4856488e3) (ReplayFast.packedGroup 6 0x8ec0718f4881e3106400c861700ce063c10080e308920c7c45c831310ba40dc1e340698ab600040468419000a269c4f482af0c5e0c5c5828d1715fe34146c7803313be00640a285eb001e02d40348067031e080407184491172217433c866d047635441f540698bd617a42ad8419055e0c5c581899d19c22bfc69e8b011d06000400c814500fa03ec42a852d04023b041e083c300ea01a417b8b81214e29ec4a881f703fe24c203ec5eb0bd2112445c807d214d00160788ec905c200040468419055e00642ad81450ea608f44da84cd03ce2bfc5818b051a0a33744ce8d17000a02040c780fb0319001600c8c8501f600cc0c7806700ea01a415486e30672184c2e887b90fa21cbc4b583eb07da24d41c4838b1dfa00141288a74867300cc64285eb1042003c3978635016a0fac1f687b907163bf40028f0114e90aa63ce86170cea208211ecec905c2000411e808c81e33b241708001011a03c411ec7091481080607d852d1a36063a078c001011a26bc76482e108320abc2ad814503ce2c0457f8b03160a3a0c682899d1a2e1dc4130841900321b8c078818f01f607f6642818d809e22fa078c4cd135e106400c8c8700ea0634034808110aa14b41e083d507860e2480687c118c23bf463487db07d9023648589a480031ab4000808385520a8c52e402591d61da44c8400591da123449140018d560d9420e855b028a21b404183eb1a0a2bfc5d58ad114a62b344ce86a5004a26c400086ad01e2001440088b310861f0c3aa818f00ce11c40fe874f1846275c5de803b02561dc42388d9d1aae016c100879d12920c5c43d8a330119080603386e30e16249418b8201095e0f141bf40058d5a1a941b2841d0ab60514436808307d62b44529823d01e20d9435286ad00ce11c400281fd9836185a002c6a50d5a0d94033841d0ab60514436808307d6341401289b10672308c0c680f108e22bfc565800106ae00145f18d9d177a00ec4578a0f0fa60c5c41886b91932111437d87711aae016c0fe904106c216fc72488e286c31cf41ee41fd8e560f743a740cb80d23262002c005083a156c0a2886d01060fac6828bab004a26c4459836515a22a545298acd133a2b2c35280010456032c140827b103a1da430e8b2b14622e0c57687c711d21bec0fe892286731ab435283650e86275c35686a501e20d9403384710c2e3dac012880d0ab610744d8814510da020c1f58d0515fe298c18b84450dc601a43e98ad1115a1fdc0c68acf180a2a54566899d15963364629800102562ef402d837d07020bdc1e284af09ba080437284fd11da243c19c822b1c3e0a04438897b08d6258219ccc6119322b7c2358a2a81e30d9420e886d0ab6051404183eb15a2294c35286ad01e2019c11ec339031d079e170831705cd03c620e886d004a26c42ad814501060fac6828bab0d5a1a9457f8ad114a62b2c741800103ce03c43a88a4504790cee3a8870b067508f60c7823d06120c5c52e430985ce2524764423d8216212c45983c1077e2034296853305ee298c30982e7061601a42e3823d15323dac26e8de706fe02d402d800e81e310742ad814510da020c1f58acb1d061a9435680f901e21d3c4258537078103c620e855b028a21b404183eb01f2079c35686a515a2294c07884211846275c3b88d9d1efa0b0c6ab41e78d5a1a943a18c2312c6275a085c801108e22ca041c6a5004a1ab4041810b101620343858a6306ca11c43a1862901e31ab438580f105da0d94346410b8d560c2427f850708c213f404181e70d4a00944d880010d5a21b420e855b028a1c2c085836115062eac57f8a4b06ca22cc2c782ed15fa336c50f80f9049e063c0d68067044d0d862ad8d3d1a0a0a043b4848282171c2c20e8145015a0d840858a4b1a2e34f4582827b0b1e075417684e90449042e20e814502150d86457803f007a18fa184c08303ce1a9401289b100021ab4436841d0ab6051418483ed15a23414355836506f2294c5d58aff1166207c1b083c9115e0e4c1db8afd109618ca1b0c81f1c2e2bf44258a1f072a03e455b818f00d62e02184c08303ce1a9401289b100021ab4436841d0ab60514184838b103e20944598bad176e2eac5d78cd91af228846898cdd133a0d944c5849311d61aac1b0832d0906385c5078afd0d723ecc71286bb12bd0d862388a628613020c0f386a5004a26c400086ad10da10742ad8309007e318455d83950d5600fc5078b1718c222bc1958ad306c22b7c42388cb11662d0c5d785bd133a1af44924309883a05141e48309176d0f2620e814506ca22cc35583790672063c5258d171a0a2c141c983b715fa212c42187de876f3e8451a887a87271d4419dc2e10d190ce607180f916710c2652a810b831e03e452e4107865a0cac5698c611a4e361c55d84c506720e52041c1e7004a26c4000886d083a020c1c3838b02160c240838081099e2b4c19cd069108e2abc5d788b2861305142ad886d004a26c43e98001083a1fdc400899f18d21ebc6a18c6100d20cdc6b1830914e229ac68b8d3d07250c26263820703722d22083c10b01060e2c1c381e7004a26c4436841d0ab60514184806900920cec0838d4306722edc52a8d790727063c13d80f904610ce60858309066e012420e8025136221b4034803b01060e1c0a2855b0fa6079c35280010d5a0d94459884b076e)))) (q (q (ReplayFast.packedGroup 6 0x225c12684ff003210444db852b1f4227e426e8b01025225b2126c55b003210444db82a710ba2034255881910760e2c3db88b30fda2eb45db8bb500ca3a0c6bc8ced03aa0f0413f824d0f1912ae00c880d0ab610444db84dd05d22df4255896d0b3a25bc46088df11c62d0c10e846f03aa14d43988dbb123a32444c845358ab60a9c3c68b6b16d22db46298cdd017a147c4c885511b0d12ae1538737109614dc25544ff88a22df226ec55b003226dc153852b1f4227e45808aff12da314c66c8cdd0e6e24642da4493898e189438a871b0d02355c2f58f7b0cae171c2e2800f112e124c07044c781523dbc2e386131ede171c08e866f0cad07366348a0916922f2c0e644ab9386156c3b1886d15ba1e32250c6251ebe275a249c6570b8a00642568d57112620bc3f583d2891b1a547b74479888e0692239c44703551106197832b11f90f3e258832b0b223a5c1b743218882115c1e789f105d21a9c38786950d421a9c0548cbd028e0444190446b81c604dc0d1444d89420d3a1e7c44108ae13b4174844d08e61c3c054846b044a343c25581f3001201641e786a10346074c09043cf89da1c3c17480a9044a343c25581f300b200340048441089611e41e78133034511ce34d84728907209c1c4862088e711cc23cc70d05d23b12239c70d089a13b41748d0f1d5612ac1748eab08e6074c00481f288e70ba4668446b89da0ba438780a9044d1136174844d01521a6c38686ea889b13b4174846b0e1a1132238c69b0e1d11ae27682e90d361c3c226c227090e24ca220ca6f13e2091c27682e908821c3c054869512fa3d72222c84b1092048c1e6444194de1a6c4f843dd80be0e021ecc623165e3e120dfc25904aa08cc6808a7b037e2bb21e4c9d112d1045e1cd8117078d0f164e8902e80ef11cc03b40cb8d56032a1dbc7eb0be1071e10e8115052a071c7a24393929235b21b8c7b107a50d5e113822503963d8a0fec7bf03f90ce632e892e863f31ec1e142ff8f5e23b46b142b1872e0abe55e87ae8553018402c8684854724141b2837905131ddc3d242518e8a362a123c7bf1215088e056838283ff001c6308b1918d2179446188eb0d9e24720fec90b03f9020e158808283fb110445f41e785f616c44ff41bb88c60cac219418d89860bfc1ba40cb8d3e006203ec8730e2501de18184791ad500164da83168003000400c869f000901d61ca803398c22aea002c001031a001420c8415028500160008005031a03e415180190ab605141b2803300ea01dc4d389df12161cfc703852f16022c146298d1704b209540c7822b00ce025c224807d1172298c42e87d3019501de0008365006607f203ac9e903f900ce1b28001000a063403a89e90e1200cc03b81bb015a13bc1118933090e074a0ddc001031a01d403b81430e120d945204077800a063403a800113d20d9407c82a3028a0a2403b872f0842091c0dd407785da1dc460c4075800a063407c82a3000200642ad814500ea2b2c5688d0518a63a0c66c8a5315fe063c0738143084201dc0358c0d0e7e26a429b88551b46400412c90031a5101d603a81bb136a079a0ddc55b028a0fac1c4838b187a0fb41b28001000a063407c82a30032213c0a186351b360cb419790590f721ebc73f8d6300ee14c40dd818f149a3a0c011863d1c35079e2ad814500ea0fac1c4838b07da0004002818d01f20a8c00c852b0b1e2c0457f8b0518a63a0c66e8d17004a063c01f81e713be22fc22c81ff04b2190439d83c31c1e005c69341ff9932005445741e78a56163c5828d17031e2c0466c8e8318a61cfc0f388552002096464c801507b101d60008005031a0a8c00c855b10ba07fc03a897512fe213c295858f1602336441082018e7e21544b241ff90ba0004002818d0546156c69e8aff03fd01d642e8005031a0a8c000855b00ea3a0c58081ff909e039e4da850080eb001415181450ab60a04115828310ba00040c680190402117c29881ff00ea039c427407583ae076c64c80f905462c045828c531a2e09640c7873b00ea38420ffc87910ba0004002818d054600642ad81ff028626d42c78b011042336411dc73f16ad080600282a3028a156c140822b05062174000818d01f200641008143136a14ac7d08b01160a314c68b818f007a08ec4578015104208f639f825884770a8c03a82c68403001415181450ab60a041158095050621e443980f9000200640ff80810842076c0eb81d919320b1c52790591ac627fc2db87ae83ff05142ad8001000a0a8c0c68873040221741b281fe840300644ef81e7121507fe0ff845918d507fe38582ed0ee21e920fbc531078506360008540800b000400c86a306ca00120a1c90b01e3114c45f40698e8e050a002c0010ab6051404682af083200144d389e913be01a470b8b051a2e03c40c641e7883203ec42a852d12220f041e1806b00ee0e2417e83711cfd063604682af0032051404b80fb084218a2078c4190032306c100809680d3000400289df13d2269c0468419055e00642ad8145006618bc6c7831715fe2c0c5828d0519c2345c03480f10dc61e543cd818d0c2617443ea81e703ee22e41be885d1cc907de157855b08320c5c5828d17028a063c03a8b03133a33845808e830002006422488550a5a0f041e1893108ee281a0f3c01901c603ec22483d0831b019c609818f041e) (q (ReplayFast.packedGroup 6 0x131e02887eb06c6131a2e7c4511ead14762258b8e809b014444e802300320134204841b082e10440918f570d4e0bba015c0510f62008c6f586590ce6068c01585ce809b0134090836316710626425852d19d622ca026c0510fd6226444e885d00320d8c02681890a960adc295858f160a33fc459884b114e131e7b5811d1edd0626026836300a2226444e885d00460bbc26381890a3a25242eb451d803214dc42588b3175a2eac5d78e8319ba2674801851c831327c40c4451d8a3a14dc00c884b19b2156c38180252002383c5a48b2d106a187c0c5900c8a3b14dc1168387208d131e1b180510fd605ac7b540bb8e9e25243c2404d86c6048c02682a1056e05ac256404d82460d8c0288899113a1f6442e80230032013437187030df21bb445380bb05de27c47b340bb8a9616f42978b0115fe2c1466c8cdd19fe22cc3c7884315ee31a457c8df9177221c45e2898b198e117c47e404d898e048c1b18051113222743ec885d0046006405d84ad0a96229c2de8aff16062c146828cdd1ad233fc459878f108631a458f80470c0e16b43a18dea808f011c2f386d50db62642023c04d008e0fb205dc12306c6014444c889d0fb2217409b816b1ede19cc00885df01761d3c32c40bb8ab600642de852f16022bfc5828c531a7a341467f83eb11661e3c42187af0a3a196411580bb0e5609522efc6731ede048c1b1844b05de06ac01586568b7b152c6f144c7824601443f6802300ce021c223837d034a0c447b744ad88960bbc0d344a187da0fac1978fa4891f05b421a81a488ef152420d82a519750cfe19f83fd94221eba1e9c37306ea0cbc23b801f0d5d0dae842876c854f00644e489c3136e0f1446c889281c333a44594051854e008c00c80e100a2015c3538f6a81c3189401180191ef60382153c62500460064153811d1ef6048c0908f6f00760ff42478363202a3dac3b887430ba6018403184ad094210fc1b583d289430bac3cf870d0dc610242958c970942163c2c582a5095e0e9c677829b0876271c2bf44a18a561284204885d00322c045818b0518a635a44ce8cff1166042c41d86530b5a2ecc2e786070f6630cc1e982df1896248c21d83f5195e1b0c36488cd11da01fc4c0829a891f008c4158f7b023a3dbc312877d1aae018c030889f0242048c42e802300320bac3a18e3f1ab21ad47c989bd132a212c14d82a5098d0ff6153811d1ede04840918f7b0c4a2174011801906c63dac3b8874300c2018c2de82b707fa224c44f85df098e212c32989d5091d177e00c89c513961262263c52b084e038c2638b01160a3a0c67f83c311660bdc405880f06fa067c71f44c78a56163c7d0853b16450ff6153812300320d8c2de84271ef604747b78f6b00c61d0c3b8812101c6189442e8023094212b426388b3175a2edc7418d1307f916f63a1877100460bbc3cf832713e235621fec2b70a56163c0828e8f078214ec21d838507f9131e15383630ee212b40118625023a1d0c7bd8f6f1ed6018c25085d30242048c00c884b0ca616b45d985cf0f660f4c2498087098e278c4a48703056e14ac0828df30c0d131e011811d0c4a1d0c32985cf0fa225c2256c019134e26e41778d5889430064329880f1766173c1be87b307a610ea249c43b06f90dae3d98b8686c720ac01142a78c4a008c00c80e18cb21a9c3a14023895a189401185eb0bd219e47bd86590cae1c6c2e385c5001e1edc41780e084970754105420989920414671820e8253209449f402382523dbc0114129813e3c0a011c625095a04a46ab87570ee21dfc38a871f0efa008c05586130c2e171438888970412048425042098156185c309824b01c60824091424b8346069417984508413006420886e30b8e02ac4db82ad10ba3dec104845109d635d41c1882f05ee371c4b784450e6e14dc74242098076156c1568fa10a563fbc42840238c4a355c3be871f0e2a1dfc3b88757095a04a400c85bd0942038c7bd81230242024c30986170b5a171438888970926225c2ad8019007626dc156802304120a9c13f824b041633845b6878d0e6e2142125c22b0ab60ab412481b3049632643c684c716ea23dc24b42a7803226dc1568d3d16d21e3439b82a68413008c44b855b00760ab442e801903aa07640ed80650652082421189b7150e2a241b18aaf18f20be42988e8106dd008e44b855b0032108c01d89b7055a217426184b7004607540ed8065065208241b1ca8318a6341466e8b6b07ce263c3c685091f0508267fd88508047156c01d8019136e0ab4011827f0412212c1534023896e130c115822d1c26416403d81af004629b2104c4b70986105c5498a9119fe2b3c67088b306d60d8c1048a0307ce06bc0a883a48b7b1b8c30b80931ef61282256c6250b7a12b433f85eb1ef619622dec7150b7916fe19483728b7b42b4256cf6f013e04742e386130cee19bc25645b391da2b6a2d8c1d71a21131e3c68b6b16ea314c70a82550b86131a2a8c41116022c0c5828e83155e33fc2a845a585fa0ef22a8c3bd1e6e22ca29ac0fd1e410c7e17d80fd063e170a27fc27f09bb092410544c78456384c70881b1041512ae56783e689270bcc22d81a8854f27944b6424d95da23cc5c141298926275c3128493098e02a40718f7b0222048c09085eb1b5e3dac6ab885d0eae1dfc38f877d050e184c6cf85ad0b8a) (ReplayFast.packedGroup 6 0x169c10c87a0842308442af82d3052e05c4109823712161e543d8421382e21d0c2af82d302ba05ac66782131bc21a2c4854213842608de2d382190f49084e2ce8795044d08462af82d3052e08dc0b882110426168c2d383930812269c485890513e20b343a188490e32145c1c287df0896334c29b810306351f7e0b887b0859b05c42af82d3052e084c3cf423782e2157c16982370eea0b3414c87471dc20994108821301e51f6e3ed826b13591f6e08c8ee28747157c16983a28faf379c51647cd96260dca3ddc17b11223d323a5c74b0f751f2642e886d1b4d1f1e42a884b003100ce01983968f870bb411c87750f760a5c7228ea08f7707ac81a47b18d4a0d943a187788f5b20347cd47998e0a34345ac41e98a3e222c12c403d8416083c01e81e88a7b0e1c29e83ea8f2f07ac3a68e4d1e811e3e46c89328eab0cbc3fe83728a63103c12a44bd858a0412025c531097a107c2c9804b03ed1cde22188be8e27110c635888f0ebe224237ec44f1de5013e45f804f08910f2646c855913320f2237cc36501e91bae43e8d668dcb0b3c7f6422389de088a36fc3c707322b0a028c9b100a11ace59f86b28d5b2cf4359466f966e1aca2a0cb3b0d6504d6015866e82631ab42a0400b8262002c09a45b58a5e16d21a8c73706a107fe4d481fe89a7134c4ef46db88163bea36ac9a90f991b3e1598f588d7b26a457846b5881641a21b1c2ab06c50f3e20983ce8943102c2504189938a06222b7c40b0add1abe4d4900c8d57108c5a142c785420b1a0f3c07f03cd119e2338a18857b0b2415e46a788aa2d2a0f1c15103c5080629b82008d4721b4397469f81f62ba216cc42305b110de3518ac8809f013c21b45959356165234ec9ab0f1d17563b285d4817b155c05e46698dfa19a20a4c2b50291031e20980c689c30acc27044d58ebe1352036c2bf00d91a5615c8cfa8d2314b47cf44ed939613b21c9c2db072503ce61580f28d13241436f4687801220a20afc43b02bd1a164468018816302c416546799b5600620c2c9bf030919d62f288be82871efc0a141718bca05c2015c0cb0055179635685e48ce707743d745298a5233e21eec1f307b919be34380188caf0e6c201463f8652175e43685d683e707cc319c02b01510ede1db8d568c2b1c343d244ed934e273c6478ea480571a6c34e8691005507ce0f983dd889e0f744098181062b07844f441f383e613b41ee842b0bca1c341758633138a0c5401188490b9a195c3378b0519fe1854459886d13b20a2230ac31500460f742f2869d05d61c3431f8ca50bd6215c66f81a30c2a00d47b7466f89da14bc4e2870d095e162c23b854b13b203d232bc5e5062a18a63868628862b07cc31985e505d60f746c483150d16048c2e681a31d6a139e1758e3f09da152c4e2842b095e14bc2c58aff1a7a1a4427343158bca1d1c2f285cd062a07cc27686330a5e27142f282eb07ba10ac257854b0b162bfc69e868b0d22048c0d184e785d61c3427384ed0fea0a943b58fe7047a074c42c43158bca0bac18a45cd886a0bac80785cd03510c5634583148c7f203c76146338bca278c175895a8c0f24fc238ca0917d107ce0f984710bcb1a542f2447183e611c422783dd03c222fa11ec54902ae0a0a0f9c2eb130e0bac3868227035a329c0ea84710642181c1ee842b12ba07cc11e89d90c3b1dcc3d2423d8a5e2714152854d1c0e2c0457f8b0518a634f467f861d01c608f4091461d834606ac09b8435050621b43b588b31092008a0f9c80f06460a1c01a806103a6119c0f9447185a211c43868ca703d6215c30e861f889e06aa30ec47105a21c341138ca703d6215c30e81eb10ae1a4466f461d92ae00d4191460993b21dec3d2447185a2182423882248c130b44304826b03d6003c08781a28c130b44304844f15623ba2304c11b0c11072e0e5821c8c131a5466f40b984b2094c05c82328c0f1f2408f82dd0346181c21a844f023e3dbc34a8f6f04d60b743868ca700b2060c06a88a28c0f0b74246c11f03550f7622383dd1696320c27783dd09190536223814c891b111c00c868902990f76246812307ba1a8417543dd891a047c303810f001e13bc64184470c120f744fe460989de380a246c6071906111c0d582eb091a0692303c4ef1906111c7f945ab85de16aa2ebc85d10d63c3c20045558e8a3b1a255c555065612ac2eb45e79d7e31ec28f45e58d42008a2f0c06f02a2075c1968a128bbf108c18f82d90b81176e29884b78362096224bc555096e076424b41f785f207da2ebc555096e07641958ae48047008c00c86a70055131e46d83c4890b0aac2c844798df206cc10743638992021c08286ed03b63392153c2a5054e249a0f1c073065a078c2ed8a22805700ac5f1435990c620dc45942a78db20a020c8c16d087606a205dc9d50e9e1e12015c02b023a3dbc5ff405182162f22026c703201900de3f9837c8057008c00c86a700a21fac01b8f6b0e863dbc08e802a806f0644011801901760134407880b00a21fa43d880370f321e5c6878359125500de02887eb006d066624288e4832b048c23c41918046006405d804d101601443f5874f13c63b1c01bcf6b0046006405d804d101e01443f68f6f0ce606440ca81990caa00dc1be40bb80a2226400c82a7135626e43b882ef017501361b18743098e01341b182eb0055))) (q (q (ReplayFast.packedGroup 6 0xf5463482a10e7e179c6d18adf17d63e1418489a7135626f43bb8c1886131fe415081030f8e1cfc20585e711662eb45db8cd9092e080447a893e851b04040778c6084770b8c5988457047617944f88ec88477008c23382e31662115c426843f0812095c01a84cf101a08ec7648309134e24144368cd3175a2edc5d58baf1d062acc5108cdd133a0f5c2ad8489051a04dc61e83ed07d6366c176832d071241643278fb3118e14cc101847c851b156c76489a7101a008c4268b310812068c0718e4d04ce368c760803b0dc60bb449188ed051912262ad886d101a019c40d837506e60f6c3d680b505fa0cb482c89a10b3609d428643d785c62cc4764859702d608e41ce423b85c608ec598425788a2095c1718b3084af114405583d71ede095c0d4435589521fc41aa43d788ce0494244802f07ae173a244c0090156114424482ef1eba064401890a70bd2184a244c03508a202ac684848918de00c401a907f1a11122600490a70bd21c442f6446788960e8c12bc2d707ae095a1f7c0ab06260e0a1ebc5e505dd0f1e3508770874b17943b843a39eba3bb408d881b1ede06a21c9c41718321e14267880d136232e43a288b30a6e2eb45d78e83133a0f54357437b8bd607c20e8c7f910061eba0e0c1210355022616680890521035606a80d704be0f1c18781d08113070404482e3026a206c5a6810d01aa1a2c3a88264838304d4225845105c61a2c3a8836706f207044a4860486f327c438487a686cf241426043218a9e319a174c4c31e590a4e27589f10b550226171808908961232044c08902421a2c1484257848e22fa0b8c2fd1625022609a808905c605c40d5845704ae2524482868b0381095e3a3837a82e327c417181350e123b1204dc7471c7d02261718451035604843458142806b00d40b8829102e20ba4044809b0bca241434584c083ff0a4c1cb409b82e20224174809b04ae241401581fe863724fc3118b2f17d5026e0b882e9013618cc0d4409b82e20224174809b19b615846f0828f8bca24120ffc7770e161e9204dc1711ede026c04482e908ce07fa12ec2fb06dd07fe2b385a283df259c4b288c7118628246c3822d0a0a0a02083c5af03dd0226147803502e20c84174802b0bca02a4385831b03fe008c28e8089087e22840d440898846008c424880d015226f42ad886d11662eb45db8e831566288408381a30d3e368c76082ed02a2052c04483e7077e0cac82c408980463a0c6d180a907ae097400383a5145e02241ed425d9d061c2c17d836f078612bc29b822704ba1a32176c423137a2124406886d11662edc5108bad07d60fb46cd8225065a2c4c1d285b703dd041e4368423101a04dc7b783eb07da089461e801107120cb40838007145e02220ffc171005602a42f2870b06360a3c01a83210d1607fc0e082ec863705c417484e908a22afa176c17105d2112c09181aa8383105c406886b137a1f1c4598bad176e2eac5d78b3519ba26740e041ff82e20ba421f8bf0838328843b5855b02ae0554837859b004a263c78383eb1b3623a47138389038219ac6e48a0103fe16e40f741c1871241642418f8f165611945768533098a070423e42d3901a24f45f38b8117062bb446485b90d550b362f287be854728245f4893c82b709fc141822b02b50a761ca8293957a2fb2147c28f052617941498171129200ac0de4293806a05c4148c247152d0a3e01a828f0f7e1d12147c5e50e890a360a5905906de0f5c1df425782e208ee2f2845682e304c40b842258716218c1f5421d9d06314c12c83c3035a0bdc2444217845a093a09cc13f027231820cbc96112ca1b0c3a0417182e20bb4151417186ca00d400080cb05da07f435287b4806b00d40b881970fbd084e462896684232c6c3b7417182e200d40cb890b0df1065e1bc8035806a065c1088cdb05a6169c0b889f0832f00d40cb829105a605c44f88614832f084466d82d3051a00ac2f280a90e16089201ac1710476084466d82d30b460a341098035109208ec4de82d308121144225843f032e2414669886d175a2edc5d58baf18a63a0c66c8a2119ba085c39f81030a6e400c75f900103ee0f0c17d821d017a155c6cd83ef0086317a10ecd010386095a10bc2390fb5065e1088cdb04760d9a01ac23b05a605c47858035032e144c14681711e1611444068409042626f4011843f10de112c3e388b3176e2acc01a806707b6193c0548bab19ba2eb466c82d303aa1d2c10b87430a6e400428a8f930eae17542cd8ae0806b0a340b88f0b08a220342048213137a008c21f886f08961f1c4598bb714422eb466c8bab0476084466d82d30e863e4c3e182930a6e40040d18137187a366c01a81d503da0a3c236879f08de1c2c56f85d5169100d60d1826b0e8608743ba8035052e1c9432a42939ef607ac0b18292847705c4169821119b63a841668569051a15b44368213137a0e4c0d487750812165c228844b0f0a1e9440687c70e8e1d0c38d870b11660a745d68baf03aa336405e85370f8e1cfc18d823a872718cc146431b9c5223a419785d916a50b360ae8ccf03950a360b8821119b6242c22b85aa8487347c207421382e2084a11bc5c70ca50866393871f052d072e14681cb04d5084e3ba894905a61d143c2421182e21dd41d1824302e21dd40b8855f05a60a5c108821312161e7c015870a8427) (ReplayFast.packedGroup 6 0xf8c57f8d0516023a0c11684dd18c22aec0c6824906560d6c70981b1002a289c42383c30aa2230446888cb020626e41e2424986de0bf421941bb8a92338420b84dd18c22aec5508bcb0a56149c12485a1058e0cac0ec81bb0662082c5718d050f521b3457f8e0f0b221bec4dc88fa89bb0cb4037837287c7020407c818e831b0dcc0c6832b1b0d00562648549082e1624581822d045601bc6308a0f157606ec2198e1306b6289c46986b91c2200541414301850209ec0ed876c851f27544a0822f18b212944848708843321b4437885d051e08642f282a906021a94436886f0eee00ac290430189ba00d442e886f10da0a3c10c85e50552020420b80f9028a063c5278aaf19c2292c69e886910c626f4267880d14e637fc1b9837507c60cb41b590090601137642e886f10da0a3c2f2877709ba1d3c0158edb1286189462c84a50cf617a448444dd84322174437886d051e179435282a887ef1d1443a42a98eee0bbc3d287850e8a00d414887190e2e0c9c62c86810cf624047564219806a0a3c436856d07ee0862147c86d051d0866436886f0f0621743e489a3043233d439182a88967148c1f2c22d04a909de4f8908a84eb1794015870884db10ac10441998eee2744117401580561b3413686d904ee12fc116822b0ece1d7413a87690dae1d5c1f2832909ba2c0c6708337002a12bc26484cd01561c244ec847d0f3a24cc1bf87d103321d1200ac20d0416005401f8e12866f0cac2598337041a082c00a87d70115137665d874513aa30ec38489cb062d0f9625f80230d6e13742ab8d871ac60f9455c8bc31a0a2bfc65d854e89bb12cc56d8aff14d613742c444bf8a4e06c425f820b19c616222abc0230d6e361c6b18ab917da2f0c09485470a9f1d142a789d50e1230ea2a7c9cb099a0c5c5808aff16063a0c682899d08662484295810318ca235a2a3c52f0e7e271465d88490ec114ce3e381030e7e314c7418cd904b209541e189670d92103c6618e408a3b277c65845178a0e031468045159376152c375451390da10ec505450d93d23b32282c73f05760962229c4531fd1140e38688b083cf04040f344eb81fa012a274c98f0fc6263201bc021028d00260048311006e429a272c0ab087611f465e81a50b8a3dec1a18f2689b3278440944c593c21cda261c4431699024e04984a98bca2ac224fc86f07d5125e071885700763fe21a0c577068112360558a690329120643388611411024e09880928863118c2a3838e87af10c46188896875b185c0cec6190bd2123445c40cd886205e41a1838106fa13641898399112e1002049c6e30dfe024c06686ff0dc606742f283198072013a12fc40308021a0c3f99080833b215c0ce42358856106c18c419d888e02ac6378617034a17a41d68f6e819b1794066409381260a12066c6e30e021bfc17683d7046a067412f86e30e021bfc17683d7046a00840ce85eb001e033406985e90072120430c813108aa39340d482f31a16123631a88910faa429a240c6ff0901067630b819d090300e409880aa833b22fc098819c88fb02ac30c4423896640ea18cc0ab18dd097e1d286e30e021bfc1e3873305da0b1418c893304be24aa18cc52d0f8e23044b385c9151e2fec4488d1305e9097e38086ff0bd2108a11ac3a505da0b1437f87010dc604c42f28789046a278418c840d04be0f1e2f485c9183e1e3c378855884bf2f7c0108f6f0c22097c2c88aff19ba0f1c46c85d0878f278449588e712d224d44c6899b1d1908d609886ff0e0217940108f6f0f121e2c1e383a505da0b1437a86e30f8e14b423e80ab1036132420f8039097a02d45808aff16063a0c66c8d3d12ce2594460893312561614473849f08da11bc24082350632097c2468103117e068472143198bca04c42218ed884bf15242a58502846b239c49a80ab083e132440d852d0bd2197463a8c6b0342110c11a853b0a920c6211ac7c7091202d4246810304be08a411a8e1104fd12363e38489155e3b045a783c307aa05c45dc8bc306ba34bc0ee8ae2891304047d7447d85da14b43e381310dfe1c042f280211ede1e2c3718617034a17a42048455007212f45808cd912ce2304499892b0847127c32e85c8878f1bfc37a86e90dc6019c09885e50042185c7b785eb078d0f5e4dd89cf0b910f1e00781a5016a1154037807b18bd0e962f28018872718442f686c50efe355c325864d13ad0c263fc899285db179438089eb02622a5a0b8c2e906ea05c41b9429188ce095c1488423006a08ec150802302061cfc3e3853705da0e4c4de8309175a314c7418c7119b2147c07583c12002080406488250c920e5c2ef8b1515750e4e14885e505de27c41d28c18861305b421f84670f8e095c211880d137a22cc2f2885d05de3d740d4881b0126034c068867f0802100c2f4856285db119c3e38257047614dc01a82a100461cfc1488423063e040c2f382ed15822b147418c79155e2a2c5d68bf701d617941778309099e20344de8dcf09ca22cc0378a16861327c41e38c1885db0a442f2846704ae0a4421187c7047614dc80180350542008c39f831f061231840a881031b46179c17783d710da156c17689f1078e0e4a1ebc2ef08ce095c1488423006a08ec15089050eee3064267880d197216c2184c2910476095c2338023006a0b34177840b0a6e040c3e383c305fa)) (q (ReplayFast.packedGroup 6 0x2d7c094819685031dac43b828115ae1eba0e0c3a50a420d94055844705ca0702156c521185d0a9e1d285970ea223820bbc177074a0b3c3a8823906ca21fa145c3a50ee905de1d285211b32189480c8e5d0bd605dc6ab427d874a1d4413e81210cb214841d282e10e161d4438e879e84ff1dcc3cf427d86ca14841d2833a84ef0ab4159803484633e0444942158a420302017c02f214d07ce74884b9214d07465cf8892837714845a0415382f200040bb40a5814a171a08bcb250b1d03f60558ca481ef07547de40a5814a0e943a140a58a4202941d280f705de0de207bc0a5004603dc3b580fd02ae156c00c886d083626e408b82ab0376054c2428aff1a7a341466e8791047a0c840aa849f07da08948378df7018a076c197844104fa2f145b98a79000e2be449e8231108613aa0a9c1bb022e03dc1d280a5004603f429080ab194a174c0e8812102a5074615580191372106c3b581570ab621b47d08aff1a7a341459a8cdd047a127c1f6866b20de07640eb84830fca42820a9c521015632941728153034506ee07b8117055600644dc80fd08360294011876b02ae156c43681bb090a2bfc69e8d0519ba1e4411e849f07da41bc6fb8507018a076c2208825178a2ad41ca41bb814a048c29083a501560654652815380ba18b208bc521074a1c24052802301fa00642ab81f305d602a408b845b035606a40e084e701e5045e290870905d61e7c05484ef14c6329c0308f7b051503de29083a50e1202944f78ebc814b03f400c8001014a179413b40c18d0237446ab40a586ca14841d2870901fa152c0008019083a21b43bc8d9901820b043ce82cf13c632ec2978b01160a3a0c68b80a50102054c07b83d503121f1c76b83090786400c0a08aac814b03f400083a50a421c2406082cf0ef20b0400c841d0a9636643ce89e319762c04741852f022e0e4c2f4815308ba275c07b87c707860bdc85380a50c1608520a9c5210f8a275a08bc521115503f608b80fd0a420e94177874306f1045e1d283650e8603f41d2852113e2241a07ec3a50a42237400c89b90b7215340dd80230ed621ac1d280fd022e0ed424c8aff19ba263c49a874f13c625b208bc3a513c61d3c2908123086a0a9c61782411bd6355413d8325022d03f60dd80fd024209fa07ec1bb05e20ed43e3852d0032109c011886b0b721dac4dc854d0a420a94703818916022bfc7418d3d166a33744c7893712720c240e88b2f157a402c1cb815307820ef42e9866101fa0be4163828682a72af431083970cd60f040a9888684ff06ec17883b50f8e14b400c8427004621ac2dc876b1372153429083a50e120b942ef82ab090a06245808aff0ff23a0c69e8cdd131e264449b8939061207446a18abd085a206c05a8231072e09fc1de82f904f910b629085d8876b14841d2870901561392178c1bb003214841d287090b7207cc15382f10a5e00644dc854d004621ac3b5842b090a2bfc66e898f127224dc4c88b0519fe2c0c5578ce11602336426484350a420ed4033881b016a3c64368842d11661f7440183091bf221c435f8966885b00644568e05022d0ed621a81230a422c3a178c43502461484172859f03810a9e29083a50e1212320ddc3650a420e9438481bb0e9e0ed20ddc5ed003210b42dc80831372153429687c70b1e2c045828e8319b2345c0dd861101c60f0c16c82f905f60bc472e82a70ff20da40c78139178231a449b859512c21cf446a42a78f8e10b4041854d137214b42c78b011d060f0c17d82d9160a33fc68b8aff1a7a314c0c4869d10ca1ebc6348139031e01ac507822b01d60a9c43842f18a420e942f581791ed506ee2dc8521074a1c242f781bb015a0bc439441bb8a420e9476181bb184518461d28be28bdf148438484b90ea239744eb45ed86ca14841d287c517c5139653484e489bf137c0d545df8242148438780a905ba176653481a28b7314841d287090b7227bc3a18ebc8b730d942dc45c78a420e9446e45b98a4205ec1d2870917fe225c3a183930cda3e022dbcf81112d16c60b281a88b4f06345df45a3864e099a26dc4db012205940ca459d82a631822cbc12105ca057a2b3c9a712d9085e7078d870366085a0ffc82503fd0d161a284008ac70f5463442138ce2084c35c446b8f8e14f42358ec08a8712d42a1858a8ac30b5459444d7818a29fa236c4d709c611b22afc86310d21eba2acc2af072915463a789d51b15131e21a81ab034e009c4524499803210ac2ab84850a9a126426385508aaf0bac4964485899212122a8c577112a3282060cd990f3d02de06080b70781153e36889908a4702542f783208a4300ac00c45178eea1b92219c0670cbd07d642e886b03ea1a021e2c9c50a5e13346d28b01160a336467f89672002230c70786d5031a0f121f1c0e102090f163fb88b286631f1c6298e8304aa145c1e0427b9036171c45281a484932714703854d0ed621ac5fe8afe8377171444b418d90be2194504401b85a220fa00ac549133a338420b84dd18c20054140827b0eae076c0ec8e11193216842c48b01160a314c68b825307c61cac39e87310e761b0c35d8023189e1dac4e88c430f3900562a4841709ba31840dd858915fe2c146828cff002a3e141f683eb15a6207c459802b134e273c4e289cb137209d40cc868b0e9e006a00ac4170a9206ec2c48b051a2e) (ReplayFast.packedGroup 6 0x4747bd808b06860df46e383a8815f02941d280630e9e14840cb801d13aa06f4266801913960224036808b0a56109c2c98b03133a0ab444a80bb101a0e944ea874f014a1dcc4a1879d015e316205dc3a50e9e065c29080ab087606945eb88a481170e943a781970429018e05280191396065c01180890a5e022c1528063101a10ac6f68b0115fe2c146298e8319b234f467f80bb0f8e400445986670cc6218406080e31ef60b641e183c10076120417d81210066296c720824e8183065c29083a50e86030400c80630856022404582a50a5e02946f68b0519fe272c40680bb0f8e22cc42e80230cc6199c5818aaf15fe34f45808e830996065c00e81110a6a036c09083bd06de0e1419484068243008c044801905f20bf416384810a89044629083a501520bac0d140bb8112022c152801900c610ac29780a51bda2c0c55784cb032e007429083a502461d0c1208c2f114a225405d40db8a7615dc23782c68177065c21a8123014a00644068521034a019c40d837307363e1a031c08901160a9429780a50032272c0cb801d004614841d280ab087602ec21387c701b6226c44a85c50c32184c38585f300c613340b2837d0b26069417b8b0101c63c5a06dc0bb0f8e006421381970876022404582a50a5e02944e583a501b6038c7bd81650686405420084cd070a0d7a06dc1970876148405583a5034a1d0c060c241114902ee0cb84da8117022429780a50032272c0cb801d074a1dec0e08409087610d440684cb0f8e022c15b810516022c0c5828e83155e33fc09080a50032065c0e0843b101a10d4204801d0af605a41d2877b13de0a6c14c85210176068c0718f7b0782017c1c2812e817705a4033881b06e6036c194812e81170e944f785210db9007629083a5032e044411b8089018205d415080230ed6006443580a513621534266842701ce2bfc5818b051a7a33745578cff201633cc085801d017620ec634808b00de01ec630408b814a0064406808900460a84805864f0f5a1674163401d814a00644d8802310d603042a6876b011205d41508237084e039c57f8cdd131e24d40cb83a5003a1d3c29080ab0876022c0d28f7b023a0d0c2498dc712dd022e044802301821dac0ba82a10a9a08dc0528019084e039c57f8d3d20162c0c67084cd032e148409b88a5191a0a0c008822d1c22075c00386fb145e022c78c4237832e0e9400e874f042b148409184350cb237ac13d80df079905d60cb802301821dac1d2801d0e9e006443580a513620224290803501520bac2a682a50b9a2fc4213843b01ce203426580bb15fe2c0c423883b1a7a33745578241201633cc4c888a518d223b40d18f7b00760cfc12e8c6081830e9400e874f0046006443580a5136202240ba819713de05a40e08409087610d4406852b01820adc0828b0116062c146298aaf133a33fc08588b31076085475e8089056e02942658019101a26c43718c4f124638d46dd421581c60ee421981a281830e940604109874a1d3c060c5212131007629083a5003a065c060810903a20446177843f042a04447bd8231903616c210ac5210bfd074604482a100461dac29b87c7003221ac052854d099a109c124818911d620041e2873d1b8904260608197003a1f1c0118089074a00d417582a5017610ec5f840c1832e022400e85370f8e008c00c886b014a26c406081c1081210ec21f880d056e03846f6401d8046006443580a51362022429083a5032e048c21a900f03820a843b581d10a9a14bc266858d16022bfc5818c531a7a3374670899d004a26444c788ed126e004c2da880110861abc05d86e30919004e0528e271272022401181c10ed60a8480580131e321bec7078627147a06c451b801d0211004e044802303820a84805812300ce004c0d28d5d026e1f9a0e8c435024614841d282ef09be12b20e0c3a50a4227bc50d419786ca008a0a9c8e905fd04ae693874881830e940528019006a27d42b04023832e008c044812b074a1dc43a189d702a63df406041bb86161fdc34c41978a420e943a1877113ae189410a82370d8904ae1d286250e8604aa0bcc865116505de3778b48806708b4115803282a718941d28743004614845de85eb1ed619ec0a98230825714842db83a51845030616183a50a421d0c4eb86250181048642e88b2811305dc090836502ee397409083a50a4217ac04482e706ce054c7b5412799c22abc103837305d21802044c52102ee39742f58127025604840718089074a029400c89cb032e1c2c1608f6b026e1b140bc842119ce3f0a0cbc3a50a4205dc29c8e5c82ef40641d2875106ca0b9432886588177006421580a5139620342a6886b01c2385a04cc60f034502261d2817701320b9c1b380890242397400083650176065a044c099074a0b9c1b3901902ee0a9c0008088813302640e081bb0241070604c875704fa05dc15580a50032272c1d287510382152420d831715fe34f40e8879104520d94172826483a30e9401180010eed070604c83a50b2e06ee1b280bb874a1dc204cc1770a4202ec0908e5d01320d942f581971dee00040e841978a4202642f581790376355a05dc27d02ee0aac052801913960e94153854908360c5c5808aff160a336469e8d0519ba33fc80c886f02ae0fac0e08225021614f41c4836505ca0a0405d87c70a5a06243fb8a0917d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a10ac647002503ee07d801283df190c00941d18c76004a0e6c73b0025071e39c801283831cb4009419f8c6e004a0cbc639002503be077801281db03b400941958b5e004a080c101002503fe07f80128207040c00941939142004a0c1c68b002505ee352801282eb1ccc009414f8e6a004a097c853002504ae4228012824720f400941219082004a08ec839002504564268012822318f400941098c8a004a07bc6410025036e324801281b31cfc00940c18ba2004a05dc849002502be6cc83f0814b33bc23640a182f6145a04cc30b153a29ea04ac1b10616090c54c408b85820c5a044c9df0f1e307a036c2d50a39018e3a9878480a327a438680f48093162c24a86ae8047366416a8115014208e40e3401d9b3205ec14c401993d23d4a009c013074a00644a4819705de181200cc013006a008c00c801d10de02241d280a5137a012440684cf082e065c177836700a21f1c29b88b30a6a016e5d68bb7175e3a0c66c8ab3133a400c80084dd0255014600983a50a42065c1778123089612b40d58c951035012602480130a420e940cb82ef015611440d581a91ef6047402e805b173e3c9a024c013074a065c177806280270e940098551074a01243a180508093029400c8049101a065c00e841b1396008c43780890f8e116c45981c1176e0a947f54051811214bc0528019009220340098197003a106c4e5802310de048c02882a502ae15247e1811715fe2c0c5828d3d1a0a267467f83ed11660d6419788430f5e282455e809900da1d9c1a581cc80db008c00e815701120254805839480a3004c0cb8521074a1dec4f7879f048201b46f5404980260e942a883a50e86014400c8089003a11dc57f8b0519fe2cd46828b0119b2008c437841b02ae0a9429780a51396152408b8521032e02ac02487c7031208941c4810b20021fdc504808b0c2e174c3158e0f0ece19aa045c521032e007400c841b011201441528549004621bc0248189013211dc5828cff014a272c08587f715fe34140ab82250f5e2844504852f160233643e39001022e0e24190808b07da2c0c67086e31e3200fc707833d03b60cda04cc013032e14841d2870b05d609fa024c08b003a006420d802300a2055c4378549011211dc57f8d0507da0ca45828cff16023364152852f014a272c08b83850a42065c0558013074a111c03182eb00921d5c3b380990fee20041c08c0f09ea122c05d879b088a327c80080ae817714840cb80ab032a048c57a40af9c1e24d450489610722389204cc197003a006420d80a51396008c4378445116501261d2819700c60bac223801d0032106c011805102ae21bc2a4808908ee2bfc68283ed06522c1467f8b03133a34f458082a50a5e02944e581170a4202ac04a82832016076c24880491c4a326404c87f706fa0cf417b8aa5146e2b6204cc01d0032106c05289cb004621bc45983591c56210c1ca87e5055d01461d28743032e0e944f780630f8e0704009877b011214bc29080ab003a006420d80a51396008c437808b0f3e1b8c38582b70b262c045818b0518a63a0c66c8ce119fe22cc3fb805101c63dec0c9803b017606bc0c34051874a27bc29088ba8027007400c841b014a272c011886f0112152c009805101321dac15281571f862bfc69e8d0519ba402c04a8155093e00946fb8cf3104a0b4c14e893c81330e94028874f0026065c00e8521003227bc0e0845b024637ac14582410f3e01b6135809880a30e943a18019003a106c0528013101a272c011886f0a96132c044852f0b162c1467f88b310860d64581899d15fe33744fa81970a420e940de84d51c121bec3574013803a152c00c841b014a272c011886f01120e94009874f011601b4295858b15fe2c146828cdd19fe042c028876b02ae0c846fb8cf3044a0a8a028c01d0032106c05289cb0a960e94009874f01160224036852b0b162c1467f8b0319c22bfc66e8d0516023a0c6298197004621bc4f781c102120adc05780e31ef6064c01d828b0f3e1b8c05d81b300a21d9464c86650712127a05dc20b01ee093a057c19700260e944f7874f0a4202ac45d406d874a004c3a7808b0a42065c055801d0a96006420d80a51396008c43780890246111c0ca80630382196409b829f05d61dac30d80d90b221f4c0c18b0115fe00ec69e8d05166a337411e80952016127c1f6866b20de37dc67981d9191632644128a751402372429388cd00d9022e290819701560e9405284af099a1c2c1758ca70f3e07543ab8063128e029400c89cb003a008c04482a5047a34fc7d040638a4202ac09184728027065c00e854b0032106c05289cb004621bc04483a50a5e27d4031858b16022bfc66c8d3d1a0a3374009872b0b2a053c3b582a502ae092411e8cf307da23b4024833d03de2a944218af88027007400c841b014a272c2a580890a5e14840cb89f500c6162c5818ce115fe33746828d3d1602314c011886f074a053c0de84d5054a055c0e88249047a00942cd900b1bee33cc1f6844711da075c7128c99126e29d40098c8b0b6a01b61838a3680c7065c29083a5014a13343a181bc803b0e9400e819700c60bbc1b34063832e00740448521074a029400c89cb00c61d3c4ea81bd00da133404584270a56164c581899d015e1dcc1d4879d11821b8c62740af803a0e9403189d50982065c057819b033e) (q (ReplayFast.packedGroup 6 0x27841e38616810b000c03582db1ea9020602f817b000604c41b28709010239dc1bb80888103000c4f087090c2e0d941e3405f826205ec042800313da017c3848365010102161b2808d00020214001817b00be02b404b850d08b200e445f408d811a017c0bd800301d304c4286408d86ca0214001817b062a0112042c36500be05ec09880030e1227a47a880e900020202041c52d078502063bb826080bf000c0bd83650b920d940bd8003026227a402780ad0106017c042800100a1017e1b2817b000604c44f4804f0f8e0234056852f05761c2404180d900be00dc02880b51c0e2c046298e8319b20acc25983c112ce3d0c1cb86c9053a2ddc55b405f86ca05ec001813113d2013c3e3808d015a14bc15d808301b20204264831f020a2c045818b0518a63a0c66c8ce11a2e09541e0818f00be3d0c09f8032815b000c2e4806b026236643848d84811b000c0bd813106ca1c244f480210972013c7a8808d09de02b47368d0f1b8e0d541bf408d82f6000c1b2813113d23d442298083009e1724042c2b50a6e1f1c06c80010b7a2c046298e8319b20acc12a8967081e31945998eb2810704c44f484091a923fa2036c9e9087a3482001c06d000627044df8185135226f401a81fd0106050c2678081082a05141c980fb084229345278e8319c22abc3aa833b011a37fc1618084822f05cc32b404380860d62074c2cf1d91000e0bd8002815f366411c800a80070e44001803500d60d9401086c50262242c16d8d990d2e025638b871b0015022e49b862280d700040fe400b8d020a546ab827106f5000e1b280030016028a007cc131b29002e1b280030042003c098839100021b1403584af099a1c2c16a80ad028e089c05781d3001611a4074406b8a96000403687c70a5a109407d858b16022c0c6298e8319b233841e1806b01b20aec00985c304b2095448c809480d700046cc80af0e160b0412540038116132c1b2806d001e1f1c296842501f604c41c8802102822c045818c531d0633646708aaf07860a9c1e082fd00be020c00180d904aa03ac28f8f43056200cc3fe806b066a0dca001c39100da04c400780fb0a5a1f1c1b284cb011600840a08b0118a633645818ce1084a3a0c1e0805f0a9a0f0c17e82a704ba2c1468b8aff19ba045c3858002822f020c07d80810842127409c8a5b072a09e40ec8d8712720e3408b40038262000a02fc05f01b20aec12a8f430a0e135a0a0c4cb0a5a1094348858b01060aec160853b1b320b22045c4cb06ca01b4007852d084a04c41c880010a960e3c2c58b0319c2017e1678d9900421b1405786e30e16306c160865a801f0e441b283a906ca13cc1b283b500421b140988d99033a1334642844900da022c29782bb01b203e41c884190a9616f45808aff16062c146298cd919ba338468b8255045a08a400786e30f360a5414c84d3094615fc03381f108d2017c794400f81f201b406c82590366052401084b9001e02d41d68067031e05041228c6104223b746a38c98875b12e422483ac833b112438580ad14c612e40ce43b586ca0ed2045c36507220ea41b2808a876b025c27943a9800213ca045c1310722366427984190a96008436283a9058213340458b0319c20fc4125c2cf0dc608e414a824b1dc10ea638580ae874b075c1ca439f8eea0fc21cac2070d1e083202cc05919e90e4e4ee8a2883ff1f1c06c8c531d06336407584b3078208040ff8128872304c44ed836507c10e3e3e3852f0576036407c869116022c146298e830026345c12a82a70842091453e840e8703276c214437993b63212046c36501190d7e00480c0860f1d4c6c5406d80da0c1c0bd874d07e50c1e183817b00da0004098835e86cf0f0c1dd8121070e36ec1c742c985921b1414d839f1ec50d7e3a989df01c90d66049820c85e32f0c35c88eb12460bc4490424b835a092a19dc8070b0d0cde1e9820e836b0c84508820f041a075c0ec833d1ac60fa40dc81b507123842036c13100d90b0e0d982518df6083a0bbc6fb02ed01b603689d504a101b6098806d060e0b0c1b2817b012e116471042c3860e00041b282c2860f04c418343259b52247a183c36502f604ee4488820822f13a463440f18e8a0b82036c13101e205ec03689b5022d01b60bd806d022f0d944ef83e080db05ec4ef830701e2106415d80f90002152c0368317099a2c0457f8b0306ca3a0c66e899d190a3664295882110ba18d43dc81170e5603dc0e6879d07821b8c1c58dbb124219f44c541178a560aec20c854b062e2c047418c53000203e412c8255029206c408b813b028209146308a7d15420c2c1dd8203870e08ca08bc4190a960c5c5828d171606267457f8d05099a045c61e818f07da0e2c0a982031dfa248a078c17b13ce03c2183c17b02620bfe4ef8f5085e31ef446b42e78fee200463442e18e161de207ac70b01e9037e20180df1066304c00790a90f6d0b4e2f483ae858725243a28696802714cc00942b38a0a004a157c54700250a36146801283cf079c0094107820e004a156ced100250a9e24480128017002c00942a39cce004a100c20100250a765a7801285172b5400942818d3e004a13fc437002509f635e801284f72a3400942659d62004a12ecda3002509263f78012848717d400941338266004a120c973002508de6108012830b0614009422d9b9e) (ReplayFast.packedGroup 6 0xdde000901486cb0004807436180023bb21acc0011dd10d560008b70830300040c041678002059a0b2c00102c90d260008cde85d70004175416b800205aa0b1c00102c509ae000826a868b00046494335800227ba172c00105c9023e000808e8233000408c43158002333a08fc001023d0bbe000844685c7000421a42dd8002114216dc001194d024600080908153000405440ab800202aa0d0c00103410b5e0008e4c85ab000465442d180020b42167c0011a810b360008c6e85970004641409d80020272164c00108750b060008454834700040d141a78002069a15dc00105dd0ad600082d68567000445240b1800202c20b0c00102c10a1600082dc84f700041654273800230fa138c00105c50986000844284a30004605424b800222f2123c001089d09160008456846b000463641f180022d9a0e4c001087d05b6000816c82d300040b441ab8002342a0acc00102b10576000815c821b0004086409f8002027a0d4c0010351046e000811a834b00040d2419b800206aa091c0010795038600080e113de043e015815a81c303840c181c881c300ac07040cd8002215c087809d0199038600080d9028a14bc01383dd0556153405d84350306014c11a848f1c0e0abc03380ab013e206c5808aff16062c1449c84c9016a0e6c66c8cdd19c22abc67f89671e321afc06a88a90b7e175a06ac0bb11661fe44018df90ed2153a029c00102b61c2442b819b050900a600080a919bd009e0008145004e27dc014844f0ce900a62f280278002009c4f78053023e03542278c0b0c3e09ac0148001023e0f4206ac145004e014c4fa8ecc80a70004013814500a60adc0f8844f0301014e000814500a6152c29780d501b2009c4f7802b089e3bc4773818100ce132c40884130e0616346ea80e916022c0c66c8aaf045a1d541e9812304f9014e0008145004e10d402982b70301014e00080e1004e05a421a80d9028a14bc4f78ef11dce069c26580e310ae1dd42c6805306920a520f8c1450a5e00ac06a40e1828a009c0008169086a27bc77881a710ae1dd40298c9681ab000401389ef028a1bf40a4815b01763b9c204854b10da132c40680e10b1501760008812804f00040a2802713ee17944094041899a024c678402780020104227805d023e302c0138d1d1fb101c60008272804f0004038805d05ca010408f861f1816113c12280271d9e3f9c05980d4804f00047b7802703e10916000805d05ca047c26381f180020b9408f874704d101c6000805d05ca010408f861f00ce302c09b844f028a153459880a902b602ac40d876b099a0aac43e84131f8602d43e98aff160634f46828cdd19c21e4406383eb1bee2014502825080bb0004020844f00e20bac774813500020bac22780a90e16187c0d4885700ba185a038c001028a0a942978041089e1534266858d16022bfc5818c5319b23374670899d048a01343fd881100e222e442e8635004a0c4c0f883d0833b1fec38180d9045a259c13e86d5121e07643b485fc80e30004381900501b208b466e8d3d048e1dac805827b0aa6283c49c8070809b1c0c66c80d917e6067471481230099091600081450082113c0fe8813074613cc3cd8097042b000405583ac83fb14bc06c854d054a13342c68b0119b208b4581899d15fe33743b5887703fa2fcc36a812318d2159435741fd80021534152852f099a163457f8cdd0ed621dc69e900b01b22c0466c822d160633846298d130aa624dc57b8b95102a07f445c885d0b6a382410a86fb03660d820fec0d9045a259c13e86d51c76246c0ec88850dc201ec2cc4041808205144fa817283930004172811f086a06120b9c00105ca060c764415b800210d40e44041805600040a289f500820bac0de870b130501060a282a501b214bc05d854d099a16345808aff1606344c66c8d3d19ba3384116815b0fee010436a886d0049056e00080bb028a14bc06c854d054a13342c68b01160626746298bf303060f140f882348083000406c8595017608b48008dbb12ce1fdc173891b0daa291c3b4802503b61b846ff886b0082056a0a2c001048a0b5c0fe814502e5091e36a827d03be1752122c2cd03f908c63ee906e840b0c9c6c241fd8002051422585f883e3000415080d9092d0726000817b021e08c442b419d89763c520ccc0ed18c1063e00080ab06fa0c4c1514185800205b40d3417b800217fa0b9c69b0df905260008ef2828b00040c1802b08cd050600087bf048e0bbc6f040838f8e020a09fc52d135e041209dc7ff141104e64f18044826303642978ff8825b31a43d78b491ac61bb444240fb8fe2242207cc7c70a5a3abc76a858b05f22c045818e83155e0f5476087cc81d326d421188ed03922c0a065c9db040902b65808592814b091c7a84023814a008a035c8ed08610006065800080b30a6402c82968007008463a86c50d010006001800102f61a12000c131000201ac4d78003134e02b43a287090e3e1e72056c00100d626bc3a2800100d626bc2b3406b82f6000c384806b0eea3612040c7450259017e1cd83448003017c07d8003000205ec4f68365009d000602f80f9000605ec040800101d102060bd805f01f6000c098801880bf000c02f808102f604c4046c9d10e1220841e48474810b1c240cc408180be000c0bd89e1010204c41b280851cee013c22c813a8113))) (q (ReplayFast.packedGroup 6 0x64296800f083e1f1c26482ab090a3c840c48b0115fe2c0c4328e8319b2338412e82d9031a296c5df8e0f038a0a740ed8961040e25e411340d5804e03641728ec913ea09d40e381ef0c5e003c40187f91152009c2a680190a5a107c3e382ab090a2c0457f8b03160a3a0c66c8cdd19c233fc12e83c3028a035479c83691109049e013800f02f20b9476489f5041218a40b6854d003214b4007841f0f8e1324155848503122c0457f8b0310ca3a0c66c8aaf12ca259c49c8979044e049c17483750d920bf42d388d4844f13242a6852d083e1f1c03381a301c609741e182d91e720d6c111c1d915b50826013800f115218bc102c8030ff2153400c852d083e1f1c2428b0115fe2c147418cd919ba33fc4b289670b2a0c24102836100321f1c296854d083e12145808cd912ca2c0c67082ab110a08242948f38840b107c0378369051a020a0bcc54d003214b420f87c70206381c1528b01160a0abc6298e8319fe24dc49c80eb05b20f0415887f902f1009e01380998056016e12285f8804f00d400780190f8e08ec14881030a6e009c04c8d99082e21b4102880d099e22cc790805a840b0aec4f88c1883eb1c3c01b41d39b3205ac1728ecd078e22d40108683028605be30683f082cf0b9476689f508890586408899d05be05bc55780190f8e25944b38e29126e37e471d832b07b632bc43c85fb16a5050e1c7814185ca068c36982d680af0b944f48ec880ab0b94130816d1122059c0c2810d05ae015402b84010a1e20cc33f40b39216091401a81410b06101a058c261112206140d4868101a6099204ccd99066a05ac01a82451b0a069c0d4826501a602cc3068d56809b1c5c0fa4027866a05ac2b481c9073a069c0d480cf04c9003e00c8271009a009c04c81750d361794055802105820e3c1e381a5050a043416b80930bd60a8c30987d5001e09ec052c2770ec61e3421c8b7481330b940b082e5004e00ac0558ec913ea09d405c84b905ad013613880190f8e040c06c804d02d6026434d85e50156008412b82c1034a04cc15f81a902fa02d406880b101260294206811305ea2c045838c531d06336467682550106259c3c682330f961d6c540821306a102964489020813301340b58019066a36641db804d014a0cd40b58271005602ac0c881a3013203d438589f5087e13bc07e8031044e0b6c2f481d3090e07b419c409980321f1c08180d9084e044c15b8e8f1602314c7418cd904b209542e190030106259c29482330f960262052cd99006a095c01582050729013606c8019020609c43e3804d0d36179413b8763028602ac01082c1071e06a40d282f30266034405282f5081a2c045838c531d063364676825901061e34294801f05ee357c11140a580420e3c1608f51112227dc20084ef0e1e088c1fc8dc7125d013606c8019020609c43e3804d0ab601b4152840d1f422c0457f8c531d06336466e825907aa020c4b385290d92007c3e5830b15322a8454f8af71a1a28345df8879004a3acc720406d84ae0b7401585f8809b09c400c82c902da02941e6831900da013417582cb03510f3605282a50a9a036400c810304e21f1c213802b055e381c055893712722c040c88c531d063364175825901d6170c04183c112ce14a43e5839706162a7455b40a584ae00ac05241cf85820f32048c2cb0122073c04e43cd82d6059c048817e876f0b0416781a904ca024405580d3076e3a9a0b0c2c102ce024404e82d702c2069a0b3c19b0352059c16b419d85ca0b240c2819101220b5a026c2a50a9a00643e384cd0b1a2c045818d1319b233844ce819d00990c66448816d059202ac6908021059a064409987931d150a4e16e829284e300642968537004f09c416e83cd021a0b5c04e81670351006600c84a9004e112400c869b0631009e00c84a9004d112e18781f10af1009e22480270032017434d80ab042a24a40a644498bca006600c802713d2017200cc1830031111e055819a80330064013802b05ca1116384826686c31afc06a414592ca263c3958dfa81730b9430b81a30cee0d1a023c2ef06c202740cd4019803221b40a2841b0176152c01383dd0a5e036415b8cbb055e2c0457f8b05126e24e4015818304ea314c66c8d0519ba33fc4b388b30f7a03843fc83091412350c58f8bbf008e3acc129825901fe02e4221c5e104563182070c2ef015603f425c8009801210a41c781a48033009c07080188003000423540fd800203f200dc00100350aa600082a885230004148443f800211f212bc00104ad10f600084d88877000426243ef80020fba149c001052510de00085a88477000411d44358002144a1d1c001074510ce00084c2855b0004156419180020642218c0010d6510b600086a68853000442b43dd80020f72212c0010d59108e000866e884300042a0441d80021c4a20cc0010df910560008a96829b00040a641cb8002072a203c0010b550fce000879687d3000430f43d38002123a1e6c0010b9d0f2e000849282ff00040bf43c980022d321e3c00116610f16000881a877b00042fb4221800208820bec00102f90eee00087aa850f000414343b9800215d20dec00103790ed6000882c87670004334432380020c8a1d6c0010d0d0ea60008988872b000452c439380020eca1c8c00117190e3e0008f6e82bf00040af437f80023d721bdc0011f4d) (q (ReplayFast.packedGroup 6 0x1244b2896702aa24dc49c80d502060b9402d80c501160a2a02dc0e3081a152c258832b1b360f9c09b805a81ab0034009887d009a152c00c840d02aa1f1c2968049054e318412e8c650516268463486651fc1032600c804d002610342a5852d001a162c25784cb09920e9c4f480a9050e0b6c12480610be502c60068183009a004c2a5887d003214b43e380ab058222fc4f480b716022bfc66c8cdd12ce246446280c51c1202c43b580e3066a0b3a062ce2904fa1d9443b40b78032004c16088bf01560134206854b0a5a3a3c2c5829f095e363c013819b0e1603ca058c00d03060b0400c804d002610342a5887d0a5a1f1c2a188ed16022bfc7418d0519ba0f0c4c882f70cca28fa045c8d114ae143202dc3b10346019c1b64013801a04d4009402d85ca0b240af810d05ae02740b281a880270034254805b00260984007808b05d602a43858365035205a41598165005a4222045c0d90032040c026841f0a5a00343e382b7027e0c7c0258b011a26314c7418cd904aa096404183c112ce141c06286c905fa3d0c1cb8ab716ee17742328aed049a0a743b281df0dde1b8202dc04d001a0b240098055001e016c0fe8b4a80b702ac16482eb0e160d94013861900620aca007c2e5001d0156164833502d2009a028c2c905d61c2c1b280f3004d013600684a90026016a024c0ef07120f0201bc3c902ba09ac1e281190335009e05581a88027060c006400f82f60f2408c82b2801b00643e3800f004e05d434d85e50092107c296800d02d6004c13d84330a9600dc5808e8319b20a9c4b28967126e24e4026824305020ef412e83c118ca00ec2f581eb07120a2c507806509161ebc3ec834e809b00643e3802702ea0124296800f0d36179420f800d002605ac13d84330a9600dc5808cd912ce259474182a7160e33b45818ce115fe3414162809309921e343ad897f008626846cd88d1119e189a021c2a7016e01340378042809b2e045218158806f12f42c58029099604340fa4013801a0064024852d001e107c013817502060afc01b8e8f16022c1c629801319da1a5404980c90f1a29ec3ad8aec806f003400c80490a5a003c20f80270bca1a6c0ba82610442024c25e8b0719da1e3401c841c801b0064024852d001e107c01385e50d3605d43e382770ec6153409e858f071e2c0457f8b0718a63a0c66c8d3d19da0a9c4b289670f1a24dc49c86e301261afc1218281078209746328033077a003401b403381d6096412a81c31a5200cc0a88d248093009c2f2869b02ea003c00c87c7006a0bb411d8291048a0e5426781030a6e0ae40b582b5034e06a40338265016a033c06980d10f76002c20581130eae1e345b58b7518a63a0c66c8e151566095412e8919041a1d5468081df0da9009e0078019004e107c296804d0056022c19a8d9900a21cac0cf80d90f3e015402b86e3074e152c40880490b16062c5804051809a00ac00c80270a5a003c20f805100aa015c2a580d480a3022c6cc833502d601340158019004e14b4007841f0162152c07280d500a103962a58019020614b420f87c709920324043858b1a8603e476a8b010ffe3a0c2b1408b809a00ac00c80270a5a003c20f854d011607bc0cf80d900aa015c26588110b1603e4580860303160122045c0270a9a013401580190a5a003c20f808b00aa015c06ac4cb0b162c045818cd9020e0582045c0270a9a013401580190a5a003c20f87c70206381c1528b0116062c140258c531d06336467080eb04b2095425982a707820f0c4b386c91e860bf4019808b1a46078c694408b883e1324043812d0ffe03e2019c38504c205b444880330562100c200803b0fb24202026c027001e006402684231a3e022c0b583351b32074c05880c90e1603d41108029116a00845bc80d3028d03262a580d90032040c296841f0f8e132415b858b1602314c74185308117013421884250032009c296800f083e153404581ef03a2071c06c8e0f00aa015c31787691e1212146b282108117009c2a6804d08422c442118b27003214b4007841f0f8e022c02a80570c5e133c2428b0115fe33644b2891912ce24dc49c88c7118a2c4c12682231a5d022e00c852d001e107c3e381031c0e0a945808c531d0631c466c80eb04b20a9c1e1820112ce022c36482fd0b82036a026c02701aa0cd46cc804d0e560364072879f13ea09d2026c0d5066a05ac0078019004e107c093804d10da152c22d818904420adc1e4404d824e03546cc800f0032009c20f87c702ce051417080f513ea03245d6804d1165032600c81030a5a003c20f87c71d0631c466c82a707820b6410089671272032406d86c70b823ff414e41458032040c296841f0f8e0adc082804b16022c146298e8319b20cc467f825507820b642ca84631166031443282b0824f03546cc833502d60064013800f024e116c11083c9034e06a413280cf01a6002a093c0d5066a003c40680270032059c093822100520c8c0188133019e034c00e83f50355049e00c810310061fe4296841f0f8e0adc082804b1602314c7418cd9066209541e0859508c6031415840d5801e0064013841f0a9a049c436845b02f2062406a814482f30a7c15283c6828b003c0138019024e116c436880d040a0c8c17580a906fe06a4018838e824f009c0b6812703de071c06c82e51d9227d406a86290a9a) (ReplayFast.packedGroup 6 0x1b434d80ab002612a40be401380d602440a7800d058201b405182bf0026152c045840d01ce2bfc66e8b011d06314c29581030d2a010400c85c30952172c45c8e6b17d62a8442e87b906160d9a045c06b058201b40c0800d00d60b0403680a301220afc0a780130a961334049808b0ebe01043c68b7516d2385466e851511da23ac2d08a67007a06cc5a4408b8122003403582c100da028c731869b0156022a048c00d025601ae0c1806a806f09ec01b406b80da003403585e5016101ae2f2806d00d600343a2802b05c101de11c83b480d71794096807700d6004c03683351b3202442d1833502d604340d1406b8026152c208811510da01b400681030a560adc0738b0115fe2c146298e8319ba33fc75f90030782042c459838b0fee0b9c5048d4317d201ac6c381b10466093a096c2ef00da00ac1d185e5066901de015825680db003403b806d01fb278409e406d825a04fc165806d002603f403b82c1001a05140a3828504fe04aa0a3c00d0d9e0bac156414580ee0b2c07e82c100da004c00688bf004222e44ef838f110622240d481f3050a1b8c295814f014904fe036801301fa10342ad82ab000a2c1c6768aff19ba2c04741807705820034095876301261e340e081ef095222e4735885d0f7200948378bc9169223b418e413d858222fa07ec0fd025b1a6c006807702570b0471040fd801a01dc16088bf13be03f4254811a824f047c142819a823702ac0a683a90436085207ec00d00ee0b0445f89df015610f40368e630952022e0a6808b019d01de2f2802b00ee03f4089c1830c5d03f62f2802b015603f408a806d055601dc009886d0836156c00682e504e613340028aff16062c140c18d0519c233fc45980c90fee04340d180b9026e0e3c371822507da0fac00882e70f5e0e24630803f0369043616b81190bd6050c15187b306e103f601580770bca03d608f82ef05ca111a03bc00d00ee1794175818300561c2c3a2868c81830bac1ac4077802621b4036841b001a01dc0608115020614ac7d085e516022bfc58289e3005609d47418cdd19fe0f0c1e088b30f820e2c11788170eae08c2060c077002603043b1876b01c300ac06ac70901c1030603b80d5095e00ac17780ab07de0e0c18885e501823b0a06ac07700da0a94009886d0836156c006859115fe33744c789350bca00ac06a40f38296402206ac0ab05de278c6528ec306a60d7a03bc06d002600ac03b841b10da156c1528005160a33fc0648aff19ba00945808e8318a6003408a81030a5622cc1e087f7071631a45048be900d607a40e68b4880ef01dc3b5801300da106c436855b054a001457f8cdd004a2c0c6708d05099a0352077cda91692118436540e5814e38cc6dd40d581560bbc067832907da04dc0a5815104f2069464c820b08521b8c25c40cf81560bbc1be8311071e063c066c1a5018b17ac214407785de004c036841b10da156c1528005160a33fc0648aff19ba00946828d3d1602314c67980b720de263c47680c5005604dc0a580ab034a326403b80e3122a22cc07b811d014e0962064c12b100222ca03bc01300da106c2ad82a5000a2bfc66e886d20de23b44c78d3d016e33cc1778025160633846828b0118a6133403b80c5026e052c0d28c9901c6082c137824e818b0fb41f5833d104a0ff203bc01300da106c2ad82a5000a2bfc66e886d20de23b469e80b71606338468284cd0a36149c03b80c51912322a036c00d05ba32d42f2806c816f05443f34077854213fa036c18300d9004e00984a900ed028e15a8d6e80ef028c2f2801280b7075c105401d801a358c17840198206176a009c00d05fe00340c1802b002609d44f180fd097217a4622401380b6003400c8427005a040c295811503060074009858f16023a0c1e0838507862c0c4ce8c5315fe0b240c9802b004e0bac02a84cd016e217442f88a9086a10045f983291a5a160427e80c9020607a40e6807715c102de16481930056009c175800d0032133402d8115084e00b4081852b03060074009858f16023a0c1e182f707822c1467f8aff19ba314c02a80ab1166042c01287f707960e0c1948d2d09ea11bc05b80c983b216ca05bc10303d2085c0e680b7141103164c8898f104a14240a940b796920e3456f40b1866a3d5200ec16d053e007202dc00d05fe0b240c1802b0156016c1e9405f819a017a04ec1230139029e28d852702a5022e24d84f480bf05b416483d707a630c4640809d00be1eda02dc42902360d0c2f5818e80330aec4a4855c80270b24006853b0026153402a81350031013619a851c803b0b2401680a70351006619a82c9030a00740c880cf0139004e15d8758801b00342548019009a004c206854b001a21f429687c700b61cac06c82e5011604d40c181ef016e2c0457f8b031d06341466e899d009209747608155051602c438488b0816f022c02d80d905ca00640268013081a152c296858b019212bc26483a708b602a41e480f30335022e0068135011502c606c872b009a004c2a5800d10fa12d4476898b132225346c186e31241022e02d80d905ca071c02680130a96003443e8183033e0b0405b842d088e009c01b8aff05ae04dc3b58b3519ba00ec4c88dc90cd5016e006813500320134009840d0a96003443e852d0f8e060c05880c916022bfc5818e8319b2341466e8aaf054e)))) (q (q (ReplayFast.packedGroup 6 0x36a204bc0050952010400282bf029e004c03b84130a9613dc34d8aff19ba2c047418c531606012c027809704860b44014841901c614ac12c81ad014e1b8c3c486e70de6087c05181d5017a386c090812f1ae1029e0208005002601dc209854b057e13dc5808c53009e012c0a78b0719da1a6c04b82d1083214ac01480e304aa08a40b58b030f1a1d5c3ad8345052a07540f680bd0afe13f40df80b5024a04ca04bc04f0082001415f814f002601dc209854b09ee2c1c676869b160626745808e8318a6012c265800d01261e343ad8097020614ac00c82550d2a0bc47078a81081e04840978a0901ca377203bc077013f1a6c0024077800a012c0368013095200e2027c0050d36004c020800500ee13845838ced16062674027876304ee132c00684a9013e035c3c681c1014e117c47680bd124624840f288071b51029e00282770026010403b84e1160e33b43b1804b0a9a07ec02784a9013e035c3c680f703820e3c05380a905022bfc66e80a3160626745808e8301cd027e05380410a9a00143b180770026138457f8cdd01462c1c6768b03133a2c047418277013e024c3c681c103de03dc073c0a11c35035e3718285086e0eca053c013000a012c0f082470ce9028e43c8cf28143004c02084cb0a4a146400e404f800a004c02581e10ec609dc020854d001a053c03b841309c22c0457f8b0709521a6c6298e8319ba33b4027878d020614ac04986e70de6147c12c8b490d722fac52f8e4107860484097893d1b76263203bc0050026012c0f0806c80971794002c00d00960b94002851d03060014050800d00961d4c6cc807705ca168a050c005001a012c3a982e50082004c01b80a108b608e41dd40a1809600343a98005030605a401b82e505c2028405783f5028201c631883c4800b0034025875305ca039c015800d00961d4c17280e7000a010400980a300960b9422d802583060f1a002c0a300960b94006811f000a277c1238251009e0fa403880d71d9d00160c1804b05ca00343a980050e161a32002c0a310da004c406804b05ca00343a9811f04d206b41dd804108261534155800515fe2c0c5828cdd133a33fc01288b30192047407b811101de029c230800d1b762d24365898a814f01042a680251b76029a077c6fb15de230411f40a3801a012c3a982e50146039e4ef85ba814700ac05140a78082004c265800d0649028e025800f04c2060c025800f04c21024172815b008205b405182ab0c5d028e009880d022a012c02084cb0d262c0c5828ce1155e33fc459885d10be21940a08067078a1eb4327833b016a06343d78a5b141e0e94054407d93be1d141c9404d825e0bf463281951689012e006804b009a003402589df00da01040098c150a9a0a943498b0115fe3a0c6828cdd00ba040c295807d10fa1dac0ab8cf30a46263c1f586db104a24f4097847080fb0104025800d13be004c60a82a50d262bfc6828cdd00ba14ac0818b03133a2abc5808e8318a601b4265855505d6027c0518bf309ba07a40e686b91692383c03e87a9025e386a03ecbeb00fa01042a68013001a0d9c25082fb0d51028e0098041182a0a943498b03013e14ac0818aff19ba2c047418c530a9a1ff440386a3004a386c0f48121039a35c204fc1d9017901b613088be809700ac006804b00da060c078406d80960bac009880d008210ac265800d0a9a0a942c88b0116062c146298e83133a33fc036815b020614ac08a81f705b20f04459818d10be21945df809f039a31046b5409f8206147c07582b080db004c02084cb08560a942a68591160a33fc581899d15fe33745808c530096203443688b3004a032407b811d021201b404f88e9014e31a412c8b5d0d821c1204fc0410a9a009400984cb123e1afc3cc406d80820a9400984cb085620342a68591160a33fc43688b30212047407b80c9160626745808c53001a313c49188e9014e2bdc12c8bb908f61b2446b404b80262034020842b0996003415b806d066a028c081852b022a164c0258b0116062c146298e83133a33fc16c8183116606346cc885f177e1d143cf86e3189e310404f40a380da0cd402082b70026203421584cb001a056c436854b0b22060c5808b03160a3664629899d19fe22cc06480f7023a042404f86e30e8a1e7a04fc041056e004c40684cb01ca248a036c041056e004c406842b09961a4c5808b03160a3a0c4ce8cff17e6060c03681030a56045416c88b3031a0d2c009804108560adc3498b0519fe203408a88b302062c04741852b05b206345df81f709962c0c4ce8bf318a600340748c4f188207a2036c013008210ac15b869316062abc40684cb01461bec036885d10da0b8c0488067078a027c1b9839b0c7d01b6009880d0082132c21582b70d262c0c4ce8bf3160a33fc57f8cdd0a9a003445980c900da047448f80ef1315028e009804108560adc3498b03133a2abc670880d099603a4627892311d201b442e885f10da203421584cb0122019c32f820d06e61f2c0eb833e812305b41e986d3085101b6009804108560adc3498b0519fe2c04629880d1166032407b811d02120392020c041048a003465a40418bca0104122800d129222fa035ced31c720062020c2bb001a25240c185548027003403580fd00d601b4048801309520102045c121025e054a020c27b039d004e048806b0582) (q (ReplayFast.packedGroup 6 0x1429682a5012500b6003802d182a003c03488be812b001429684cb0a9227042c58b011d0601241538aff1a0a336406c82a50206080448c85e707aa268449f81511ba501a60038549182a27040458bb71a2611dc2428068801f001400389c1001e14bc1528ded16022c1467f808b0702024e08181fe811702ec45b402d805a01f445f800702e60226002852d0f8e10342a489c101b20a947d08103055e062458085e710021fdc74183d50c0d01f600280070a9227041bc80f5083602ec23b852f01b20a945808aff160a0abc66c8d0519fe08b40c188b30fee033c19483ed07ce052c41285090ab100b60028007138200b429782a500ae016417584cd00ca040c213859303fe2c02032c183000a02ac16a80c5059901660c9802680af001463f40078132001400382bb120a1c2430e404f800a15b43bd8905057600d4344803d800a1c6c38c805919a9001e0028905082a060c003401d800a15ac0e48de08017001438a834c800f001448282bb0eee1e143a28005057624143bb87a5006a0c9c00282bb120a1ddc3c28035052205ac04a4005800a269c005800710ba25d44bb8089136a26e44d780b11cf201b412382c110fa015c032800d00f9001e0038005134e007401e8089137226bc058854d0ed6022c049804f00da02c400682e50ea61e14390871f0755003615584c9082614ac081858916022bfc5818e831a7a2abc04080770019024e0028089137226bc00e8093009f0bac02740938116001404489af003a26e40588007134e01b40ab803d082609cc3b582a50a46040c295854d099216245808aff18a63a0c69e8d0501e602dc1418d9b20b2076c1e180f703d1022e00280891372269c02e4089800a269c20a8183000d00f600289a7007a26e409e403d8526007600289b5136209141fd4007800a269c005801d007a001c4dc89af00ae01f409c843d01620adc29581030992104c2a5858916022bfc5818e831a7a3384557807700ca021c23c8081001a1da45a48e0f0ade202409d400d810e03cc05b800d0d6902060d781e680cb39dc38485550342022201ec005134e002c4d889b51352244c15d8245003a378420380b31c463a8200ec005003a001c4dc89af01f9001e0058005072a26ac003401d800a269c4d8813c801700144dd8005136626dc1ca4005801612a40024013870e0e2c1c48b13025e0a2a006c8090ffe3142002c013000a00340584013803a0014006801305d600f4027c7450a05010615285008027003400289e300161dac020854d00260aac01e806d02ae104c2428aff1a7a341466e879110fa08f41f583ed1322263c28581db104a110449e8b73178900f60c1800a803b12a4005c03d0d360014006804f00161c3c05480888017013c002800d13c20204351808b013e09ec027800500420e3c00689e1003a1d5c60f82390e9a002c39187ce803b004c00e8065083e00f416280810a9613242c88b0719da2bfc66e80930f1a1cac04b409f80260074032841f007a0b14040854b099216445838ced15fe3374049804f000a00344f087630f1a1cac3518097809e001400689e1003a02042a5803d131e24d43e782368117004c00e8065083e00f416280810a9613242c88b0719da2bfc6828b011d06314c0498005001a013c4f0814f0a56040c12a878d014a1a5403b875b0b961ae47078a81081e04bc3518c6909420cbc05f820307cd020601e8005001a179421d4065807a001400685e50879013e2f2803d803a0014009800d0162153401e804f083e019426482ab090a021c5808b031d063384557802b00ae04e423c852b02060d8c03b8081169215ba040c10300ee004c40487ff1ae101de1c58121078101964f182eb12b5013e01e800d000a278c015805c8097149c25b4043854a146c1f2403d801a001438489e30101001e4f28006803b003400289e5072a1794003c2bb0aa9001600284a9013e012c027816b012e09ec03b8013001a001c054802907e60ef42f58065003a11341a784fb0936096a00ec8890da5001e027804b012e09ec20c816b008201dc2a58013082600142658093058a13dc5808aff16063a0c6828ce1133a028c3ab875b014e028400e803d124a248c23d88cb11d2001a01ec75b01261ff440380b50372001a00ec0130082013c03b809704f605ac00284130a960b1427b8b0301461d5c05380a10eb626746708b011d06024c265803d124a248c474801d0d922324003401d8082004c03b84130996003400e8da9070e04bc2d2403d802601040278077012e09ec0b580050826152c16284f71606028c3ab80a701421d6c4ce8ce115fe34145808e830126132c3fe8807016a001c36481b7124226144d08043021240b40454007807a083c530807b00de2be40038121009102d63ad85cb1c1e31a4090887300861282050c00501461d6c020801300ee104c2a582c509ee2c0c4ce8ce115fe34145808e831a26024c02784cb0a4a1464050831d14ce00f43648921124a26144bd808b100e054c1c58b5507ce065c1ae83be814f122c05e81d50a21028e0208005002601dc209854b058a13dc5838ced15fe33745808e831606024c051878d03de03dc05383c3054e0f040248e1b05fa0be41c3838b0ce602f2053c0050382010400980770826152c16284f71606267404984cb001a149405088ed01d202f4490880703be) (ReplayFast.packedGroup 6 0x1cc07f820b00de3dca03acaf7104a24ec2558d2e80e714bc06c80bb138a10ac0828b0119b2259c0d986bf04d901c60028241024610a41c883d280ab152452b404d800a0fda012c001085a0014012803f8ef60cd400089d900563062012c0050002009416086b080770b9404d4025800a00044ec8173000a001c012854908360004152803b022a14ac081802b0e1210fc2d68183010a32ec15780d91602179c6298e8318e203ac03b831b01b500ee012800103060382012c02b000a00040128183010900de081852b054a14fc28f87870b110096012802783060672012c005000e009421389c505920164580801b0082060c257853b0eee05b416a889f0d02090401585e901bd009600581f100020b2436f800b0139003e00582c9013a0e0a005c00506220c4c18782b3112a0d02000c0050002002c19a877b004e2aaa005c005001600944088007099600044ea800f0812009c1238261014a1c0c18382ab010e1524026401b854a396a009c00513aa0292000c0050026000401389db1d99000600280130ef60cd400389c10016003c204852f01b2006c2658811004e276c12382610f0a2a143e3810318e6231c38d8719014614ec2c580f916022bfc581806700e601fc7418cd91a0a26740009003030e248c477828a8027001400389c10016003c2048013004a132c013824704c21f1c29685490b162c0457f8b031d06041c6828ce1155e267415380491342055c0658703010e0aac3aa89fa804f00ac0054025801e002c00dc02b0581004e01282c9012e0bba005c005001627540538335000a003c00589d5014e0b940038055099a1024155801b004e01b412385490a5616245808aff18a63a0c682803702ae0554063832107d60fb41c4801320b206c400c8a37118219e201bc0050665009e002801b000e002c4ea80550556003c4e5880d00ea00b4171401b800a001c00589d500aa0aac266800f08120b0416482ef1396152408a852b0206391c5808b03160a060c7418ce119fe1ddc024807707863afc06488b30fee0b9c3d78aa300221b8c117401185563c6400b8c610616075c25f400b800a003c003801100160bac38580270ef61e943cf89db073e2704204808b176e344c265852f0b1614ec00d4027800a002c38582eb000e00440078027004b2704204809f160a33fc045824704c21f1c04a400b800a002c0128ecd13b6003c0038011006e116c08f80051d9a276c0c182e502d602bc03881a2806f00142bd81690a2d0096002800b05ca004400389c1001e1024155802516022bfc5828e8319b2341467f808b13b6091c1308ec900f21f1c29682a70a92055c395822d134100964e08fc30d220b8a005c005000e004427c89c1001e102429780d9056e37b45808b0518a6336467f808b13b6091c13087c702060064100809512ce0cc449a83351182122c03c821d0ae6002a008c0250022001438582e5004f1dcc1a34011800a0094172800f058202ac0088ecd030605ac0d18517023226540a14011800a001c266802505ca003c177852d058202ec05582c9138210242a482ab012606245808aff1606060c3fb8e831a0a33844ce8049004e068c05c8137071e1b8c11283ed002227ec173803f18c1009e05d852d0092133407182d700ee020c01d84b905ce1b8c630801f802e007c1074025800a003c16082ef01560b240038409012e0cd43bd80250e161e943cf80270ae6265427181cb06ae068c06981830355009e160801b83061c6c00d40258206036429680bb1382133415b859316022c146298e8319b233fc00c85c300ee020c11681bb1165003e002802713b600ac002800f066a009c4ea89db134e001c01b81490a5e109c050808b176e344c6f682b703060882007c005004e276c0158005004e276c00782e50049003e002802713b627544d38007001e106c0448477160a33fc045802b00f9003e002802713b600ac0074065885637ba02cc42700d1003e0028007054a009c4ea852f13b6269c007805900ca0bac2138069099a02b2007c005004e276c4ea80070856003a053c74500f10136081852b001a16245808aff1606344c7418d0519c20204026820d04f22682052c0050e8a0ee203cc00513e501d60038549101a10ac4e584cb054a3f0c5808aff16062c140158c531a0a2abc67f805509ba0324459802d023a042407b804300962c4c1f683e706e6052c03d807480ab1d140de402d8856045429583e2804f009c3a280051b15009e0028007005a0cd43bd802700f21e943c280570826015476688110826132c4e0871b0e320c9c0c08103014614ec07c8067026a05f2051c005121a0a5a02ac005066a1dec3c2872b0f4a2704766814900aa1c2c29787c702062c0427c82b7007a33642b989671182087203cc007138210ac0458bb71a2600ac02ac0050ef60cd476687a51bde0adc385402f800a1dec19a87a2804f0014016877b066a028c62b87a50f0a009c02a8005059e315c38d8327075a0b2c01781a880ab00143bd83350af605a403c4027866a0b3c01380ab00aa058c017c02f04d5028e016802b01430cd4013818302d5027e1528dee805b00b445f409992ce259446280c2812f001429687c7081a270406c82a51f42040c58085e718a63a0c66c825907aa020c10089190a52007c185893f14ee2a62049c2ab062d00b6015802c80d3))) (q (q (ReplayFast.packedGroup 6 0x3600280070ef60cd42bd81690536000442e82e3080a129c2684009800a1dec19a857b02d20a64000885d13b21c9c6be4007800a000400482e5000e241400e886f0eee3c42003c00905ca00340c18015000e116c01583c6800f00140068007002a00040c1800905ca3b244ea80190dc6099a00cc0050556272c7e18b03133a2abc670854910c621a4215880d099a3a7c7d989251246157c57c88c51546297c5e2833700f60714186820b079e076c47f401583060024015800505aa05b43bb82e5000221740a0860d068d0036002800905ca0004006886f0eee005400c852d13aa018a00cc00500120b94000800d10de005408a80071396106c2a480931602336474188631d92275400c8beb1f0a246437b81ef1d810066002801900020034437800905ca106c00389cb0556005408a8ec913aa15240498b03133a33845808e83099a05dc49288c30abe2a8c49288c7118a00941e1801f061500965068101051a071402d40199152000200ac11f008d00360138009800a00041508009001a0aec48282190039003600a8005000e002440684cf139600040c18777003200ac1508fc3160610ac55784dd19c22bfc2a4886910ba146c293852f13aa32840128adf163e178c0028b651a7a133c150802d00190096002854909160764195857d15c6251462d4015800e002440684cf139600040c1801900560a847e18b03133a00ec2158aaf09ba2c046298aff10d2009400a8037007900ee00287770002217439580d913aa30ec371803a807b152426782a10096096412a804315be08ac0ec832b193223c45714037800a1ddc267800110ba2c7c2f1803701b207344ea8b490dde00ee491894318b500de150825904aa06bc2214015800a1ee4004842b000e203426780190542272c7e18b03155e137457f8d3d1602336400081830eee00ac42e81ef01fe03b41168d27002a04dc77585e9051e1eda012c005001210ac003880d099e006415089cb1f862c0c55784dd19c22bfc69e8001030600ac2a488691f0a2c7c5b285e3004a00b603d8c610886052c1804025899e0036150800c8033001400080070012060c3bb842b1396133c42e82d5003214ec0168025003500b60b682e3022e2e2c20284290fe60f4c2f883c48033001c00481830856272c2428b03155e0064012c00516021ddc000885d02da1a0416a89cb00b200ac4ea82d28033000442e816d0856133c40682e300320dcc1948401073600ac1e280908033019c0438018802303fc0cc400d858610ba004c005000221740c18009120a0aa2004c0050306001c00089cb099a003420d854901262c0457f8b031d0634f44ce8009022a040c29583c107860f7c454801118ca0c0c1828925058e1bbc37d836a8023001c00680091396152420d809316023a0c08a81030a560f0c75f80491606338426680010abe3e145518177002100260c1800d0056001c012800512860022012c183001a00ac003854908360a84157893500110066002800110ba03347754009800a0bbc1d180ab0eee000442e80cf00321e6c25c80090c2d00660028c59094a03ea006c005000e13344e581830eee000442e816d05aa1a040068427003600ac58085e900b227541d7400d800a000442e816d08960d02003c03b009a001415089d90002217405d80d903061ddc15489c50a5e001c2158105160200ac66c870912ce259446089351b4e1294006857d0b0a24ca006c005000221744ec877705522714015816d05aa016402985eb05c60f4c12f839b0789001e00289d9000221740c182a90a5e27143bb80d901760a84003886910c6106c2a48477055e2c0449a8e8319b21f2425289670afa13f401580d5020631943034007800a2764000885d055227143bb816d0d02017c21380691602010429d872319450006002800700022764012800d066a1dec00c80b10a1a182401b8e3f0f8e14bc06c86e30e1a1c241d3806f083e040c15b831f007a021c035853b0b122c045818c531d06338412a90031d7e083423c8d0103be077435c4019800a00fc006c0050002276400c8777001a0bac30a400d800a001c000802d003201142a48777006e00ec29582a5004a107c4ec84c90b122c0c670806d010a021c0068479045e0014371820d03b60daa036c41f0a56040c15284c90a9216245808e8300ee2bfc6828c5316061f1c06c808304ba3b04153900304b20bf456981b3134238440a8813118c20a2c63488f915c5011600289d900890066002800113b2006417580558e1a187200cc005000200b401b8007007614ac08182a5004a107c4ec84c90032023403680870a92055c2c48b0115fe2c0c7418d05155e020403b8055064220240b8403b800a00ea00cc0370a5a1f1c26482ab083e0364081831f00de15240ab858916022bfc6298d05003209540aa80c71c2501be00282610d6100de00282470d6100b6002800113b200b4175870d03060a22016c005004a001c000818300e201bc016802b010900b6002852b02061324155842b138a0364016801b006e1fe44018b011d06336402c80770c0e0802038c00513b20b94764406f800a060c012800700022764026800509920aac21589c5017614bc06c810504ea2c045818b0518a633646708cff12ce259445988c10ff2200c495893311ce240c278846f08fe01c403a8bb91d66235412c82530d7e) (ReplayFast.packedGroup 5 0x144cb404180060b2a01fc003050900f60028234807700340b640398eba000201bc277000100d629580148063103400a402f82ea0002016c52f002900ae2c68014804f1e3400040258a920052011c001139e005200fc00d0c6100760068680803714b400a40198006003414283c6801f00540008005139a0262005c003000a223c123800b001e11b42b8839907a20ffc2144015800600d2009c00513a6092a001c00500020034001800718ea1a6c01c8a8e8007004c0068001000a05ac3c1869b0bca0e840558021058206946f4800280270004003801303c2003400a401780021f1c10982a70092283a00ac00507c1004e0028001000e1efc160800d18ea00240558021071e06a40d286d305e60b5a008c005000e1724006c4a90001002634d8000800f1794000c005000e00044ed872e800f0004003803500120034437816b0022004c00a845b06ee05fa00ac00500260024000800d10de05ac3bd800705d60b2c01181eb0779004e0088001001200344378007006a00ac009845b0441004e0028007001a0024000886f10ba0dec008802b05960d2406981330062098a008c005000e0004006886f10ba00240b58eeb00560314014400d800a001c004877b05d615ec0b48299000221740c1872506f5002600382eb006a0004004886f10c6106c2a484ed002602ec008852d002a0034265845b0b162c047418c7119b20a9c024802b078e040c00c82d907b100360038001001221bc00a8013002200d404b800c802b00143bb82eb13b21852008c001001221bc00380c105de0f74175803509da0044015862e802302ec40684cb0836218c1528def01b214bc5808b0318a633645578967045a231c2af8f85154600541968b13002212ca00ac37306de005c1864009800e0024006c02b0225002600380350012109c17582a5001a272c015801d00b22c0400d8065095e0142006c005000e0bac4ec80548013001c175810e800f001c0278005000e0cd4000885d001221bc0b58eeb002a003401583c70bd6116c16b80ab03450036002801500022174003800910de05ac775877b066a047c0d1816f0002001c004886f066a00542d1800c802b00140038001001221bc00684cd139621741bd861b02d63bac20d877b066a0adc00a852b0056164c5808c5318e2336400e80d90b86006200ec00513aa029a00cc103022a036480080db1232170458a8f84802b05ac01585eb0852068c1e280dd03f10036002800110ba0dec19a87171c7d002600280070ef60cd42bd8169053208e40028007001213344e5877b02d20cd42bd829904520adc0068103084e14ac2c9802f1602275462980d904a9)) (q (ReplayFast.packedGroup 4 0x100a000c0030016000402e4003800e004401b800f16ea344c033801505de0104012800d000600b401584af00e9005601b806700d2006c003803c801f00240078007048e01fc00088be801f00440038017001e005401e400f802e040c018803500d62c04741807718a62bfc69e8cd9000e00140818035006e147c00887c7045a400412e82a70782003c01c8032802f0044003805f006200dc004802500320b04000806f16022bfc7418cd91a0a012c00287c712ca259c49a88c5009e1b8c0138063007201545768017009201145f3815109fa01ec68a404f801200fc02680790c2d012e00d8004803f014416b401380a6016402f801d0096004c00f804e8027014c039806100d900360068012802b025c00a40038006049a03fc003001a046a019c003002a00340194005800a0034199402980060034014407d801a049203dc005025101e6001800d086d01d6006814c80030784000407380060ef2010c00d004101c6001800d075101be00084e1002901b60068003057901ae7d0801480d3391c00a40679f860052032c00306a9018e002800d0ef9017e006800518e9016e002800d113d0166002878080ab33f40004053801a05aa028c003011d013e0018314809b000c054404b801a00147464049800a1292023c00305a101162be80148087) (ReplayFast.packedGroup 2 0x7000a00bc000802300be1c1a000c0070002004c000804700e20164029805f003a002401480d3004204ca000c00700060004004803b04c201340d2800d00b6002a006c261007600fc0d4801f00c9002e03e80570266034c068801d0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700261 : (runProg 6 (evenMask 217) (s700261,get4 s700261 0) p700261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h40 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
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
  have good : Claims4 f s700261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z579,Z3320,Z579,Z579⟩,⟨Z1197,Z3882,Z1197,Z1197⟩,(R u40 Z1835 40)⟩,⟨⟨Z158,Z2815,Z158,Z158⟩,⟨Z748,Z3449,Z748,Z748⟩,(R u89 Z1317 89),(R Z2027 u104 104)⟩,⟨⟨Z266,Z3030,Z266,Z266⟩,⟨Z899,Z3615,Z899,Z899⟩,(R u25 Z1453 25),Z2242⟩,⟨⟨Z351,Z3226,Z351,Z351⟩,⟨(R Z1040 u116 116),Z3774,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1602,(R u109 Z2424 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2692 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z614,Z3339,Z614,Z614⟩,⟨Z1213,Z3910,Z1213,Z1213⟩,(R (R Z1896 u33 33) u45 45)⟩,⟨⟨Z181,Z2835,Z181,Z181⟩,⟨Z778,Z3495,Z778,Z778⟩,(R u89 Z1378 89),(R u40 Z2044 40)⟩,⟨⟨Z288,Z3075,Z288,Z288⟩,⟨(R Z930 u81 81),Z3651,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1509,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z396,Z3261,Z396,Z396⟩,⟨Z1078,Z3813,Z1078,Z1078⟩,Z1652,Z2484⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2744,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u109 Z659 109),Z3380,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1236,(R u40 Z1938 40)⟩,⟨⟨(R u1 Z206 1),Z2946,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z794,Z3530,Z794,Z794⟩,Z1407,(R u41 Z2121 41)⟩,⟨⟨Z306,Z3133,Z306,Z306⟩,⟨Z967,Z3697,Z967,Z967⟩,Z1557,(R Z2351 u45 45)⟩,⟨⟨Z479,Z3277,Z479,Z479⟩,⟨Z1119,Z3848,Z1119,Z1119⟩,(R Z1736 u33 33),(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2790,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z719,Z3424,Z719,Z719⟩,(R u25 Z1257 25),(R u40 Z1984 40)⟩,⟨⟨Z244,(R (R Z2995 u106 106) u121 121),Z244,Z244⟩,⟨Z816,Z3561,Z816,Z816⟩,Z1433,Z2195⟩,⟨⟨Z330,Z3180,Z330,Z330⟩,⟨Z997,Z3752,Z997,Z997⟩,Z1583,Z2391⟩,⟨⟨Z529,Z3301,Z529,Z529⟩,⟨Z1165,Z3866,Z1165,Z1165⟩,(R Z1787 u33 33),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z587,Z3324,Z587,Z587⟩,⟨Z1201,Z3886,Z1201,Z1201⟩,Z1846⟩,⟨⟨Z163,Z2819,Z163,Z163⟩,⟨Z758,Z3455,Z758,Z758⟩,(R Z1340 u94 94),(R u40 Z2032 40)⟩,⟨⟨Z270,(R (R Z3049 u107 107) u121 121),Z270,Z270⟩,⟨(R Z906 u17 17),Z3619,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1465 25),Z2266⟩,⟨⟨(R u40 Z360 40),Z3232,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1045,Z3780,Z1045,Z1045⟩,Z1627,(R u40 Z2440 40)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2705,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z618,Z3345,Z618,Z618⟩,⟨Z1218,Z3916,Z1218,Z1218⟩,Z1901⟩,⟨⟨Z185,(R u40 Z2846 40),Z185,Z185⟩,⟨Z782,Z3505,Z782,Z782⟩,(R u89 Z1382 89),(R u40 Z2048 40)⟩,⟨⟨Z292,Z3097,Z292,Z292⟩,⟨Z936,Z3663,Z936,Z936⟩,Z1513,(R u109 Z2326 109)⟩,⟨⟨(R Z404 u104 104),Z3265,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1091 u81 81),Z3824,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1656 u94 94),(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2748,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z677,Z3390,Z677,Z677⟩,Z1240,Z1949⟩,⟨⟨(R u1 Z213 1),Z2960,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z804,Z3536,Z804,Z804⟩,Z1411,(R u41 Z2127 41)⟩,⟨⟨Z310,Z3158,Z310,Z310⟩,⟨Z972,Z3704,Z972,Z972⟩,Z1561,(R u109 Z2363 109)⟩,⟨⟨Z497,Z3281,Z497,Z497⟩,⟨(R (R Z1143 u94 94) u118 118),Z3854,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1754,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z146,Z2794,Z146,Z146⟩,⟨(R Z723 u94 94),Z3430,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u89 Z1273 89),Z1995⟩,⟨⟨Z251,Z3004,Z251,Z251⟩,⟨Z820,Z3568,Z820,Z820⟩,Z1437,Z2230⟩,⟨⟨Z334,(R (R Z3206 u94 94) u118 118),Z334,Z334⟩,⟨Z1005,Z3758,Z1005,Z1005⟩,Z1587,Z2401⟩,⟨⟨(R Z538 u9 9),Z3305,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1171,Z3870,Z1171,Z1171⟩,Z1797,(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2648,Z35,Z35⟩,⟨Z594,Z3328,Z594,Z594⟩,⟨Z1205,Z3898,Z1205,Z1205⟩,(R (R Z1865 u104 104) u116 116)⟩,⟨⟨Z173,Z2823,Z173,Z173⟩,⟨Z769,Z3463,Z769,Z769⟩,(R u25 Z1355 25),(R u40 Z2036 40)⟩,⟨⟨Z277,Z3055,Z277,Z277⟩,⟨Z921,Z3635,Z921,Z921⟩,(R u89 Z1485 89),(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z381,Z3236,Z381,Z381⟩,⟨Z1057,Z3787,Z1057,Z1057⟩,Z1631,Z2467⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2725 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z643 u9 9) u45 45),Z3353,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,Z1228,(R u109 Z1912 109)⟩,⟨⟨Z189,(R u40 Z2859 40),Z189,Z189⟩,⟨Z786,Z3512,Z786,Z786⟩,Z1399,(R u40 Z2053 40)⟩,⟨⟨Z297,(R Z3103 u116 116),Z297,Z297⟩,⟨Z944,Z3670,Z944,Z944⟩,Z1517,Z2342⟩,⟨⟨Z471,Z3269,Z471,Z471⟩,⟨Z1101,Z3829,Z1101,Z1101⟩,Z1725,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2752,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z693,Z3395,Z693,Z693⟩,Z1244,Z1968⟩,⟨⟨(R u65 Z226 65),Z2964,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z808,Z3542,Z808,Z808⟩,Z1425,(R u41 Z2173 41)⟩,⟨⟨Z317,Z3166,Z317,Z317⟩,⟨(R Z985 u81 81),Z3713,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1568,Z2370⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3291,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3858,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R (R Z1763 u97 97) u106 106),(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z150,Z2801,Z150,Z150⟩,⟨Z736,Z3436,Z736,Z736⟩,(R u25 Z1289 25),Z2017⟩,⟨⟨Z258,Z3009,Z258,Z258⟩,⟨Z824,Z3577,Z824,Z824⟩,Z1441,Z2234⟩,⟨⟨Z341,(R (R Z3210 u94 94) u118 118),Z341,Z341⟩,⟨Z1012,Z3762,Z1012,Z1012⟩,Z1594,(R u109 Z2410 109)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3309,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨Z1177,Z3874,Z1177,Z1177⟩,(R (R Z1815 u97 97) u107 107),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2681,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z601,Z3333,Z601,Z601⟩,⟨Z1209,Z3904,Z1209,Z1209⟩,(R (R Z1870 u104 104) u116 116)⟩,⟨⟨Z177,Z2830,Z177,Z177⟩,⟨Z774,Z3488,Z774,Z774⟩,(R u89 Z1368 89),(R u40 Z2040 40)⟩,⟨⟨Z284,Z3062,Z284,Z284⟩,⟨Z926,Z3644,Z926,Z926⟩,Z1502,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z387,Z3248,Z387,Z387⟩,⟨Z1070,Z3799,Z1070,Z1070⟩,Z1642,Z2477⟩⟩,⟨⟨⟨Z87,Z2737,Z87,Z87⟩,⟨(R u109 Z648 109),Z3372,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1232,(R u40 Z1928 40)⟩,⟨⟨(R u1 Z199 1),(R (R (R Z2889 u104 104) u116 116) u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z790,Z3522,Z790,Z790⟩,Z1403,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z302,Z3109,Z302,Z302⟩,⟨Z954,Z3690,Z954,Z954⟩,Z1525,Z2346⟩,⟨⟨Z475,Z3273,Z475,Z475⟩,⟨Z1114,Z3842,Z1114,Z1114⟩,Z1732,Z2522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2757,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z697,Z3413,Z697,Z697⟩,Z1248,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨(R u65 Z233 65),Z2983,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z812,Z3555,Z812,Z812⟩,Z1429,(R u41 Z2183 41)⟩,⟨⟨Z322,Z3176,Z322,Z322⟩,⟨Z991,Z3725,Z991,Z991⟩,Z1572,Z2387⟩,⟨⟨Z518,Z3296,Z518,Z518⟩,⟨Z1161,Z3862,Z1161,Z1161⟩,Z1773,Z2575⟩⟩,⟨⟨⟨Z154,Z2805,Z154,Z154⟩,⟨Z742,Z3443,Z742,Z742⟩,(R u25 Z1297 25),Z2022⟩,⟨⟨Z262,Z3019,Z262,Z262⟩,⟨Z894,Z3595,Z894,Z894⟩,Z1445,Z2238⟩,⟨⟨Z345,Z3222,Z345,Z345⟩,⟨Z1036,Z3767,Z1036,Z1036⟩,Z1598,Z2417⟩,⟨⟨Z568,Z3315,Z568,Z568⟩,⟨Z1189,Z3878,Z1189,Z1189⟩,(R u40 Z1825 40),Z2635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z580,Z3321,Z580,Z580⟩,⟨Z1198,Z3883,Z1198,Z1198⟩,(R u40 Z1836 40)⟩,⟨⟨Z159,Z2816,Z159,Z159⟩,⟨Z749,Z3451,Z749,Z749⟩,(R u89 Z1318 89),(R Z2028 u104 104)⟩,⟨⟨Z267,Z3032,Z267,Z267⟩,⟨Z901,Z3616,Z901,Z901⟩,(R u25 Z1459 25),Z2243⟩,⟨⟨Z352,Z3227,Z352,Z352⟩,⟨(R Z1041 u116 116),Z3775,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1605,Z2428⟩⟩,⟨⟨⟨Z61,(R u49 Z2694 49),Z61,Z61⟩,⟨Z615,Z3340,Z615,Z615⟩,⟨Z1214,Z3911,Z1214,Z1214⟩,(R (R Z1897 u33 33) u45 45)⟩,⟨⟨Z182,Z2839,Z182,Z182⟩,⟨Z779,Z3496,Z779,Z779⟩,(R u89 Z1379 89),(R u40 Z2045 40)⟩,⟨⟨Z289,Z3077,Z289,Z289⟩,⟨(R Z932 u81 81),Z3654,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1510,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨(R Z401 u104 104),Z3262,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1082,Z3816,Z1082,Z1082⟩,(R Z1653 u94 94),(R Z2485 u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2745,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u109 Z660 109),Z3385,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1237,(R u40 Z1939 40)⟩,⟨⟨(R u1 Z207 1),Z2957,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z795,Z3531,Z795,Z795⟩,Z1408,(R u41 Z2123 41)⟩,⟨⟨Z307,(R u109 Z3134 109),Z307,Z307⟩,⟨Z968,Z3699,Z968,Z968⟩,Z1558,(R u109 Z2357 109)⟩,⟨⟨(R Z483 u9 9),Z3278,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1121,Z3849,Z1121,Z1121⟩,(R Z1737 u33 33),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2791,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z720 u94 94),Z3425,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u25 Z1261 25),(R u40 Z1985 40)⟩,⟨⟨Z247,(R (R Z2996 u106 106) u121 121),Z247,Z247⟩,⟨Z817,Z3563,Z817,Z817⟩,Z1434,Z2223⟩,⟨⟨Z331,Z3181,Z331,Z331⟩,⟨Z998,Z3753,Z998,Z998⟩,Z1584,Z2392⟩,⟨⟨Z530,Z3302,Z530,Z530⟩,⟨Z1166,Z3867,Z1166,Z1166⟩,(R Z1788 u33 33),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z588,Z3325,Z588,Z588⟩,⟨Z1202,Z3893,Z1202,Z1202⟩,Z1848⟩,⟨⟨Z164,Z2820,Z164,Z164⟩,⟨Z760,Z3456,Z760,Z760⟩,Z1341,(R u40 Z2033 40)⟩,⟨⟨Z272,(R (R Z3051 u107 107) u121 121),Z272,Z272⟩,⟨(R Z907 u17 17),Z3620,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1466 25),Z2267⟩,⟨⟨(R u40 Z362 40),Z3233,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1046,Z3782,Z1046,Z1046⟩,Z1628,(R u40 Z2446 40)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2718 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z620,Z3347,Z620,Z620⟩,Z1219,(R u109 Z1905 109)⟩,⟨⟨Z186,(R u40 Z2850 40),Z186,Z186⟩,⟨Z783,Z3506,Z783,Z783⟩,(R u89 Z1383 89),(R u40 Z2049 40)⟩,⟨⟨Z293,(R Z3099 u116 116),Z293,Z293⟩,⟨Z941,Z3665,Z941,Z941⟩,Z1514,Z2329⟩,⟨⟨(R Z405 u104 104),Z3266,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1093 u81 81),Z3826,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1658 u94 94),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2749,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z678,Z3392,Z678,Z678⟩,Z1241,Z1955⟩,⟨⟨Z218,Z2961,Z218,Z218⟩,⟨Z805,Z3538,Z805,Z805⟩,Z1412,Z2143⟩,⟨⟨Z314,Z3163,Z314,Z314⟩,⟨Z980,Z3706,Z980,Z980⟩,Z1562,(R u109 Z2364 109)⟩,⟨⟨Z499,Z3282,Z499,Z499⟩,⟨(R Z1144 u118 118),Z3855,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1757,(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z147,Z2795,Z147,Z147⟩,⟨Z724,Z3432,Z724,Z724⟩,(R u89 Z1277 89),Z2003⟩,⟨⟨Z255,Z3005,Z255,Z255⟩,⟨Z821,Z3570,Z821,Z821⟩,Z1438,Z2231⟩,⟨⟨Z335,(R Z3207 u94 94),Z335,Z335⟩,⟨Z1009,Z3759,Z1009,Z1009⟩,Z1588,Z2402⟩,⟨⟨Z543,Z3306,Z543,Z543⟩,⟨Z1172,Z3871,Z1172,Z1172⟩,Z1798,(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z595,Z3330,Z595,Z595⟩,⟨Z1206,Z3901,Z1206,Z1206⟩,(R (R Z1867 u104 104) u116 116)⟩,⟨⟨Z174,Z2827,Z174,Z174⟩,⟨Z771,Z3464,Z771,Z771⟩,(R u25 Z1356 25),(R u40 Z2037 40)⟩,⟨⟨Z281,Z3056,Z281,Z281⟩,⟨Z922,Z3637,Z922,Z922⟩,(R u89 Z1490 89),(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z382,Z3245,Z382,Z382⟩,⟨Z1058,Z3792,Z1058,Z1058⟩,Z1632,Z2471⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2726 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z644 u9 9) u45 45),Z3355,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,Z1229,Z1913⟩,⟨⟨Z191,Z2862,Z191,Z191⟩,⟨Z787,Z3515,Z787,Z787⟩,Z1400,(R u40 Z2055 40)⟩,⟨⟨Z298,(R Z3104 u116 116),Z298,Z298⟩,⟨Z945,Z3672,Z945,Z945⟩,Z1518,Z2343⟩,⟨⟨Z472,Z3270,Z472,Z472⟩,⟨Z1102,Z3830,Z1102,Z1102⟩,Z1726,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2753,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z694,Z3397,Z694,Z694⟩,Z1245,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨(R u65 Z227 65),Z2966,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z809,Z3543,Z809,Z809⟩,Z1426,(R u41 Z2174 41)⟩,⟨⟨Z318,Z3167,Z318,Z318⟩,⟨(R Z986 u81 81),Z3716,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1569,Z2371⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3292,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1148,Z3859,Z1148,Z1148⟩,Z1765,(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z151,Z2802,Z151,Z151⟩,⟨Z737,Z3437,Z737,Z737⟩,(R u25 Z1290 25),Z2019⟩,⟨⟨Z259,Z3016,Z259,Z259⟩,⟨Z826,Z3579,Z826,Z826⟩,Z1442,Z2235⟩,⟨⟨Z342,Z3211,Z342,Z342⟩,⟨Z1014,Z3763,Z1014,Z1014⟩,Z1595,(R u109 Z2411 109)⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3310,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨Z1182,Z3875,Z1182,Z1182⟩,(R (R Z1817 u97 97) u107 107),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2686 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z610,Z3335,Z610,Z610⟩,⟨Z1210,Z3907,Z1210,Z1210⟩,Z1871⟩,⟨⟨Z178,Z2831,Z178,Z178⟩,⟨Z775,Z3489,Z775,Z775⟩,(R u89 Z1369 89),(R u40 Z2041 40)⟩,⟨⟨Z285,Z3066,Z285,Z285⟩,⟨Z927,Z3645,Z927,Z927⟩,Z1503,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z390,Z3249,Z390,Z390⟩,⟨Z1071,Z3803,Z1071,Z1071⟩,Z1649,Z2480⟩⟩,⟨⟨⟨Z88,Z2738,Z88,Z88⟩,⟨(R u109 Z653 109),Z3375,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1233,(R u40 Z1935 40)⟩,⟨⟨(R u1 Z200 1),(R (R Z2890 u104 104) u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z791,Z3524,Z791,Z791⟩,Z1404,(R u41 Z2118 41)⟩,⟨⟨Z303,Z3114,Z303,Z303⟩,⟨Z955,Z3691,Z955,Z955⟩,Z1553,Z2347⟩,⟨⟨Z476,Z3274,Z476,Z476⟩,⟨Z1116,Z3843,Z1116,Z1116⟩,(R Z1733 u33 33),(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z702,Z3417,Z702,Z702⟩,Z1249,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨(R u65 Z237 65),Z2985,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z813,Z3557,Z813,Z813⟩,Z1430,(R u41 Z2184 41)⟩,⟨⟨Z323,Z3177,Z323,Z323⟩,⟨Z992,Z3726,Z992,Z992⟩,Z1573,Z2388⟩,⟨⟨Z519,Z3298,Z519,Z519⟩,⟨Z1162,Z3863,Z1162,Z1162⟩,Z1774,(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z155,Z2806,Z155,Z155⟩,⟨Z745,Z3445,Z745,Z745⟩,(R u25 Z1298 25),(R Z2024 u104 104)⟩,⟨⟨Z263,(R Z3020 u57 57),Z263,Z263⟩,⟨Z895,Z3598,Z895,Z895⟩,Z1446,Z2239⟩,⟨⟨Z346,Z3223,Z346,Z346⟩,⟨(R Z1037 u116 116),Z3769,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1599,Z2418⟩,⟨⟨Z569,Z3317,Z569,Z569⟩,⟨Z1193,Z3879,Z1193,Z1193⟩,Z1827,Z2636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z581,Z3322,Z581,Z581⟩,⟨Z1199,Z3884,Z1199,Z1199⟩,(R u40 Z1837 40)⟩,⟨⟨Z160,Z2817,Z160,Z160⟩,⟨Z756,Z3452,Z756,Z756⟩,(R u89 Z1323 89),Z2029⟩,⟨⟨Z268,(R (R Z3046 u107 107) u121 121),Z268,Z268⟩,⟨Z902,Z3617,Z902,Z902⟩,(R u25 Z1460 25),Z2245⟩,⟨⟨Z353,Z3228,Z353,Z353⟩,⟨Z1042,Z3776,Z1042,Z1042⟩,Z1606,Z2435⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2699 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z616,Z3341,Z616,Z616⟩,⟨Z1215,Z3914,Z1215,Z1215⟩,(R u109 Z1899 109)⟩,⟨⟨Z183,Z2840,Z183,Z183⟩,⟨Z780,Z3500,Z780,Z780⟩,(R u89 Z1380 89),(R u40 Z2046 40)⟩,⟨⟨Z290,Z3078,Z290,Z290⟩,⟨(R Z933 u81 81),Z3656,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1511,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨(R Z402 u104 104),Z3263,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1089 u81 81),Z3822,(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R Z1654 u94 94),(R Z2486 u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z671,Z3386,Z671,Z671⟩,Z1238,(R u40 Z1940 40)⟩,⟨⟨(R u1 Z211 1),Z2958,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z796,Z3533,Z796,Z796⟩,Z1409,(R u41 Z2124 41)⟩,⟨⟨Z308,Z3135,Z308,Z308⟩,⟨Z969,Z3701,Z969,Z969⟩,Z1559,(R u109 Z2358 109)⟩,⟨⟨(R Z484 u9 9),Z3279,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1127,Z3852,Z1127,Z1127⟩,Z1750,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z139,Z2792,Z139,Z139⟩,⟨(R Z721 u94 94),Z3427,(R Z721 u94 94),(R Z721 u94 94)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u40 Z1986 40)⟩,⟨⟨Z249,(R (R Z2997 u106 106) u121 121),Z249,Z249⟩,⟨Z818,Z3564,Z818,Z818⟩,Z1435,Z2228⟩,⟨⟨Z332,Z3182,Z332,Z332⟩,⟨Z999,Z3755,Z999,Z999⟩,Z1585,Z2399⟩,⟨⟨Z531,Z3303,Z531,Z531⟩,⟨Z1169,Z3868,Z1169,Z1169⟩,(R Z1789 u33 33),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2646,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z590,Z3326,Z590,Z590⟩,⟨Z1203,Z3896,Z1203,Z1203⟩,Z1853⟩,⟨⟨Z165,Z2821,Z165,Z165⟩,⟨Z767,Z3458,Z767,Z767⟩,(R u25 Z1343 25),(R u40 Z2034 40)⟩,⟨⟨Z275,Z3052,Z275,Z275⟩,⟨(R Z908 u17 17),Z3632,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1471,Z2268⟩,⟨⟨(R u40 Z366 40),Z3234,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1051,Z3783,Z1051,Z1051⟩,Z1629,Z2458⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2719 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z621,Z3351,Z621,Z621⟩,Z1221,(R u109 Z1906 109)⟩,⟨⟨Z187,(R u40 Z2852 40),Z187,Z187⟩,⟨Z784,Z3509,Z784,Z784⟩,Z1392,(R u40 Z2050 40)⟩,⟨⟨Z294,(R Z3100 u116 116),Z294,Z294⟩,⟨Z942,Z3666,Z942,Z942⟩,Z1515,Z2340⟩,⟨⟨Z459,Z3267,Z459,Z459⟩,⟨(R Z1094 u81 81),Z3827,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1712,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2750,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z681,Z3393,Z681,Z681⟩,Z1242,Z1957⟩,⟨⟨(R u65 Z221 65),Z2962,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z806,Z3539,Z806,Z806⟩,Z1413,(R u41 Z2171 41)⟩,⟨⟨Z315,Z3164,Z315,Z315⟩,⟨Z981,Z3708,Z981,Z981⟩,Z1563,(R u109 Z2365 109)⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3283,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3856,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R (R Z1760 u97 97) u106 106),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z148,Z2796,Z148,Z148⟩,⟨Z728,Z3433,Z728,Z728⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2015⟩,⟨⟨Z256,Z3006,Z256,Z256⟩,⟨Z822,Z3572,Z822,Z822⟩,Z1439,Z2232⟩,⟨⟨Z336,(R (R Z3208 u94 94) u118 118),Z336,Z336⟩,⟨Z1010,Z3760,Z1010,Z1010⟩,Z1589,(R Z2403 u45 45)⟩,⟨⟨Z544,Z3307,Z544,Z544⟩,⟨Z1173,Z3872,Z1173,Z1173⟩,Z1801,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z599,Z3331,Z599,Z599⟩,⟨Z1207,Z3902,Z1207,Z1207⟩,(R Z1868 u116 116)⟩,⟨⟨Z175,Z2828,Z175,Z175⟩,⟨Z772,Z3465,Z772,Z772⟩,(R u25 Z1357 25),(R u40 Z2038 40)⟩,⟨⟨Z282,Z3060,Z282,Z282⟩,⟨Z924,Z3639,Z924,Z924⟩,(R u89 Z1491 89),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z384,Z3246,Z384,Z384⟩,⟨(R Z1067 u17 17),Z3793,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1640,Z2473⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2731 u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z646,Z3359,Z646,Z646⟩,Z1230,Z1924⟩,⟨⟨Z194,Z2875,Z194,Z194⟩,⟨Z788,Z3519,Z788,Z788⟩,Z1401,(R u40 Z2056 40)⟩,⟨⟨Z299,Z3105,Z299,Z299⟩,⟨Z946,Z3680,Z946,Z946⟩,Z1519,Z2344⟩,⟨⟨Z473,Z3271,Z473,Z473⟩,⟨Z1104,Z3831,Z1104,Z1104⟩,Z1727,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z695,Z3399,Z695,Z695⟩,Z1246,(R Z1972 u104 104)⟩,⟨⟨(R u65 Z231 65),(R Z2970 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z810,Z3548,Z810,Z810⟩,Z1427,(R u41 Z2181 41)⟩,⟨⟨Z319,Z3168,Z319,Z319⟩,⟨(R Z988 u81 81),Z3719,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1570,Z2375⟩,⟨⟨Z512,Z3293,Z512,Z512⟩,⟨Z1159,Z3860,Z1159,Z1159⟩,Z1770,(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z152,Z2803,Z152,Z152⟩,⟨Z739,Z3439,Z739,Z739⟩,(R u25 Z1291 25),Z2020⟩,⟨⟨Z260,Z3017,Z260,Z260⟩,⟨Z827,Z3589,Z827,Z827⟩,Z1443,Z2236⟩,⟨⟨Z343,Z3219,Z343,Z343⟩,⟨Z1015,Z3764,Z1015,Z1015⟩,Z1596,(R u109 Z2412 109)⟩,⟨⟨Z565,Z3312,Z565,Z565⟩,⟨Z1183,Z3876,Z1183,Z1183⟩,Z1818,(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2687 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z612,Z3336,Z612,Z612⟩,⟨Z1211,Z3908,Z1211,Z1211⟩,(R (R Z1892 u33 33) u45 45)⟩,⟨⟨Z179,Z2832,Z179,Z179⟩,⟨Z776,Z3491,Z776,Z776⟩,(R u89 Z1370 89),(R u40 Z2042 40)⟩,⟨⟨Z286,Z3073,Z286,Z286⟩,⟨Z928,Z3647,Z928,Z928⟩,Z1504,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z391,Z3258,Z391,Z391⟩,⟨Z1072,Z3806,Z1072,Z1072⟩,Z1650,(R Z2482 u104 104)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u109 Z654 109),Z3376,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1234,(R u40 Z1936 40)⟩,⟨⟨(R u1 Z201 1),(R (R Z2891 u104 104) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z792,Z3525,Z792,Z792⟩,Z1405,(R u41 Z2119 41)⟩,⟨⟨Z304,(R (R Z3130 u45 45) u57 57),Z304,Z304⟩,⟨(R Z960 u17 17),Z3692,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1555,Z2348⟩,⟨⟨Z477,Z3275,Z477,Z477⟩,⟨Z1117,Z3845,Z1117,Z1117⟩,(R Z1734 u33 33),(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2787,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z715,Z3418,Z715,Z715⟩,Z1251,Z1977⟩,⟨⟨(R u65 Z238 65),Z2990,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z814,Z3559,Z814,Z814⟩,Z1431,(R u41 Z2185 41)⟩,⟨⟨Z328,Z3178,Z328,Z328⟩,⟨Z993,Z3730,Z993,Z993⟩,Z1581,Z2389⟩,⟨⟨Z520,Z3299,Z520,Z520⟩,⟨Z1163,Z3864,Z1163,Z1163⟩,Z1784,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z156,Z2807,Z156,Z156⟩,⟨Z746,Z3446,Z746,Z746⟩,Z1314,(R Z2025 u104 104)⟩,⟨⟨Z264,(R Z3023 u57 57),Z264,Z264⟩,⟨Z896,Z3613,Z896,Z896⟩,Z1447,Z2240⟩,⟨⟨Z347,Z3224,Z347,Z347⟩,⟨(R Z1038 u116 116),Z3771,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1600,(R u109 Z2422 109)⟩,⟨⟨Z573,Z3318,Z573,Z573⟩,⟨Z1195,Z3880,Z1195,Z1195⟩,Z1828,Z2637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2643,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z586,Z3323,Z586,Z586⟩,⟨Z1200,Z3885,Z1200,Z1200⟩,Z1842⟩,⟨⟨Z161,Z2818,Z161,Z161⟩,⟨Z757,Z3454,Z757,Z757⟩,(R u89 Z1324 89),(R u40 Z2031 40)⟩,⟨⟨Z269,(R (R Z3048 u107 107) u121 121),Z269,Z269⟩,⟨Z903,Z3618,Z903,Z903⟩,(R u25 Z1464 25),Z2247⟩,⟨⟨(R u40 Z357 40),Z3231,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1044,Z3778,Z1044,Z1044⟩,Z1611,(R u40 Z2437 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2700 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z617,Z3343,Z617,Z617⟩,⟨Z1216,Z3915,Z1216,Z1216⟩,Z1900⟩,⟨⟨Z184,(R u40 Z2843 40),Z184,Z184⟩,⟨Z781,Z3503,Z781,Z781⟩,(R u89 Z1381 89),(R u40 Z2047 40)⟩,⟨⟨Z291,Z3090,Z291,Z291⟩,⟨(R Z934 u81 81),Z3661,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1512,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨(R Z403 u104 104),Z3264,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1090 u81 81),Z3823,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R Z1655 u94 94),(R Z2487 u104 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2747,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z676,Z3388,Z676,Z676⟩,Z1239,Z1943⟩,⟨⟨(R u1 Z212 1),Z2959,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z797,Z3534,Z797,Z797⟩,Z1410,(R u41 Z2125 41)⟩,⟨⟨Z309,(R u109 Z3139 109),Z309,Z309⟩,⟨Z970,Z3703,Z970,Z970⟩,Z1560,(R u109 Z2359 109)⟩,⟨⟨Z496,Z3280,Z496,Z496⟩,⟨(R Z1142 u94 94),Z3853,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1751,(R u49 Z2529 49)⟩⟩,⟨⟨⟨Z141,Z2793,Z141,Z141⟩,⟨(R Z722 u94 94),Z3428,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1272 89),(R u40 Z1987 40)⟩,⟨⟨Z250,Z2999,Z250,Z250⟩,⟨Z819,Z3566,Z819,Z819⟩,Z1436,Z2229⟩,⟨⟨Z333,Z3184,Z333,Z333⟩,⟨Z1003,Z3756,Z1003,Z1003⟩,Z1586,Z2400⟩,⟨⟨(R Z536 u9 9),Z3304,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1170,Z3869,Z1170,Z1170⟩,(R Z1791 u33 33),Z2600⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2647,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z591,Z3327,Z591,Z591⟩,⟨Z1204,Z3897,Z1204,Z1204⟩,Z1859⟩,⟨⟨Z172,Z2822,Z172,Z172⟩,⟨Z768,Z3460,Z768,Z768⟩,(R u25 Z1345 25),(R u40 Z2035 40)⟩,⟨⟨Z276,Z3054,Z276,Z276⟩,⟨Z920,Z3633,Z920,Z920⟩,(R u89 Z1484 89),Z2269⟩,⟨⟨Z374,Z3235,Z374,Z374⟩,⟨Z1056,Z3784,Z1056,Z1056⟩,Z1630,Z2462⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2720 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z626,Z3352,Z626,Z626⟩,Z1227,(R u109 Z1911 109)⟩,⟨⟨Z188,(R u40 Z2856 40),Z188,Z188⟩,⟨Z785,Z3510,Z785,Z785⟩,Z1394,(R u40 Z2051 40)⟩,⟨⟨Z295,(R Z3102 u116 116),Z295,Z295⟩,⟨Z943,Z3668,Z943,Z943⟩,Z1516,Z2341⟩,⟨⟨Z470,Z3268,Z470,Z470⟩,⟨Z1095,Z3828,Z1095,Z1095⟩,Z1724,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z113,Z2751,Z113,Z113⟩,⟨Z692,Z3394,Z692,Z692⟩,Z1243,Z1959⟩,⟨⟨(R u65 Z225 65),Z2963,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z807,Z3540,Z807,Z807⟩,Z1414,(R u41 Z2172 41)⟩,⟨⟨Z316,Z3165,Z316,Z316⟩,⟨(R Z984 u81 81),Z3710,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1567,Z2369⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3284,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3857,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R (R Z1762 u97 97) u106 106),Z2548⟩⟩,⟨⟨⟨Z149,Z2797,Z149,Z149⟩,⟨Z735,Z3434,Z735,Z735⟩,Z1288,Z2016⟩,⟨⟨Z257,Z3008,Z257,Z257⟩,⟨Z823,Z3575,Z823,Z823⟩,Z1440,Z2233⟩,⟨⟨Z340,(R (R Z3209 u94 94) u118 118),Z340,Z340⟩,⟨Z1011,Z3761,Z1011,Z1011⟩,Z1593,(R Z2408 u45 45)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3308,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,⟨Z1174,Z3873,Z1174,Z1174⟩,Z1810,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z600,Z3332,Z600,Z600⟩,⟨Z1208,Z3903,Z1208,Z1208⟩,(R (R Z1869 u104 104) u116 116)⟩,⟨⟨Z176,Z2829,Z176,Z176⟩,⟨Z773,Z3467,Z773,Z773⟩,Z1366,(R u40 Z2039 40)⟩,⟨⟨Z283,Z3061,Z283,Z283⟩,⟨Z925,Z3641,Z925,Z925⟩,(R Z1497 u94 94),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z385,Z3247,Z385,Z385⟩,⟨(R Z1068 u17 17),Z3794,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1641,Z2474⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2736,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z647,Z3363,Z647,Z647⟩,Z1231,(R u40 Z1926 40)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z2887 u104 104) u116 116) u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z789,Z3521,Z789,Z789⟩,Z1402,(R u41 Z2085 41)⟩,⟨⟨Z300,Z3107,Z300,Z300⟩,⟨Z953,Z3689,Z953,Z953⟩,Z1520,Z2345⟩,⟨⟨Z474,Z3272,Z474,Z474⟩,⟨Z1105,Z3832,Z1105,Z1105⟩,Z1731,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2755,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z696,Z3412,Z696,Z696⟩,Z1247,(R (R Z1973 u104 104) u118 118)⟩,⟨⟨(R u65 Z232 65),(R Z2971 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z811,Z3553,Z811,Z811⟩,Z1428,(R u41 Z2182 41)⟩,⟨⟨Z320,Z3175,Z320,Z320⟩,⟨Z989,Z3724,Z989,Z989⟩,Z1571,Z2382⟩,⟨⟨Z517,Z3295,Z517,Z517⟩,⟨Z1160,Z3861,Z1160,Z1160⟩,Z1771,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨Z153,Z2804,Z153,Z153⟩,⟨Z740,Z3441,Z740,Z740⟩,(R u25 Z1296 25),Z2021⟩,⟨⟨Z261,Z3018,Z261,Z261⟩,⟨Z883,Z3591,Z883,Z883⟩,Z1444,Z2237⟩,⟨⟨Z344,Z3220,Z344,Z344⟩,⟨Z1032,Z3765,Z1032,Z1032⟩,Z1597,Z2416⟩,⟨⟨Z567,Z3313,Z567,Z567⟩,⟨Z1187,Z3877,Z1187,Z1187⟩,(R u40 Z1823 40),Z2633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u49 Z2688 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z613,Z3337,Z613,Z613⟩,⟨Z1212,Z3909,Z1212,Z1212⟩,(R (R Z1893 u33 33) u45 45)⟩,⟨⟨Z180,Z2833,Z180,Z180⟩,⟨Z777,Z3493,Z777,Z777⟩,(R u89 Z1371 89),(R u40 Z2043 40)⟩,⟨⟨Z287,Z3074,Z287,Z287⟩,⟨Z929,Z3649,Z929,Z929⟩,Z1508,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z393,Z3260,Z393,Z393⟩,⟨Z1076,Z3809,Z1076,Z1076⟩,Z1651,(R Z2483 u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2743,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z658,Z3378,Z658,Z658⟩,Z1235,(R u40 Z1937 40)⟩,⟨⟨(R u1 Z205 1),(R (R (R Z2892 u104 104) u116 116) u118 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z793,Z3528,Z793,Z793⟩,Z1406,(R u41 Z2120 41)⟩,⟨⟨Z305,(R (R Z3131 u45 45) u57 57),Z305,Z305⟩,⟨(R Z962 u17 17),Z3694,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1556,Z2349⟩,⟨⟨Z478,Z3276,Z478,Z478⟩,⟨Z1118,Z3847,Z1118,Z1118⟩,(R Z1735 u33 33),(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2789,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z718 u94 94),Z3420,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u25 Z1256 25),(R u40 Z1982 40)⟩,⟨⟨(R u65 Z239 65),(R (R Z2993 u106 106) u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z815,Z3560,Z815,Z815⟩,Z1432,(R u41 Z2186 41)⟩,⟨⟨Z329,Z3179,Z329,Z329⟩,⟨Z995,Z3746,Z995,Z995⟩,Z1582,Z2390⟩,⟨⟨Z522,Z3300,Z522,Z522⟩,⟨Z1164,Z3865,Z1164,Z1164⟩,(R Z1786 u33 33),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z157,Z2808,Z157,Z157⟩,⟨Z747,Z3447,Z747,Z747⟩,(R u89 Z1316 89),(R Z2026 u104 104)⟩,⟨⟨Z265,(R Z3025 u57 57),Z265,Z265⟩,⟨Z898,Z3614,Z898,Z898⟩,(R u25 Z1452 25),Z2241⟩,⟨⟨Z350,Z3225,Z350,Z350⟩,⟨(R Z1039 u116 116),Z3773,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1601,(R u109 Z2423 109)⟩,⟨⟨Z574,Z3319,Z574,Z574⟩,⟨Z1196,Z3881,Z1196,Z1196⟩,Z1834,Z2638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700261 ok700261)
