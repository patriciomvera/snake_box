import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8389501029) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 1144019871287689374) (lf 136903762043033)) (node (node (lf 117110136348821) (lf 132507192107185) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 139103053766861)) (node (node (lf 120409073868947) (lf 140203773386943) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524986900) (lf 14027432133) (lf 436900846807679008)) (node (node (lf 123705863938201) (lf 3277117) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221098) (lf 1744981) (lf 135805726957799))) (node (node (node (lf 1417373) (lf 139104396091565) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 1736788) (lf 97318121808009) (lf 97318121808009)) (lf 106115691323553) (lf 52232909905947)) (node (node (lf 86871620378770) (lf 2023635) (lf 86871620378770) (lf 86871620378770)) (node (lf 12819226791) (lf 138553766936676) (lf 12819226791) (lf 12819226791)) (lf 15637995717) (lf 53332690034775)) (node (node (lf 3394471143134332141588) (lf 3211529) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 846777897163456660) (lf 7449731143) (lf 1859683)) (node (node (lf 11476967587) (lf 3195211) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 119311307415701) (lf 62129454243941))) (node (node (node (lf 1812127763) (lf 69826572574799) (lf 1812127763) (lf 1812127763)) (node (lf 3959775267) (lf 126456320278586) (lf 3959775267) (lf 3959775267)) (lf 5570617411) (lf 999920078253867210)) (node (node (lf 101715094462601) (lf 136904835801273) (lf 101715094462601) (lf 101715094462601)) (lf 106114751783085) (lf 972891882010476680) (lf 105784551419033653416149022)) (node (node (lf 6375612447) (lf 3227925) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 1513262256791076940) (lf 1876069)) (node (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 135804653084887) (lf 132506789404841))) (node (node (node (lf 46732801122323) (lf 1144046262788341966) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 68725987057749)) (node (node (lf 1269787) (lf 16980476092) (lf 1269787) (lf 1269787)) (lf 3557187603) (lf 119860593516738) (lf 140202699579551)) (node (node (lf 14966841503) (lf 3162407) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 6107619411) (lf 130307766132933)) (node (node (lf 1026919682631049378) (lf 136349643374616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 66526963769431) (lf 7449976907)))) (node (node (node (node (lf 1335443) (lf 8389500973) (lf 1335443) (lf 1335443)) (node (lf 2066251531580122365960) (lf 116560312827956) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356260897) (lf 16711885013)) (node (node (lf 954862087519248530) (lf 132507057660081) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (lf 13893165251) (lf 123709890928797)) (node (node (lf 981886983818403986) (lf 140203706269886) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973740181) (lf 15906480325) (lf 123710025179345)) (node (node (lf 1008894837821505688) (lf 3350935) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 855786745484361882) (lf 51133264076869) (lf 131407143526599))) (node (node (node (lf 385055) (lf 1135039063399366828) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 1867876) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 414381199000682522)) (node (node (lf 117658348609682) (lf 1728691) (lf 117658348609682) (lf 117658348609682)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 14027382921) (lf 53332690001999)) (node (node (lf 14832345243) (lf 3244301) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 14966989007) (lf 6778806307)) (node (node (lf 12013854883) (lf 3178833) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 990910679573217428) (lf 62129454243881))) (node (node (node (lf 12013707411) (lf 7449927727) (lf 12013707411) (lf 12013707411)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 999919527894007962)) (node (node (lf 119307817394325) (lf 1121531562716496056) (lf 119307817394325) (lf 119307817394325)) (lf 132504104607919) (lf 1044953874766004360) (lf 123710025195679)) (node (node (lf 4228112407) (lf 3162395) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 16174948559) (lf 55531981545509)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 122609976533143) (lf 136905372803301))) (node (node (node (lf 46732801187861) (lf 1144045712428351662) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 131955623329876) (lf 11611234469) (lf 11611234469)) (lf 13758931139) (lf 68725718556749)) (node (node (lf 10404224882845128286226) (lf 139104060407996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550840499) (lf 6241755211) (lf 9371954918371161129118)) (node (node (lf 53330676293663) (lf 3162411) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205636650) (lf 6107586579) (lf 1062977070778040516)) (node (node (lf 56628003282983) (lf 1376296) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 53332287332377) (lf 7449894987)))) (node (node (node (node (lf 1122313) (lf 68727060930637) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 125356405981236) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 15101272217)) (node (node (lf 47830836387863) (lf 1085498367919390896) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 126458870415456) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 139103053717661)) (node (node (lf 4093878299) (lf 3195139) (lf 4093878299) (lf 4093878299)) (lf 103916265447589) (lf 5436465227) (lf 123709890961569)) (node (node (lf 2617548835) (lf 3260741) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 396363501956268052) (lf 135805189808295))) (node (node (node (lf 1695903) (lf 1957999) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 2064508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194036617376) (lf 122610379350171)) (node (node (lf 3246879172297385738248) (lf 16712130775) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 15638077637) (lf 69825498701855)) (node (node (lf 12684861589) (lf 3162383) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 16040714443) (lf 811075)) (node (node (lf 8338730055520019054755) (lf 3162451) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714816837451367415836) (lf 1761367) (lf 66527500738601))) (node (node (node (lf 14161207443) (lf 69826438291503) (lf 14161207443) (lf 14161207443)) (node (lf 102266125508770) (lf 123158187999296) (lf 102266125508770) (lf 102266125508770)) (lf 14161600707) (lf 68725987057755)) (node (node (lf 101715631349897) (lf 8389492828) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607913) (lf 6107521091) (lf 140202833862863)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764072) (lf 132506252353741) (lf 468429893160960036)) (node (node (lf 125906229436579) (lf 105563317338136) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 9076798002144061571222) (lf 136904835899561))) (node (node (node (lf 99516071190675) (lf 508967238281003088) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 105181121517887267174711324)) (node (node (lf 102815008792731) (lf 8523726910) (lf 102815008792731) (lf 102815008792731)) (lf 12550824083) (lf 7315529805) (lf 53332690051153)) (node (node (lf 10625612834976808796184) (lf 3326251) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 279255615845777434) (lf 14295916739) (lf 1062977070777794724)) (node (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 14564384981) (lf 60480387891242)))) (node (node (node (node (lf 11275534473) (lf 139104396091621) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289447) (lf 138550545711156) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 1794139)) (node (node (lf 87421443301523) (lf 811059) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 9298167940976811278492)) (node (node (lf 6241394717) (lf 3293443) (lf 6241394717) (lf 6241394717)) (lf 846777897163571364) (lf 5302214727) (lf 1013431976714764448)) (node (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 121510330785941) (lf 9076843046387410583718))) (node (node (node (lf 1543675923) (lf 7584210991) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 117660227125306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 122610245066955)) (node (node (lf 101715094462613) (lf 1144050661371723990) (lf 101715094462613) (lf 101715094462613)) (lf 11216124826914795126824) (lf 15637979273) (lf 69825364451407)) (node (node (lf 1302559) (lf 3293455) (lf 1302559) (lf 1302559)) (lf 11511308769138242289688) (lf 8781650092566125297862) (lf 15369789603)) (node (node (lf 55528894275619) (lf 3342685) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 423386749323591702) (lf 15638257893))) (node (node (node (lf 1220629) (lf 140203907735759) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 136352327729216) (lf 4094009387) (lf 4094009387)) (lf 8338874188302428700867) (lf 51133398294557)) (node (node (lf 7969822190145161576596) (lf 68726725247036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1080969475564880040) (lf 120410282221763) (lf 122610245099679)) (node (node (lf 12819095707) (lf 3195173) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 5839167571) (lf 128108474425541)) (node (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 1777753) (lf 16175145129))) (node (node (node (lf 117110136283283) (lf 508967238012370992) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 15369674949) (lf 123709890977949)) (node (node (lf 120409073885339) (lf 69826371108926) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834773) (lf 14027432139) (lf 53332555735073)) (node (node (lf 106113677910169) (lf 3309873) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 14430134419) (lf 495453140528414758)) (node (node (lf 95668787273890) (lf 126455112319016) (lf 95668787273890) (lf 95668787273890)) (lf 140200551866543) (lf 136904298930391) (lf 7584194661))))) (node (node (node (node (node (lf 548883) (lf 7315693645) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1474612) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287591070) (lf 15101272277)) (node (node (lf 810733705035423890) (lf 132507192074449) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 139103053766813)) (node (node (lf 837756402579759250) (lf 140204243271902) (lf 837756402579759250) (lf 837756402579759250)) (lf 252230719546621972) (lf 14832771277) (lf 436899747296051232)) (node (node (lf 123708011454621) (lf 3162431) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844221082) (lf 51132995625029) (lf 131407277777095))) (node (node (node (lf 1679517) (lf 139104127590605) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 1753174) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171377) (lf 423388948615282762)) (node (node (lf 963857191877664914) (lf 2023603) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040452263) (lf 139653278580836) (lf 16040452263) (lf 16040452263)) (lf 13356277897) (lf 53332690034767)) (node (node (lf 10805813403) (lf 3227913) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 7449862223) (lf 6913040483)) (node (node (lf 12013838499) (lf 3244363) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 121510330671253) (lf 66527500755045))) (node (node (node (lf 3422740499) (lf 69826572574767) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 131953878499386) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 999920078253867162)) (node (node (lf 119309428007063) (lf 136905708339416) (lf 119309428007063) (lf 119309428007063)) (lf 132503030849709) (lf 1044949476048404616) (lf 123710025195735)) (node (node (lf 2080595991) (lf 3277077) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 1513271052884099148) (lf 57731139264549)) (node (node (lf 10773132750418941878306) (lf 3252619) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 122610110881943) (lf 16712016103))) (node (node (node (lf 29139004497941) (lf 1144046262788341934) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 50031738724379) (lf 16980345020) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 1679437) (lf 9371954918371161194702)) (node (node (lf 8191210140627843104918) (lf 3211559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 5839151171) (lf 130307766132901)) (node (node (lf 1026919682631073957) (lf 138548666662936) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956079) (lf 53332287348761) (lf 7449976875)))) (node (node (node (node (lf 1597587) (lf 68727060930661) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750325284) (lf 117659824472116) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738222010417) (lf 14564368537)) (node (node (lf 954862087519273109) (lf 1085498367919587536) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449468971) (lf 138553095848026) (lf 7449468971) (lf 7449468971)) (lf 14430036163) (lf 139103322218701)) (node (node (lf 1286173) (lf 1148553160883421374) (lf 1286173) (lf 1286173)) (lf 103915996995749) (lf 15906611405) (lf 123710025179297)) (node (node (lf 1008911880453079196) (lf 3178821) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1548349) (lf 51132995510293) (lf 135805726941383))) (node (node (node (lf 647215) (lf 1080994217999302828) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 1884262) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305118384) (lf 423388398255423514)) (node (node (lf 1253401) (lf 135255098540210) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (lf 15638143175) (lf 69825498701911)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 16040730831) (lf 843875)) (node (node (lf 15235080355) (lf 3211601) (lf 15235080355) (lf 15235080355)) (lf 68723570810909) (lf 972894631594852500) (lf 66527500754985))) (node (node (node (lf 14161191059) (lf 8523735119) (lf 14161191059) (lf 14161191059)) (node (lf 102816082649251) (lf 116561118134336) (lf 102816082649251) (lf 102816082649251)) (lf 14161584323) (lf 1810525)) (node (node (lf 101715094446217) (lf 136904768684216) (lf 101715094446217) (lf 101715094446217)) (lf 106114751766697) (lf 1663051) (lf 123710025162959)) (node (node (lf 6375858207) (lf 3195163) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 132506252353743) (lf 59930162274341)) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 135804116066455) (lf 16175145189))) (node (node (node (lf 10182836931263069331474) (lf 1974385) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 14295802051) (lf 68725718556701)) (node (node (lf 10404368998033204142098) (lf 2089087) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170915) (lf 7315497035) (lf 9371954918370892693662)) (node (node (lf 53328528777241) (lf 3195179) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636634) (lf 102157552558725185994768402) (lf 1062977070778040484)) (node (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 11732417495893935505438) (lf 66526426865689) (lf 60480388087882)))) (node (node (node (node (lf 17716936713) (lf 68727060930605) (lf 17716936713) (lf 17716936713)) (node (lf 101716168335525) (lf 126455917625396) (lf 101716168335525) (lf 101716168335525)) (lf 292768064398032928) (lf 136904298930329)) (node (node (lf 47830836371475) (lf 1085498367650955440) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (lf 15503909063) (lf 9298167940976811344076)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 103916265447573) (lf 5436465223) (lf 123709890896033)) (node (node (lf 2885984291) (lf 3293509) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 414377900465750036) (lf 9076870068535266394310))) (node (node (node (lf 1695919) (lf 7584211047) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 2080894) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869298094524989600) (lf 121510733439179)) (node (node (lf 3246879176145877778440) (lf 17114783975) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (lf 14027366537) (lf 52232909938767)) (node (node (lf 14832345237) (lf 3211535) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 14966972615) (lf 811043)) (node (node (lf 1351717) (lf 3277139) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 52232641470535) (lf 66528037642281))) (node (node (node (lf 12013756563) (lf 140203907735783) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 53332555816989)) (node (node (lf 119309428072601) (lf 8389492796) (lf 119309428072601) (lf 119309428072601)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 140202833862815)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (lf 1116998273120764056) (lf 16175079633) (lf 486444291670442020)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 9076770979996205891734) (lf 15638241449))) (node (node (node (lf 117108257235091) (lf 508967238281003056) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 123159664394326) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 123709890978005)) (node (node (lf 120407194837147) (lf 8523595838) (lf 120407194837147) (lf 120407194837147)) (lf 837768498751226002) (lf 6241755205) (lf 53332690051105)) (node (node (lf 10625756950164884652056) (lf 3178801) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559979) (lf 14295916691) (lf 1892455)) (node (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 136903762043093) (lf 59380205174826)))) (node (node (node (node (lf 630813) (lf 132507057823949) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 139650057355316) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421857) (lf 52233044189259)) (node (node (lf 118207768879251) (lf 679987) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 1035945575865442498) (lf 9298154428528259072156)) (node (node (lf 4093878293) (lf 3326211) (lf 4093878293) (lf 4093878293)) (lf 846777897163571348) (lf 6375989323) (lf 1013431976714698912)) (node (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 117112149942421) (lf 9076870068535266164902))) (node (node (node (lf 1812111379) (lf 69826572574823) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 122610245066907)) (node (node (lf 119307280507029) (lf 2039929) (lf 119307280507029) (lf 119307280507029)) (lf 11216124835161333678124) (lf 15638143185) (lf 69825364451359)) (node (node (lf 2214846491) (lf 3326223) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 1712209) (lf 15504007363)) (node (node (lf 29140078370853) (lf 3277151) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 396364601467912214) (lf 128108608659625))) (node (node (node (lf 29138736029715) (lf 140203907735727) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 68726725247036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1466419) (lf 120410416439491) (lf 140202699612367)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (lf 34638710399027) (lf 6107603027) (lf 128108474425509)) (node (node (lf 810742502202319010) (lf 125354526933016) (lf 810742502202319010) (lf 810742502202319010)) (lf 1564735) (lf 53332287348821) (lf 16712016041))) (node (node (node (lf 99516339658901) (lf 508966138500743216) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 102815008776339) (lf 140204310388959) (lf 102815008776339) (lf 102815008776339)) (lf 29140480991253) (lf 13758980293) (lf 436900847076180048)) (node (node (lf 123705863954585) (lf 3162419) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276699) (lf 14698569923) (lf 468430992672604198)) (node (node (lf 126455112851618) (lf 131952670539816) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866527) (lf 123709622509721) (lf 8389533805))))) (node (node (node (node (node (lf 548899) (lf 7315693613) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 102266661453876) (lf 26940786663433) (lf 26940786663433)) (lf 1144019321196232862) (lf 136904298930389)) (node (node (lf 954848893111279762) (lf 132507191877809) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 1468220762757849154) (lf 123709890928845)) (node (node (lf 981871590655615122) (lf 140204243271870) (lf 981871590655615122) (lf 981871590655615122)) (lf 270245118056103956) (lf 15906513101) (lf 123710025212113)) (node (node (lf 123708011454617) (lf 3277119) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844155546) (lf 51132995624981) (lf 131407277777063))) (node (node (node (lf 1679533) (lf 139104127590573) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 1785946) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171361) (lf 423388948615282714)) (node (node (lf 117657945956498) (lf 1859795) (lf 117657945956498) (lf 117657945956498)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 14564335815) (lf 69825498701915)) (node (node (lf 10537361557) (lf 3178765) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 14027448523) (lf 827491)) (node (node (lf 15235063971) (lf 3293515) (lf 15235063971) (lf 15235063971)) (lf 68723839311917) (lf 990910679573217476) (lf 57731273498665))) (node (node (node (lf 10134659219) (lf 8523735143) (lf 10134659219) (lf 10134659219)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (lf 6644392003) (lf 999920078253801626)) (node (node (lf 88520954912905) (lf 136905708339384) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783081) (lf 1044953874094915720) (lf 123710025195727)) (node (node (lf 4228112411) (lf 3277079) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 14027448525) (lf 59930162520133)) (node (node (lf 10773348923201055662114) (lf 3187075) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 135804250415255) (lf 136904835915945))) (node (node (node (lf 46731190542357) (lf 1080995317645164718) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 1459212463857246274) (lf 68725987057741)) (node (node (lf 50031738740763) (lf 139104060407996) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 5436448843) (lf 8265145767599913156766)) (node (node (lf 1318945) (lf 3227943) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 5839151123) (lf 128108474179749)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 66526426882073) (lf 7315677259)))) (node (node (node (node (lf 1597603) (lf 62129722662989) (lf 1597603) (lf 1597603)) (node (lf 3837174991453258285064) (lf 119858847760436) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738221944865) (lf 136903762026649)) (node (node (lf 1237015) (lf 1085498367919587504) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 15503777987) (lf 139103322218653)) (node (node (lf 2214830107) (lf 3162371) (lf 2214830107) (lf 2214830107)) (lf 103915996995733) (lf 8707854109071898132676) (lf 123710025113761)) (node (node (lf 1008911880453062808) (lf 3195205) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738222026805) (lf 414379549934633028) (lf 135805726941351))) (node (node (node (lf 148439304618014) (lf 1135039063399170220) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160329) (lf 1966192) (lf 128105521160329) (lf 128105521160329)) (lf 869299194305118368) (lf 122610379350227)) (node (node (lf 18143619768341) (lf 17114800375) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 15637995657) (lf 53332690001951)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 13893198023) (lf 6913024067)) (node (node (lf 12013887651) (lf 3244369) (lf 12013887651) (lf 12013887651)) (lf 95507501207548606221221916) (lf 990909030104334484) (lf 66528037642341))) (node (node (node (lf 10403111059) (lf 8523735087) (lf 10403111059) (lf 10403111059)) (node (lf 95669055742114) (lf 117660629778496) (lf 95669055742114) (lf 95669055742114)) (lf 15235326147) (lf 53332555817045)) (node (node (lf 119307280490633) (lf 2072701) (lf 119307280490633) (lf 119307280490633)) (lf 132503030833321) (lf 6107537483) (lf 140202833862871)) (node (node (lf 3468267126628559306774) (lf 3244315) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614182553) (lf 15101206733) (lf 486445941139456068)) (node (node (lf 99517413499043) (lf 1245208) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 9076798002144061571270) (lf 132506789388457))) (node (node (node (lf 10182981046451145187346) (lf 62129856946257) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 15369543875) (lf 105180088500219139439820828)) (node (node (lf 10404369013426501148690) (lf 69826438225983) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148170899) (lf 5436448837) (lf 9371950412022486253726)) (node (node (lf 53330676293661) (lf 3244331) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205571098) (lf 14430150867) (lf 1044961022799544484)) (node (node (lf 1324083581899038754) (lf 105564391079976) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732696719070832476190) (lf 66526963769369) (lf 60480388087850)))) (node (node (node (node (lf 17717067785) (lf 68726792429645) (lf 17717067785) (lf 17717067785)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (lf 292766964886405152) (lf 16711884953)) (node (node (lf 1252017190694215698) (lf 1085497268139327664) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 8265136760400524181660)) (node (node (lf 2214830101) (lf 3227907) (lf 2214830101) (lf 2214830101)) (lf 101716973625493) (lf 6376005711) (lf 1013431976714764496)) (node (node (lf 3422855203) (lf 3342661) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 414379549934518292) (lf 9076870068535266394278))) (node (node (node (lf 13825851550) (lf 8523751535) (lf 13825851550) (lf 13825851550)) (node (lf 8560118005452542083208) (lf 105565599039546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 121510733439131)) (node (node (lf 3246879176145877762056) (lf 17114783959) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (lf 15638143173) (lf 69825364451415)) (node (node (lf 14832607389) (lf 3244303) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 16040714439) (lf 15504023779)) (node (node (lf 29139809902627) (lf 3178845) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 52232641372183) (lf 132506789404901))) (node (node (node (lf 14161240211) (lf 132507192058063) (lf 14161240211) (lf 14161240211)) (node (lf 3288703019) (lf 126456722931776) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 51133398294605)) (node (node (lf 6789122479188201341064) (lf 8389361724) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1080961229026328744) (lf 113813212455107) (lf 122610245099727)) (node (node (lf 14966595743) (lf 3277089) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 1080987069898670284) (lf 486445941139210276)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 9076798002144061472918) (lf 16712081641))) (node (node (node (lf 99516339626131) (lf 4169459615997977296944) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 14295867589) (lf 123709890977997)) (node (node (lf 102814874558611) (lf 69826371108926) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 7315497029) (lf 53332690018385)) (node (node (lf 10625756967207516225564) (lf 3211569) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 105016045559963) (lf 14698602707) (lf 61029808365639)) (node (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 119311441764505) (lf 60479716802602)))) (node (node (node (node (lf 630829) (lf 132507057823917) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 1523770) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 51133398278219)) (node (node (lf 118208171548823) (lf 6577340466) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 131956697071716) (lf 12819226795) (lf 12819226795)) (lf 14027382981) (lf 9298167940976408625308)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (lf 828761849185206420) (lf 7449731147) (lf 1013431976446263456)) (node (node (lf 3615787041520735256611) (lf 3342663) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 121510599237829) (lf 9076870067985174806694))) (node (node (node (lf 3422724115) (lf 62129856897103) (lf 3422724115) (lf 3422724115)) (node (lf 3959791659) (lf 123157785346106) (lf 3959791659) (lf 3959791659)) (lf 6644342851) (lf 122610245001371)) (node (node (lf 101715631349911) (lf 136905775456441) (lf 101715631349911) (lf 101715631349911)) (lf 11216124835161333661736) (lf 15638077577) (lf 69825364418639)) (node (node (lf 2214846487) (lf 3178773) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 62128917192783) (lf 15504007331)) (node (node (lf 55528357437477) (lf 3318163) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 423386749323493398) (lf 136905372803303))) (node (node (node (lf 46730922074131) (lf 140203773452495) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 139650862661696) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 139104127525053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959857203) (lf 113263389532354) (lf 140202699612319)) (node (node (lf 12819095703) (lf 3309861) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 5704933443) (lf 130307497681061)) (node (node (lf 1026915284316102818) (lf 126454038577176) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244527) (lf 66526426882133) (lf 9150666052579048063144))) (node (node (node (lf 117108525703317) (lf 132507192107241) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 1026937276964839618) (lf 139103053766869)) (node (node (lf 120407194820755) (lf 140204310388927) (lf 120407194820755) (lf 120407194820755)) (lf 31339638464533) (lf 14832738507) (lf 436900847076180000)) (node (node (lf 123708011454623) (lf 3195187) (lf 123708011454623) (lf 123708011454623)) (lf 105015911211163) (lf 14698569875) (lf 495453140528185382)) (node (node (lf 126455515512999) (lf 136350717116456) (lf 126455515512999) (lf 126455515512999)) (lf 864796144299262110) (lf 16711885015) (lf 7584194637))))) (node (node (node (node (node (lf 141841429446674) (lf 8389501005) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727649128487) (lf 105565196386356) (lf 57727649128487) (lf 57727649128487)) (lf 1581121) (lf 123709622493337)) (node (node (lf 954862087250813074) (lf 132507057856721) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 1468229558850871362) (lf 139103322218709)) (node (node (lf 981886983952629915) (lf 140204243140798) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524872212) (lf 14832738501) (lf 123710025212065)) (node (node (lf 864779649745649816) (lf 3309887) (lf 864779649745649816) (lf 864779649745649816)) (lf 846779546229620890) (lf 46734814781461) (lf 135805324288167))) (node (node (node (lf 13691617436) (lf 1135039063399366860) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160357) (lf 1835104) (lf 128105521160357) (lf 128105521160357)) (lf 106115557105825) (lf 423388948615217178)) (node (node (lf 117658348617879) (lf 1859763) (lf 117658348617879) (lf 117658348617879)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638077639) (lf 53332690034719)) (node (node (lf 12684861595) (lf 3195149) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 14027448519) (lf 6778806339)) (node (node (lf 11476983971) (lf 3342667) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 8117540287063797563540) (lf 66528037642343))) (node (node (node (lf 10403094675) (lf 7449927759) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 990912328639266970)) (node (node (lf 101715631349909) (lf 136905708208312) (lf 101715631349909) (lf 101715631349909)) (lf 132503030849705) (lf 1044953874766020744) (lf 140202833862875)) (node (node (lf 6375596059) (lf 3326231) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 15101206735) (lf 59930162520101)) (node (node (lf 95119098552483) (lf 3219847) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 122609976631447) (lf 15638257833))) (node (node (node (lf 46732801155093) (lf 1144046262788145326) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 1459221259950268482) (lf 68725987057693)) (node (node (lf 50031738707987) (lf 139104060407996) (lf 50031738707987) (lf 50031738707987)) (lf 11289668610479358230546) (lf 5167996997) (lf 9371954918371161194654)) (node (node (lf 53328528793625) (lf 3309863) (lf 53328528793625) (lf 53328528793625)) (lf 32439015923739) (lf 6107586627) (lf 130307497435301)) (node (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 66526963769429) (lf 7315677227)))) (node (node (node (node (lf 13020446866) (lf 62129722662957) (lf 13020446866) (lf 13020446866)) (node (lf 3837174995301750308872) (lf 123157382692916) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 16711950553)) (node (node (lf 47830433718291) (lf 8892402629997261095088) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (lf 14430101703) (lf 139103053717709)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 99517816152213) (lf 1695823) (lf 123709890961617)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 414379549934632980) (lf 131407143297191))) (node (node (node (lf 1433759) (lf 1135037413527748780) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 2031736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305052832) (lf 122610379350219)) (node (node (lf 3246879176145877778452) (lf 16712130791) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 14564335813) (lf 69825498701903)) (node (node (lf 14832378013) (lf 3326221) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14966972619) (lf 6913024035)) (node (node (lf 15235113123) (lf 3342673) (lf 15235113123) (lf 15235113123)) (lf 95509714830349899919622172) (lf 990910679573102740) (lf 62129454227497))) (node (node (node (lf 12013723795) (lf 69826438291535) (lf 12013723795) (lf 12013723795)) (node (lf 102266259734699) (lf 119859653066816) (lf 102266259734699) (lf 102266259734699)) (lf 13624729795) (lf 53332555817037)) (node (node (lf 119309428007061) (lf 68726792364093) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607917) (lf 6107553867) (lf 123710025162911)) (node (node (lf 10805829787) (lf 3277083) (lf 10805829787) (lf 10805829787)) (lf 864792845361676440) (lf 16174948557) (lf 486445941139456036)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 8191327264458147414166) (lf 16712016101))) (node (node (node (lf 86321931657363) (lf 62129722499121) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 105181121531399715726917660)) (node (node (lf 87421711769747) (lf 8523726942) (lf 87421711769747) (lf 87421711769747)) (lf 12550824099) (lf 6241787981) (lf 1843297)) (node (node (lf 53330676293657) (lf 3309867) (lf 53330676293657) (lf 53330676293657)) (lf 270248416591036442) (lf 14698586323) (lf 1062975421309026468)) (node (node (lf 1324114368627269666) (lf 116559507521576) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691405487) (lf 123709622509781) (lf 495455339215929386)))) (node (node (node (node (lf 11342651529) (lf 68726792429613) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222823) (lf 136351522422836) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421881) (lf 9150593986187843240088)) (node (node (lf 1252047977422446610) (lf 811091) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 9298167940976811344028)) (node (node (lf 4093911069) (lf 3260675) (lf 4093911069) (lf 4093911069)) (lf 103915996881045) (lf 7449747535) (lf 8302034753247350751392)) (node (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 119311307530389) (lf 8781695141208057757862))) (node (node (node (lf 1204243) (lf 7584211023) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 88520954929301) (lf 16577781975) (lf 88520954929301) (lf 88520954929301)) (node (lf 11215908654132681343016) (lf 139654889193596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14564237449) (lf 52232909938719)) (node (node (lf 8117414157133615939732) (lf 3260687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 16040845519) (lf 15369789635)) (node (node (lf 55528088969251) (lf 3277149) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 423386749323591750) (lf 136904835916005))) (node (node (node (lf 7748434236364146507923) (lf 132507192058031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020251173) (lf 131954281152576) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 68725718605909)) (node (node (lf 7969714099905612644488) (lf 68726725247036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1080969475564880044) (lf 120410416455883) (lf 140202699612375)) (node (node (lf 10671579287) (lf 3178789) (lf 10671579287) (lf 10671579287)) (lf 1116998273120665752) (lf 1728595) (lf 130307766132963)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 9076798001593970114710) (lf 136905372803241))) (node (node (node (lf 117108525670547) (lf 508967238280806448) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 139103322218715)) (node (node (lf 120407060603027) (lf 69826371108926) (lf 120407060603027) (lf 120407060603027)) (lf 33538661834789) (lf 7315628109) (lf 53332689952801)) (node (node (lf 123705863954589) (lf 3244337) (lf 123705863954589) (lf 123705863954589)) (lf 103916399648923) (lf 14430134467) (lf 495453140528414790)) (node (node (lf 127005338427555) (lf 125355600674856) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 15101272279) (lf 1941613)))) (node (node (node (node (lf 147339658756124) (lf 139104396091597) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222821) (lf 1572928) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389089) (lf 51133398278171)) (node (node (lf 118208171532435) (lf 2023651) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (lf 14564253893) (lf 1826911)) (node (node (lf 6241624093) (lf 3178761) (lf 6241624093) (lf 6241624093)) (lf 846776247694688404) (lf 6375989319) (lf 1013430876934635680)) (node (node (lf 11208532131) (lf 3162443) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 121510599237781) (lf 1908841))) (node (node (node (lf 5570207763) (lf 62129856897071) (lf 5570207763) (lf 5570207763)) (node (lf 3959808043) (lf 125356808634426) (lf 3959808043) (lf 3959808043)) (lf 5033746499) (lf 120410684874907)) (node (node (lf 119307817394327) (lf 136905775325369) (lf 119307817394327) (lf 119307817394327)) (lf 97318524526761) (lf 1044953874766020804) (lf 69825364418591)) (node (node (lf 4228128799) (lf 3195157) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 62128917192781) (lf 1035953273856082082)) (node (node (lf 55528894308389) (lf 3342687) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 122610110881991) (lf 16175145191))) (node (node (node (lf 46731190509587) (lf 140203773452463) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 117661971955796) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 53332555767885)) (node (node (lf 7969822190145161560200) (lf 16980476124) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3557187619) (lf 119860593524939) (lf 140202699579599)) (node (node (lf 14966579351) (lf 3326245) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 5704933395) (lf 125909316706469)) (node (node (lf 1026919682362613922) (lf 131951596797976) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244511) (lf 48934106603545) (lf 7449976931))) (node (node (node (lf 117110136316053) (lf 132507192107217) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 121510733455517)) (node (node (lf 120409073901723) (lf 140204310257855) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986916) (lf 15906480331) (lf 436900847076114464)) (node (node (lf 106113677893785) (lf 3277113) (lf 106113677893785) (lf 106113677893785)) (lf 7010609527555859234970) (lf 8043744303020015894674) (lf 495452590436827174)) (node (node (lf 126455515504802) (lf 138549740404776) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287689390) (lf 14564384921) (lf 7584194605))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c4794cc587162352661c16f0df9330615a8872997f20c44474cbd8d8e1c6a65dc5590b1932e60d288aa996f15f40814cb58e4a1fe43a74cb386862312658c5590b1d32be0b38700924b007c269899f124932b633b88e2995713743244ca987c22dfa5b3c8b516cd329e39f88aa994b21a44494ca3908a1dda650c835193f1aac4774c9d8ab219842c74c9b908a1de264cc8310ef1325e32585ac992b158c4864c938d3e1902648c66111a1323e1e48356991b15742af8aee99171c9440184630e9932263de88c4990f20044694c8588fe130a582c7250ff21eb43a64911938e2442489c91308c22c1257dc16d12e32bec016491d92e2134c48e89a69907098412d841499031fd43f684eb09a531fe4008ade98fb1f6444a4c7b80ce2e4a63cc32905ba0e3417f4c77924a007a63ac7fb11a131ce2ac8c7180ce163a487c3db07012436487890c98df20044684c6d87462352635c067060123d61f088f4933f27144cf4c69889213ec23e4c678ade190a5c3cc6516de207c5c34c6591c62384631c69117b12f6e2a88bda98c3013c0504b6f879a2dba62fc5050a021da262ec5750ada1a6a62dc85718b307dc3ca4c5598aa1a2c41188de98ab2e3462a4c5783061a3438c4c5591be23843468b6e98a7240c48383f71671306e24c8c1a98a3142c013868d105d313e45b800d092e31363c98c4b8f32215c0fc4c498a0e11f2623c8571125310661e8823104a3102622c7350ed9310e61e8821103e31065818027187f0f344714c3d91be23841e58b02987715d432486410bae01343418102987305440ae842e96071a0c5814c378a6214944494c3590b215244494c33868e061406e4c318c221c72617c3c9063530b62488792985722942d54b3190ae2cc2614c7bf0f292eee097850b1775309e168842a984b225414c888a984709dc0134c218392307e0f88234983b124460dc8550f2530663fb8768982f005c06e4c158d421bf2609c275004d30461a288c6981f0d144624c0d8fee21da605c7cf1191302630a88ca980f18544634c058c2a2322601c02d07d6261649b89c11309300644f8bff83ae1f343b54bf787a20f3c5fb4bfd87262fee3fd88d297f3180c2d44bbf8a2a2efa5bac33b16e92fde40f802697eb124c2eb4bf385d20ecc18c4bf186760b4421449bf937e24ee016891d12752fbe1cc836a97db1584350862497d720d44774be9913616425f3c10107112f9640d802697c70f244714be1909e23ba5efc4790ed12f7640f889497b7206c44a4bd9903e2eea5ebc83b17ab1c8c3bb4bd38e461dea5e8c72b0ef12f3e391883b0f421de25e6c933109a00b25e5c6df179321744814bc789261e4a5e2c2a100692f0e3de88c297831abc3808bbf8a2e23ba5dec33f118d2eee410802697731f54461477f908a1dfa5dbc685176b11d42d24949938a25225d9c16108052ec624985d2975f212c4784bad805a03ac499894b938e252a5d5c80b0f422d0a5d4c6ab11e52e9e3558ba5908a23ba5d1c5b70a4223ba5d0c84111dd2e7e35a88f2973b0b442184b9b877e0e0a5ccc3170edd2e5e2a58890972b11ec0134b938ab216425c8c39311a92e3e3e788c288df11bc2d24b8d904a009a5bcc8b516f12e2e3e2834911892e264298904970f1a3c46f4b858bfa230a5c1c3f315c52dae3ed8b6a97031f6c4614b7f8d4a23ca5bec5f716f7154c38e4b798ada17bc36685d096ef1b642eb4b7585a210ca5b8c56f16e12dce3ed88c496e319cc3214b6f8796009a5b6c8b10bfa23225b5c34311912da641d88f096cf1b5c2eb4b658ca223524b2c9c312c92d8e2498b4c96c31edc4614b5f8c12230a5aec4830b6e148c3bb4b5b867e23125acc4930f312d5e49a899b9386266a5aac84511e12d4e24185b696a311fc3bb4b4f8aae16425a6c56d0be2174a5a5c5f70d9a1c725a4c3c911c12d1e16e839905fd2d16283802696871c8c3a74b41915a184c4634b3f878a009a58ec4fd163909fe13f8242967b10e427384d308ce267c4e2898a96771db43b58509103a009a59cc53516552cde42f853500692cd639287f90fd92cce0f987c50f312cc642a8034965f22bc4554b2d8e4a20043f54b2b854a00d2594c8ad12052c9e39287f4964b13fc1368026964707940d84b2184960e2258fc83315212c7627f88de963722a41bb86429633091c1c24b178e7222aa58ac85912052c4e4ec8067141d2b5e56b8006962301642c74b0f85fe2c360d9876e961722d41fd86e112152c260808642960f0e0c4518904960b24440034aed800e07045764b038d02009a580c2ef15ff0bc40074afd8bfe174a57dc93315f3007c57bc913124d2bd6419877895e7243c030890d921a001a578c06915df001c576c01f121a27144924aeb8f5a1d3a574c02d0a822b96572893095cf267c572c9c513512b8e17483b307052b864058adf8746234a56ec4930b992b6e2448ad989b6116256bc02d1222271c4994ad5926600b2569c1f30f312b4603f85aa959f075c3b64acd94261e9c50a4ac195822afa565c329143d2b0656081d71593287c563c33313d12b1653387a714d12b0e23c85a495830c8c18c8abf943e0ca45014abd957a2a7c55387a115592af655e8a9b0f4e2a7255ec7a30f5a2a9255dca750bc22a3a55ccab91576297c2f08a629577179c2ee8a72957329ac53d85db1529) (ReplayFast.packedGroup 6 0x22aa371c6e700621b8a051c15f0145391623a84c09c8711ac2604e299c6238a2720c15f015138fe39d87929c7b1ebc3d98a9e9c770bac45581a5063138e618d832105d60772719ca8f0bda276a718ce3114e617944ec49b1936238cc4684e378b5604cc2d24e3585da15cc4554e3391a60e645078651141938c62f085ed13a938be03f80d8938b002417689c49c5b33fc468880b142138ae3ca84ab0f3938a654a8a7b0bc62782627ca0f1416178450b4b338046040a4d9c1a11365271e0df8b46938b01e44e1c31d063609d40ee49b1936223424e0c2dd064a06fc17f49bd82de0cc420a49b384d2076a4d8ca3d0ca228ea4d2c1bd1685268639d8c4e9323176c64e4989915e2cca00fc989003d001e4c4800692bf26244af49479312251a016c9bd005924664de8918930726f44d2492b938224aa48dc9c11235245e4e0891692fb27044c84915938624524adc9c312b525064e189409247270c49142e7938e0b9a4bdc9c7134125ae4e3896a92b3271c4ac493f938e24fa49bc9c5126d24be4e2892e92d327144c14961938a25a249cc9c512c115ae4d9856a926f26c42b542e792fa0b9a497c97b05cd00b649c802c925724dc016401f925e007a494c929003d246e495801e800f246c00349199232001a48bc917000d245648a800699cb014c6724d3b8afa34ea684c57d1a11358e3918d628eff1cac3bf4c09869a30226bdc7b91af537061a68dc097370ba45cd4ce38f4a338a62dc73d18b52e2e4578b8a96671cf45994e278f9e2db26e5c2691b95389619f8bf29b530cec6d44b63916e2d8a13fc25504fd353e27d8d4e9c471f444644e2182de0c9c2084e1f826a1a7470ec02507b1386e1dc8cac9c3305fc2194e178a6e14a44494e15911a14ac44a4e13892617dc25f4e11842a130a707c01701bd306e45b8c1a978f22dc5e34e0d916e22aa705c123085937de4598904926722b448249279bf6212c0168933138e249c6fb8809100e007a704c4770ee1381e0ad83829c0b158452f4bbb91c22eec4714e03823a2352498c93100593806136824c9bff22d436689069bfb05943814dfb8cce37e61d588d49bef234c46883ab0752199400f4df58d6223ca6f9c06307560c026f8c11d060124b600f89bd125937be35a8ded8ac216da6f5c8970e9937a6454838281f703ec0074de78ca229826f2c88d0a0a224a6f1c1550861378641a8a6e9bbf060c2174985930a00b2488c911000d264e4de89929bbb192c3204ddb8ed211dc34e4dd98ca231d26ebca67108a29ba6eac2b715ef007c57b8974888311042424dd3803e1194494898f9386263a6e8c9ab131b271c4c64dcf87722382604c7db1811373602381250111372e0d081e09b93005c06a4dc784d209326e2c64b11cd370e0d481a70701341645387391a09370600b861501b936fe32888d086ff0024178804d049a0dfa6dec269070136ee2a687169b7313fc4164db78d4a2e926dac54315cb2b940164db38d4a23ba6d8c69f11dd36be3fc88728b9f22842e74dad8a0a13026d5c46d0ed136a60eb8bf29b4f122c2e64da58dae242a6d1c575115536860a781230311367e0be80ff02c5367611d8b349b37116c6ccc53b0981365e43981b3055208ba6cac7d11189364e40588729b2315845304d8f8aa6224a5f2c4770ed120a640e8be4904f209c012882899cb01546724d8d805a24c44b94997938a265a6c5c74f0eaa1c9c2324d898f5e33026c3c8f11b0b0f8450f4d83804600844154d818ade19f44718c671aff190413c8d7d824e2c740134d7b8e6a1006248879887ff100401783fe9af3199c46a81170df935de35f88f29aeb0a7c1264d738d221a3c0134d718d161a340134d6f8d4a33aa113c227044a13226b6c6a90e0235ae28985b69ad3008c01283d29acf22b44614d658bb632ea6b1c7a30ef5358618e8319026202126afc7d7196535760e5876a9ab7216c1fc89049ab30b1c42d88929aaf1f243b84d5584e20f4a6a9c2dd14393546321864508aa1372498c9c51261353e22484dc9a9b04c45ec4d4b805a025449b89c11289352616e82fe9a8f0ad443d4ce18e461e946704d2b8be234aa6a2c5f70e39350e0eb822e9a83014c0814d3f868e10a269ec3db11e134ee005804d195534e64298d379166240a69ac2f311552f0e4578bc29a6722c44634bd78f422f5a698c6a517d534be3e188c89a5b07cc3ca4d2b8ada22dc56e4d29906223c2693c83511e1349623f85b69a471ee43b44d21916a173268fc56d0b99347639a81d70f761db268dc3e111e1346645a89028aff0024006857e9a2f1f2c44a4d158e4a1d3a49ac9350059344e3da87689a2323042184d0f90322382686c46b0b55342e24684589a13002c0808caa9a0f22d42e84d05849a0e02681c7fb10e5340630488c699ff0e6446a4cfd8c9631d267dc80b11a133e6174838299ef0bbc1264cf580fe037a679c8330e561dda678c3db1209339e02c8ce699df0f6c4398831120933b603c831e8813102437e4ceb8bda330a674c35100fe0d5a673c45b0b55339666688aa99c706fc5a14ce1837e1d4266fc7d519bb22c45c24cdb8fee1d325abcb570059336624987c30bfa131a66bc5e919853356033830299a71f0c4614cd18bd631c2667c38d06d5030e06780c300ad3336004800b0e7d332e229844d0985332622d84c0998f)) (q (ReplayFast.packedGroup 6 0x28847998f2d0bb218047484f338c9a156c6384f31916217f45c74f2f8aba157c4864f2d918e287c795c34b13993ca62ad8a209e471cd43da8bc698e317a46384937944e24dc5014f218ad2245249bc93713d13ba61f488f2926f28cc7748445146224dc790879f1e4e2a7c71e89c11e453c9e2f988b111853c8e52c8b8715593c8649b8a291e420c8c51785f31a653c860df872505ba15b467385f3145d24de16e85810b620cb479086a515061c940df87b1113a1d3c3a882ff060600fc401880508760e5c49b8c769e4317c4790879f0f621eac54d8d2b16c63c1c0af873b0e7a1ba40078e7b01360062790c5f1065a0b742b688f317d60f847908725037e339a790ca9d170e294a776c64b0df5339e3a88ce706053ba62228ee91dda1a7c7918a9913ea2a0454a8a0f0d721aec6958f2115213c8e7768f231e4b1a945124f239dda1a7c7748445156a28045468a1b0d461a9c6958aab1e431eac0ce4f1f8e623c762b3889c833b0b74395889d0ad2159c78b8779109224d448a8241036a067278bc1e903ce2b5a776cee9088a15b47768ab514022adc50d832d05ba11e42f88f170b56297402c8f1b871a0c02787c1671262262a776c4451dda3c3c78ccba515513c3e3dc8f0e9e2f15b423c85f10b4a3c563478d7316de20944704eed974a3bb2789c165085d3bb67768f1187c223ca787c73511de20c45e34f079a562d8c5e3853702be1ba2776cf0711de20c47768735178d3c363b6876904ee076a785c81911153c2615a840e9e0f1ee43e58e8e9e0b0e540dd82fe9e03265c4c54ee99dd211124dec2b513793ba62f98ebd91622e3a757c38b11d13a3e4778beb0fd3211455244459d7a1fa451887411d023c0455c8e8f153229fc5378a8d088a286a747cf0115723a047478a5f14e2282c539855b0c9a163c31288f300ce03947574e8f9d023c0455c8e8f144a289c47788311442193472b8819111614ec37d4e8f9d1e283c7748a0c9d1f0b7478285611d1e22742db88ef0eea2a443da8beb15253c165308559113a16dc4778775150a1ed45f58a869d1f0b742b08e9905ba23cc1f483e707c21ee42b08aa71e0a19346688e8e9e0328cc5118a0305ba3c042ec8edb1e0a15642ed8e9915213c165308a670ac23a62780ca2505ba158474c8f009e0704d434a4f019d0228ac2b085b708fe3b3477dc83111dd3b7e326858e8fd33af43f48a311466280c16e8edf150229cc2b08e991df62a4277fc2b5064a103a77ec34b11953b7e7408a231dbe289277cc917128a025276fcef91dbe3bee3db88af16bd3b7e76f872b1ddb29545f58b8715493b3639a87b7115e1e4a3f4c5811d7a3a043f48a8b152e28645598a7d13fe2adc2b082dd1d9a22723f4c7e91436283c5068a0b1dda281c77cc3e117513bb65c38d3114293ba66d98835108a28543da8a128fd328cc74087e911de2fac4228a791dd229da3f4ce810fd23bb277bc8190ed13bd6398890c9de71ffc63b4ef18ae211cc22c4eef8ffe2be23f4ca2511e60f9c1f488ef112e1cc439987e9109618ac49a80e712293b3647983e107ce0fa447788970bc216dc2dc84430a423b32776c2dd113a3bae2b08a249dd320643da8ee78e6a2f7a75ecebd14513b3e15688789d9b24d476781b5122a1fa47664ee58e9e2b544018af89dc70fa4770c3e712e13b7e16e8edd8ac2227275eca231d7a289276dc8af19a53b664578a2a9d7b3af45014ed781ce2bba76acbeb13f53b4e4798a329d6f183475b4ed18ac23a92767c14907ce23bc290892b1262250c4aa8ed10c4a1bf40718ece9da30b74329864f18ee0e541828d4900720cac0364ecf86be05c41958d489d9b010431541438c4a050c3114ecb9aa62272764ca750d422a0a763c6a114493b164f98a89037e0cb474f4ec385ba3b062ac8ea49d7b158475344458c9a0b742ac889d0b1e1634311844500c2139c75e4ebf8e562a6a75ec7331d77119c00389949d730b7444e4eb78696231a759c8ad120d3a3674680e8828716dc2dc8eb30286227407482df122a253275ac13d008204340744eb38e461ca47514eb18e5e121a757c3e707c23a3a756c3e71a953aae58e84590a12141c46f4ea18e521c9c3918cb100c23a82754c17112362552753c2dd1d4b1c9444e4ea38a323a86243800713393a7e16e889d06063524393872900d201841ca890d18ee3a7632f8e9b88c6163274cc72b11393a5e48a89a29d2b28343508a0a9d2729843508a5e9d2327644eb8e8f8ab6193437d86fd177e24ac4aa8171021a1892746c94b15a93a2e326889d0fd2188a744c5610b712f0637e8bc10cbe25c2743ce8706660ca44f34e8793da0cb45034e8593d20cb450149c1871a2702740ce811d062a0435a8a729d071a943558a709d032a6453f86a1151939fe54a8651151139f636f86e1006939ee2948533098d39e600784530ba539de29f853d12e139d625784b5111d39ce04083c706350cde4f48337139939c64008a289cdf05540c44e6d9052009c735c47b0edd39a614f82a30361399e0fb879c9ccb1efc3c94e638a6614bc22c4e6182be029a72fc5330935326e3958c9a9cbb287472dcd8511e5393e7278e5990022a8a72bcbeb145939565588aab1ca720cc3f54e5182b6040a727ce4b1545393639288010e99392e392874c9c931fec4008a9c9c8f00bc37546e785d6) (ReplayFast.packedGroup 6 0x11142c7858d08c6118463b805f12213ab63df8bc69d3f212c477445d98ee11744884e8b92f62b52489cbc1113a1d44171891297831ca4393891097631aac7b1410d821a289a5c7c835152504360868a30923f3cfc63884458aba157c48841bb87d23ab2086c10d088a06ec5194371871a3882155c615171d0a2e2ac8a7e83773da40dd828b1d0a27f2145c1bb1ed20cb451742098bfe2ec20ddcf6905ba186415584071d3e06ec5178f5b1e0a3524181806100ce08241f483e706ba0a2c35788ed12623a2c63b428b8bce3e140b88bc084130b742f3830300ce01847828f5b11e223cc35886af05163d944988ad5123e25444b98c7712963cfc0b880eb0e060dc429f819900260aec104428b850a0a2c147820906e203ac4a6892300252f36142828f041506ee30c81bf036a06ec7ae8f5b1ee22f341f483e710963d962f38f6a979b179c47986af0d6223c47ad81b505ba3d940dd8f3f17993d967c68f650aba163421e889c9ecb245c48a894f126a03ac7c54f5d98822a7a74fc2dd13fa31042f389f71eba0c0c74f88970b0e1d4c3fb8c3c9ebb31044fb8f5d03723d947b84f8b85160dc27bac93115aa31dc79f84630b293dc62f38f5b11de23c435886af07ce3dae498893515aa31dc79f845d1f1a2452155cf690c323dd47b5869f0d621abc3558f7114b2179c6c388ed1f1e3e2c1554f8f8bce0b740df87b11e7a3a7a155cf5b05ba238446f838b0c960dac1b482ab1f1b157c030858e88bb157422e858c9ee33da47ba8f6b0d621abc1f088f105ba0f841c686191ee13e0e2ff85d09ed70b7447983e907ce0f8452c85e71eb63c145e08f8502e2019c7c183011ed63e261c588e29f0b25444a989311e7e3e065df86fa9eeb0b7430c89ed07c20e3447888f30d621abc7b8cf5b06020dac1b4806105553da64f48f69064a287c1958c3d1ee206fc7ba4f7b803e26542334f758fee3dd27b4c9e91ef63e047b48f8d0d3e1aac16e83591f0a3de46218cd50d023e227c6cc431cad3da64f48f7b1f020b747c9869f0d5623b47c68f6911c60e2c1b580e10c8615d45114f6986b21a043418f8f071a2f64710840f056a3da27c9c9e91f023e3447983e11f1e1a0c7c2cf8511c53e462fe8eda9f1f2f647be4f8d91c23e161c58d489f0306fc7c081bf1cb61a7c3558f851f173e2c4128819160635fc2ba883514f13e2e53a85751afe1a0c5ec8f7e9f0b0d6447088df1ad21a0c7c283d29f0f20ec52a4f858d561a7c470827111be1a0c1c581bf10620b741ac830100ce3e147c38f89906a3da64ef8f6914f13e1e3e4888c9f0b29d47b489da9f0723841c58c6a9f0331046218f7f906a2a727bec83514ad3dee7bd88f107b6361c61e82dd1a920c0c1c5806711c63cac215827316053dd67ba8d149ef727a40df8f711b0d3de63418c3e9eef15d46bf4937869622c449b4f758f5e1e9462189df154a3dce30a8eda9ee331045144f6f8bfa13227b6c87310e20ab473b4f6b8fee1a0c5818bd9104a295c5298725037e1ebc3a74f69916215d430085d10b9a027404d81030c923d9e296844f09b93d96621883513f53d8e2ac85b89ec30e347afc16908213d761ca82dd0382095c4fb836918820f844f64f5b85ba0e5c5d6c069060104362228bad021a28c27acc155085d3a2e7ab87311d153d5e3f684eb0fe93d1e23c85ac9b031cd43da876a821b0d640868a0114de2ad42b7867d065a238c46f8d7f071609e47a88aa318823d1c1e9410d9b0204345354f55901a14fc4384f4d8e4a200c3f64ee58e4a2134772410d93de0cb47a6869f0d621abc3558a5f0aea35fc581810d14960f2c62088e114ca1fdc76ac1bf0f623452086c2dd07c20e340864d819daa3604196832514b231046218a9f155a06fc71e8cb49b0319f446f8f4f0d3e36027a9cd4f0b593d3e76a867d11c60e2c1ac8f4f1ea231046218beb15393d460df8d489e9f19f447188df04f215bc1e98f471afd3d260df87549e870f345b78b1d0a12191c7a185ac9dab19f42b78d7f0d3e23cc1f089ed18863b525d6c44514623d2451042ab85162eb2086c30106d6103c710841100760434155806d128224d26bfc8e311be35fc3214f4d9e9a29946208f1114953d360df89c11496310c5348f4b8f5e32d27a4c3591e813d1e09381310c8e16b47a2c52f1a9d3d0633e88e311be09e42b78d811e8204c40138b1d0c8e3d0e0238e509e8315bc33e8f398c1216a2222c44514053b8644e8ec58d761ae478f8e8b8e6624447454e918ab61634312862311e623bc07284e70a3a3b82745cf3915a911162228a26926f180446344e588b61642222ca3305ba24dc22289e91d223a2c35286b10d5e29845458ec50bce2a0c79c8ad5126a24c44a8897309ca22747918f3f18e216342c7843d00d2018457c891509da065c3818c7902e13cfe331865f15f13c8e1968f0585ba3c12272c92314c2179c19682dd112e15742af8915036a31e41818d4900d2019c2c2839502e22be4381853b09ca14fc0098a8705761f2c1048f0b033220c43fa4e8b93d228844778e8b1d8a2a0c4188beb108a2a1c7918a849d8b0cb42f388bb05ba06fc3d88ec51e7b0c0c79dc8970b0e1d42745c8ef05ba156c7454f25833e07e2748cf251d213ce61f38f37909a23c279ac1b503763232796c47f17ad3a465128a2f11e60f841f383e91162))) (q (q (ReplayFast.packedGroup 6 0x25540ba907f00b242045368a4b18862982840d07d137e238c545507f860602bc0da8fdca0fb1a1c3398a8aa0f717747b150798f5a27da83ac197038941ce03380b0a0d709c416a41bba01606ea834c60314d53e6640588709f1f33fc1cc88d309ee0cb46f88ee30d723e3c7cc50658c222782831c65b0cba3b8a0ddc1bb13d141861938c6aa0071a1c2d785a90e3e228425888c29f1315644f74f5d84f20f4a4dfc56f0ce616a2360c9bf0d812d864578b60837706ec0868f5d0c1e28b48018f891e96294a7c4c7cf11960c8c8318a1e9eef326c5524f5d821a28b45188c551e9628a262acc550d1a30fa0ddc1bb13d13b1636786cb0069315e1f38b8d908623c24bec82317192396343843d8ada16a20ddd06505ba04341ac8e570d3e23940dd8ab3087a29ec4be8a9f13762a248398a6b0ab63a924ddc6771eed25f68348a7a887b1a7c35a8a890cee3d0c7ae8a6b037e25f4308843c92fb06fc38c8185087b27841958cd4837728c419682dd0f6604340dd897d137628a40df907506063cec21e889c9377043434f82dd0f660cb4791897d1eb6315c2ad889d0d7220d476288f101ce26ec77184cd0c51315e8348c4114e125f63d9897d037e32d2579c68711c525f64be869f20d629924bec69f18ae41a452f41bb865a0b743d9869f0dde1ad47c48559113a06ec0df9075087b1c9c3948af283770cb416e8559113a3d6c2ee86b5087a0cb479187b30376349a21ec55900ce31cc2c8843d09e6119c337897d136d3e26196906120d6298453286771f123d42835c6030d0e1c542a6906aa0c3315c6208a6098af180c62b48e58d3e2ab455788e514f20cb420382dd1e4641845349069153a06fc3d8830300ce3cec0308913124225d4009820f041a0a0415d50698bee315e62b8c54a0c31a1c83090271a562a7422d8ce11549239619682dd06b21ad48348a870cee3d0c6208a69153a06fc3d88f510716239444e87f70e4e1ca47a4846315e541de2a0801f135d2bce16e8f051eb60c0c5798c76a0eb118c4068f48a0e71a1c8309027153e38f422d90718e4a41be3fc874ca0db208c835cb6f11c541a62ac856114d23d0c54350678caa1632831c3e120c541965168d851a4d418e1c68f08a0c317dc343856d1585417e033859083771ad435e82dd1eb617744dd8f8d03754176339856f15852b762fb8adca0b71ddc44b85b6a0b322bc3de88c8a0af412c8298c7720ab199440888d0a0a7199c828c39d11a9413e4c78928a09b204c158887aa0970e6c824c81311a5411e13188d2a08b0e6c4695043866205bc20950418e5e079c3bc503f856240f63ff8872a077263457c81bd1b1540e64228a129dcf1ee47734c2b8c121f3c23c8c2b0ed940de4918928a06b05bc03650338df6050438150318a7e13d4438502f88b640b62ad858ca0571cdc39c800ea05301642d650278ada17c42d250258bea16a2811c56f0cfa16a2810c6151815407e40888709a4b1564692501d8f9e1daa809d01311a5406e1958c6aa03305c437e50178cc2288280ac8d30cc2404e3fd8a68a02315b42b78e80a01f158c2db500d8562204c439500b945a40261cc8bfa9e9706fc7a550078ab216da802c7c3178d400e1f08ffa9a5f185469750018886121a7ffc3e11a4d3ff62fe8adc9ff70e3477f4ff99e3e24327fbc5270aa93fd672886469fc73f8c3204ff3908a27e27f8c5591d313fbe3da873510321daa7f5c6531fd53fb61f083709fd7038c3124fe98c4a13a43154eb18e6a3ac27f3c84515513f960ad80569fa7212c7e94fe382b6191a0b8c171125625527f0cd4f0c8d3f7e38084ef0df93f7604789110ac6227422185b69fb7049402380829fb3049402381031faf112427d803109b93f5641a8a2c9be30b746f84fd3837e1ec47724eb18f722f1a4ddcfc51fa613bc57c41bb87ce0fa40dd845d126a24ac002899b13761b042ac85bb1d6222726f8c3971be13f4e4768fc510e23f4627b8af8841322dc1044fcf906a29a27e6c1b506053f2e3fe8f6c9f9307943be4fc7865a3d6a767c8431d9d3f161f483e715a93f0e40b89a4821b04345014fc191e60f9c1f488d511a21bec7b8839b09e225c21b6c36906da0b940754fbf8c162b0a7dec80911a53eee0b784109f732b544038af89bcf19846f34fb788f231127dac65114493ece23c856d0b553ec609780de9f5f3e04510410d821a28ca7d6c149027e02ca7d2c7230f4a1d42086c10d144d3e76336891b136d3e6627b866d1372202400f410d9f3204347ce8fa513d13eae494895b190e07127d2ca211f560c8c196832b11e61aac5178fa5118e22c45114fab91e637ec35786b119fe19947828af91e6e2b5201cc0390aca16e27cecf9d02193ea616788949f4f212c4984fa58be618344ea4fa388f21dc27d0c4790b553e761cc88d319fe19946fd83e707d23e741f383e90d5e2b544048af88083159402085b89f3f11cc2d24f9d924e23ba2b5c001000a15aa7cdc13f0df91f8e1b487e311e13e667c9810c97471af45d14f978a4216da7cac6bd17c13e4e7c08a269f1f0cb416e839919fe234c7918d491eb60c0427b81b500c216144948f8b922a3e16398889c9f03198467f4f718d5e3e0222ec93108ba2b52086c10d14053d0e33e88df11c615bc7a18d7e9ed722bc3ce4f6991c623844128b0280bf179c4988ad51e7e) (ReplayFast.packedGroup 6 0x44ce1d49048a263150c381512f8ade16b21d7c3af1303246c4c0512d8cd22342895c31d082e0c7a28ec51d225310e42695127883e1c62892c34b1681448e45089029f371ab47cd51218cc233ea1d6c91b13020eb288fc6dd0c8144763308c74a237182c06b51198da6241a88bc067210944562fb8718a1bb00bc86e51138716234a888c3b307013d861ef8f60a21f0fa46fa510d865e31aa885c8410d7a23da884c5dd1961441e27684ef197504568828411023204546585105823e046c658510390821abc4775101868e39ba87fc1850c221c6287ec8a307e643ee3638906a1f30e6446950f783820e7c17f47458e8a234287ac58b06051d1644e87450b1943ce0c28430a1e31ec4877c1bf0e9d43b60b0815b070943ae3688b14a1d302340b280d4a1cf1c9c394890ca1cb0d344635087914622a43669086a1c71f54870c60f1185437e06f80db02a2062a7fbc4c51fee1322639c5db18e543760188864a1b70fcc48350d99f1a07040dc90d780d24356231846115dd434e2978646a1a30a6421850cf82b20ff2866c18d030e1c2c0a98906a19705540c550c98d56397221ec5ef0879431e0e08d14a18b01fc18d50c38046008441750c18faa132285fc4510a4e126a85ec48109062b5a85dc3cf07a2009a5a2c8e111be0f3c1e88b44a173238446f876b026a304a85bc50911bd42d67a0867d11c6237c1e083c30a12009a82fc5590bbe417a859c553098d42c6223849aa15f04a41c350ad8bbe31ca855c26d070d42a64518383071209ac1ec50a7870609ac1c450a5850e066412150a399f20e1c14e8e00a143075c3b5509f856a1ecc43c509d8e4222947a7cf4f0e99426e3d78e4aa077150481d89aaa133234c46883a7074a13bc83b509791320bfa801c68711be238c13c9003004e141438a871f084a42560aa8186a00704b40989002a127139c2324aed83722bb2848c3a9102e234a847c72905be2272844c7230f4220ec8448776a11b09848455089907623bc28f88f12112052c3d08723101621c4498893b135226743a6851f086e13b424286ab0a81422e57c907ea1130a345e7508798a61732842c3990601420e19e8bf2a103055c050507f8a3e41f60a58ad4a0d3016c1708300a0cb16a42d5813517293fa63e9801709892bd63958af49fa71d8c3b2850c9f1f11d4813419d833a0e640dd810d1fa63e3c7f4861120f93fa61cc82dd20363fa27c7cf8f20ca0e6416e901b20d13e3e1cc88d30fee3c8c37785530f96222c4188f8f11dd1ae635c8be09fa706741cc8fd314523d445174fd39b0a067408681bb0aa60e6467f88d30c961fdc38f818500323f4a83ec9e113b63d461968f509fd30e6419586031fd141762b189109fd33d445324fdd8d121a140134fd38aa61f2c263871f112a222c29a817d1f8f0b2401a4395859214d4434419d837604340ce8a31072a28845c38d849e9f116c2d243958c1e36145e182dd1456310c51281ef8ab63a620cec1bb05ba04341ca819d071607bc559832d0c0629b4635861113c507be1c583e105ba07bc52c8b8714d6406c8324ee18f7e222a313c47b1a2507be1c582dd065a3d4418081ef00ce189c30889da8c4f0cb416e838b060207bc03383e10c4e18444e8462790320f2c1cbcd7111bd07be1c5832d05ba0bfc0da8f5107c20d640f78a5314ca17bc3038f4314ea276c54183970c4e23ba0f7c3e103de3a4640c88de92271ae447741ef8d0e1a2c5b78a4a833b28c4517819d07c217647918fc705ba0f6c0f7864b0e2219dc7c68913149e156c7708e9083df21ac1f383e11e4607bc4748819145106761f0819d18ca292a0cec3db033a1c44489c42f059e35c20cec19d11d21fdc76a8a28872f299454185ef0d6a29d20cec3db103223a4343819d1e9d0e560dd810d072e28bc1ca891314613cee2a9871e92270b74196838b18d63d441f0891314a6276c1e58b6f030a35c477dc5510e3d244e16e832d07160f8440c8efb0d1619dc5b78a4f0ab6244a77dcd8510322dbc2a887150e3e1a7c2138efa872b0cb41ca8f51146228a41ed8fd31b09244e44e82ff0e5606cc6c08a54872b28c443583e707c20e547ee81ef865a0b740df87b10606018479d8913113a258c4ba87290e4607ba7eecd0f14513f4e3e5881911d235c4167842f0e2622527d9c2cf085d3a7e2ad8624872f0e5c51749bb808a020a1cbc1bb021a0e5c4dd8a20833b0f8452583e907b6310453088e90d7235c4167842f0e2622543cf87b5033a299a4ddc69f065a26ec7a88e9f1f662a827e6cd2b14f93ece19682dd060201644df8a8b0d6a3ecc53e4e9f8d0e154c38a49bb871626ea1cbc1bb021a0e5c74f8a209e9f23a46b882cf085e1c4c77dcefb11213a7e1968f5107c206ec0868a310d0e237c5c3881914a526ee5798a30927f0b3c44846278bca15842dc85b71fba14847e243978c4e23bc1af8395072e0cb416e89bb10963f14771893f1fd215a42b3806d1f9a24424ddc38b144223bc1ca8397065a0fa483e8fd31e9e28c2313c35d06be0e541cb89bb1d3e3b8c7f48897099a1fcc27b862693770e2c83f89bb20ba0164840505d937641f41c5832d05ba0c0c0df905d1e9f23a47a7881915054176545905d154126ee5368a6114be1b0c4dd41ef83de0aee15d820aa0ff0e5c1c5832d07c20f9c1f482dd0dde179474f8fc51256)) (q (ReplayFast.packedGroup 6 0x1642ca52db85de22aa57dc16915f54b6645a856d11554b5e0048082a5ab17fc26452d38afe22aa968c6af17c14b3e03f92cd86820c72965c8b311554b263dc87949d6f22b475b52c78c2a3042962c5e122ed4b0e0d081dc93030efc47343b193020ec25a8cb5109814b0673b887aa57f182c2d452bd80fe0c7a5b3c57516cd4aee0048088a5730d04305807f1c1d4ade208841505060ae295ac3f312094ace3ea8d6696e70d0c5b952b18936130a6f5cdeb0b194abe39481910e9d4ab63d68cb4985322cc4298c28a5572144478828d25114aa641588e6a54f097417f52a58e4a1fe43d692a383661d3a950c99312f14a7e75b8bbd01054a760058082a53724dc05052998f86231282cc60d20b14a5e3559006a52b430485884c6a527097c1328414a52313dc2788702a51f0e9457c528d8d3e34aa945c25d05714a263918778a2870c9c8a14bb18bb62ec2943c8010e4a4a16643874f071606cc18c52838ca231ba940c80f18ed49fe41a8d88a4fb08e411b819f03c149ee08c8410a4f3197432d8af8a4ef23cc93ac1490b7149ce1d392718cd62352937c6110e2d472e15791caa4db1edc462526b8e8a119a694c3db1a5149a62bd88aaa0930e9482452679026234c12e88729f2f148c7cb4b098afa2c22932c1d1063d498e1f1885111e1498622d8768a4bf20ec477525d91a2116c60c525b8726234a92cc8a90af2495e042831ea4ab1454291887099df33bc2075253889622aa928c7b3198131ae18e80451ac12fa61978c6b00ce2fa276fc55b1dbd493e229849aa49b097c207524b82020e1a924c8010e9d491e067808a9c070eac70183068fc3188c3f088eea48b195c63a524390161d32920c65711a148fe1c58306a47b1854304808aa477113423e52398202191a91bc1ff046548d66e181f8a467014402788aa8f37227c3cd523181ba037c02280a8a45f01fc2d4522d8c9631ba915c4c721621322914c02d12ce07b2913c39314394896168888ca4470efc1748380a4431fe43f5521f8016021290bc31d063204c490b521d85d20c6490dc3bb077a009a90cc2eb0e720c7418c876b0eda04c4284921784f2009a290c6ab11de16dc2908486971b0a0c5c6521591a22354408839d18ed484e4518383071204d41358026a4230d0c1a28018a41f0edc07c8136a41b0064261520b867e3cac8568a02a4130a94202803110cd48162b69204a40f1ce43b752058be61692901c57d240315ec00751ff8a1604d40134f218ace3c828fec8b709262d8c7568e3f23f7026c8fcc73d001d47de2a987bf116e124c2fb8e1323f247ec8fb91fd08fa31a428491ff240200d4367871702a21752900c8550d9614e28ffc8570f360a5444751fd8f7e124c2fb91f723f622dc2b68b631a56057c365803518b6003c02285a8a3f747e43df84930bee154c70991f70a0e31243448b631a56009c0af86cb006a0b0c62351f98f7e124c2fb855323ee131c45b87351d62306c3cc8857006a1b3c2ea809d013e00640f9800ea3ef22dc2bb8e3f0b9a215c76251f58d4a179c8f9cdb30b1a118c74f88f31ee21bec0a282911b6947c68f7868d1ae22f64746c3c111c118ae3158623028a044c74651ef91c6237c1e18bd8a3db154c3018714a3d71f040fa8794a3d30e641d483eb12d231da8f3c1f9091a1e628f2c3f7120d478e42f91e187ea24128efc2d1112947763798410a3b70bac8ecc2ed001d475e4788baf22de0a1456a51d5891a003a869c56f21a6319a8e9c5db23a1028e02880a2a3a305b433186fca17f132485f84c4a39f04c404151cd863a012c6b051cb856625c2807c437201d247e033816f233237f405a891f124200528e4c13502520e1286cd0d91961374e44e88d11bf610ec33286611ba5471e3058082a38b09c416b51c3866a3eea8e0c127020546fe23d85aca37b0f3c6b951bb8a06130a8dcc3c9025e238a8dbc6b511dd46d6095842ea36704bc0c451b1825204126a1c33b1a8541f628a907ca35f0c6c18f834303b946b645b879ca3571afc1f288f6a3531aac37d51a78746236a576c46308c22bb28d2c28d22892696391919f134a468c8d2519d8aa61efc26149a5968626948ce51a59e2e2b54105825f15f1468e0f48bcd0ef1468685d88e2a33f06f48cec1b715dd466e2ac8591037e46642308303060e226417091050e9e24541328928a33306e416f8302a32f183c76d51958fae232a8c9c6b51e21464640b918f874a234a8c6c6b517d5462e43f871a9bfb0e7c0e08306930b14ec6fe43ed930a0fb28c4c8451a35461e35d88f2a30b05f42185183852a10c28c0c47f0a76130a8bfc54b111502be0b780aea28719848a1517d855e39da8a1d143113631c28bdc605118d45e61f28970a2ef158435085b8a2eb14d448451738cc232ea8b8c66111a945be09f814111e545b629884dca2d7052c601516982fa1c5a8b3c7d30ee1458e1469162a2cb066c0c882fea2c70a0420751618e0614542a1486f90de10528afc3bf063d457632b88d4a2b7156c32b858ea2b30fe41c05157873e0bfc8aac25b081d454e3908794a2a31984636514f8f821e528a6c51f0eed452e1528402a2930e8c2074bad87422eb28a3c8f3175e1b028a2c91120fd450e1d18c6aa2831f54465513f8c1e232a89ec835166944ee0fc879ca27320547a4913789e6234289ac03b01d1) (ReplayFast.packedGroup 6 0x22429b9c53726e5512e99f8a98a89315e42bb800ea88f224c445827305a551164ad8928a887214c4845441825a061aa1fc65119d50e461c88e76a87b0f1c0c4543b8f6627e2a1cc133010950de00c84c6a86b009c23d85a4a8673584042802103b950c613782d4a85f1f1c3cb542d8c0e3f742d4542b83a20c72998c85d266150a624785cea84f0b1c447542585d6003aa11ca8314ca29d42ad85b699ef142c67b842f085604bc1a5802704da0e141c08da1029e0bc433b810499ef142c1398027025247241c1829319ed3e9e4268fa6a29317742ac85ba8bab01ec18d44098bc21aac33088d508122ea22e7c5cf0ba92cfe1e38b3e9fa30e8c8a4841115be31b412f91d702323f422f9c8b10be6347aa10c9cd066a287a84ac71f212a1c525fbcc6517ee46f2959c609256546f647091bd11bd09ae135824ea83f0f24451831911c22f8c13b850b10554a664579298a83b072c3b65043856a410aa0dc1c9063150664718bf711bd505e0e8876ea4f30d843f6506398ae49e483194159082244a831c3e92096418c4989214a4f3315c82588f3175e1aec4988ad524f248523f2c7e50c45504e450940b10b62164a08c03522330fdc88c540f80321302a06c68711bd502e4509123120a50260b086d125f9501e45481cd079e0c7aa02c85f120950063958eb89cd750041e783d11cd55006454831f280216644be88e6a8070e1c0ac8104a80322a4040831ea7ff0edc1da8026a7fb25540b953fb8f7230b29fcc8e727ef0f0c9fac3c1004d4fce47188df27e30f0c4be4e6b914a009c4be8e6aa7df0f046b953ed863233a418f53eb8ada288a926c265249945561309154a7d30414013815907824f9e1248380a57f01cc95f53e5a7ca27dc3d58a9aa7cb1e8c3d889f8a7c72a843d889fea7c32a543268a88a7bf09941d651b1870e0e040ac91b0a7bb156444e53db8f4607045a1826505fd4f663df885527af12443cb53d595162e7c55b53d38e461e8c3a653d18cfe19ec01353cf8ada17d42d553cd915215c42b993cb863a072400753c983a6009a924c72524914f1e13a81e0a78b0c9c83453c38e7a1cec00753c1a17623849dfc277063d4ef636d93bb8dba00d29dccd7310594ede0eb90a10eda142490b53b5913e228461153218d9a37fc68c82a507fa4c840a985d52767129c38e53b18d9a37fc68c83fb167234842ea93af8af202829d6c13507a94eae13c827706414ea603d833d1c714e9e35585590bc2198464f8dfb0dfa33447b888f322de0a440b853a58f86130c25f861500314e8e2e685d70bfe02829d0c57b004e2c0c26c8640997b195c33089f3197a27d29cfc1d706394e76298939b8aea19245b38641273304a498c5397a72a17442b6857901094e5602280a0a7270fe41c0829f1215381e0b08e06a723228c45387991c7e4e3e15181f8a71b19ec323538b814a058a9c4c819270f2f9485c4c2388f22b0c3b4876d1c6e142c6115385915a231a8cac34923293f9645388a502be3f929c1c00d04994e0645787c50f292d663e38b58a6ff217c48551f59b6619342ad883b23e94c660ab9318a6fb02dc0958186a6f71fec50a53798f6a1e529bbc0f9070d4dd63d18a12a6e70a940b08034a6e3123c2e6536f8fb24bd29b6c16126654dae1c9915ca6d314f44385367838607b449c8956a6cb217401a53638ab622729b0c47f19e54d7e63a8a14a6bb0acc207535b830a1c729acd0a512c231da9abc09d091e00d289ac0170c2d051e3148623028e44d29aac2c311214d4e1fb92fca6a30b3c219409f813e003a94ad295269f08a400c534d869a383a9a5c099001d4d268448a14a68f15642ad8a0b0dae28329a2c1f304694d0e2fc85cca683056401a533f8cc231ba99ec03712194a5e2ed9296a67714cc5e25339942a20d450d533784ea0e0299acc7712c2090a999c6c500694cc642f8034a65f216c01a532d8faa154c30791410e2a0d2c1a480192182131c995c44718914ca63ea860f097d4c9e2ed86a10df54c9651f81bf13d54c8e19289e8a64305741fe531f8c9219040948102a63b008434e531b9486202c51f5319809a040a97dc90725f6240a98bc8651215450e5338a13152229548a189dca62b28544198a12a627379c531865715014c4625184a90a194c3e27e84dca61b140c34e530b8a4a13e42aa530998d219243208129260f141c34e40af80ce0c9c057530582620f62981c2a510c94c0624d92ff898a131c280847ca5fb0fd401a52fb82ba2ce297cc45b09894bde00b8238a5eb005c11b52f3854600d2978cde711a147a61d191e8833b0bd40ce41bb840206ea84dc7f92135496647592f2a18f0bd49784e798ada4962431c805218d218644f8e788f37049401347978f361e5a34bc8610066218a349c69300461a5a0a1c561028547a61d591e8833b08040ce4be98bd62fa20ddc8eb03754bce17a81baa5e323ac086511785ba445a910c7252441189e40d86269d4710fc7514ca38e56328a73cc8a51cf13f0e3d28fc2979722d45e551eb90ae47aa697c8af1a5d399e39e8e66a2f722b48bd48e58bde2392849c43921254bbe4568a329de31cdc7785081809a4202976c45b097d4bae262852709914ba629987c30f2530b66168034a5cf217459b8bc50f314b965368ab7176229f2971c3b911c54b863308d64a5bf00240e88d60a5bb)))) (q (q (q (ReplayFast.packedGroup 6 0x43c450d421d806600c418f80852106100a10cc2ef0066086477f90d30ade0df484d821d0e721d942f9c7d129d5087610e85f329db1a7ca7f45f385de086477f856f2136434c1ba88e701f20df410e80330062002432084d70a5a009c2f984b509721f6c2d494ed039a020c20190ff29f253fe51694fd97d628caa7cd4f329f253ee55b8a7d0d562a5aa7cca3329ee4224a6fd4df14e953de54886ab14ed53ce5588a790d562a4aa76c033006209ec16c841d084238949188082a1371cf45974eff84321f3c77f4f779eee2ac277fc219043a0bbc00683db08b61e7c23e8c69004a140425087c30fb652f434f86d50d8a53b44528ebf29e641bc6e7898111ce078c1c583730362079477f94f72136326c54d509b979e426c4fc54f7954a53d642288f69dff2ac45008a1b1dfe2972a79c69f29e93afe3928ebea9db1b1436a869f07b6191c1be837529da078c4c094f3146153b634f803329da1c8447394f520df2abc8378aa0a9eb0f6ca79c8f3297553be3a68a28a9db0bbca75c1fd036152eea768a7e8433086423c82190e72087417783db08b652ec36a86c511be1ee4a77855729c1538ea758aaca977086439c821d07b6116ca6594bb096a12c43dc94e30aae1c54a77d4ef155e2adc53e8ca1152d53be55c94cd29a253b44788ba9163d53b654c92e114dd53ae535911d1529538e17794e0a97b1a5c29c54bb8eca1ce417780330aea22ac32188b706fa1e1e0d887d303f90866a5e90d329da18f429284b50e2a0874a5e856f21a60df41ba94ed0c7a135c07c8027096a53bc47382ef07b6116c3cf87870fba071c13d82a9043252ec0d894bf29ae3924a758e4f213a537ca5c54d7956229e454986ab29ad1e1e3e3878729c62abc5598aa1143227fc3fc8ed4a9d329ec3558a94a9c70f6c3cf94e91c921e7c5018e4f29721aaca7189f5037e2a3aa78c9fb153a2ab476a8a14a9df00cc0188d2b0fba100c0e382cb04f553b6a5e90d306ea239c2b7821d08b61904a6483db0d3e1e7ca6b94eb97d6393a55dcabb153d53a64798e4e8f0f1cf40e68786a9af23cc55854bd843a003422d847d18d20094a6b85570aea52f436288df29922ae4a6a858d0cc2289aa5ec45b043a31a4006847d004a12d4a6b8575114a1404177879f29961914a60837d0d2e1e140d881b30e2a52f2a73caaf156653969568aa0a9c7393c3aa94df8d562a3aa6bc6410c8e1b54362837d06ea535c47494c905de1e7ca6f81a529c1537ea6a8ab905de537c0d594e1917222aaa6fce4905de06c439094b90e9a32eca6ec661151d536e18c831f06820212a6bc79f0f8e535c0d981e3130252f6a6d94bd1572536ca6a8e4929ba225c2ac874f14e953762c6866129a5536e54e94d98e4a1d42a6bc73d05de1e1e0d88787115552f6a5e8ab2a9ab29945348b0514d5534e5478b05152952e653d8a75160a29e210ec6db299608743e786db2996087445694b90ade19042988902a973003436d94cb043a22b41f982ef006600c422d879f08fa31a401180250a02190432294c1096a1f0c3ed88a50aae15d41be94b903fa062c0d881e3258e28c4a6985e3a9aa535c4e985e314c5535e2ed85df13b153565398a5f0bd22752a69ce491062534465e8e4b14c932f663a8661197a2a3c6c48a50a9a329a454994cf8cc21632a66ca7314be447453c54cba996135c9fc54cb8c8a0dd4473421d843a1d9439c86db05de00cc5e487d303fa06c41be86450c8614c4891421d8db608741ba864521a631a210ec6db07e62f243ee84b1299a12d438a821d2995533636d82ef21a615bc23a837d01f219040138531038e240c13d889f043206c2a65c45b298f280ca6394c9a97e2acaa63ce49298b2b7c4688a4b29871984528421d83920bbc63493090c8a22941be8319043a06c25e4c8b317915306320856f08fa14042508538a97f2abca5ecb05154152ee5538a9f155a2acc6c9c8331b2552e69b98714a96f22dc2e95377a4364ddaa5ac157009a02a2a59c7a3251152c63e58bdea95f075c19d8320a95b20cc39594ab8f4e1ddaa54c1e910921de215dc1e705753bee0c2833d1df610cc1648ec518613bee19e85fb030a2cfc1e285511df61c748ff86cf0d9600d4164843126e62242a53c5010a0e1c7aa52c2d10f8208daa51c3cf104223828afc2e922bd3f862b790d31fc152868ed831ea93f16b402c83009ea719f42b78f6911be25f4093813121a63d4c323549d997616342ad8a70a93711a426184f908b152660138b3f0ba9525e0e49344a92b141c59f4c318aa630c2a49c5530e3552461728914a91f158435085e10b6d52363958a2aa917180ca35548985ca2272a43d1db11555216453831ca8a71cd40f99452a9074fac2fa922ea90317d4a3e807f0b52141c6b990bb28ff074c190547d80fe4f3aa3dca2928f31fe45164ed78e6a1eec3ca40e381c63b5a784c3331e1150be249942ea8ef0a840fc547598d2130aa39ce7d1a5547f63df91fca8e31efc3cb53fb8e6a4feaa37c7f914e951b63fd8a7ca8d71cd43dc8c2292932524074506da0da237aa34c85b1209519e23585a4a6e317c49b8546583722432a31c5ab1c6e020aa30c6d11205517e3e38230a8bb0b14117545b90ba4f5a8a7c853229d516624b800ea8af0e8c208545582de2a62a29c7bb0f3151462368f0ca89f266c494544d852e) (ReplayFast.packedGroup 6 0x19043218d4f09f6149407094e3096a1c5455c8a312afe289c5119173146e28246a98beeaaff2cfc18f557daa7a5574abdc6db0069559eab383feaaf309ec013557794724964505557580ea015aab9c7fb148555c63fd8ab0aadf014c0075567aace23fc65e87590db6353c10c92031156191c029956c999f0b74667556d88da003aab5ca6f149229fc5558a1b05ba3fc2ab4cb5514a9559e10c92030c8619040ac8d4f2acb00cc1fe555d9156190c32080532ac5554e36a8034997b32f4aa982191fc20404aae55638892003aab0d3251409557e022800ea10b290c8428a14aabb11ac007553d806254f2aadd4e32a35556650195572992392487c5557947e29145828a42aaab0d0418d5553997a3f840ac94e30ade546a65ec8df197955463e288af227532f610c8cbd2aa6554463483db08b61e7ca988b0924021902aa9ccbd18d208641ed83f9240654dc3204acb959628ba65ec219197a554aaa8cc692a4e5542aa9cc692a4e10146349551806a553e36d954da4061902aa5caa10e4a41baaa4c41b0e3d32f646f8cbcaa3f049c98c4ed395462ac45828ab4997b31a410c92030c8e1904aa48cbd1da5538e023951e997b0a84152879f07ea1b1c47f8cbd0f8628c475f845b1c9253ba65ec45b0f3e32f4a6ecebf20de3924a6e54c7a9c62aca65ec4a108b61e743e388a70e7648ec0078025197a011c0ee831f298d552614b82a509622242aa3ce4911a555168448aacaa8739345145541948e286452d89c113fd53060d98750997b008c01283d48433530410c8cbd2a7a00d41fc856f1a9e1904769c69f07b63b4aa60c2192a7a530401a553f943e54644f4553d82c20564a9e553b856a294aa9ace492a6a2a82a8ec8d3147e0e6450854c1805e32f42b780092a3a3f8265ec219197a530439c87652a7600d407f81612a7b353c322553b85de0a84a9cc24b036154ce1fc952d87f600d2a60ccbd04320f6c22d8c69094253040b08035178a0fe4a969532aa6f1a7c76955358ff22abaa99c161006a0fe41258bc50d3e0bbc1ed879f299e54cc0d881b314663afc3a893a711ed54ce45288e706ea191aa67c79f299d54c634f952f91e6532aa96c24b0d3e0bbc3cf873d036253460d988f329b22a8aa60c2ef07b6191432080ff06fa22944508035178a0a941fc81b11cce06cca604ff59d7e396265ec00d001232f4452875908fa31a40118ff50c8132f610c84b9096a116c65e87650f721f4c3e787cb1a9e5342a95c8f311e253cc41d94f6aa53354c7438301139a019c5105525948a28dc88689cea9a30f6ca9294d10d3e058401a8bc5053a06c445482db05d6191c07081270246239c769816107b60fd436386d706a248c45188a0316262fbca8354d18c8a03cc01a8bc5053a06c44548640997b086425884a1001a116c23e8c692a4e008ca928025001200d408182a5197a191c4508e6729a1364e5008ab715462aac52e8ab1056a364aa68c1b307b65302a25d44b14dd530675f879f0ea253045514cbd8012040c3228035052e0a941fa88ff0d8e1b5c32388911cce062c2ab88df197a078c3ed94c6997b1e7c0e487dd258e3afc83785e31d7e3924a68874d14ca2a6c4198cbcaa4b5494a93c16102b21912a92c009006a2f14081829d0c8e22a40d85523806254860198404aa0354040868a49147e29048448a42aa3f04940815501821a291a10cd5010ade0864018800921a6547608181252a3712d42d4550f85ba2fbaa81c8b30f3a06a44555501843200cc01895010e721d94a8185310a5e1ee43e9950f0809546615a88331a05545e06d80dd02560222a8aca4314ae2854549837113bd543e0fe950f1146240aa89ca210ab2288aa86ca690ab229e2589cab9299a2274a869511223a2c4c2c855118e56299aa87c0090362093c01081032246190aa86ca69142a31ec4ef550b8aea3482a81c219006200cca818404aa132dbc47355079472156451b5505896a12842e65503aa021d9439c8219006600c400486db043a190408188a900421ee43e9824f29d5540610c803300620034004847d18d2008c081821d080953763a688d119735374532421d8db6191210cc03305de086410e90d306fa32e439c87650f9a1ed4a754cb984321f5465c54cfa9961a7c66350c5867a431265cc219043a434c1ba8cb90f3e1efc22d94cea9f300cc0188402a99f239c1ed94cb299e2d5455454cf91e239349d354cb9c9e2adaa60cebf11e21d449d3c845153532e686980f90ade00c400686db2a06135c2968525096a12e43ec8d210e2a009c1f9818b197139663a88a28997316a467492311fb6073490e421d84321f5410c87cb04390dce55b8a6f299e2a6210ec21905de00cc006847d18d2008c01285010f7e1f6465c88a52a06396429b863b043a078c0d0838707664e9a10ec69f05de00cc00483db06e6239c10e94f886e70bbc1b994ea9cb3003410c8c692a061e7c22d847d004614043df87d9197215d44528ebf096a0f6ca65864529820df41ba88310e2a39640d988f12a01396675f82ef001208740d881e51cb21de477fceff1551396672c8ab6aa071b6c42c94c09973191c32083750d3e1b5436d8cb8aa031d445514cb985de00241ed88e729f222e465c821ca9f33afc51888f31cb14e9e16988909dff2a445538a67142629dc20493a69cb32ad45008aa31cb2)) (q (ReplayFast.packedGroup 6 0x57de6378a30a9a7013ca2b8449088e12c4a6995f587f20fec01a86db10b214e2af9c67d0c96566aaf8c8b72bdf2c0445555ed8e4a29d2af5c2e9243655e413481cd070e57a6080800eabcf42042e755e58806568e0b095a2abc70bbc0ef55df880605740b085cea8af515c23c95deabc31b5ca858b391a31577e10c94572bbb19f4aedc45b0f3e575eaa18a30aa171b5ca85557985d255e2a2bc21918921ee4a2b95d6abb3057401a55d787b628ccaeac8f12ba7211451555cd91a256a63fd8a2ca8af086462487cb0fa61ee425884b90eca12d4027879f2b92141c32595a90d8e19dc1f983db2b9a1c740b28a312a323a149af94572ba331d452b551993fa2a9c556951914b1573e4198cc0ab9b0fcc174921b243a0c7c1ab80c70e3956a6ad48c48ab8f092400755a987e60fec28383db08b6571cad495cb96060f047b455a986a2192c34e95a9025e48c2ae4c6d7127d56a65188ab92b5231d4a8655c78a0e0ba4ad98b450d3955deaca957714fd55f618c832105da021249fc4b50942542a027c93f08da013a80dca011436406c4f25573821a2922a90c679004d013e49f8479009d0ffeae1957311a1013ea908219127e1d943ac8507096a407425c87b90fa61f2c027957d18820ffaabec69f07b655f4316952923b65382adfca6d0ab229f2a94c6c30d3a545e8ed95b2809f0584316864b08b61b5c36388ff157222acae2868318823da45a290cb0716545c027804906a2280c06a9528aa2f2ae405483511406545ca94d5292b7d571636b86c7157256e48ed95c314da2a5c6b28a7caa4324fc2369520ab7b56f453755c399fe4d7aae0c831235944ae8958b3f010a0cf418c55bf94d632ec53d55bd96aa299aad9c133026a0c7aa90c93f08f25482ab5cb3f295d55661528902aa4324fc3b2875904320f6c25a84b9094212c43dc87d30f965564ad986770d065484ab555bb95720434adcca372a0e1632ab5cb452a5655aaad9c50707fe56cc099869d2b6e56d459f831900925092adbc41f0e3956ce1ff95b32b6b560c51955b3ab6644aaa90c5752a4156ceac29424ab5b28dc53792591411569e2f585dd13a95566283901d0c96116ca8595a7160619dc3418ab9188256b4ad995a307fa538c0199558ab5b2ae422d95ad2b67155cad7c58d144156b6ad183db03160ff4019829d052e353c13d8649071642ec07093191406035c6a9836b2a4956a62c68a6914c627bc4e990431495569e80e950b0c96116cad686792b4e0164ad48557146231d42c98a68ab53568ca7186491a9e14c401983fd0e3a240c0c2841f0836228c18c808aab4f141ca8595ad0cf2009c325845b146256bc4548a2f11aa0e2c18f95a914461774ad355afab46116c51895af07fa1c7420f818508360c8451788d52b5256c651185e50bba274aad7c29d052e331413d55ad8a0e192c22d869d157204cc094813514622354ad4831f11520bac17695abaac61922ad4ca231976569e5018399146d5616176912a962700240d880a905b60bac06b9585162554be1c98a4aaa030e641c98a06a9af1c8c92154d1947e2e4452954c9967e0c6a89dd53511a2532249fc93f0432534433e913b29a71a7c1ed845b2a5d5136152944c927f534489d856f127e568c202493f8432534433980330962353c01784a10ade19fc2ce913b2a424f4433e864b08b624fc3ea87db0f860ffca6988bd0c92040c4e29500a9a72ef4a80493f854a0f6c3cf94cb07fe24fc75f87bf29ae23cca6986ab297124fe3cf893f2b215486ad285cf1a9e0574a9055a58b9e4c64324513b8432534433e864b2276058448086db096200d414b88912b3554c6390879d1d7d44eea68856f2b4608649e8867d08b6128425895312b4a192c3cf83fd2b4e56443908ebf10ba1f1c45995032275569e42c893eab4b00d4ad1c03102b255666a78648aa630864a6884b127a219f422d82a5053a0a5c481879f116622b44488ebf0fba55640e9827b071654d4469906ea9a30864283845b18d2312491d800b0af6563ca9886492b4605842028b030f3e1a7c14b829d07b60ffc5b794d104f5568e2bd800d001623fc470959fa17634d2ac9ccbb14c954c610c85072476312425884a118d20f6c22d879f2b2654c4acf55a19d7e5642a97c79f2a5d567e10c8c691892002cac7959d8af61922acdca312b3354d4468559794da29f455995958ab217742c655938016563c2bd864b0f3e19240b0890111fe1b6c5e280350f3a0a5c75f88912b2354d4468906eab1f04a40ac8102aaf3486c18f555b82b2003c2be8642aa8b15bcaad8642aa7b2a7c55a8ab32a8a2a9a65ec8e707820f0c5f7c477004d086610c8cbd0eca2fbcabc953d2b1e562cab6558f96124804ac6cb092ac61902abcc033053a0a5c9018d4f2472191c007837501f211c4abc558b806a14bc91c5589a9762ada91cc57d24712fbe46f8beeab0f2cfc676c2ed19d91f8e5aa8a4105ba0e643f190f8ab0b1feca865015a02a2352ac1ca032acf496450e555d8bae1734300908097df2fbca9e84050066353c10c92032ace32f43b283db2aba228c32086470d3e538c89587cb2afb23cc524957d156d55765f78cbd04320f6ca9b92030eb25572ac0ca47156e27fc0dd8a18aafb2ac48048a1a97df559c65e821908f20fd4a9e87650eb20f6c22d92032afa228c45a88ad11fe) (ReplayFast.packedGroup 6 0x56c4038833d284a0c62b48c595144159768ed957eab5b28dcaca8a38aaef292caca8a4c97fb55dcad6493f9626568449f847917f9570e46a9501140a31b451a55b9aa02545eb2c8a0497fb141c325876508b61a74ae48ab917fa29ac54a8d6514f52ff632595b92d2a33fca8b965c927f2c4c25a95a10eca013c363893f09621f2c5fe8aad19fa2aca5fec6730d8e192c22d96912d2a1c7448388a111462ff49ad817d2cbe56e4b2d95c32c2219225fecbfd2b2a288ab4aca6d2b2a29f2b49c8d10ff6290c5c88a56ad23192cb47c38b11aa28c2b46caf514a92c4e46f8b128b831704455568b9b0e2872b44cf111f0e23bab42cf170ef52c4ead087cb1625547e5488a3d23122942a66c607245d45a647988452cf12c4e8b48b132b421ee43e98a3304325a14a6696891b62547cb3656898aea12c425084b50d861c5c2e781832d0f4c6432154cdad0a1f4cb43966d2d0a1ee4a66951f8aea128425a87652a0a228c321951f2c215a1e3619600ad0b1ee451982192d0a59de513967711dd5a16519821911de1a7cb0056838d3e3972a66c69f1d1e5332b40c7fb13bd59fe5219259142959f6026800ea2d356843e5916896ef15d45bb567b948e28f43308a36acf329041f08a54a2d32c4cad0847922d145ce0af9172acef1aac51154e9a9d22ad2a66ca49156e2974ab8925aa2e7055c322428b851629ba8b4c0311a9e116c25a84b10f7245cc8b48fe306e728c42ab857515720dcca669675843259ce64f8a26a2e712c40188d4f08b63f8c2ba966b22e6531ab38c70d085d59be92c8a02acdb043450e566b8d9219140a7871aacd301f4a165667858209ea8b9cab922e5599651e95898d5628e27c3cf8714ad54ae13883d6aa3f15d4321951f0b9d45a63649168a2e75624a95917307c2291c51e8a37081228e28b9ca4b14b629448b98a4c9627237c58956638c86191c36d8d4eacc328f45489401141d447e485961f0c89097e43c825f10e131ee5318a73141e31ec4ec4b13a23e2c4ab2fd5b114f629ac2ef89e0acbb282c5049173141d447e36e8031009e241c4508d4f223d2c4ead08479162559661d18a349c17049c7054b1396261b1cb004bfd946e29a45fe8a4aacaf17745114b13ab422c4c2ba8ab908b61f2c51894cd144e45cc510565395ea2a42ae2c8a91cd2480a8dac1312369450e539866114bd2c4ead087b92ca61d943ac804f08b6595c8a188a32c6e1b6c6a786472c2635040298123096a12e48ed95c5001e06a40d68a31144e2c4c330965ca287013cad096572286594c55c8765096a12e43e984771462289c80a965b0716190432396130d3e52d4abf965902ca1bf433088cf2cbb28dc87c8a08acb310b406b8354a287116cb2987b90eca1d64b2d86410c8e584c36d914311463504029890502464bcc432800f053e12d425c82eb1462280c58994c4a287594c3b29659096a12e43e991431461596e6a7961f0db624228a1c6472c2652d418f835101b6450ab2cc38b1462405451356578f9656828a1d60f22865956a898e98aca71b5c45a9504aa4b54945025651a88a070ab27c591023a1632a9dd53b13ed593601a8e67001d396e50e8e5b1465592e1ab89c2ac93116cb23ca29145e59165828a2cac871984548564186760c72b1fc32f139958f651385e1144558ee0e381b0ac73202c87c551daa6a52fc3a6951cac6f242cb0f8640ac6b54d422d8c690c821b1c55c94c71fea52fc7258cb8ac67074c18c56318e36053c0c3562f945658b6518962b945258a68448a2cac4f422452b5625858a10aab11d0f9141d5886ac8906f0e9a32e2a60d4c11fc258342d4561f8a62353a999c6c926655876217842b067a46cab0dc17d1e7558661cc836eac2f557c2e95615949a327c52856138c8258343235611a9c60c7ab07cd5314055686ad095daac1b056ca71560b890216dab04c1851e753c667268f18ac0f2a544f085e914d558165658a02ac07116caeb5601896a57fe2588714abfb1904a608c68aac328fcab094d8abf728fc1f08a52abf3291c1f08a5aabeb06fc50c55a191be566e33e8c48aa6f216c1648890a9a319cc62454c18c823f5caa247e99ce243e23c0cc6f29a1013eacd846d009d086641a87e8809f013cacd857b2b46113422487810432141c22d87d50f861e7c2bd94c12a6e192c74695a0abcf1b1429c553787b6009c07c95370c9153062bd94c1115a19241bd88aaab371e043e782190a0e1e043ea864b08fa19f4acd55e391a228c2abdc74d153a394c54d545785d2578a3c0d45708da1e02a6ac29d052e09eaa69c7fb14ad1e06a2b846b0432013c3c094cf9d1a2c0a838cab91feb5354a5c95932b2a41c45564781809e515c2bd95a30432141c2588ff5089a111c224864b08b61e7ca6793090cf2009cad0879f29a615ec324837b06ea0df4abd83ef006a14e43c088aaaaf70f6c5198403052e09ec0d995352af61d547bf55df916e1732abdc8f12995534e2bd864906f60fe401a853911fa22aaa67d4cf29830fe4abd4ff5a8ae11aca60804f04322c0c3df84b128ae111c224857b08b6568c62183c12bea1e7c201829d052e09ec0d98ff4a983086428387bf009e515c2248447096257d425a844d0af6116c3cf94d32612192433c802706f60dd41be88ab29824d6caf388b8a98322ac45c8ebf2bbe28a414b94c104f5))) (q (q (ReplayFast.packedGroup 6 0x31ee9aa96d30f3e5b3c3df87d90d3e28cc22d8b4518f52c661e08b18a6ab0dccb698b030db61b74258803510b64d529f3d4c72d2a31d49f356d3abb65b3e23696b8ad7b11acb5cc373009e24fc2838631242618b4b5c847d16025af2b5cc63127a21d6457f90a68eb30bbc124838886e70dcc2bd844911be1d6432056358f865ae2a65c53710cd1d66a6583732c6a1d6423596ceada30ba445556cf88da116c3cf94dd8f86537280bd017144d5b3617483b3067e5b22a65c373009e1d64b1a8b1329955b2e5908a52ad930e04149842a9e334ffc78c8026ad8b0b242174e0b9c163942b1ac7d50eb14a7e8da929e8eb30dcc224857b0eb21902b08d1c12c211d661b984490af6002c3ac96350c8e3f8c8e088e6a80b22cca024ed39cae3b4ab1ad6c506e545a68b488ee8eb30dcc2348758a7eb28240df89ee8eb30dcc224857b0c8e03e43ac93f511cd1d661b9857b0f3e1d6436b846d2d9211acb1a56c986e615ec224864701f21d647f186db006a12c4234885b26aa009a3acc3730eb2532e3cf845b08da599ca6556c7a4360e02b62c79f08b611b4aeb56c388d2009ab5fcf1928ae0e02b33c69f1cad58861da8f18a7cf29a488f959514f13c66123966696371a7cb10475986e61efc236879f08b63c622f9c1bf13f912e6ae988ee86ef0b14b54437389720dcc49f93e707160ddc32086432b1a5a7c58d8d4f06f21f0c1e082750faa00ccb5f87590be50dde46f8376ac433a3c5194377927e4f9c1b98f450c8e0ddc7f184b92c4222b436d80352d7a5aecb60c38b2d7f551c51856bd8eb222aab5dc8ad1ab5588625c87c30d3e116c3cf96210f9e5ae674794caac431f5425c53e789720dcc49f804f11ce5884ac6969f05de4f9ab10cf450c8e03e47f1845b0f3e1f54b5c82ef1b860e04124824b035e009c01a85330a6e1b147b587cf2a6a3afc23a9620ad6705b495b56a983e20a9ab01cba5154d31ee75f88ef2d5240e43a881bf1fe512e625c879f11be580a25cc7cb127e0dccb5d96b3009e12e446f87d318f55a7e320864309f603e40134c7b8eb20bbc3b2879f08ee31ec34f8f450c8e03e4013824907020ed4747969e98f70bbc32086431a9e03e4019802703fa5ab225cc93f06e61d64b5d82ef11561d94b598dbd009e116cb3188b501fe03e4b5e86410db61b1ca9c803511be370c0f8838b096a12e423c84771b9a2ae45188027076a062c1a880df202a31eab5ed66301f21d64177876509f6353c013803304921e1ab5dc93f06e65634b5ccf452472003ab5bc0ff07115ace3df96b2a0bb2b542b2905cabff57fca6c56b58a6614dc3ce56b38f725922b58c2ef0e7a54e4b57c1f700695ab612481b086e7237c1b956ab945a56467a589e886e71e7c22d856f06e65ab43ea95912a9615f43e1800f2a6a36f423e80250fb6078c2508c69096222a449f804f2d5603fc8898382ad57444cb55559186e65ab43ea87c3009e116c46f8b131d7e15bc3cf9590ad5b1f3c1b956ab915222941c18dc30c7652f4a9c56a19cd22192b4bd039193d57fe72695f5abea27fa1b9c8df06e6576a76acaa113fe3b5450c4373896a1ee41b955c797f631d43fd811f10e61fb43f8825d27f31cc4492511fab6229a2590c3a317f518e645488a52d410dce2b7893f08ee4fe449f804f0f962c842be800f08b60dcc45488a12b8e18e431d8383223e0e22ae3c8a1120d2c862be800f115224fc02795ff0d8a1b245904dbd927e013c17496972b8e141c2d193d1243636f4abc55c7896a571ab4cc47b2af1571e027893f2d2e15bc2d4807901020ba423a921b004e571c1c05697927e0ba402796970a0e312490d8765070233e418f81012d3117062ba85c10c815a9e18f80cf06315646a9a874d1d7e2a8465c9590ad2f5a5c49f879f2d4d3c6634f94cb1e325aa69d388eead4f2604b0156a58c760e22b51c0ff0d921912b50d53903e200d288fc3790496447c10e93baad3f2adc5558ab114022974ab895ceaa7354e401a569d81fe00d292bc2e90766420c92b4b218c762c8401a569b8d8e1c52b4bc93f009e5a5c91c876505d211dc90d9579070233e4b4cd5c70f355a5e17484fb18d2486c3b2838119f255e4080879b0492558ab48c10d2cfe28fc4f58f4b1409391e0198e46acdf228c45e966f04ea0c6a7fdc9e91ff6287ab37c8a3117a0c727ecc56f2c263f647f054d78062538a49fc93f2cde1f0ca6b566f927e3d0446f88e118922c0c13a8759203938b650e8e2d153a27ec4e38a14a9af24fcb2187d529ad597654d89f914aa270450954d79462116c3cf8a2b145a535c51456438f9e24faae4d5a114cd450e8a18a7cab632abc3308a92ab43590c5545529863e0c641a28084a1f722a43238fe31a812c4e45690fa927f5684589893f0fa654a433b8b452cd954a6589893f08b65724517867d0c96288caca8a20927f56843e5893e97fb11fc651493f945e24fc58995a1096a141c325876508b6128423c87d317fa15d4ad8966f2a522cfcb2e95050b9e04cc4518045063202e4042566fab02287467f966f143559762ba85072a5255fc4519504ab6312c425084b50a0e192cb2e95292b62173c09980450d3a021405b871cacbb570cac055b18aea12c425084b50a0e54a4a8285cf114656cc18e869d06ae02f438e4bfdad2a2ff4ad68b912aee2cfcb2e80592d22) (ReplayFast.packedGroup 6 0xba41dd826d07025b761ed96d99caa28ca2e0c56f0b4a22ac2e088b89cab086447841fb8f963bfc3b087570f3e39543e981faab8f0ed49fcc26d070107ee34b87f714665b640fd882d09c613fc28593f92dc219029fcca310c3222a42ba821911de578c4698a230716047c35e838104764fe4ae38a14a7f30ea43f893f90fd907ee01283b504e609b492583811da622a417780ff03f5534e26587ea9cab1f2c77f87610eae1f4c3fb83590f3e395410c96dd105a008c27f850b0a0a48e4b7288ef0d3e190432285752c6223bca7994fb10e2534ca6286f1141d58c638a86112c615b76139826d04f25b7272acab71caa2802b6ec69714665b6410c8385070203fc17796dcae174f44633570989ba48e2ac9c0f907b1553eac9954eae0f1b6c58a56f586f6136c324550590b2224277fca332dea1f2c77f88df16060f0410c8d3d114e541481557058d3e12e2b7ac7d31dfe013c3b796f5039e2c0c46f56f58ede5bd40ed82751ed15c0e1f883ef00695bf61778389054e5a72925c2f124955bd64c081d916053bfe77f8a329cab2aac55888330e5655c463a8bfb1caa1fb4806877926b3047c27493589dff1f2c77f96f52dc25bf2b80c07120555bf617496fcadff44ec00756fd8432229447883db2dd240aab7ac7cb2dc25bd2b7bd6f724355bd677f804f0ede1f2cb7a56fb8c962342b7ac2191a7a5bd2b7cd3d10b5944ee174810122762c22b7ac1d12406074417496e903b25bd4321864101f2009cb7bc4d9001d5bd617496e90c9644ec31b95211d1e5bd4a7d8c7529e55bd6007848b08b13bfe3e98efeade75bac3f556f18af6190c32080f909b2009ab77ccf3155d5bb63fd8c750fe25bae32584cb0c813bfe3e596d91dfe2294453902b2dc25ba60808b09214e0e0c32493d12a4204d4b73c4fd0d393bfe3e58eff2dc31a7c74756df84760e0277fc7cb2db2013c77f80ff0ede26cc31682ef07115b6610c8d3c9dff5b6402787cb2dbe076c177800913660e041c48127154e009cb72838b03b6067c4d986971dfe00d415384272dc15b962b793d10b5a471c2d256e1adc228c2b71d5212dad5b8646a90150c965b5c5134eff809e1e7c2a284d71dfe4f447e956df9366086434b826f04ea073cb6ecd3d070222a417881fb83f60a9cb6dc03515b72b6c00756d9809e1dbaa5ec3b51b865ab277fc54509ae1434a5e952108fe123c6518efeadaf1c6c25d87188c5b26cc31681daa9330cf4a4c56d591520e22b67d1c90d39548633a9520a66f4cdc0ed56c787de5b12b48c6730b49590e4048aeeabbb0ba42b7800902022c2403c913b0cf656ee0ec9578ab4b429c9e8559389b6003aabbc4db006954160808382a63b009498e4b779d0e2dda89dc64909fa486c838ccf9070e0a741264ce183a2003a5bbd56911e240e45aa8fd115512d1681588aa954f09d41ec462d84ea0e12027c6330f86013a1b9c33f1385013e319862d009e0dcc4598906927f15ec01a80ff0c910dce319837316ee19f467087bf0cee2d1449f84470d0615ec31684490c924c640058103154e2ae4325845b0f3e3fd2670c37316ee19f433b8633168a24fc22386830af618b422486492632002c0818aa70c96116c3dd9592968b0dcc5bb867d0cee2c0c319862d0c96013c22d879f1b7a2d1425084b50f7e577c8384b7786e62d14325845b22761efc3194b458f7218ca553c8b716ed18ceabb8aa70c5a57741b985070c6611f42bd95050cee192c22d9690954f577431983732aee19dc25a84a10c96116c3cf8ce12a162ae47fa8ab908b61e7c3ec8b45154d3386aee863318d20dcc283847d0af618b4abb86770d0612d4250864b08b61e7c67095a515723fd4aee863318d20dcc283847d0af618b4abb868319c219dc25084b52b4a192c3ec845b2b272d14add4ce186e6533cabb4aa79d7e2a9c51195932b2a4fd43a84aa7954e27f454f8ce1142d576e3c08a30aa0b22c4a8255cb94b20e8c50b55ab98da2842abbd5db0c6718cc2369642aa33361451950fda1765a9a7d9cfb3004d18ce3e786329b7b22a431a90a68c6718cca6783728c6718cc3e595dd0c5a0dcc283804f08b61e7c25a84a1096211b43e9950b1b7a192ca8c93e727fe19e401390fd26b60e041aa826708555466acb95192aee31b49af46338f9e18ca9a1d21b05d254a23b2c8b1268518ce1b995cb0c5a0dcc283804f0c66009c07c8135070622a417782f12b5518ce3e5862d06e6013c25084b10d2e1d9429c86330c6e4d523b2c04f06e61f2c2368dbd004257743b2862d0a0e192c22d8d092d8e565ca698f19006a03fc3ac800ead8f11b42ba9505001e228c5188249198a0e02389c713085d534e46a88d126be0e8ca6956bdaaf20ba413496c6abbb0dcc23c95dca9bb0e4c52453558c921d6485382f12ac531ee5398a0f20be2762316c69f18f618b436b94fe9da74ffc1c2462d9da60dcc316850726aa22b4a6e8b0311c20f0449f800b001a1134acf56b993de29947a58a08a9bb4d540278ed3162631ec22d879f2d7a5b3ca6e535586e6192c22d93550cee19f4b48ca27144235945115655ad2255cab1ad65514554d56b678c7b1da61a7c22d879f2c693b4e9aa86d72d7231ec22d846d0d3e3b4ab69c29f053646b2b4ac2cb22032dbc217910108554d561b996d30cee5af455c8c7b0c96116c3cf96cf1fe9)) (q (ReplayFast.packedGroup 6 0x31dabc5ca910bc229dabc4ca910bda2772a2ed47d28ba11ac8ed5495a1122a4aa2ed47d245e525486249b983e25172337c01f137219babc3c01d145958be00e81fb2c5d5e1633288d0af07299cad08cfaaf034c642458caaaeff04ac096831a9b4f228c6d391daaefb273c4e88b9113c55dee33a854d0e295de6534908914d95dde53c908914f95dd601f806caee717b4675816f0cca199c3808af91356150c28b972aaee323a4219817f17b148be305922eaedf522463b576d8e4624743358c7722623932a44cf2f29122432b9bc66b075944c62308583113a0b94171890c9dcb31dc57c8931135605a489849a585c2245237fc72318ee2be44d28997121a26ac37f86ad1dc9007600e8a32ad5b0bbcb5653359092064c99a4887910e5cdc5ec4f5982c23d6214ec29d070532de3208cb70c895dae1238380aed319f463288df17b235340938fe1225d5d9e0df832d05fd5d963858185281d5d8e2a996d70e2a053c3088186aec34ffc1f7842e9e7b3cf444e575f80120212baec33b03a608ba00ec7d900395d6e666975985e222aababc96121495d562b785a4aea74294640575181c2333aba7c38d0652103aba6ca3905ba282aba5ca3d05ba283aba4c119256d5d1e5028f11140d5d16332881511a15d0e1dd81d305d20c62ba0c81720895cfe51e8cff141d5cf61a3973b830a10cab9cca4117222952b9bc12d0e354dde1749377004d007600e8a2eae6b00d407f90a72e155ba617896e8ae673f448bcc3e322f132be00f8af9135e2b542a18caeae63403c23246ff95aa150c0b486feae5f281487889eaae5b4f442b796730102546ab95c5130eed5c9685d88e6ae2f1abc3588ad515f2199c1d388d4ab2f29b423195972dc713dc3a65691804e060cb71527b874e49ec46a5137902a44dc9e9565d89ea2342938c3ab24e1336e2b786032d2118ce3cf845b19b618ca961caf907623d7c56a523f84d24b0a8bcd27322f13d36335910511a93b9600281e7090a1dea48ec463102a1d3200ec01d1455017e28d9128803b017c0fd879f123a00744f44987908a52cc6518b550a3e0f8c0a5802d126a259c4cd81ed0882066c44e401d9d7e00720f4c11f1f39007642282f50c3252cc4778ca316aa052c28f81e703d2211483f8935130e25ac4cd8d1b0882007444e49878296147c0f4802d126a261c4cd83eb088248fc44e401d9dca00741218f4c8883147c2d98440a47f0b941b28f17087e2c9a772c97b12d65c5a48ec1fb14511d5e0c28c3080bf07ec3ab8ebf0f3e24744fc8a13153643c40df832d0fee2014401804f1dca299c6218a1313f20cb454d81bf2cba017c5204ee58cfa44bc4738059247d017e52a97251096017c47983e51dca01a41d0830680bf212c426861911da5cac772805f0bba0452b95d16f0d621044548838b0cee23a2b92ca5511de23c40a583e32e4a47c4a7b5729829e5c9e0918186ae4b1a7c30c85b100be1abc54886772dbf154c2fb871480bf1b044b8805f05be2eb248ec1fb0eae3afc3cf96df080e2e1c5018a290c3224744f788451d0a5c8e4778ca30a3e326c4318c8b16aa052c146908b005a3d6c4c383ea923b211447794b3194624745aa56df908a1d5c0fd879f11de1a7cb6f97218ade19f46bf571fa25e182c7ed56df99362d54146884511de328c28f8e871d7e186451496df13ce281c504907f20820f84645896b12f6111444e971785ce000c26987eb0fea201485256df851a052c28f8863123a27bc498802d191631dc4b38069233207b248ec863051a147c0ce90f1037e5c5a3abc1fb0f3e2474203875715522a844ff8fe7143223bca5981e92dbe328a3abc1fb0f3e1d5ab8ec67323d95c6e40088631c9a49246378c8709e6047c17b8dd31f395b7e5aa851f0296067460147578eae5b7c4fc8a1315365c660df9248adbf3afc42288ef1a7a1a7c5148c87100236141c587ed11525b7ab8bd07f0ea2200c4b5897b086e42942698b269b0b31bcb758b2c923b07ec3cf861912392dde5098a5518fe2a6a48ecb771d7e28a425c8d85145628c472692ab249223b44008c9b194631bc643843709e609840c88b2d0fda147c48e8242ae2b122c0075711908a290292bc079225d07ee0fd8a329bd3076458188e683f7495c3e58de903f65c444be83d11ed15be619196f9066d5c4e10c968aae230864b8888e707925a2a784ca2d13d23c2450f57118d0242ec7b452578f9637a43e9821924ae287277fc0310d9235426f4c1fb1dfe25f41e1868301f21f2c10c88ef1caa1a7c1ed8de90c855c3e8b48d1b2a3e1aac52641fb83f628cab86c66b0cd231da568c60b15a11f8e2ec8ab915a238a20fdc1fb0f961e7c3f156f980f60c82b70c72d0eed1f8e51887e314392b462b78ad08fc708647478e55145a28acad4872b17f649543f156db8bae12ac2e84b0da1f22d1c3fb8b0cace715bc04096f880b7016c78b563187320b741b4525791e227a40ce8a02a25715bc33994cc8fc70e6c1ce835d1eae3b8a3b0c7610c651d5e50e8a030fc606744f445c1a9f63a3a0fdc1fb0f963bfc3b187610eae1f4cb1882e9225620b401184ff0a1648e42e09256a2570ecc1748025004209b4ae3924b22560fc41f7856f03fa5ab4b6d563185d21fdcb70882d004613fc28585050b8228ccb338a3304321914b1886410aea578cb399142adc3) (ReplayFast.packedGroup 6 0x228432181232ec54336b8390cd0046048c6a8403980725e92b91c5d91572542c2ba86d7116a417697d85d0807300e45184e3185ba0ca41c68f61113a459482e40398fb25ea434f801b2bc215bc2c08ebf10d61e7c30c87810072192c9178e312f4e192c2b7879f0c665c8c2d684cb2c255eae529925b147d5ea600d8ebf0f02192c514856f0c82132c63386330b5a538c0ac890910622cb2af0c56f0dae22d448397910be25782bc8c6d702ba5e42bd3ca9b14a628fc54789db24b62024bb95723ae4620047269249190e2cb492d87f309e609841ce8a5514a2274411f8847195d5c8e5208a35147a27ac4e78fc32ee500e63c08ebf0f3e1f64743972313ee294c51f8a8f14ea2aec5088f23071a31e46fd866505ba0c040da8c77113a00e464a5723ae465c6c50257a594625e8e3c0967b1972200492d8a4b267e2942bd0d28714515e7e32595daae472004b91579b94b6291c50c9793871a0ca416e949eaa2f5c8ca8b88d2af2322d4b6d57898d8e19e4bb6c1830e35546e2b791b52a3644bab97c34708615cb651f8a410e465cbab91d50111a559ce2b7864329c616b2b17c0212ce54a8eb968026a34b228c18d51458dae3462819c3f70dba2422757ca7d228629345c88a389d2f32e4ad0976d2cf537ae04d800e9b2f29445c88a3c850320fc944828110e5324e41f886d20662b5200dc01b146524e649c898a979f01845764b518cfa15bc47188df077e42ec28484ff03f7584c897401b83f6006c51449cb930625e200dc01b145d261e2f483271bd62d0c6388f8d15da226c5d642878e462d0c576874c803b156475c401b803a07ec3cf861919261fdc00d8aa51d7e08643a6887110e648845f588f109da2efc5c6912912f641f200dc79f03f600743ee962f25462d4464989cb0fee080430c82191d2e261c5e7979104321c8c100801b10e20a1c3788ba4979f1e7c10c8e970e465c8cbcd856f1fc212d47ed85a8930f1e7c00e81fb2c5e4a8c5a887dd1926272c10c8e970fee080437789870037365c00d8b4310e621c45eb8bcf03720a042898541135224e649c81ec930f1c8c4c397230c0626fc66d92e31fb13a5e39191449b2f20ec5a193d310e22f5c0e084ed0a2641da4e5c7f704021864325867d0cee3afc143979314250a1e10c8201050e086450a8a0f139628246f58c8b244221cc5eb8e8f16aa440c8948b8d12f641fa649cb51254658bc0fd801d0fba08043cf8619009e3afc10c8d971d5e2a9450987f9160a21c457588ef192613b428a81b90aae488444e912908720b8474b4eaf84325e248a2979b1d5e44bc7ed8c670d3e2faa757ceaf04321fe49108871099614ec28695089d5f3abc8d2579b84325c8c81394f311dd5e462b78c92af13086466d914511ce0e2c61e91a5ae462f5c5e7979b065e4594834979117d211845f591a51ca95c8e10c898714d2101cb915145942a1fe43a781b319262294454857b0afa2cd45e7800f164708ec5914d97803a08640fd8ebf16a24a8cb1787dd0f3e192c33e8677228a2a9450989dd2afa299cbc4832f19a2365c9568f8d160a226c52a8bad15d9451610c820114060a1ebd0840714425c8c5eb8bcf2f3e27642f387f9160a2cd45d28b551f1a4abc230828722895c8e4ef832f2e455e864c38bd72f365e7cbc8d79114955e7e197806719a246642228beb13321102bcec5ed0bd6298abcdd79113a15e4e4ee832f0c9619f4581867714ce094c548978900ce33448cc8595088a3cbc231892118ee00540b580b4af0f0a3485e570f8aea190cb6d804d2381272e50785ed1395562658182cb08552d465a88a2aaafb53dc7474d978aea365c649d22117d6132c6494d978d022c0c5b782cb255a06cc6ce827a96a35e1c0fd801d0fba2d441a380170f3e2f3c0f287f91076365c5a14b51945e28ac00e957d0f3e07ec3ee82011d7e261c00b95890fee5c3c5288b510bfe5e4aac4c01d2afa1e7c0fd87dd04024a8c75f8987002e58bc3fc958911bd5e5630585a4aafb1e7c00e81fb0fba080475f89870432186437787f92af95e4e6508a4cab131e7c325867d2f265c3c5258a510bce5622bc9ca0f16a217fc6508a0aab134ab4ac48deb0bfe4364526570f8f3e5e42ac4c7f916a155f6582887111de13b428a85410fd626a44cf912896a320ec3cf88710a761e7c391883b0c662d42a69ca550652284a951ca2f2c5e07ec00e87dd0f3e56241e4833b1d7e0864b87957d11ce1fdc6c192a317e60c64a6990faae1f3afc1e48cad0676005cb8788e71b064a8c841831906420bb487d82eb00fe003c9858c6909fe113c41584c105965d7406481ff054210a2951c7f725455c3e19d83c91606074c165975d06320bac0ff82a1085555f619d83c90cfa2c0c34181d32af95626b1781fb003a1f74100879f2f2a5e6c75f8219130e5e4c47183bf17d65c3cac4951eaf3707ecbcd8cdb1d7e18cabcdd62f0cee07ec00e87dd0f3e0864bcd83bf2d155e6e10c8ebf11ce1fdc6c1874f03665a2c17494db00120404851579989ae136424d57978c220d0403d81811c1d5e56b17801d043215d4bc98db11afd5e4e10c8681160642ec470826d1caa5a2c1ed9222930f08645528a57130e23babc8c9871749374e46982f71ba558beb178a32af1f234c939889d074a24a40ca978d92b6070a898c8d311a2098433583ad2262))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7441ff4f9b8c921904094864b263a009c6a081032d26235416a850b115600241c5876f11fa546c0ed475b914a229c3ad86490c82538c32588d507160c7c1ff414d8ec21e7c2b796730c92192c33f80e129c6040c2d580370bb2182cb798aaf15522a5c4ff8a7d13c633cc39594a9208242f43568f9b0122059c0a656f38cf6192cb498b710eb6561c1ff56018fa60872319c63314615786397890c8c6700e431992fda02e5732633c8a70eb60c62319c01b007208743b0863312123a5c32596928c6718cc10e801b00721d849a9890b113e319c5b8967298cf15bc3b08b711586319c320912f0c1603cc07e84cb1fb64bf401384ff09b233843b752fd83b21dbc3fb9131945628b4729c72b1ca53db64f488331ed92dc632585a727a118ce10e8761006259cc32580392b99169e46887f70ede07641ff421d9462006c01c86330fba2dc410e88310b4e080489892fd120e228475f95352a8b5bcc46852fd854a4332898c6ef0c3244c4515421d806214c4a9a88d10c965b5c10e8123196d2dc600d80390c66169c37787dd040224245b88a2b0c3244c481992fc96e3006c48189092246451401c8633006200cc1fe95351d7e169caa388d10716192cb6b86430c82107ca7184cb234a1facb079315113a43e4a8345a78ce62dc4b0096d7029e169a319ca3100725784bd780392f4e18cc4329599005e192caa24633803600e44848a291d7e5664319972caf4f00c4bd355e180725784b98d5352e61578600d8039120e240c981856f0a6219243208ce52b1d44c6514872322625ec298dc15302ba0372898d31b145a202c5d593d324b643e4279913114954c6ebd88a43146a2b843918a4326362eac46995e127a55ec646888d52636202c1c98a569397272c15b57afaa6a2284bc188d1223e32e44198d84af5b0cec0e48320a9930ceca645783954a5e0c54d57a98cf619fc2b785f12f035b6cbc0950aaf4f54d4b7d9544af1f0b2c2145545aa8a59cabb9c8d314aa0e4c52057678fd620cc521925b14ad5ce65189731a02e2342a72d4e5155d4dc645a9370ae5b192c74b45a78ade19cc5b8860329c6169ab8ec0230a1632dab8dca6d14fa42b450c40398f9600e2b85c85b07ea2422b74c3fb001e5b9e2be96e8abef207441480f92e15576653395a12e7156ae0a78034aa3710bc215833d1b42190c324812f2dcd4fd626b8026a66b13f43244333866631e47918f611eb606d47b24e9798ce44bc0ac94e2807300e451746ff916a369201cca29003600e474b86c718861bfc1f993348dff006c01c8e970dfe3afc2a987d90d8e56ac99a8a3107ee5e24363879f249231bc64381b30c960e2cb6b8cb7083e132c5968a231062240c45183192c1e4f749fa4e978072310c01c801b1d2e0fcc37f879f1d7e18643ec8a310a3a49247268c6f05b60ba49fa858311394cd648388a1266a28c274bc03918863a5a866c3f700693a5e37f8a310f3e49246378c8704c23a5c51046ff9452006cacb80390dfe5da475f86331462006c1f9856f18de321c325838b219a4cd66c2883112111bfebb48a31003600e475f863318de321c37f864b0716433636d86dd006a006c1fa82c92a3610ac2178e6f018e44ba37fcc6f0c9615bc6c28831206659ca01cca29003600e499a86ff2bb2433432595f6abff29b42ee8a7cabc313cc130811f075a3e742c1978ea66b4cd437f80392bb228a4b968a30abb347bca518b02ab2f1b1cb8e5335aed200e437f82e91d7e1f64514879f0c662b441ab928714611bfe00d803923361bfc866887d8c963b9237fc0390fb2466c99a801b2b563afc435879f2e4621f437f8aa0a33747bc58188211d191bfe743887d2bfe2aa452d8a6d152e286453e89ff2b2e11842ac88632952466c5ae80610b1601a437f55ab8dae576299ac01b266a1b1c00d93350d3e1e7caf097690b021864ad59731154156ae3cf801b2bc2160499a869f0ade3afc435861916ee56ac5298a8f142231b456f864b0fee202402797732f2a276aad5d71b18dd4cd63cf9769266a00e228ecc6f1c9a321c400924909e60e2c08f8261070231dc11d899f0fda14743f955a58c62569243ed5ab197221f2b98cee514625c6e75f8e4d190e13cc08f97312e36313ab98cc8724920984726971b1252282c4c79730ae5b405c63755ad96124c7489d55ab90024924a6293f5267e283aab0d75b27454cd61ac856f14523b94518864b0c82132c75f8e4d16ee321c40092491b0a13cc08f87f304c24cd2772d5f710fb2a84ad58a528073006c01c8ee50d8e19dc43e4ee5803600e4bb497230fb25e9c34f86d70f3e5da475f886b2b5a5064bb38e871d7e28fc5208a35147a28e451b95072e5a27ac502956123a2322c5ae88052952466c2c58ee4ab5b5da475f886b0c962c0c12994a32b5a5d9e50182dd2ece29949ee8a74aecf0b74bb393dd2f515d9e16e8a4d13e20e34bb355ad9d0e3afc51f8a41146a28f451c95ad146e541c4f58a0523a2118c2308f8d16ba52a437f57a78fb2006c01c97691d7e21f4581882129465764470960f14460e2cbd393dd14ca2824bd4c9ef1382292abd3d60f147e27acbb38a04abb315d445a91452db65c1c483885b2bb15d8e018803310b20ff4484487d90fa22846bf487d920621f446f569baaee137201cc01b00725e7c866c5530d8e5b5cb4d8611219a) (ReplayFast.packedGroup 6 0x5f2602480848e2328ac09d87cf0e215f1e0868a048e2328c451497b30e2204ec3ed8a2d10165f0c50157c5904e013abe1cce313d15f0615081feaf7f2abc41d8ab6af7b2a7441d8aa2ae375c6c4f157bb94de29fc85689e48e2304ec3e787108dcf1ce4373471182761f6c3884d93915a5eea388c71102765ecc3048d93115a5dfcbddceb312065e26ab29302aeff0cfc9c24d938e2204ecbd986090ade1e7c413804f2c5e5cc456885a50cf64f446c9833f167e5dfc451831904de10ac21981530311364eb168d92aeff1c44680813aae6315bc339968d8c0a1692388c13b0f9e1c42b37d77f08594b7e17592dea5f74bec6905629aabe270aa07d089146532ae1378271063d1c4651897312f66209c0278711195628a2388c13b115a2c4c48190dd26062ce4b46852b0a62503c1a188c72aca2cfcbc48027196e0b2c3888432a81f4b1c307940e995704ec3ed97b32e6204ec3cf8cab2c52364a655c60f067e2ef4bbd88a111465a4459f80212cde0c64137842b0866548c0c2817d010a538c0058caaae635cc451857b9946e28fc99f8a3caf6f04f437e5731af665cc24c8ca7914d2264454957b5953a2a3c6508a74af671f5409d57a9833e003a7c4cf8913e15e060b780b4ae5b40e450d568d8062008c33a84d7196d546e2ee8a689a7722d468c8d3b120d4e66411868111bd369686e90329a773e6c9814c678c824e643244bcf80d22f3a4afc95f038504ee09d8a2e829b22d4ab28da4827700e400d814d2bfa04ec3b08c67114a5ea486e92032f5e2c0c69d951b03a257144324d3b829a006c01c95fd02761d8463388a52f52480cbd78b03106215bc2ba857b115231043cf972d004645b4322812711ce1fdc3b195c5049e06c40f287d31a765c7cbc08cc12d195ebe41281cf0edd5ea6633912300355e9e0e89202af2307643b74c67829a319c6bf571f954a5434a008a149a77290c4f58cc11469319e01c801b029a57f409d876118ce4374b8f8b030d021a0c4128d3b2c6a07641e7876f114e5e42b1ad60f2c695e4639b831f22da538c324578193f21cac4f789f1003a279a69dd0dd1a75319e0a68c671afd2e664be8b9911cd5cb64be88e70ede09d41e956d780461372633c039029a006cafe813b18821d8458188250fa65b5c1e781d90ede229c39b873918ce0c7c1ab972380e2003ab6bc01b00720534afe813b0ec22c0c4128c41143a5c8c44f876f03665b5c50f57239206006ab8fc67d2ce557f633b960121ba0874450857d195a241c8e095fd2605087633b8d7e827700e43ee879f043a04eaafec5310c892c8eb07889c843b155c454856f0aea229410e8a2d145628a4901883315ea2cd40e48b22843b3afcb078a1d2f023afc75c413b807257f401c813b21ba1f740a6801b0c9619f458186810d0634ec55c97a7079e074c10e4d3b9f3634ea718d1631c615c3e52b92ad14a55b8e51f92ad148504ee01c813b2bfb19042658a2d14565b8c51451459ca628aa77aca77106629e209dc13b00721f740a68b03079e074c33e864b0036346455c821d9dea087209dc039029a006c09d95fd0c864e74bd38643116a5b6cbc893192e1e360c473413b9d7e00e43ee814d00361e7c325867d16061a0cbd487f711ba09dc1399723228a24247fa83db2c1e5cb409d903307ea5c7c1918a29144210cc3a791b3002e08bc0ff80090206192426597af1426394c50a57af85fa4424511571f9d7e5e0475c8a211eb63e349ee858714ea2bb4181413b9fea3afcb0297812e3e5d3c09d82af145904ee1c6813aaacb00c4ab257a9829a30f40a686830d0219f400d97a9006600bc69d97a6ae3f295c529971f14955e0650493dd141504ee2088ebf06023ae4516836906d6161c01f82410276299c52f90bd19e534ee45a96db2f0217fc69d80a0af53053400d97a9006a5e4433e97a6af2322d4bc88da4af53053433e801b00620ff437f97a6ae3f5c7c52657a7ac1e0872b96ca3f148628dc5028a392e3f436495656f38062002c26d81030c915bb650893151b5e2852b71c83324415b5e63c8a02ac0319dc8918d7ea73b5c7cbaa4ef585b6226c18f8b11144137765138a21140631c44e645a789e65b8a20fca110e46284a10eca21145628a4511872327b90536518821d029a00e43b0801b083e43749ce8ddd114a22842d389072a364c0a6eec01b0072107c0a6821d143a43744188761145a3774483889f0b4e190432196d7099614c40918103001600dc26e84e32b9a412c5fd87fb2dda047c3f582411dea31da2d3c64b0b4e54826eed3032b9a14c46ee539ba7362872a8dc57d115214c4901864503a258429cec039143a28b48048a02883f006c891841ea73728b43fd8b0da4b6287a20fc01b007208740a69601161a4e6c48489032066107c32595cc883f190cb6b94e30836107c8d2539b807228b4b49864b0c82132c515872b0ff65d9a97ec63316892c3650e87611206227c7428b0d14053e6e29a939c829b00e40a692fd14612dc6007875b89164e8a319c04d1a76192427e8642829b18cc01c875b10ca00bcb008831043a1d8400d96730cf63e6c0a684dd0e6e2dc45184f9b916a5ea23adc0392c0218cc418821d003600c429a8531273605345188531006600c441887610eb63e6c2ab92032a36447cb3d95c917f61cac74c87fb24f1546e46887f70ede)) (q (ReplayFast.packedGroup 6 0xd2c1a4920c981f105c1b9813b0d021a0c6078c412fae25f485c8721113e230c2fe86151b25303e1b98681186e105c09d8cdd2b120d1460797df1196228c87e55899812595266ec373186e105c09d95892fa23374515959d2f9e290aaceca2d1066361c5195589882e30dc1b9813b2b3a56d45818c3d04e609dc3408b6f06925624bec8230ab3b3afc20b813b19ba364eb078a1d300654649ee88c0986f0dcc62197cb186e19dc65688df1ad22f6409681270e36152c6a84c3786e65f2c20b8c37143a30240864c3799be0dcc20b8c4302762874a8c8c371ed22064b1a88df113e2c0c461827104ea22542578d56986f5f2c61b8d93021930de46f8d7f11c62f6440f88a10af6049c462847d0c8a354461b852d0a4a4d3c2614d938c961a0c5818bd9059a22344188a0311e25eea460c8c11415105e1b9813b115a60444628eb31652364c98190dd188230f41a4834b18a6105c29585312e3a006447184c32de6563cace959ab0230dcc5948eb3054a310c1fe981102a619dc8c588deb0230dcc62197cb027622b44618eb307b618543885635a732206485c4711943a287c5018a2706e227321b9c7110aea22c41b9813b0bfa17442e6848f0916319c3198d4f09ba40acc124db98ed236e422c513fa432075c11c8235058a07fa388c13b302258d419f913f0e21609627f87688e23288c3889675304932562b28c94a433074490c582582766044b1a833f303e28cac11c1d7276e538e3b68ddb88da476a388c13b06e66044b1a833f303e2d6ca71889f0e2220a46ed58218a0e1da2c0fc8ad118933feae48cfeb03b0d2489f534d8c2a4d32c0cca412a0e3a62c0bd70726a560563099814b023287450f8373301a6044c0b98191465606e30983451195606610c8d1aae4f1c6cb938644b02f04ecc089812b02b0d3446558138c1e154c46188cb0e3a1c5444f8ca50302548459d882904de2252c08c13b301f183c6b3580db00e28c2c05c38d05ba4182c04c34d1189601e50e980594425ecebd98a26b007298c5258a6f14123fb44e95801868a4082bffca2d223a289abfed56512155fe61a6902086e70dcc51854d18c1e232ca688ca49dfb184c77e540fab6e151c01a437394520dcc5154e2daa1a4224145437386e6183c716813b118628b4456940eaf6331a425f844f0a5a126a94ac80b145938b61b9932d1c5a0dcc09d9295116215d42fc85d10aa6534438e8715025e05440c3562b9d7e227294ac3731c5a58ac09d929529a3154c618871501a24304263844729a14a5609d97b1194b154c38e8715025e061c018802f252a3292bd8cb131652216c5bdc3fd02a62deab15c60f06e538b61b9813b227d0dce51897b12c560dcc191833f0692405c716437386e622b4bfc57b1946228a4b1597b1147a2a4c528880b24b55ec6b158a210cc25ec2bfdc6612b8558ae1b988ad1d665c1c9a997a4a92b2a5c5478a91292a2a621b9ca2b146228cc1b9962aafef42245145779aef229921b9ca2714620dcc51097ed943a5ece33096879722287aaecd5d915510dce1b9813b29c65fb41a4834b144e3374b438a310cc25ecabf6c37329c65fdcbf68a8f14c628f45488a0f14e61c8c00e57edafda5fde09d8b6cafdb04ec465837329c65fe445086430c825fb48a186151b425fdc51857ed91965fb430a82d11b4230dc2198431024e05641eb8bc504ea08c2bfcc13b11895fde3308a6f2d0e0b4421883db1751538e09d8b5b067e228446586430c825fe4bfb94e2aff35fd48d297f7967e13fc2a784d71116225414c8868afeb011c0928084a9c7469406494e302b210b2bf9c2db11362c4418d57f1869259b21b9c37319be43265138a332192288a1b9c64b06e60cfc1a4834b144e337cbd9437382760dcc16897ef2fe21a72bf7c50b2fdd0dce09d88c51162192cbf6813b118a228c45087110d3a142c27e85030c92222c44a829910d200c4a71810300120dcabf8c135025e10cabf7c50311295fb646586152f66298c5078a73215a2762bd9d687021a541c5028c71139d5a1e0868a36910f373406a4711878e04cc8d2413b82761c447a0813b0f9e221a460ca3914e629341b889d4910f1c44b4388c10cee32b446f88872bf9230609d87db02765a1cbd988c11b255fae5298f4b13d95fa653a8a0b2fcf3d2c4f857e58ff22842b79cce52fc15b6e50889e71b12281a460d7b32d0e1c4409d8eb3165222b461e8c531ef20fdc98185310a565b6c58188dd04e65f94460834b00321304624857b2de55f9646384332fc718540c457e1801615f48b68648adb73acc46f8d832db55f7e3408b03217609dc47057dd824e04b46a886450a4a1c6ab43c13b0f9e5a1abebcf69273242eab43c7112d0e5f5c33b8cad11be221c13c97db1ad220aabedccad0cee3de45b78b1d0a0a59ac65b57d782761f6cbeb57d98866548c0a98bc4afaf5a1cb3657c7af8e21ac51f8a112fab496455157d393ea3d2c50757c7af8e04347a589eaad0f5a1c51557cd8cee32b446f90bb09fe1414b35971cadb7549c65b568782761c44be58a2d2fa25f4cbe688b10aea5b6c2fe8c670b9a113c29684dd00461a04b4357d38c1e32b4bbd90baafa35f2c61e833f1ef20f245f1941f16064b1cbe4c27727565f2418c57cf947229246508a3caf9b28745138a1f1466288c41d86ab11e95f2ea518b032831) (ReplayFast.packedGroup 6 0x1cac515959d287a0dccb37869f1ef250f4b379675146559beba38a310faa2884be88373287a391c20286eb0a6e14a4299833f16b633c470b888b11460b3c6c9920d2f6614241c5966f004d5f465109747067e0dcc0b08155085a0e2c51897b3a2e2289aa1ec3730db61b74a1e574798825f42a1ed77f115a0cfc01a83f5120a0a64218842b0c2a50f2aceca0b1412530e2ac8b22a6e728ac50e8c7b14424dccace9373115a530c50197d716e6287c5168a2913d21e843fc95ceacf3227466297f2a9875ecc518537386e61a7c9b994c32f965456ba38a1aa98760145185373a6e65f2c501537386e61f5451886db0dba22b49b9946900694dce9b983fd052e406c3fb888ca037496ca6188d09bc7488464584d298f728bc47ad51518f623d46f1872b1481378e36386c520361cac555860f1bc64964aa4c3490fb6232a80dc6c70d3e1cac555967911e5382e3f39630996f309401a48f591ea299c53b801d148123d6a8a8c7b0d8e1b14364869f11ea292401a8cb71bc6382a65bca4905ea32dc33b88df11c609e41e9812d149238b47054cb7996e382e92f8a42996f28d45238c250fee2b7a47ad51518f61b1c34f8cb70cee237c471827911ea31046218b6f19ba142428286c50c1e1c7caa484251196231c3ed88a12d92191c24d800b1c1523d680d8a211d720a2c2ac950d149a20ec47a57d5869e232a80dc67711c60bd446f827907a604b4716c60f1e7532dea8a8c7b14621b14363869f196e2884c0c8e2d303a406c60487cf2fa9406e3ed901ab03b3bf4c0e901b87320b7417a9259203538b616e8e2d1139606665b8de39b261f546e0c60f0aa6465467fc019245532de65b801d14fe3c445264c258faa154c6124cb794963c445374c7baa2a1a7c63d872b148233fc65b8a551b823c445554dc1948232dc52a8a67115a602c4ee872505562a6a67fc72b148233fc5544cf186920b4470b86eb02c2378a65bcc411d7d31ee51595150d3e31ec6788cb71b823de653f925f14f13706c0c801d196e33c434f8a6924be29ba65bc6dd0db633c46e08cb7147200d4c1682f5139e60bcc158f79031160beb3d90ac996f33c436d86dd1b8260b436e86db05ea32dc7bc8e6f006a60ae61e8c41115a0fd44828299086210bc1a48b6f079647fc0f184ff2b8a191c67291c09b8322b451b803507ea241414c8dc1188230f47bc8a650fee60ac0c4982d869618549c2582b88620d2467189ee9b8329a48048a6c99e333c450e4d93869618548a04cf19886288465bca271f0228c263dca1d2a2a33c451082f53056043463d8615002e1f6c73d86eb02be05546e04c7b85ea31ec65b883b1b2560ae678982b305a22b4155582d945a302451489e90ff2338ac15ca21143e602c4e64cf199e22872c0cc2f52c1e6062678d5150d3e396ca8a8a2130521b7436d8a1f115a0e3400e8a73006a2754710885b19e160263eb9808b0531f5430a8d66b04f3e3414358118a0a1552c01c2cb03aa4bdabeec61102f61c62995c4c7265613225eec54f17b95f6e03486630b1d5f6674e97cd15f23cfcbe7c0690b1d5f3640781c11685249e4268926a1b3177486c54c18ade5302990c8b5264148568259214aecb1fe493f53e980124fa29d4c6ef218d237646e8dcea7131f2c9c443c7878e4ea2a40c3412901528ea518d712831247e193891e8a4317842904db98e6e36e2a60d4c10b49567e9fb959ea64317dc99053e9a7d204220cec8eb0339400e3029002ad931c34bb2539d8cfa4e72140c7a10501540e1f796c8a0e30ba483854bd85de52f267bc73d2a05237646e8cf6a78300949e053b1916a4ec29d4c02127515ebe3d192aaa1470ba485141bb85ea06ea0f5c72f03d55b361f796cc95b7480c56d56f9adf23a12b5ec0252d793f662d18fd8aab70584aad555d91625572a9cc2ef2a7152a639594a8a90315b4a4040af8bd202ba9c8c00d27214c9e3269326a5cf22cc9734da79152369aa2ec56d28b95d76165975cac330b74b0c558bab162c228a7c8b3229d4afe2b992be95bb22dc56e52c98e6a4b22a41c5b129054ee628593b8a71b15bc9c6537f91664dfa994c55326512d6645b8b58aeab1ce4bd756018d8e5802273c67d2ea9017e273805eab8b2294ae2542b85d650aa8f1c033270544a627391288c4f22cc8f145c78e6a189a051c5c7014547fe13c91feaf632be463b8ad503d6243297bc34725ed582e63b8f65121a1ab4b055713a062119a7afc3df1ebd5bce1948f6105ba1e9c1c6830100c2458c75c8cf315ea15742c291651222266456a84410a7a1beab59c0690cc64422718c329071a299ca888cf315ea120c71856558d5a56d60b486fc83d720fc0f58778a2c720fc8b18778ab1320f456a551586e628ba87ec56518f20e3416e83291ea24f6c0dc8c95127a25ccb59806c9b27346c00e8a4c9b0f185446488a10c824c2cbd84cdd89fe20aa65bca5707c2545263dc9e51436602c52e4c37916218044644417ae2628ca1b9c373082e303e33b97cd195a237c13c97db1ad25f741e94417882e30dc1b9813b181e35fc45288a10aea231465b8c412fae480c155834f143a072ca8c98030eda116c63d8cdd0432361a66ec9e514360dc452e4cb786e604ec6bf88a1118a237c47182790af615d461b8d8310562c742848505196e00c424d8cdd1ad20d141a1920c99bb))) (q (q (ReplayFast.packedGroup 6 0x174422790810c915ef613a81e2aa5b09e41ec538588e21da2193ca23064e22eca968c7aa4174ddca4a85db2b9232c247bcaa32f7a327a193c327117631ec47b88ad07e6241c6d289050db6219414c97791442289c9c28a310cc2482a9c2c3f3270a10ac21883b72fc55de61f988dd91ba4b8a47bd77911ee54d4a4a9377192260e247bca27064e22ec63d8a3325c623dc46e5839aef22aa4b168ab6aef322ec63d98392a5b5de4513952d145560e65108a27064e3104c1c57df8c82365632480f90d390c9e5118a211b2a0c9cbef97cb308328c4c1fca27267e28a2c1ec8ad1abd2d4e269805f16a55f7e5108d95117631ec19397df3077289cc1cca2d306f28c4be88c74b06b2a6c52989f72b9f1ea4ae7499193222ababefc2e9077e23844718d8316065f7c136924b2a5123de1ed88f6b05754d4a4a9377192228c2be8c661146123de355821911ed5bfe1749071070e0094010923f268559d652e816f13c94ddeb3a8a669b2b22ec63d93772ef23652b74c6dd2dd136569bb96ff2fa21f3c39c8737114a22ec63d83272fae40ac6ca982b068a60cc012931d24722c2429784dcb0571ce439b88a5117631ec17494850632487403883bb227611dc72f87710a0a48326cac8ad06863652be8d6ff0e72229419393772056076445688bb18f60ba4080913b20e21b7418b80573002029ab7fc8bb18f60c9c9bb97d7115a0ba4455857d240607443e7958aaab7008caad558b8ed61db428493432ab700844165377917631ec19397d705d25f443e4982b2dfe4ddc45287370e7240ac0809833214e20740ec931d0776556ca6a958ab0670ba489d81011cc241c41898056a6ef0ba4c189833001a074459d80232b660ef407c937719f2092c201803109ba549ac19d831305a6072c18c02103b22ceac0ed21b004e03e483856ffb0560c9cbe887c9117631ec90c9831004a60b44528737303a11dc2a781d7241a397cb7f583185d2486c90e831b03b25fd4838582d90362f92c15d7d1117631ec19395e510361f245f2889f3001607690e9819903611dc6ab57d19466289c3558e56adc356a464855e5868a36ba3e8c7d106864eda6d7c2e92436487418d81d900f6009a606d5e50ee10c9e511832714551be6325840f08260e2c37c8c0d11cd0c9e45d8c7b064e20c46d78845153222b458f96e1152536be45d8c7b064e36bcbe897791066295abe8c84514b95b86b5d8b292e0e4eeaae8c83304322ac2193ca21064e22ec63d96e114a2261c52d8661193e2974bbc95d0adc336bc513532ba14e09326d7d32b14420c9c45d8c7b2dc2261c6d78a1910d66072b70d32b174e286a995ca21064e22ec9958c7aaa5b2e9c519532b930e454451851a789025b826d7c8ad1b5d3db6c148a2c9c9303e41c44dafaa5a28526c3c6dd19df0fec48349879ed21fbe9cc93f6864f280c5148327143d1bd60b586fc864f5f447248a790fde33bcbf48a7914ee29fc41d87a114e63db419386f510df1fe4438432794e629fc7b6869f14f229dc41d8daf02da198c1d087030a76361c4ea832710de261a6c3c7db002e0d3430a932b1b0d36be5398a7f0d5e1ac453c8a770f4220ec7aa91cb1b5d3db653b8ba514fd39263f78e491eda469a991c1690e01469e5488ca115553db65138cef1c9222ec63d83590c323db24c3c7a110e21bc44c34f6d8f4220cc7aa87230ab2176c3fc98189c935f445164cefafa21fbc52f8a6314de328453447ef9452280c72488bb18f6533c3fb97d10c32287c5138a2314423afc1ac8a2d145660ac67787a1234e14f429f85590bb61bc4331883310e616dc15987ee99df1e842ed88ad2caa4c8c677839f07423db28d3c83310e133be3d08cef05660abc8d3582bb056192c32f866311c60e2cc16582f855e21cac16c2010f4222b43ed8c09118a0c8c67782b30bb62734033816f15f2248400a80b4b057176cb2a982aa34f20cc8d38870b0571e84419887310e20acc15791a6a99f533c46f4e49afa239245048a0f14326076330935e9c935f4445d8c7b06b218647248a7d152e2aa45368a5b15422abc2ac85db0e461e84a9a88331eaa6066439887105660abc29e91a70d5a474c2db87ef925a007c240896f134e134c3f79817a14a1de28d3c5db0ab25f6c73b4e49afa2605c5298cb91c92469ac0bd7d1145a202ca6258058c2a439249cc7a10e461de449c97f78f421c8c3bb8f5509021192be8c8bb18f6466cbe857f385e2381c853930500ad5f46be897f32d2f282c507969714355fce5188a232fa228ccbf98a552b9231b2bf9cba7144d30163ea8c04afa322ec63d9779915a54b29c1c02f01fe190c32484fd1c3e4c741c3938309b954b6b5d970727765aeca968eb2aeef183c3e788caab3b0dcc363959d14565d1cb375689aeee29d2b3ad77914dd50f6a1e8a1cab3b0dcc36287d52f6550f6a1e959d2fa20dcc34f96892ce95f461b986c50f925ece307855311964844915567586e61b1c5194c0b8c1e302aaceca2b287a0dcc363869f2b3a5f2cb448a32ab3b0dcc363959d2cdd589eb138a52acdf28b451997f7146156761b986c50d92287c01a8a3124b61fdc612543d940e0dcc3638a1b07c21a7cb9688f8a4bb198492e92e0a3b311b48ec5373a6e65c1c9de935328d14dcec0b89069ef3075c90c8235847208d414a81fe98f728bc515937318f6) (ReplayFast.packedGroup 6 0xd2114c60f0f9e230c451889f2a925dec9ff985f070203e44d980272b8e4072045c3270c1e022c3ea855311961fbc11497b330361b1465247ef981a1b240a9871c84530c9c307808b0faa230c45188cb23e2154c65b94d10d8a1b2491587ef0faa08a401a8893112a0a7c861952d070132de3ea98130d8a1b2465b881d1052548407c8e2d025a0e0a606d14b30ba100a3f7d7d501a238b433a86312425022e193808b0fde554c33b8c0b877e238a3f7c08b27f20c9c3f78c0b2ab6303490d882d268609b49254c0d864e022c9fc8c0b14661f3c33a84ff247261bc45096670c81302e3e782e930ea227c452873920566004605810130660eec0ec829d18194fe6c35808b27f2618c1df9552a7f361ac04583270c1e1f3c3f79871113e61d49fc854d08ee132400c95e514654fe6174921b27f220b2c3ac76b0ed207440ec84773039579610c98711142227c3e783272bca008c33a8477305636c432058738e561fb2c38c7cf05d20c9cc008c0b30de00242be8101214e60cac37c3270fde0ba481588ab24060744ac5586d956e2a845578a5b2eca27fac35c08b064e183c3ed834311955aae2a684d90a19022eb6e808a8c7300bc0199203039618e2af3c7a919812c6e5548aa11432338c4ff408b864e022c58d808b18125aaa58dcb1b2aa539262a384892aee579a58dc60f0cee238c1e193f706f3153484a408b864e183c3e783792faa0de419387cf1c9200bc0538b1b0afa0bc4080805701160a7258dd02b005e00cc58d800f03e2072ca9c4b1b88da5a8ca908b1b2de160561d28f9c9c930c9c1bc87ef0f9e392401a86c52dce40aca85986b0396556cc0a876d1b8611dcb568026b0d73574a855815aab654b2a85d56d15b539263f787cf0c1e1b2407f96e7014a058c0bb90a911850de619387ef0f9e6054a8580331c92002c1788101053a429c1c483d90046548426e83789c9340acc3582ef04960e041c48e4901f254b43b54be785e22f9ac35d56d1e19542e30787cf0fde542c0fe986a8fdf19dc3f7586b806a1b14b73902b30da61bcc33846d08ee1d9cc35800eb0cf1db478689b330cd61be3b4876b08da26cc5808380b0db61b43b687692ab62a9ac36c46d08ee2c040078e490ed661aeb56882c9c9326cc7248aa6aa171b2407f817b2dce542c81595211b7a4d54b5158158f9e605419351c5a38a08e2c34c54b0d8a224c16784212a421c6a1bcc24b06f2480c323586785de0e02c32d21b06ea47fc27f8644b0c70ba467c838101f2040491f9528b0c309dc0f056d5b09a5b54321585f9142484c321585d852e224ac26cb090496091cc24d6f1001d60d651f8a411492290c8448a4685830b04bb05625869258923f7c7ef11c560aeb51876909fe009ab44d68914ed60664ee89df2112276a9a1c1d92685589eb138a54afe345bc20856a38eda09dc3b4550b81fe5a8c38b84f91dfd417633b8cad299e4b8c1e193f70a0a2c7438d87152d46184c0c34327864e15d445889370dae17f482e950aafbf54d4c1a8a9cae8f5fd418f4b0ba1ba2c2ab37c0312705554eb378a2a926f0c9c66f9553305601bc19385fd126e5d1caa4966caaa701bc19389371c4e0cfcbf853499426286c50c9349142124de193893719be3cc4c154d33adfe0d2c699524785e2040401a8057053a04c492354518a1620b249bc06f064e22c42ba8c4111ba24dcbad83f107de17f4aa998489edf2eac55147d786921f5c4624ebd83fe08da060c031005e03fc007893f049a13f4769406fb09a3af43ea83270bfa22c42ba919b119201bc1749211068a22ac0609847091e122cb7f975b14621cfc36c8035034a3dbc1c597e29edf0ba4a948c3781f20a72060c34505d217f445885750dce1cdcb7f800f0daa1b640808035053a486c188981880df3af419385fd11621f544648c37069e01bc51997050bfa22c43ea88c9233615d498485d10b9a0304247848b1ede153c26e97de80df466c3ea85fd116215d4c2c86d50db201bcc2d800f0e6e5142c2dc73925b501be2ba82f10202026c01a805700de20a414e8e1f154e48e46a78d56853b0a741c358598ba2173404d848b20564b6c0075857912a222c14c82d2b0ab1a0c5ec585398da280abf1c8d511a6200465c4c3794660c9c75e87d7186e22c42fe97052dfd02d603380b4adff15d42e685d12fc6123cb7f585190521da2c27c4c7098a14042aa4ebd9d7a61361b9984b8d3e396ac22ca3d14c629444ec8a0f071a4182bc1c957038930de1a68c36a9db5e0c5544ebd864e17f4a768ebd30555bfe840930f8c924c3c3214ebd9d7a0c9aa76c327116215d4a76975b0bfa0c9c45896ff308a612248fc9df0bd2247ac24c5750ba25f8c84080a10c92190c018930ead735ae45345847898a113497f56ffa9da0c9c2ba984714526134458857530925aac17483bf30960c64b7f81dd0c6209dc4c056abad5628a2c24d8491451613645885cd0916003cc2496ab30970efc71d5849868a5aaeb558a02b08f0c9c1a687db186d567ebf28a14a9db53b42fe8326811704c404554ed864e22c4a7687370e72003c080959f308b1a7c25c8a32b087280c50f8a27015e2732acfc5750b9a1744319852d0c9153b619385fd064e15d445888ab05de0bc4a7688b10aea003c2e6844f0c821a04acf8f68b0731a0c581897d03aa1daabf1c5750b9a)) (q (ReplayFast.packedGroup 6 0x22c3e180c1197a0bbc0c6808b115e30741f880ff118623d46f08795093e07cc0cf81a7188a0e1ca9a911330d934ce045863f270532f6060970301161f0c0c680c1011622bc60e8de1240603fc045863f2cde19242278b00983b18e45e28b390f2906360458cbd01161f0c060808b11ea22bc3ca8bc501fe063247ac2a510cd063604580c1031a0bbc0d3838727ee1a041938645099628cc5148a2d11bb20d4910418d915e078c90088af03c60634455837b0c92003c2278d33054a0a847b541e38afa5d620c6c8af001e15ec455837b0c92113c6f040c18116078c3de919b2dce06342ba93c3183613ec06088dc831b078c8cd96e701161ef445793c3183a0632212c855185906368cd96e701161ef4457818d01820bbc62d803501fe0e0c462834b084a4e2a060d19b2dce022c3de88af001e15ec47a931d0182123431c418da3365b9c04587bd115e23741778c5b006a03fc8538383071206840c68023026a35420c6c3d9165e0d14052818d02c52cbe6028d6091bb466cb73808b0f7a22bc007857b11ea2374227893f0c92215c07c87950d3a0a542858503111d23d6320864301fe23d431c48dda3364c7404587bd115e1e643c9800f10ae4bcc2bd824d01fe18fc70f838489f70bbc84d41e3811613ec46e96e71b3e22bc0f18b2f203a41746e187c30801370e0068c491b8607cc9ff8503241f12449d2505d9b3e022c901800f26122b6624a8ad8a03b00cc98e88af0f6e1004a28876b0ed2067c283824d2d9d367e9e1808a965f078c0458b2f0f860bbc04588af19c2219c14f83890c6a426a597c08b09f62374b73800f0f8622bc2468de08c7f0ba459741e389f6022c4578b0925c632dc0f18e1b001e18fc3e184011b860e2cbf18a308c7f386c584808b115e1edc20097a91b861db423b93fe83c713ec9718b09011622bc6cf88a90af6003c80e88270f863784670878f10ce0a64ae2829f2daa0e0431f83b327fe0ed498881e3069208da80ec08b1b3e15ec4578b09001e13ec97188a90f6e3384433829f070239261c58dcb945a2fec5184d9f89f62c2404586410c8603fc01a8d9f1602426c0074d9fb09a4b8c45796f1089e0ed46f08dcb07021edca2b88272c4113ee0458ca50aea367cb7393c309f64c2480e8e4905de2cba724d31d001e516422c84fd0d3a4724b69824c9b3f022c652901d0aea367c24c85fd2bbd367e3408d9f1a124f0a6cfcb030d0215d44578da31a120bbc5808e4928b24d546cf8de0a03b15d458486432786392645788ab05de5164aae4e2594de2a64558911d156d386e01980310af655dc3204de18f321e4c15188669b9722bc3e281f50f3132f639d873d197a32de045873d0e7632da6e0c48d2721367e5818dbd08b218dc58c8d3390ce554267fcde114d12e3e5c78a9899c31e540fb81a72d6e00d265ec6811a12003a65bcb09001d32965168a27144630de6508a32981b299453a8aa329be401a31cc79925e61e4a27dc08b0f6e1cd445784fb2dce231431c840109220aaca858989033e562c1a7463981161edc45784fb118a5b9c39a82ab0c720d3c1748b2f0af61edc39a8ce12b152d1601788668c7313ec04596e70f6e1cd431c931d28a21dac3b481cb2ad918e6b73808b0f6e1cd4457832701fe00d431c81f530b619043cc88f5889e003a27dc08b0f6e1cd445784fb006200cc2008b4109224fec2958b4511ea4e9458484772a164fdc6e14b458e6a60e40f9954c968314c4296879291eb1a049fb9234917b619c9f8876889f7022c3db8735115e0dcc58196a31b7a11b4af74373864e03e44be8cbd0ed10c9e3228d5109f66092045c08b064e1b1c1b98b1307f622b44818b3921b6417430788c3118e1f3c3ea95330a8e1c5438e88270cf2013c0c380d109811fbe1a28b408ecb1924080837b168906be1fc803483571f6c1a692f481170c9c04388b10d8617e46998327010e1b0c1b988b10aea17e42e8876520ba337c04582e9091e4bf4aa9408b864e021c361837320ba22c42ba87650116123c24586972eb6003c17788ab035e06acb6e822985de5bf41c0838904e2564a045c5750d8617e445898592dfd021e19388bb010e23d4a1e8a03067e5ddcace4087864e183c04580872282364c3ea8553067e3704362932d2b6e08a2043c3270116183caa4808705d238941d9833f2d9a50c4bbb8433063648fc0c297f5070d021e193808b1c36183c04383f107de1fbc01a86c50a8e1c5438e864b030a30349a447ef87de183cbbb936d07de0fc4a074087864e022c307954911ba1fbc4138ca50d8a1b2401a8087114630dc65b804f117a540c9ff86750a1a1c7cbcc96c8996f183caa48efd19fd30de2a6870d27fe0b0461b8026810f1fbc1938ca50d92022c307954911ba1b1401a88272692230c463804f0696303400c864b196e0bbc1789457010e003cb558f190306483a65bc6c5196e397c9279268996f5b24260854d27fe5d841498380994b022c193860f11ba1fbc41386972dce5dec9ff8ca5113e228cc2f838101fe03e46e58027297a58840078e490069329604583270c1e5dec9ff954911ba5b9c3f788272692230c463969106963034052864b1b3e1c542a38035309a5afa606d377146228ccb4490ad30311fbe193808b0c1e55243e78efd1186006445182290d8a1b24915854d0e1a4ffc21783810526) (ReplayFast.packedGroup 6 0x18243b045bf915a0a9414f89070dae16fc3068b1b09cf42d42734b1b8c1a1d8403e8073118e032c60888c321ca15bc5af88ab055654d44138b1b009e1694325867b0c6215542608e5f001a0bcc1c2838b11b52d7e927902b104e013cb7284c1004a15523b0c8c30ade408c2d587612f8916fe456856f16be3adc2df88ab0c12344446188c7104e013ca3183090b55491e8e783848b7f0a945af8eb7115a241c36b8b81249e15bc00c902b104e1824c27804f098216fc2d24eb78ade19f45a888e3216a473c2d64b5f915a014c75b8e3516be2e063048b809a0315bcb31912e96bf0d3c68047618ade230c3b085aa80a7014c5af917b8db62f225afc0530c4e480401a4b1382762d7a029cb1300a63ade4568ccd999a34463e78b5e96274804456856f16261b6c86d92f49627014c8bd8b132566480475b88ad006a0fd496d8907120a006436b8299249e1824c27929f1a2145eebbc8f42962719cc30286c71626449c8bd4053a40222b42b788ab00a600241779247006a1b6c97ac9030a624c7a923c8ad2402014c2b788ab05de3d04175800925663adc1fa8b13120a0a6497a90d3a36a020a029c8ad0ade22ac923805325fa1b6c86989030cf65f8297ec56f115a480492388ab00a60bc47a0804900164acc75b8035261e0fd4363890505324bd65af8d118ade34443b097c49a2316b42d591b31a214b6e1a488ad07ea58941628907086204b473752478ade003c75b846b0c125dfca3152018dba0fdc7594ffd915e3ff270fcb41089e18e2697d433138518ee04588af0182361c060863b0db6022c01a8cf187f25012464c3451a5d18fe42f800f091a38fa31dc08b0182170c01a885d1651170e1fc937e8b7f140c2aa44fb90ba12543c940c18116030427d873b0e7a16fc07f816124d116fe045863b0f7a13ec39e88a5018222bc67885bf0fae2d6c46288c3278618fc36a85c3248d18fe3758e4703f24f622dfccf10c76466c04587bd09f61cf439d88a7114a030445793c30202338401988571c8e0a7470f85bf0f2e2f1431f45bf8b9216fc02b83131191387e6b08e1f2e1133c6045863b165f1ef4597463b81161f0c04584fb0e7a1cec06088af19e21b5431d85bf118533c69008cf1011613ec39e80c10dd6391c29985370f2e2e2c0fc520181161f0c27d80c10d8a33c4361808b0e7a1cec45288af1dfa23144618b5b014e491c0074cf181161f0c67851e79606387a7b5cb1d247133c604580c11ed633c4299920099e3022c27d873d0e76229c060863b0066003c0808ce1880648d231dc63b178a23d43cb463b8c7600d43cb800f0c7f0a6c5f3463ba9960a7c5f3800e89f7030434f808b115e18ec3de8f7f09f6058431f88a919c2480a31fc08b0c7e18ec27d802f01821b2436c80ff02c21ef467891e7115e4b6c934c02f24d1479e3de88af001a479a974cc5b0069480624986eaa1c348fc1c344fb81161f0c060808b115e3dfc01a8c1d203a13ec45496a489f7022c27d808b115e03047bf90e08c7f030434f808b115e18ec3de8f7f0c7e0bbc62d803502c233869008ce0a137288ca8985b68c7f022c31d92030c7e466c060909b005e1b2407f92e9001e4bd42278fe3263a387c12690eca5eb022c060863b115e1ef434f8793240320c44778a32a13722bc3de8f7f183a426c0078035203a2f9a84dc8af0f7a3dfc005803525ea215c82e870911253dfe29985370f2518ee060808b115e3dfc90082ef213618ec97e802f02c2219c3e18ce0a5fb22bc01a824b07121f0c60e520181161f0c90052f58dd6516431c52e982be0584bf95201a4023dfc060808b115e3784974802f1c8e407460e8be728b14ba60458f7f018200d407f8161091a49a65809235a6560e22900c08b115e3dfc06086c921c3307431c8035203a2f9c8ea505d85320a543ca47098e12230a80ec29b053e1e527bfc08b115e030429b92e89ed72cbc0454e1dafd229e26e1c0d1003135463e1808a9a670e8c50f4cbd848625ac56a40c1818230b68cb808a965f22bc87046358716234c518418d9efe2a8a060c08b031a466c06088a50e7a4f0c0808b09084a192498e803309ae30b2212c101197a2c22060c08b031a1ef44578d3318b6030401884248183022c457818d0f7a34cc62d82ef01820f6c60e83f101fe370c31a8b2f1aa2486c1dd98650a9e0b4c70e8e258f1e223a70ec8af1c3935461778009070e0684a9480232b663542597c0090686072459746358f7a22bc31a4dc39a6603040c6919b05de022c45787bd183a0fc407f83db1b860e1c0d38e1d83c61e526e1ce1f1aa235860118e1c9a67022c0c687bd115e480c699885516821e4c32484952bd134ce0c6919b0182022c45787bd183a0fc407f83db1a661924178800f089e18d63c981e3906223c4519418d8116063401981e3114a1cec39e800f02022c2432484fd0c6a4c74616c69d049a04d49254635831a078c452808b0e7a1cec00781010c922c2427e8033006203049fb924b1c02373c20141e3831a03041ed808b03c61f0c0458033006222bc61688310c6932de1a58d2e8c6b23c471241e383c60bbc04588af115632dc97186351ac1367e3228d6185de1a0458193f71a1309241c341e38182063404588af03c532de06094f90319078e90181e311565bd4007418d831a22946cf8cb7020232f699a8d08831b)))) (q (q (q (ReplayFast.packedGroup 6 0xafc0fa8017046e08cc19181b32aae2d1ca5f43ff916600dc22d95352c1e38ac0fa87950e42374c1ff51318b0244c4b668d34a26316042ec91311c515b3645980372a6a1604b078e2b0f8e07d43ca872107fe23449fc437d8dba1b6c01a80490cfa1b5c029837d2d99316645993c318b15b3632595350b0234d4b648e2a9a6b2af469a56c9916658e269ad53511a2291c50c82dd1a695b069e18d0aa5472344b774ed5aa6a53c467d8ed4a263583ca9a8e2b002e13243cf87c711a234d2715c8d11da90df6318867b07f2484c48240498dba1b6c0248034861b1c941be8eb880931b7436d80530ade012418682ed24ae01e495f845b08ea3f842d480f7093e12d40138d012a6a38ac55e94ee9c571e5c5e294049a035c9485d93be861b3404b6080532a6a15bc02486dd061a11ac7ec8fe1001e16a48e082eb093e0c7c95f8cf703662af43a78a28861b5b04a9a88270ade012468085a5225e584c26591310ade22cc9e188ab1c560bac186830f052a0a6c007863f04f6136495156c196a20122b5fc44f1cbd5ade27984ed0df558e63e381f50c7e1cf43ca443b8e4a2a821ffd51d087613cc27683ff28cb1bec54b4d359d7e22745578a9714fa5a942b2853f0875020eb1c8aa8809334042b780830092116c7ec85a9096a127c69a52bf8e424b2c75f4dd3a7f23d0c87c95569a6b014c514947b0e4a1d3455e87ad0f2e07d4a78404980a64afc01b800b0db615bc89780592c26012426e84e309fe34d4a328ebf1ba5519645988ab0e42374ea9a85812c1e10ec9fc8f432c1e374c9a14f43942a1eb45084dd3aa8e0e64b1f8dd32aad10eea9a951d113a10ec232898b131e3d0c1ff95472686199c494839b075228127a1d4e51542519450c4d359e8623fe6b488e68107340436e80530ade020c22d846b1fb23f8400785a91ca2470424f8d8319ee239c75f8abd2a39020e36d94cf0aaa3404029856f0b4a44bc8e3860b2c2604c46c180830996137422788e7001a54d469a8ebf2d560bcc45588ff2d6e0b1486956b794565d9cbcd56ab8fba483269ac8b31a69533e0118475238d340636e86db006a1b7436d83f91a020ba4a67921b2a560e04123981ca99f014c2b782e9299e0fe430c847524ae527cb4856a5955e2aa4550883310dd5a4655e96599d7e28c428e8a28a93f4f0c9654d01a99e0fe4b2c8d012d224ffca4f8101160d5a46011802508ea5b9408096c1160d527e36d86dd27fe54ac007846b1d7e533ca9a83f90ade471c07c86471da6132c11d87f29ba7527c18182611ba559be50a8bfb143134060299659299e54d41fc8905114659bcb488d0121515a4655e810101f2009c123838104e20a9c0f291c708b653028e3c56f0b4a471c897566f8046009423a90a902025b92b2cc3f91bed533ea6788271b062d44b2c5663944e2734bc08a1eacb30fe436e86db2cb24e7426e93f7247254ac007539d8ade11d427f939d0c8d5966005846b2dca4e7458c5639954a284c5209639153558962b786431fb644bab11cc95113957be4688aa8abcb24c482b5373a6e6228cb8583f312122164b9a55c5859a074c11c559da7a2192c3c088d53062076439c87370716564e676800e997f14ec65f558b82021094bf086490a4a223c1338271249555b66378a9aaabb5da42b7864312122164ad58035225e16940798fdb019e5342aa8c739039e1daaaa6c97d004e239c13a876a9a033404aa0c0f9026254b614e93bcaa570bbc01a824b2a660e02a85c341276d5406509839915515346216952b08613d766c18f5ca99709e466e54c19d7e1d3454d8af5153950f65508a1921e227faa19c0fd261d503e39a8b411a9e1da4aad982aa13b22cc018909ca7f32abc3d68aa0a7e33a1c18053bb953e27f47a58a16a71722cc42f8902965b54d49c18b2d2f554e0e557922115414db63c0954115414d560278fe12186040a9a1d62314794cd627f88e6a65b01e485a4ad98e762b6401a529f87f24a7c007532b8c822c2498c44fb91661cec27d531991664c6257fc56f0e6a616c3b496a311564ee4b788afea6332d0439e954e9a7f05e469f5311953e20045594ed783ea3b5a669c3ff1461014e456860919a6014a984c48d097d4bf663384dd261e008c98c52f580920bca96dc1f50f2d4a7e17895a4a16b0ba4abc83bb04d20e1a84ec90b02b24c3c3249023889e38fa666c85d2ff92d7e0b68e7696271cec455476190a62ca20c5c18b246116fe916909c8317062c095812f0b510df60dc8c9486eb15bc1ba437b80e616aa1bad6130b510c264058a2883bf496c50e405380a622b42b78309006200cc36d97071d66240c59c852b0a62190432493d10b7e1d941bd837506fa22ac0ef876116262c6e30690e496273f6c58d476186865d0a0efd721104e0b6413d81a503be1cfc96380190c12390a2dfc3090db622b45894309915a0c2495988652776240a22bc3fd12020564324930f0016003422b8d34861316fc9598308810715bc2d696130106115cb6b45bf8ade19ccb9886c71a9e1902184c053115a15bc2df890507f23d04184860d18221d845018fd91462169432588d52a025962184c053115a15bc5af88ab0c12230c46387610fb60c241a74b5f87f22d7c7a08053115a40ac41386091186231c3b087db29820d3c189831529aa4f425afc8ad0ade333445580491637) (ReplayFast.packedGroup 6 0x1e1c024856f11664e2c674864b1a6e20c442e803507fe132c56d43ff8c9203f41ff4ce99166020c0248e97120d1e1e0298a2f0f0e11e422d96451451305e3dc87352d452c1e296844f261d1e1e0418b070f0d2bfe00684dd22da14b467b4adbaa6a23449c147878092062a2dfd0dd02b2242a16cc347182d062e2b797952c49020e024818b0106577457f82d905d24f441dd8b2521521e1c01a42d98092020c0c5847915fe5774174856f0c82190c89780ff05b200941dd90a90f0e5a6a16cc79b09fe6124115c1d1240d020e041818b009208ac23584750b7e209c16c93d10b4657aa16cc475243611ac174856f0c825634b4f8f0f09ba14c412481cd12060e0413d921d113e0fcc7a982d88b7f062c115847508d6116c024856f0cfa2604320958d0fee1374298852d19ee28ac9e98a288457062c1748ad11b96209c72493d10cf62c9411585bf02024cb2115c2e9077642a412481cd006a0e0413d921d2af20fcc16c934f0b3e08ac97545bf83160ba472493d1077642a4592867b00a6372ca9a804919d22af4568803515b6003c44f8453120614acb5581d32af2167c51885bf145142a61fc976a9c93372c41380530092062c6748ad105d215bc320864324ae4c2c07f8e49004a0eec7879577001e45b426e8249039a240c296921d04f6227cb558f53842e58ea787d84d22b139262b7864301fe1904985912f204e495c56882e900a61e6c26b97992d566124a99803503e20724c2681b1113e241a6e5c0492e4133a6174856f1166170c965873d0e7633a448196e926c933a633e9257001d062e0c58479009233a46e595a91c913bc60d983029dab091c01a4787806611e48158adb2d46073c12482ef0f0d3926024818b08f233a4b7d8dcb8cfa28c257fc47911661ee457f4ce98ade190c58480f9238d2c961fd80ff214d18f632595e2831757cc2b780490c8603e43208b0900a6471c22d958d2d3e353cb0f824905de00cc2968cf7157a062c4819535113e18f4b1d81e5298118f6a9a82ef257e53ac0d997bd0ea60e041f997de8317014c2b786411612190c07c91c72c3e56346a7852d19ee2af417792bf08b6533c9fb88e70fee53ba024c083009211e434f863d0c964f4433d867d03162b440ec8b2519d240acac396932efa12b62568a9699d307643b78cd38fee578a592c63127a20ba41dd952c8317062c31e8b078cfa192c66944ad99d6296a0c5c63d0c6219ec9e8804908f2062c1f98ed32b4a09a413688a70edd062e31e93d1009211e436e86db0ade062c01a83f9048e2f9ca31862f27a211e41fc902b1ba65a8c2558ef0831718f402486dd0db600d423c856f0c1616ac039862f0dba1b5c02983f92056374c6118ef10fa612b4674818a8c7b012423c856f225e2c1cbeb863d2c26132c7158b249b7340acc154b25946228b43fd91448c7b15bc0248b0705d23394beb847924ae58bc89786dd0db600d41fc902b1b7218f41c18389062e2c943b74db9946228b45fd838b2a56003c778847f295a28aa672c73525952c1e0248479225e15bc561860b1fb6191c2658ce51c562c1c6e58db91c922abc50a83991485392672987fb146136e6a808a40960f01242b78479225e2b0c3058fdb0c8e4ef436b8ce51c565afc02983f9160e36e41788e49053936e623c82bf0526092c123912f0ade2b0c30591c7239e003c09584291b721f4c1aa4b0788f244bc2b78ac30c163f6c1fc82bf053e24145838131215138ae45987b9281d33967a9804891f720cc51547e3957e1f4c11b80112cc50afe5f382be82d75c946c1882b1a823402024c0490107014c51740498dba1b6c01a804902d623ec36e86db0ade217c04187e308b611ac23a8f4519ca191c69ac64b189d3396672800f05d622ac0d29611165b486ca9547e38106014c024885f157a09f40b5953510621b5c34f85810fc62b44596864b2bde234462792a3155e2a5c53e8aa113c65fdc37e84831e1d2d4617495a4965b020c36b8053009205ac42f86dd2c5e2b440c48299120220c42b78619225e2d44b0984cb26165afc59696ab067610c25a8c2e92d21020e029804910be0a7c0b5890110621b5c2c0861916a234d423580831ba718c49e88759253d34d655e8ebf02d654d42c08619010618bc31893d10c9615bc5f395a50eb20e14453800f0716116423f88db0eee2aa25a8c049053e217c0b5890110621b5c02985810c322d445f3808296a3014c024885f157a3afc0b588310dba1b6c36b85810c322d4422d846b08ea003c041952b07164ffca9a874d297e59bcb658a9c96a3012442f816b10621b5c02985810c322d44041cabd1d7e34d4a8e84f301061ddc21b84651316267c6e985198a3244a26e9d5350fd52d46024829f12020afe2b785a5225e182c7ed924682d719f45a888df11c64e7413c882a80931b7436d8035057e012433e86310c961b5c2b7816b05da01e402b8e6115a2116c627d535189d05ae024867d2a6a192c0b5845b189f2344a5f416b809219f413e82bf00a654d49e882530c5e192c36b869f0ade1f8c5688c4f157a2344af794e5155e2a5c4f194bf10662bd437e96b719d621cc0b582031ba9313e45983ffa7865b041bed42511550afe024867d104e1b6c33d855527a2192c36e86d70d3e014c2c0837d0012002c01a929f2262013c69a845b07fe38a455d8c4f1daa)) (q (ReplayFast.packedGroup 6 0x4f441ba88292aa25a8c3b8873704de003c3c388590a92223a3c3d43300690afe15f80488eb32c1c324462f9b0a28a2256c0fd009e0124256837507e6242448388591146062c9e88b25006912b6029804903f615bcafb818b0ee22f7c9e8867b039e1cdcac5800e86eb0124041976910f903f60249769009e5c2c041864b01fa570c5184351916a17c4b7f42bfaed2576a07ec04901064f44325804f10b65da41fc890b11465a3c85440838316013e029804903f61b6c36e804f006a216c07e8f4501060bb403c82bf27a20b0c2ce888c857f11d47f0923906ea03dc01382c30f0e39d2041c0fd00921b6c36e804f006a216c02981fb0ade020c33f93d10c62168c16182bf07ea223448291ff114610bc2158057017a39ba15fc0530092013c36d86dd006a03f4041800900164a7c32584790d3e5da415f808300925da402780090db61b7401a800b253e4f4416180fd0c9611e422d885b0dae1a7c02981fb095a3afc449888d0a761fdc51794ef06a22aec3d1978a895b4db416181f506f61e5c13b84a9893a223a1bdc1f506ef005c11941fb8f7e00e2041c0490db61b74027803501fa11d47f080f7004e0b0c0418f4510b60dd425784b5112503f6027804901fa1f2c0fd82ed24ae01e49e8859d062507ee02780fd00921f2c36d86dd006a216c0fd867f27a220a4161888c86a3570ca3241fb80921f2c42d800b001215bc041912f00ee584c41484dd0ee200942a7942703b503f602786d70ade03f4176925700f22b443188e6100ad03f602486db0dba013c01a885b00a615bc07e867f27a20b0c0fd862707ea00e444691ff085e0dec73742f1a1e227a20fdc0490db61b74027803501fa0024005929f0c961a7cbb480530ade0dec15f40fd80921b6c36e804f006a216c00580530ade020c07e8627059200e46f284dd03f503f636d804f0dba00d404180492ed20912041c00b00925da4080923905e20fe41c184dd0a9e13fca9b8d60809f4ef407e847508d611e404186dd0db61b5c34f80492ed2014c42d800f05d62cb47ec83510c9619fc9e882c3039a1674abf804f111e432c72084b322360afa1a8c6db0dba11d4235800f165a3f641758f4508f20124bb480530ade3f849178e5123820dd4b0890c3063612bc0e4953706ad03f636e86db01fa00d2189c1d90ee1092e429947081fb020cb17804901fa40ac0c4c829296103f6041962f0dba2b440c480530d3e0124bb480fd0c964f44161824b057e0fd41e2842e857f28bcbbe87810959092e1fc8b5081fb020cb1786dd15a20624024912f01fa0b241fa8431062610ba07ec08300a60124bb4856f0c3203f4122ca29146228744008b0c81fb0fe417492bf293e28bc5148a310a3a034e3d18a2a81074ef4041846b08f2014c02497690dae216c00780fd0c9619fc9e886310b460b0c122824b01a6189c1fa837700723afc44687f7145e0a9e468943c81a7432c069835326da0b0c3ec81f1038e08c2125c3f90eb103f6024885b01063d1423a84792ed2014c07e862705920fd401c8893120a223425788a3105e571c1ba40fd810611ac007804910b611e422d80532ed21b7407e935518b208a65178a3116ee28a43d18e4c81fb3f84029804910b611e436e86db2ed218641fc952b01f20bbc1258aa704525ac40f88cdb145d034e3058e4101b2446c00b835081074ef436d80490ade034c3e5902b18462f7c3b6982d2d46176430587f710524f448978fdb239e191c26e800d03b60b1c04183f521a5020e9e8856f225e016402980492ed203f4b0780832a2e5e6a07ec049058e3f6c02c80532ed20fe4aa0838506a60b6c14d87e30105034e024885b00a615bc07e867f27a218bc16182bf00720a9c1fa888d23fe10ac2178e6f01a6031c2d542a7809203f433f976921960a9cbcf42bfa7860afa153c04901fa4f44161862f0c62192c42d86d72ed2014c2b783f9048e56946e98e41070a0a9c45382db2d8211641c591ff03ca00e423f888f094a12a4a3185ab01ba01641918ced15fe34d61808a1699db23545504aff9ac62aa44008afe99b74f94b2c4aff91a62aa215fcd0b185207dc00740fd80921b6c029856f0b4a471ca67912f0c16473c092864709ba113c15f80fd05920fd48da4acb8f4628a215fc56f0c8e132c024885b2ed20fe414e82bf114608ec14d9531145228c440087f28f0f09e413b8cec8c6f1ec44fd459da3fe4efa1ffcaa117aa2aa21bdc60b06f50df63e9941c82d758fc50140fd945e28745019793143d01262b780490ce61b1c301864101fa353c2a3871481fb336c0244083942e2accae58acb060101260298a2f00a60ffc23c804901061e1c07e847502d6116c69a8abd1d7e54d42b78641099655ea07ec47908ea05ac9c588b3104e013c7ec846b0ade33a433f859d01fa4c2c31b961f1a9e2bfc583890b199a516cab184c72b0a08540fc40fd916615bc3248d4101fa4f0c1be4d418ade1924459931f006a35040048ccd28b653240fc4ce991661904b0f890295b70bb418d416b9fb215bc33e86430c823f5c0b543ff8f0e020c0248dcb07fe58bc2b78adb027633a444f982b2d464f443204ce9827615bc3738ce927a20764b5187710e6e47fcac94ce98ade190c2df967295b722cc71587350dce342c71a800e87ff372ca9a83ff0c7a020c02496731d2e437448443ff9b96) (ReplayFast.packedGroup 6 0x28b442f88b30dba1b6c3d682451451161e51686d71446287c00e8cf104d6012436b8ab90d3e22cc42f86dd0db60914221d07b200e11fc2ac885f144e474422182a714521c949568b051916227423082e5233e27a2221c27d147e5b8c3fc8b051916118415389eb233e351c0de80931ced091639a92c90f7207dc31c9203091a521a00eca2f145a012436b8245157200742c3844314ee29cc51c8a0b149a1cacb794443803a091402486d70b0e1564b30869f1572401c501869f20f61564221872b1d95110e2ac8a5529a629041c68f5f05ba3ae4c05830108861ccc0308ef88b0f298c52f8a4b14122b147188a368a331e9c515401d9406012436b82450c321a7c00e8a1f1642261c51844b78ffa3bca135c0491441007655c827d157a12b400e971f1485007675f801d1412283c98a97e5140e28145098a1114165bb43bc8f55234e474415992af2edd007675f826b096e29d400e8a3e896f4ab45828f4b10c612dc51c8a4d179e0b741948f1a896f06e42ac90d92cc23ae479f8a4112c607b457a44ad84fa28b41a8cebf06a2282450793152fca281c5098a1114165bb43bc8f55234e416c8e8848320f60acc8e592af18ee0dd6049890c86a33afc1358a29160a218c645846101fa29dc5398ef5149a33cc43791d10a7a31dc4cb848481fb4ab40dc87f91916218c5828359200e41ec5e783132d662bb463b809312c2267c7ba8243106e03f2189c559160a11846458a91163e2d746f1886f15ce1502135ca6314be299453387f919c64ab45828833037224e2122ca2f19e222cc02486d715721b7436d869f048a1ee439a863908fe426a122c85f116609147a183132a1a09aa189c79f0f5a1ecc5328a75147e27dc2ac81f522a63ae2122c2452a1a2854135ca9d1d4e290a122c69f1572217c459824504d60c4c508934706671c94591431384fa0c4c3e381f50f2a1e5c390847f200e28e452682dd1d720ca41c694b90b0e0c02189ce87057e29d451f8a5313ee474c7b08f05066639dc41b909e857f1c949568f4b264a3e2475c424584fa298c5258a0914ca28dc122886306523d8437e8b5f0df50a9e3e392da84d729cc11485590f8e07d42db847f0f2d091642f88b314be28245328725160a3d2c2d392ad0372403c4f784652c724cf44c54229afa62a3a081c8e31eba237a07ec7f10a32392a027cb030c622c62024c0492b2e013a041c00b0f0d014e21780c70855013e024976900a615bc0fd804f010603f4b85810308f211ac23a8229167e0a9c320864927a20b3c61a87872b56563c2174103809e012407e970b0106014c0fd856f15a20d4471481030c964f4416783c5186a00d41fb842f085605940a7833b0c92006458384c30a761c0c51341afa36610ba081c04f009203f40418ad106a258bcb85805303f615bc32086431b42040c1ba8e9710a606bc59f8fb2835f153c27f9799112a130c168801882072b44024970b07e60ecc07f8bf12886242421795770032216444292b081fb020c07e93d10cf6040c23585a32bd6014c024976903f65674518410381fa4f4433f808300a601240fd810310520c4a081c0492ed2040cbcf80fc8207020c56880fd0cf64f44029804903f65da4174921b164a42a401a885905d2486c85480350a92040cabc859d04de223a081c64b0b3e132400c82cd19a6223a07ec083009e014c02481fb0ade1904321922f01fa353c0188033035e3f642d484b7048a040c1fe963682073f646a7803108ea11e402480531146040c1ab91a5138a4702081cd4f006600c408180f72ac60724b084103804e040c0e982cd001248da122c56f19d106be029856f0106013c32080fd1a9e01242a4976908f2587c23a84cb05ea07ec1ac82e92b1a5a7c90d932b257e063c0e6825327da080416681af111d03f62b78083009e190c3208053009207ecbb492572c5e03f442d88592d3a36e412240fd810615bcb17804f0c82014c02481fb2ed203f474b890b113e60ac12240fd810658bc92b856f009e1904029804903f636e4027808305d20d642b7962f24ae48bc32084cb05ea014c02481fb2ed24afc07e85491c36135c995852d001e130c013921b031e0734124801904a60b3413d8201035f1fdc5178a31145228ac6c287f30f46212412192492f1a25b207ec56f0c8603fc0d7856f0c8603fc174902724ae48bc3208049121622cc01a8f0f01fa486c00c854f2f32130a07ec2e9309a3c3c16396a92ded020e0278053009207ecbb4856f010611e4235847501fa5c2c11482a70c82192432593d1059e30d401a95ab0f0e568c00784312886241c217889f114622d4135827529d60d1c40042a7ac3e353c2a48c3511160b3c4174229a6e6012207ec0fd010611e4114864b057d08a6029804f0ade020c3208d4f01fa11e422d80492ed25594b1b88b3045103f604180fd0c9611e402497691dc903f6027808308f2116c02980492ed207ec2b786411612353c98c82288107013c029804903f65da407e84ad01060dd442988590fc6192c9e882cf006a0fdc483889f116a5a8c0fd856f054e20067148a3111a22354b9f87f7071622544c2842e854f583c30581790b5610c4217805906460d1c1c58ced1a6a3afc153880114611f8e02488590ade190c9a0955c86eb0124819967327a20b3c61a8034810703f40278053009207ec2b780830cfe))) (q (q (ReplayFast.packedGroup 6 0x186455e8abb053e488c2568acd9d7e15645538b5d062628b4356855915aa28a4bec8a0286273afc5498313151d2a9e54d8c8b154d2aee1fc801d12112a9e5488a9b14261ab435488632d6625c2256c5b10959261614b888d30aa35fa442d30b28e91b6e78790a916051b5e3e9983906e5110e42d890886a7189c50f80490b6200749bf85c304d634e455c8a2706a628bc35486ad1166217c15092c90ab20f6c313827d088628b450e8a2915aa3a7436b8323157e50841768071254a0c7236bc11523962be41c7840e888722cc42f82a1259215641ed827d2d9228745148f0915aa3a74882838f15f10c36005873b061a1e721a9c26b003a4dfc1508d3910be170c4598049259228bc2d88ab9145a28a43d68442861b15ec227931e803b00749de42458cc235e4658900720f61bec37e85130db5013e92d8a36803b012400e804f0c4e022a027ca2f009e012436b8ab9003a0fd434f830d14e60914621885b059200e453e888d11261fdc29d8352848b012436b830d14be29cc0278a77003a101c13e861914f23bd43d3824515ea310453a94b90ff24ab4437846110e661cc10182570a7a272c6f1430d8dae013c0248ab9003a0fd434f830d1886216c1648039111a224c3fb853b1109258e215843127fe2cfc13c812d07ad22165188a2706a7234c380838b1e250c3636b804f00922ae400e840704fa1a7c18683530f0e2a4c88f8aaf154a1cac4428abd0f5627ec2ac8e991962235402c838b05f252bc56648858ab235e46588b5d20f61b6c37e487da23a2aa23c3d837144d0d4e00e804f0d3e09f402486d715720c3483d90070ab20074027835318823afc36b8049157209f434f863f944e287475c889d14060b941718be3145642f432597b686a70fd41dc8786861b101c024861914c654445348a67158a20cc82d848309020c346208a6d0ff635e463a8bfb0fd6340c332825d12490c364198a650ff24ab4582887315ea5fdc12d820325420ada080c24514f1013e313801d8092007442d804f011622b4a3487bd05420a5c5e18797094a311a027c6d714460d4c36b8049009e31ec55c869f0202288443e95d920f61204241855904fa1cac44e8043061a28c433092e10dfa2354b5b863f1af232c436dc13d015a05c231fc66123a259544d7430d94a228f454b8d9720360b8c93986692c850406024869f003a216c36b8ab906a600e40278c7b2f9604042ac886b0c7e1cac36d8963061a22124b1ca351d72281a442d0070906156413e8a0323a21cac75c8985147d1b6e5078eb9147918fe5098a4105ba3ae4b1587212c6904064358a632a22292c5338a3714120b7444e810114ca0c3678588190a763bb446f410185ba0ca41c6830118f21e8c4e08863061a43f44b9863e809f0d4c00e80390092013c36d8a9514b229ac5599151142e040499f8a9e8db7012400e804f07f20d4c01c86d70c321b6c53b8a4d228629f43958c6d14160ba4080896314e91b6e024801d009e1b5c1a9803915721a7c30c888502020fe417486db1d7e09f48038a310dba120c4e2c96314a62a3c65c927325c22354b2a96b7135f0e944b846ddab4255b236dd51114ce29b44b18a648203040436e86db205660b4c188b2d3039258e3d1851c910b012434f801d10d61b5c55c8353009e221413e900720f6258c4d7866125c21bec37e96b70a26150c09e8ae4935f00740278a30930b1e8c6458863003e2be44d78ad50a864c8a4b1c5591522283c5288a9709022b7c74c92711012201c17082df15dd221653195111496299c5048a6d07460ca44698809100e35e448d892d18ee250c4bc8885113a16dc17082df12bf120448648859136159464a82ff060206d4036863f82de4ada027c3f9009e47ba1a9c01d0dba1b6c45983530f6a1cd460e946886a722cc024801d06a65f2c0fd8c5b0c7e0404bd2487da00e3aba080c85b07f204045f38cf90526486c2a7888f23fe13fc91c43539166007436b804903f6356c1a988852c1e257c514887d1d82293243ecec114f6282c43e89f092bf583c4428a391d8228fa1a9c8b318b60b1c0fa895f06f60d4ca2f495f90b6078413b888c927b0e34886488594d6292c51b8a65141227bc43ec38d1ea1007600e888510fa28b2442c049011622b436e86db0f6e1cd460e940490fb0074024808b0dae18ec135887d1192221450f8a2713d22734a0283db2085221600e804901161f0c4568cb290fb2874442887d127328a450189c113d1221642f81f527021c84b07888527ba2932442ca2714063024a0289cd07b60dc243ed7eb140d007651786d7003a288a122d14318ea29f200ec245003a161e28c8a2c803b28b4122948d0dae0914135855900922ae434f85b9200e161c3a0801d05ea09f45138a2b143e47443f18a1d130e60da3f1c4811066156444e82e505c6243485e893d1316024403597130b21161e36b824500922ae434f8abd0b0e29dc52f8a7314f23bd45268a7529724744679886f1eaa1fe4230853d10e61214159944e8b0f28b45148245157a012436b8ab9003a0bd42c385591d7e186464587f9160a11843f18801943a227417282e3000e28ac4d38b531ca51f8e1228ebf157a007430c83f905d2147451883bf0f0f013c471458794c6292c5348a6714ca1fe49568b0510662bd4bfb8cc110e64abc4ca82b312bd0916517801d0b0e) (ReplayFast.packedGroup 6 0x23fc16d889b2c1e22ac5138ae7240627a40e8835b1e12410c1c589cd063e016403d858f12fa37121adc2b50f660f6c1ee835b12161054418816d130d23fe57f826b00922ae400e830d1a720dcc4598ccd057e00d409c87351576288c5139513022a227447f8ae713d23c243d982b5071e2c1c66086f90fee32ec3dc9260960f20e43ef92c091ff23fc7fd8a02957704e43a0801d116633341ed8a2707ba242c511883127ba1cc455d8ae713d21ecc660909f0ffe14f473b8ad123a12aee09c88ff140627a4b598f2315752bfe1b98a1c95cf1cd43dd983921422b9c19348ff8e6a1eecc1c832701e625f447f954c95cf03cc4be42bf803a34e451682bf145d1aa63549006857f01241b9801d1a72288450f82bf00920c34573832328422b1ca898a290e4a4ab40d9889d05b60c6400b87c723892b9e186801d1166333401a8139057e0bd430c8ae7106228a43d687f9255a2c144378a2710e6362429e825b055e24d449d895b134e070c89481930fe12b9e0248ab9061a00744598ccd006a242c51483db0272289c51189c5a55a45543d68c8b0ab204545738af9117b20e47cb8ad4857f012400e88b3199a0c34b078abf14420afc41880350272280c45e8aff149922f65d688bd22ae271257fca531d8628d24e2c9c515fe1eb45144aff94522b9e3fc886f22fa21ca4e2ca73147a3b0c54748bd944e28a43d687f910de218c43982831ced0afe02488b3061a007448583fd117a280c15f8a28917b22cc3e3909d114a34b4901437386e60fec36bc30d26ca1b5a1d8c7fd0ffe0ec23adc80522aa1d3a36bc01d1a6d109639e81f308010dce459801d1216217421288a50dae1ee41b98dbd16051b5e212857b115222cc00e890b106234e4186936501fe49a46cf8389099608ec36b46378eb62ab431b8a9c8eb738f483c89fc8daf51ec3f8442591660074485885d084a1d6cc2d87b90e6a5b4436b800f08da22f23adc8b3003a242c42e8425106234e4024830d26ca03fc9e186430c922e6c9878b070c962c0c455843504a627143ad8a2c938b27149c8475b95721e7c3e38ff51c3a5ae49dd85590b1e08a4818875b1f1a01a400f8c77132a243423381b925591d6ebf296da861b0124186808b10be007459444ada1f2280a1a9c00b0eb50c3651784ad061a012400e83532e166032319c73526f10d4e5168049095a0c3400e938b15ce0d4c51188b5120600cc418857514561e9c5138aff006e18cc5b3847f2dde1ddc82b872d2bc12bfe00e8033095a0d4c511802f116a240c2ba931f15fe4c3c599916c95ff00742ba88b50eb52b9e51b8a3d148e4474521430d803a110c1864aa783a60c7a4e2cc692616221489a84be888734e4221430d945a12b4553830d0a320074019813b116a15d401789c5145633cc23f8c3b16ce132c6a786332056306472949c5803a22d40178a2b106633cc23f8c3b09964884514430d954e22d42ba84ad005e00cc00e937f10be0a8418692fd09262d9a256c35307f212b442d86ff144512b65168a27095a14760249837144112b628e801d0b86110c0178033154e15d445a8425095a0fe437f8831006600742ba8425116a170c0178ebf157a2712553c353144527163bb847f2745147600e85c3145512b6c2d8b7086a728bc02484ad003a147451083532e1628c4400d7ed144d1e1e00b8f7886a7012400e84ad06a6147409d8801144228ac4e288310f0e28b42ac872b223a1fec74c8bfb24f228f23c3c787155d2716481889f146249745134801803a147402484ad10025c2cbd24801938a0d4c28e85b1009212b455c8619157a53b42ac8ebf2a6a2274400954711a256c4b3d8cb910660d8459a480190022aba4e2c01d0a3a01242568a6d138a5c2cbd149c580920d4c2568a6d14c61864288451d8b620d4c02484ad157200cc00e83f904d62a9c42d80391216227c450851d138a2b2c3b48d4f0a0e3652565c829103603e4c2f49c580665b5432080f91a9e60aa28ec51d0db72b2c515451d803a5c2c28e8a5114b64cfc529451d8ab23afc36d8b5d07f2007442d890b11465c2c13e80490c3228c44e292730a3a198435688d511a20e947dc451d8a3a2a3a572ca910f4e2a4a43eca9715261fec58f887d30e63a641c5823b05b60e02553c4ad04d600741fc89071212228c14f838107161e1c55795b111a921f654b8bfb15251b76548887d15491b6e36e8aa88c7f2cec0ea80268a23299c5348ac50ff620cc63a90151ca621cc43891a70cca199c12e8511124912b600e8353088612b431f8c41143d18fe1a9801d088628b402485b115720d4c13586db003a110c55e84ad1d7e15642d8804918f609f45138a2b16ba20cc6798af5234e080c5688a530c7e16e236dc01d06a6110c2568a1f07f20ee448388a30db5080e95687f919160644439820304b60adc6ea89752d6625640e149859d7e2a6c5098aa701f9110e42d80390886448c4c244ad945a01242d88ab906a609ac2568c7b15ca289c3a0827d145628743f1c5590f4e1cac419940119e62d748d38ad10b7247443f14ae5945a09ac02485b115720d4c2568abd0c3228ac400ccf309023afc2ac947b14521d346458800895b12b45174ad18d5a24ec56a89952e265654378825f1e7d261e660909f0ffe39da256c98709592aee73b909e895b09ac1fc84070b620d4c0248ab904fa)) (q (ReplayFast.packedGroup 6 0x110c4e2d17b0069268e00e86c7043a241c33b81592a4e2c7477f498783a21daa4c2cdff054a3462221c01d0d8e110c4c2938b0276261c4d1970b1459268e46688ff10b6242414b8d8e930f0074363938b088623344c2886b11fe0fd448388a114561fec00e86c718ea5bac7294985803a1b1c1fc890910b6110c516801d0d8e0fe4484829f120e228c1c0838b17f5110e4c28a31003a1b1cb00844310be57f24c2c01d0d8e0fe44838a31043b228400e86c7043923fe9cd8a308f132874ad4925a8f070b6c44e4761acae28820efc1df143d0c360bc972e8053176476d401d80920c3422b80490052022c186801d0ec21e0cad48a308f070c34af146d78f8a32ca22bca272fa228821b8d5b32a510c360248029011600747598bc90dae056418687b70e6a3da49cc832723fe42e2186c6d706e20124014808b003a2f247598d39061a15ec2be800f131223fc340959b0aaa4e92186c01d00523acc36b815924020dc4024808b16522f2469c88ad0c760c34ad184570c924c2c5b993a48daf012401486d701150dc60248029011600745948bc91d6622b43c48b370f060564461849f06e2305c581832686e30124014863b115a00746298eb301162ca47b983db106234e450e8371144d23fe46f88e32996549a1b8ca1f145a28a4a3d89cd06e2280c5b98d8913d118be5568cfb153d053640e888e805318bc014814d003a1f8e7cd8d188ecb29b437fca6919f62992296ca6d18ea29a20a6c14d0c5e00c401488b50aea007429687e30052007445a88ff029a18bc48388b50aea00743b2985b09b61bfa43ec7350f6a1e4a3f1c3f32dce4e8a37fc30d003a01240078b09263a093489d91e7249514b6014848f0c5d053643e8c410c5e00a400e852d1f360532296c87d188218bc01488b5003a00c42ba804930b614b45b385cd011a0d4c2ff93a32abe42043f1452d916a15d429a852d0eca1bfa43ec87d0c5e00a445a801d162a34ec47fc87d0c5e00c401488b50aea0074247956090fb45ec31747e396122c0c34090b5308628823acd79d13a6179c4ec46f983e6453a356c09d1f0518be014801d061a22d401a81a7120d14765218a3f148e59ec67d41a78aea05740ac875916cd0526075819306dd0406825970d242903f60d381f8805328bc511851d020200a40a48049157218641a8826b01fa28c20b4d2f7033e07fa07ec55910d6101c51392e10cc2442446888d5100e202408d8af9003e26ac4d38a2b0e563a6407e81691aa644a456a93df047e21243fa4351b0760d42080c14900520c3400e804907e618bc35681008c5f012400e80290292147451083f30df21f8c5168039120e242444f88a110b221f43178acb0ed118be1f989091062241c450862e90fb01246a786490c8203e498347e3809200a40a4851d14421be41f9911d10d6156443e8a908df30fcc186801d152e60dc55786ad920e24244508859006a03fcc2f930f09b21922354ccfb1451147628e826b003a34e4bff451d805228c2288c73d138505260248029029260321d8c1d70ee10afe5c88a1c8293288c0a4804900520afc5168039003a09acc208a31143e289c80b8c6d1406497402488a520561ce4ad64149857e0124014830d003a22cc0a48ccd144628b4429890b219e288451897a50f6a1cd492e83270c96365a1add09910e10d46531851114d90afe014851d144d052600e88b312060c346c39364805300a40a48203988628b20a4ca2300920c3455c82bf003a00a4620886b1b4a2af41898c7b006a143c2038619029221ac4198af5144e2884a3d8a290502080a0a4ca6715220524520431387e60ee448388e11146571c58192e282d3150c1ad41498ab22a6cb158b0505ca0b8c2308911000e24544cc89a7090e378c80388390d5a24d2014c029145d04560eb8341063100a65118029057e09ac08a8a2b145a1cacbe594c2822b00a48cd8a2c81fb120c3544029857e012455c86190052288c51085190ab2289c51588330e56469c5ae8a1f143a227417282e3122a268c6f18c81047e1f8a014c0291445024e159903c80530afc28c8093057e012455c80fd143e0efc1748ac10092288451385590e820bd41ac88cd11d628ac419872b234e2d740a4811502d200a48b183b106a105a608a8ad1062605a44c243139fbe104c15992c281fb024c15f8a1f10d63afc17a8a2b10662bd4a3d8a2915d60a04af38873255e0acc9b34093943e0afc28c82bf157e00740248ab901fa09ac513874106b20c3447588ff0a1e0c4c0a48a03022a143c515872b234e024c1a887fd0ffe472cbd886f91f19024e08a850f0ab200a435681692caa41ec7ef84130c96024c1598b092c16063caa741499456469c57a828d15a241ec0a483ec930b2b541a887fd1ddd0d464398871220e472a189c2bf11f503f60248ab910d60afc55e8a21143e012455f861910d60c4c466830d003a23fc28780fd130a28a443587f910e60abc5668350930b0a44419898481fb3afc514811506b24ab464589c522aa00a435680fd258523fe4358865006a03fc1fd890b1142617c340864286270c4c53142bf861a007445982bf06e7241c5e490cc86b71ab483d813d0e010afe00e8d39145a28bc00e830d06e622cc66682bf006a0d6c55f8ae715910d6e50f8aff04d6012455c801d061a34e41b988b3199a0afc01a81390e6a) (q (ReplayFast.packedGroup 6 0x2ddc5f38b3f185e0bb4054815d1a7e088c2e28bc89833229ca428c2f0366075c5f3473f817e0d1c00b82d10fb24dbc97b819f03ae2d7c59f8b770a9e332c39f4b778392075c0d985ff0c1602ec30885d9011a2ddc0078c2108d230645f34c2183922ddc00785ff01760d1c00b83c9185e22a4054815d1a7e088c2e2949a9833005c3ec854f0b8a130a5bbc1d7036617fc30580bb0c2218542ec808d068e005c1768c2f17ce1f642a785c516ed2f9e20c9377292a15642dc92e5176253cc7b78aaa96ef07240eb84c308b611a4284800f05da30bc5bb82d1111e08dc15181fe979f4c4c3268a8a979317fca5a81c903a6075c30a80bb017e182c2ec8347002e2cfc0138b5f026e0b443258abd1792130c22d8ff4979317fc3088555006202a45b9c2ed29912d7e75e8b53806600bc1628237178a10a2599c347002e383c26384c502fe1404584cb3f28fe009a2e2c347002e171404d848f09160274007878d984200d22e2c347002e171411b92f7033e1d960ff8033005e2dca2e2c47f0b8918bea1185cb2c062ad22e5d2ad145917160468405068e005c65985c505da0bac11a80a9061605740bc842c8b8b0b441a38c2f2a1654f420c914926ee431421392b888335a2453f4405868e005c8d28405046e109c6048e0f0bfe171445c8017068e46942028237084e035416288a3113e4edc61794c9063a072415482d10832302495c8e0f0b8a172c01a85ff0152002c5af8e5f22e9172e55e86110bfe0234450889f0132057c45c800f003a2424a4d8447089e1a4c418847f094a14343fb83ff157a4c4c439862f0eca452453c45c5868e469400b8405046e109c70785ff0c22035495c82c505a2228c18e81c90766532444f93b7114222cc58485c5006a0264599800e8b8b12444428797106214dc6338e8111dd10161a388a3063a07248d283b32992227c9db88a1002e08442e585c5116607d43c8949b001e2d4c20284308b8b0d1c451831d0392171401781fe8b970d1c451831d042207248d294c9002e06140bc841b1812172c06d85ff0f1a07fc01982a311720074372890896ef2af4aeb478d802e0d1c45194c9063a08440bc889f276e30240fa878d0f2200d46f285452c92130a2e5c017017e172c0fa8791006a151426345cb83fe00cc1518de5309e172c5b9c49b16e3002c05445c5868e228c6178017269a4ae406a8e0f0b8a184445c81ff003a00cc372970b14622d9e989959896bf0d1c5a991a5114630bc00b82d1058a109c01a8c092572035470785450b8a184426188b908b600749f38b1fa62628c2584c347002e1f1ca4b8b1f1612003c44f88a111461234a4d94c896130d1c00b87c7292e2c7c007873b091a1e4c3cc82a316be30bc5848ab696bf0d1c00b88a905d2526c59f832103a60844013817f01aa10a40ae840496130d1c00b87c7292e2c7c007848d0e762324a6488ab08d215c42bd9449098629bc5468a7f0a9a195c7408b08963f23241a387c7163e2a8c00b82ed16a630bca648ab716be07d401a85450922131c26186110c1617fc22d94ba96bf2adc55a87c7294a08dc55882a9058a202c3d68873006a20c49eb4b5381322d460bc8dc896671234a4d4b2da49206e4431872518de321c2d382f7075622744948f211f392c9639a8d22963f075ca429822963317746b2948f0df6116c8c04b0995322ad42ee917721d21bf2583c8df0a0a1c7a573c52b0a6e1c72568c0810c1211e46158e37138b074447fc5710ae6003a3f1c7cf0c124ed23c4c2d305260a5c1c046c791c2237c34590ba895b15d404586c315b9110e4578c8886b712b450e43138cfa1a1c51d86a5147909ae39a8e0c843b29342ee8a4a80931a7c72b803994660076024801d301e00e2024c039009235420d3c7bb214100e6517801d0d8e00e40d387e3144600e400e86c7034e45ec09d8313043a2164c348908843b069c8bd821d007228ac1358559143a28b4ad4883315a23a62189c039003a1b1c0d3821d119a5d8c47f41a78886007436383131bfe069c01a4313944600e43c4844306260d6c10e498783aa2cea1adc01d0d8e04ec1ad88a1006a227c50f826b07ee3694819883114561cac00e86c727ba583c6c28ae714521fdcc1887692a42261a3c4c313003a110c459835ba822287a189c21d0072110c1898a23003a1b1c09d835b10621e24483889f11422874203801d0d8e3614b43925b1452192c3fb8769130f596c3204789809200743638407144204ec8678a1d14560e4c39594c30f12229490188d30fee261c7384789803a1b1c321864b17210d6e00e86c70276101c46689032246242444f90cf07fa192432195a30c9619e4c1595da8627087401c801d0d8e22cc48188530f1100e6221821d06b627141898035145a007436380390a965c1c42c888b1126228413995210e361904321812327e92bfe403880912512b9e00e86c72a890d6e00e86c7062600d41ad8a1f07e6241c48488a10a6233f4320435b803a1bbc18989c5006a143c1ad49c586262712568d87306c22fea566c2ad12612b2e92a8d6b10e12aee408912c86b71fec51587a710660d6a4d1d0991a8d087610e8a308627007436383fb01fe361cc2f88a10cea190a10ec9a3043a110c00e86c715760c4cafe90eb00690c4e221801d0d8e0c4c4d186772c0200d4298852b2e4e184438a4abb9346) (ReplayFast.packedGroup 6 0x1fc5b98765001e0b640bc8489006a0b14245848d08fe30cc02983f5178a3a046a181ab045e2ae40d9862e80a7026416c8017068e036c038807f16e61d940078179091200d416283c900a504ee00b83470132036c038807f16e61d9400783c91866173c127802703a65d7484182cb25ee1f1c0ff829b02761f6413d801703fe00ccc088cc900b24bdc3ed8ab914422f9c2c8424f88d2131426087d90a8a02eec08850311cd02661a380170176316420287db094e0264a2e809b013a2dcc12783c90eca003c24585770a3a369c9d18319113e074c01384690e7e130228ec0bb18b210143ed84a7013251745b9824f01361d94007848b0aee12841e4809d002e12c401a86e9058a5cf2258c0330a5207fc260975d2d8512861e48be31a422384366844d8a161a52127c24f01762dcc20287db18b202643e9945d013a026c25387d90f3e0d1c00b8ebf104e11348ed800f0a3a072422d84b1094231a44dc80350a721b7c9ad94db07162d2a29ccebf2a7a1a5c29c86cb189e4c4c8374b778dbe3482226c0bb16e6026462c84050fb6129c00b800d091615dc226873f098211a459f802703a65d74a6a81fe96e70d1c03d8b5f82fe383a39fc4b108b213e429284de889b02642bb848b013a316420287db094e02ec00b889f114e11341a984c10a5200d45e283f52eba1ba42a69498849f10143ed8c5901321f4ca2e809d0136129c3ec879f01760d1c00b824f0a3a122c2bb84c10a761cfc2a6854509f200d422c82c52a6a2d7c214838b16ee5a925afc8a70e421e7c05b9485063606cc1c5874f16ee2a825a5cb7720dd1cfe05d83470e7e383c0bf8b088e7f0d1c03d80b70b8914768ed800f039226e401a848f0982151459f8318849f026404e809b18b20d1c00b824f016e05fc28e8035161211a400781c913711476019851d001a11a40ff975d004d14768ed93ca849f0264a2e84050fa631a425084b108b61f6c62c809d0136129c3ec879f01760d1c00b8e0f00b201ec2e2802508d2476caaf818f039226e401a824f26ee54f439f9495085a179c1d985910a3a225c2ad855d15162a1ca4490568e7f1b2c599424fa8ba2d2c45a86df274614e48418319114a54d41278831071606c40f2873e927f24fc5368a6516be29a204cc0bb068e026495c807f279a05e42d5922f0152141c5b9409998b210143ed84a70fb21f4c05d808d068e005c04c9231015205940c280b705da2ae46178b67191224fe55c8b6718323084615893f14fa202c978493fa29245dc23f8a8b26264b846cd8702894f007400d4099880a1f6c3e994b50fb2316405d8347002e00c4017809902ba05e40af8e0f00b201ec5f884a1094e126c2278ccd26b62884669893f17361a4a669cab90c9604ec5f3858e999b05742e291730a1a209c1e484291d7e088ca6d82db192b28845f3889c97e305742e280590fb61f643e9808d17e2557c23484c10a9a140c28284f922e632541e488e6992b2ae464a4bf182ba17140af87db0fa61f64046800d0eca2ccc55c8bf109824c2c2819173192b2d9c5e78c8994be45dc5304bcf97ce2f3c2c74c19951245dc53d4bf18eca2ae4006808d18d231248b98bf1071630625f8c1c905d6536a5f3c55b0ab229c25b3ca93152e2a3c5afd31319f52cce2a684c118921c5a3b2c1c905d60f24a6d440598b202ec1a38017080a00c404e8179227e4ae43b2800d26011d9605d8347080a05e4707807b2572027462c8017227e00c4915815d2abe2d7c11a84c503a60c5c227802717e21534281850522e6239c5b38421b03e554a202cc59017602341a380171912383c2028b33179206140bf8b6b0eca00d42478e7b0a6a149c05484c900120bb4617823503fe06cc0e98237004e0b44210847512122ae45f3476581762ccc62c8347002e0b1497b823703921d9404d97149913316405d8347002e01fc038807b016e307caaf8b5f098a122c0544c1f801a072490c8c1f006a02a424792fe96bf557c2348b3f004e0b2c5af4c5981760d1c00b87c7292e32ec62c803509222ccc26384c500fe01c4aaf852b08da611c5e380a898b31f1c1a38017292e02ec04c815d02f2003c707848d00f6131c26285010b8b2cfcbc7802681770d1c00b85d90c22182c2ff85c50f8e525c05d803119120e2c1e48c95167d02ee00b83470b8a1f1c65d80bb080a02fc01a849118b22cfc666832104221e6445394c8999b2cfc2194c598b8a1f1c00b8c5918f532ee0fa82c5046d32560468099001e4f0c246949b0af63062644c0bb0b8a1f1c2028347002e525c05f832116a600d404c815d001e4f0c214848d04221e6263dc49118cf15142614c598176171461d87c7068e005ca4b85ff0c1618442348507001e0bb4028804d185e0c6c63485d9071602343238c18987755ac23b8d1c98572a1c549917714f130865418a8f22ee29d22e2c5c5068e185430880bb0c1617fc05f8017184230aa5b3cb6716332acc5368a7d152e2a2c32686a1163130ae5e48b75064206cc00e842d07ee02a41768c2f16ce539a610c3c90716171400e860b0bfe18442ec808d18332ddc53e8a9722ee2a2a5bbd31311a91cfea7688d325122a822e2c017068e02ec5e485ff0c161844046873f0b8a0c841c583c916ed2f263e9913e96ef4ddca4a917125c917161a3808d0bb2184405d860b0bfe1cfc60c81b303ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a445388a905da05e4210800f1c8e526c23f81ab1d022af47bb8cb52845151697b81c9068e005c11b83510792006c0648b5303fd12861e485030a0a239a20dc3c90a3a006c3058611068e0b443ec8c4317b25dc48ef85030d290d4600d86150bfe182c30885d901320d1c00b835100b22f246e4816509420bb4317854505a24dbc20d831a8a8b0d4402c83470132006c2ec86150c22182c2ff8017179237240b2862f080a06cc55e854515522a845368a9716321c8c00e875129f6162c37e4545802e0d1c1a880591792006c30880991b92059430585ff0bb2151400e93770832525433088d129da23dc37e880b29e5151600b834706a201645e4801b0c2202642ec860b0bfe37240b2854516cd128604c834706a201646e48165002e2f2400d860b0c2a17fc30885d9094218be3ec84a716ce15145368a7d1516193460a4545a6261bf46378ec88a73202c6df44a181320d1c1a880591b9205e428e8b09002e10140e484a1046e0b14258c00f091311a42448034894302641a3835100b237240bc851d1612005c007846909422f14244c48918cd12861a3835100b21014108841b0855108600d85ff0c2205a401982a3054204ec485441b86a20164202821101320d1c6e481790a3a2c2400b8bc9003617fc308841b02d200cc151813b1bca2424aa9440581320d1c6e48321084e4bda1a8c347002e2f2404c8017068e0d440b280d500e2006c30585ff0c221764202847f084212849bb8419292a1564be8858e894314741a382d10fb24dbc12792f7001a5ea2210c35102ca006c2ff860b0c22176400e84a105a21f6421044a196ce12845e78a6c89432d9c6f38bcf0dfd10161a881650036182c30a85ff0c22176400b8405003a12c421082d116ce2c642508de714d632c453d44b18fb22d9c2508a6b14f64f8465844a1979e297ca478a60884312c40b444058bfe182c30886150bb20d1c21081e5080a0b449b74405a6ee1064a4a85590b1e1bcc8034351803617fc30586110c2a17641a3801706a211fc25584a517921014168936f03ca10846ac81688843108453d8a771ac629d2210c42114d62acc64e8a94884310845328d6314cd10862ac84210b1e30343d195c88843163c6068bd32b911016250801d26ee1064a4a85590b1e401c33094fa86a3147421083510066006c2ff860b0c2218542ec8347002e2f24202451d81320d1c03d817f1b9110861a380171792005c017801b0bfe182c30886150bb21016210816908420aa416884a1157a00749bb8419292a1564905859108b6163c261911f0cc214ecbdf887882d30d1c00b8169046d0d4600d85ff0c16184430a85d9068e005c2028071006a2f2458482c506a210863ec84a709410d4611b92f306a2153c447850909850d462508619003a54f41a88418880b006c30a8421080a129c01a84b18132005c1a380d5058a2d4c18b92f6880b006c2ff860b0c22176420287d30fb21282202c017068e101400d85ff0c1618442ec824f227e1282127c347002e571412780268843005c1a38405003617fc30586110bb203245e48b09084212843ec824e89432d9c2508bcf1d25108630885ff0276182c30a8017094e093c442800f240611a48dd8640849f005c2a784c300a711a4007401b81320d1c00b80db18662dcc16c805900fe01c40b2817900a6006c28e84050a72093c2a28421003a24dc25384b08a8b147404c82d902f2005c1a387c7197600d2210c421096348ac262984f0a025714013424f8132005c1a380db00e2006c16c81790a3a101429c805302ca01fc02c8b731866003c2468451089e151412784218fb612c2127c09905b2005c1a380db00e230cc5b9807f00a6006c28e8179080a14e4007848d08a2113c2a2816500b248ac11a913f03a6009c2a78421049d151600e8937094e1904986922a8a735c542e7451d80360264a14862f0036014c00b83470132036c038807f00b22dcc6198539003a24dc2538ab90a3a1a5c16580270a8a135c264845b0a0e11dc3208b4f26ed1a5e3178099002e30cc1a380db00fe007449b84a700e22dcc11b92f7033e003c0eb81d324061224c23949b004d18be5b980170f8e12442638545004e16d60e982cb25ed14e6604805301320b640b28017068e036c038807f00b230cc258851d227e093a28ec347002e0b442a4823725ee131c0cf8489001d093e55c824e89632ae43e987d9049f24fc5b3824f09422f3c52f8a610b6a523a127cab9179e29aa00dc05301320b640b28017068e036c03f805918661a7c00d8e7b0a6614a43e987d90f8e1f6c25384c108b6093c36f8ab916ce12865e786fd262629b2127d53d26ee52542f385910ab62a345458a8515064224543401b81320b640bc8017068e036c0388c3302761014b8a8017068e026416c8179080a30cc06d807116e6006c1274405839226e401a424f802e0d1c04c972301b5006e09d800d0aee2184a5b85d3116a22c4374801b046a526c9e4405381320b640bc8017068e036c038807f16e630cc1e48765001e014c202824f004e074c16592f729b61f1c3ed84b11152129c09d84a10dd11016245848902771b9400e86ea80a7005c1a3809901b601c403f8b730eca003c1e482d902f230cc09d848d091200d416281ab00a64dbc1508c268357007449b93a10036074c11a40538132005c1a380db00e2) (ReplayFast.packedGroup 6 0xefc4718d9706e200746cdc67d0181365e1df88e111c6142c6a882e90012365401390a3008e4f026cac021026646ba1b8c3bf11c2238c2858d5105d246c41368d73004e0dc409981a1235d35ae17483bf1ad536461c38d87853a36160d08dc69ad7500c9114d659cf6613a6a8c2e9077e2384471897d104a04a4ad981d120e1350e19f8b4907925dfc5f18d510c1e350a6a8c8ad258d350e6a1842d1d6604bc7374d4387ee0fd48d9843304e60b524c2c6cd130935061e788e09a7f1fe45324d3b8f625c6269cc8090752234a69bc6691a6b201c46843af86060bfc08d8265075d34beb5b858c9a47180c8594d09916633f63dd87350f310b5e13982d699e30ca47e84ced84ce08ca674cf712031336e2a987d9098d334e16887d91b1d333609888e29997183c3ea90b2999301f40c080d699772bcc343827911bd32d62a68e4499631a1c2d44c9d8c061a1c56145638ac63e12644c5f70926173a633c6851b7531665ec808111c9307e2ff80170682027404d8c1f001d313e5378661156d313645b85c902be18e2625cf7f0c72057ca5b4c3b80ca163a615c49319b240142958de0984322bc39a8ecd18334e3c3cc4c1580321322606c2091d5a02745984bf18792343a5f3d22b006239ec5f2c7150e3a04bc0c34bd3916222bc30787cf0aa65eccbbb8033067e4844a238535098d2f3e9f585a8908f133c42387ea9793183caa44b9b8ae211cc2d691ff0edd2dce3d8924896cf0cecba1403d8ab64574468858d04ca046c27a8c771236007c4a18995007a01ac17c8f8516cd00f6001803d24d52d9e7c6842112192d4635586a1169728cc597c01d14492c665158a33107636ca546c605137d0afe15f8a8d14512b6e55b86a515152a365468c6e9387270c0228d2e951b2a341a18442951b2a345e14abd8e762af2546c60915192b46a6e8a5c957b111c6264a8d965e1ef4325801d28322c7a3dec7bd0bfa2f0a3dec7bd119227323decabd0c760afc5688b2f163e1ef44578b5b1d022a3450f816f0156178c37e4ad185d247bc1df88e117b256cc09490e0957b2cbc3de88af16b64322546cb2f144d26e65d48a32932329cc2ac8a6285170a2c00e87d0927f287c9138a30926f0e1c1c08159229521861ed83810ec91f463e88be714bd1d96a8c8a1c857f1ef445788c30c1e22bc3b2887d10a61ef415f92190e6a00340e88d8119be20c440d835116760d1417595b316b6289c5688a3310c25fd4477869f0c8a3a0a430d5792d151d9639a87bd057e07443b688af093e230a15fc2bf115e1ef43b247d197ce36423b2c46d091a347443046ff93aa29cc6618a4c86ff296c32b8a4a857f1cd43de88af001e0bb43e888c310c21824307849f1dee22bc3de8735001e0bb43e88861118a230cc188b5b305a009c03a849f092212946228311126e00d407782bf0dfe05740a8837f0eca04da15fc57d20e22c7c15f4937a0ba311a430c735189621f2406ce811cb51d9632582be8e7f60c44148be5004d0afe50f82bf14611bfe17680ef2ae91bd636687148de72adcbdf88ee8dcb429c98283828d2f234446a84eb02224f7a317d3f716020e0a2e5ca271406273450f8fed1439171632592048b6b0bbc684458bac66009a2a2c80d250114760d9830689ab194c37a44b5931e001423244ab886e1212250c6cb2851122647088df078235c2227c89d211e0c1c170890d074231da210c2df0e66227220dc47f25f11016227835196821372187c15f0275093e49d899d0ab23d8c2db8d4b0006121a11ad80317dd06ae537828b0b210266246846d098501c6013897d17c9014e00b834719760b4497b803502f2014c13a843280a7005c00d82d1068e529497b81f300a605e4013830d0866057409880d480a7008c012854f03c211dc4148e250985006e1a38017013214740d587c71976525c11a802700360b44a5292f700a600d40bc80d500e2093c24697a880a7153c63d88550a12223a00dc01b0c16185418781ab0f8e18440298071187610140d983510716531caa394e486a30d1c029807115b5014e28e8235004e06ac1a380170f8e525c02991d50a3a08d401381ab068e005c3e3949719760264007848916a2006c0648059002e06ac3e384c30a76182c3088d1d110a0d1c39d8d0b114238fc3cc883106a20c5c108843286a3006c305830f0c2206ac3e385ff25ee0aa4a9a887713210c3e28e8235004e06ac1a380170f8e525c65d84a1084201c4007848d08d2130a11ac1ab0f8e16d20d5c51d003617fc30586110c2a0d1c00b8351083606ac3e984b5095608d4584802700e20324bae87652f82171211ac3c9068e08d461797ad05da003c25884fd266908d625383c9068e032411a82c508520a841fa84d5045d08d60388765001e03241e48347046a0c3c18c88a711523aaa187c4a7061e135674081b309aa172c51444d59d1e2ad211ac0710eca003c06483c9006a135425882352d4d12c645388a908b108d61e483470447088c21941ab86a20f2428e801b0bfe182c30a8347002e06ac16582c5004e108403880c90eca003c2508469199612242618451046a5384187c3f7085908d6187823488430f2404c8347002e30bc6e497ad05da05e425841ab86a2106c1e4851d003617fc30586110c2a176404c8347002e08dc97b81e50366075c0e981c9004e15146178dc9234a)) (q (ReplayFast.packedGroup 6 0x59e47088e3104a35c203ac075001d02ce3688f8481630cfc94c405b865602cc058816700b53ede29b813a9f672ce42e745d5868a17527cdc42d08660a5c16a4f858da600d27c1c53302be00d23c2c00d00125ea43c2876a889f37f41819199060e0b841d090d4864b0c940df87a50e46338c3a88dfd060613d4230889b089d3de6a24826a9eeb1e8441e972b10e13dbe45885fd2892174222fc91108be2be27afc2e9070d3b1e76385b69ebb16a428385aa84170ad43d7820a88070e1c1c0815908053d4e41d91b68d272e145138a210c761a4c1b8864b181227345018c7314453c8e6c188e0970b22c43ed8b849e3b0e0cae38129004d01de03b800e9e1f1ac4af246f38de62aa2428c85107ce23c2784c72d1e3915ce2b98571001e2294734c47906f933b60e38ced2c7533fe0a88136972b12345a2c46b097d07de39e81f71cd21e52599c73b092e577c36589e1a96e3134aef45e98f7217a24e1cfdd286917a602285d9010a51aa112c76b0ed207645ca40a381021a242d440858ae615c400781d11f6d01162ec965f1e1222dc0268045114a22a42bb8579001e028c3dc81d125be514c7588c450ed60d5c00c84770bd255fc263808510fe556a051c5d92cbe3c240268045145e15e42bb88b713c2028c2e784a10d3e1b3cb2688310449028e2ec965f1e1201340228a2f116e22942bb8579001e270c3df8c8f13c21f1c00c879f1152028c5a2819f01423c2c0a88357166617a423e84c10a7654d44388f0f0bd633fa787c83513c92d1602285d92cbe3c2445b88a50aee15e400789c30f7e27848d68b450141323e4ef85eb14d12d160188b4493c31764784965f116e011445285770af2003c4e1804d0d9a32244f091ad266205746ff49e18f0a02840ae890a93874bfc3cc81f300311d666b8871511be141441545e987922f8c47094390b3a35c2022c04d2cbe22dc78485d90ba6577c0af86c30d9a01140504225844a17ac4778a6e844b23bc4f2404d8eb2581a022c04d0f8e00642ec8f092cbe22dcaef85d302be002c0228f0f13860bb40048dad044a2a7c4f08a6b151217a454a87051e4623a464796289e472ab45598c6b90164902382cc490e0a1302112c04d0f8e597c45b85d91e12174caef815f0016011478789c305da00241128c6a9d2f00d40fc96b498d722dc2e980192bbe057c00580451e1e0bb40048dad0d3e58a418f835703660774012826f08fa130429485550e1a00d4382842f054223a41ed82a511e646b45588aa30e4254d45754225916e577c2e9815f1b5a1a7c1c5962906ae0f2472b9547156d01362ec8f092cbe22dcaef85d302be002c0228f0f009a0bb46d6869f25fe00646358225042a0c6ca178537266200d447a86e9053e0e245178f23167e1d947ae8f5298d7002c784965f116e1764aef85d302be36b497f8019008a3c3c02682ed0d3e31acb20821b285e20c429b9331006a23d414f83890eca3d4c74b8f5d8bd628827a9c8f313c93c8e2a696491c253c3e6d687bf16623c4c97f87970032086c10a94849387597c45b85d91e12174caef815f138636b639a87b91e25270e0048f090bb2270c13b8f510f8e20ac2848505097d270e6d6965f116e176478485d3008a0bb400595df02be270c3e38d83104e3c4c97f8187290a0c7c10d91ff217650bc583853726621ba24e1c2ed00120d5c4e14dad80160024b2f88b70bb23c242e995df02be3c3c00c8f230f723d447a985091b593d4e02282ed2afd3d4613b81dc9e473c4c39a92fe9e273dfc31c4f0f85da0cec77a88271dcb1eec7724f0b91524732784c4932cbd3c164398a2c9dff07cc0d84ef987e20e0277ac01b1de93bde453873b0e7a5c8c6174ef587920cec77a82ed185e0c6403a8277004e142c5f14ef587920cec77a94af17c6142c584812f16ea360a77acb4128722f8a5fac8b717e93bce5128eed8c9a289a772c735276d34563d68d149d971c945144b4186762d042c5850909fe142c7768ecb07923b9418c4ecb9682162c284850b1dda347419d8ecb03e607244138eef8f820b441184eed80f215cc2d64ecb9682162c28484ff1d953b960e48ecb801e1cec2b88d0a8b170cec7398b3f0b152d0617582ed001e11ac17682eb114e003c4548ee516821f1c68e882705a2228c17682eb114e003c454833b167e342c7658e1e96831f1c45182ed05d6229c00788a906762e1c2358d1d1dda20ac13b8b409ddb22a44538ee589fe342a5a0c82b059608c40fa848d1a161e4c5a08867003a137a731c8a31152229c00e84df1cc6240a765c43302a6258a764c8d127aa29f2761d3ff07e210ba760ca6b0cae2a2275ecb6f08593abe2488e649d5713bc6a34a71803a29c2753c8eb1d02397274bc8ef15693a4e36f86e109260a9c01a4e8394ca1eb45344e7584ce0b52728c081004d39363018ac29c9329543d589ec9c8b1b344844cdb8c22005c66d4e418c0e32c271ed3d1245d38d63668adc983f122c60f4e3194ba00745274e2b8682005c3e981d72a1648647bc91d918893896477829111e52e761a38b9c9c3b178437e4e1b8fa62f7a6f3c48912fa1a341e188e29bc728cc6f0d1b71445374e19f88ca9a231f8c6884dcb8a0e42e26e3ca2d14521e845154dbd8bf2230a6ddd061143d36e6ab289050a6e241a6d2cd730b32501a6cfc5090b49365ebb289f086e3) (ReplayFast.packedGroup 6 0x40c01488f90046360cb9248f9901a139c04588af003a030487d88f9001e15ec58948f9901a139c045801d018243ec457873d1b46288c8cb801d09ce03043b289b9144d203640688de917f20c4b45480d8052139c04588af003a13fc3e1880d204647e41a84889892e38fa406c53110ce45b401793c31c3d1f5e0988275062e0f4a273cf41003a366c31d84e711c618349fb8f6b1d6d1ef61c3829d04991c469f98d73104a3a32384c6cd1a3117e6b138a5a8b971b7c42c8d188b772a3c3fc8a928af315e445891191bfe17e4366940b25363eca221c1f316b10bb61769459183110764598b8885e7181480188c680531f5401440878d162dba041ceeb144501be018802f10d100a604180292832021c462806f17b2238c1e688c30c2a0d3a0d2c9f5175227c2043c06f17b200a4471812d1a9a0f348f78086810701bc5ec802911c604b46a683cd23de020c043c8ad115e22c43b281a5010e28cc71688f8834b228479c405780ae003a041d0e300de2f6401488e3079a47bc04187653012506438840c38b9628ca041d809005250648f7806f17b2238c09683cd01864acc04140c38186462c59440c381661c246ac408391d6337c145801d1442583cc228ddd0c9a2892014c06f1042355c6288d730106220401488ad19be24144818b15118a107414b813b05a61a4c6dc4029810601bc4108d731606355c6288cdf00521a4c168880c8053355c037882118a22c0c66f8d73010622245ec8133025247fc01480c31c72484419f81a5117e0b4c019922a81873a0432580c31d7e3252061c2db2c1e1e241c183db083a23144658ed90c2a53d45ad40299aae01bc4108c511606337c6b987d1010622045ec81330252192c457844317861ef401487d705a60a5482e8797114a229c39d91f908fe015c061808d0b760bca3ebc7d11406289c7958c7114411c3e3928a1085e7282c52f8a7318e22752041c06f104235cc5818d5718a2020c461870f0d261f5c179806f104235cc6ab8c510e1e020c0d298090c9623ac66f828b1bb92c56482816112051c3e04181a5118a355c037882118a21c3c66f8b153052385c72dc0350276216c5944e1797b204bc8ff834f1abf0fdc2174b159c2e2c520d6c12923920e0c0d6824c8e1f01bc3878083034a355c75f88c3118a20846b98bd9025e2c0c628864b103e17f430a87d11d0200641a78d5f2ec23b0c01a8549112614d444e84c305b648ec9298c4896b75eec50d470f8106069446288c300de2f6409788211ae62c0c6ab91ff1ee60d3c21785fd0e1e224c2528e650f2e1cf4a3b470f8fa22cc41f8960f0bab3b2c44e41a59186176403788211ae62c0c6ab8c5123fe192c5ec881f16b60dc417988eb19be36e414581a509be0bac176800f144e288c510949d1d8e116c23f84b085e717f440641a5ab6636540d292d2810701bc5ec8133104235cc6ab91ff103e228c041870f1b2a175418d82f3001a006445f847d21811c3e03788211ae62c0c6ab8c5117b204a48ff864b1cb5020e03788211ae62c0c6ab8bd9103e020c03788211ae62c0c45887d11aae314445788a317b204cc09491ff0c9615243878e5b1b2a175418d800d003222fc24d84c49cb722c43e888ad1d02228c6af838307b628cc47cc8ad11623a0447c88451db1357e6ee8d931cb51c3e3258c091bba0bce1a1831a810722c43e88c51115e228c099812f025247fc325845b189212bc259800b001a232c6ca92ef05e6020c3498ea685e7364c2f195ae81073afc1a780d7015205749098b2280df237c4708135010622b445788b100de141c0138b6f27ee09c43b28895111a20c438797690d0e0bca387c507010e154c34a406f810622b446f88e100de0094bf7868b0d021a3c281888b0e1e28cc45688b106e2237c340868b1d022d243b2883111f11c3e45888ad1d021c3c21182d1119622c45108a230bb2401c23f8d9324191c3e09a98570d260f4a037c08311be238409a802716de4fdc13888950aa6223441888ad0eca22c403782f39d0223e4977406f915e22b4bb4806e81073f9446f88e1026a23144618d5f004e42ec5b793f704e222544468e150e1e20c430a8609094a3c0c00e806f10ae1e6404182f31156480c4c4834e85e706a41794083803a15f404187650d3e23e45194fe591be238409a889f114a230c6af802721762dbc1388895111a38543878609247a3c0c00e806f1662215c9e18fe50105357e4628135004a5fbc345868f0a06108cc2b86931abe0f4a6abc7c9103240ac819889f118a237c470813504e2108c01385070a06355c10f9856a06720643e493869b97372c46f502b90321f2444a902b18be42e2815c8190f92225444f88c311be2384bf78135004e12bc13a8d56a03717f43e184931ffa14dc4f05019915a4ad280acf4b1405260e28d824312de260c01686bb00bd3fee3e5982c9feb0b241fa8430878f2fc41e38bd89e3b142c8ff8f1c9fc33f846b84fed8c2258227f0c3cb26a10f7e0c286110e3d0e4634388e8871f0f741ef838f0721306660c8792889b238c22688e09e470f447914e9594163a54355801d14353f5e2fc8d669f6301ec7d84fb99aca613c2e685cf00624eba238c4710edd1b9e2bf86e69f0b0f444be4f0391be3c0c4704d138e72076a3b1c7351a250e5e47088e312fa1d8cad9432b82ce0f3c1e8897d072d))) (q (q (ReplayFast.packedGroup 6 0x27a430495488b8b171437589e8980b338c50145c58c12450419f971914050afe5148725180a39c460490591c3e00641a782bf0faa18242e2874d11a2116c32590bf0b4917163a688d108b6171270fce1f20b31f5482c513b908a59da604cc090f3e416630488ca981330145148c091c3f0d0c5018a1f1b2739c456f4c09869e27a43d282bf145530167388a291b26287c6028e1f20b228ac60487a513d130166c98a1f1c3e30144518adf250e280a70fc34515be280a6fac5610d6e02442dc403d8cae00f260fc8b51cfa03d4356803491f30d0447c4b4587ca37d23c6c48b091e005c2ec8c1f01b60374b91817b0f191dee2458b44851f1dec147877692930f94bf84363ad76172c70f413d804615442839094822f1a8432888d504ca17842b085b9022e387444e8625027a010c63b8363129131f61688c7ca26b20245d28b552116328a898cfdd23d931f62a98c7c9bf319746fc512f8a965412896cd5b0166240a891c5490069446e5988bc50f2d43f66248714a1f7223470a8868a1eb2cc48bf8b31006a0b2444650eb916e43a42e94eef83923bba04dc8b721d252dc2e6809d01363c4a874c8b7114a2b4ca2450e19662223a86fc6bf24ed43661678026a1af02cc4844df790a60fcc6fb50d391425a326afc17d1abd433e9ad9537016540d637d86fd09e22bea5f0c03f2069213e5f0884f229905d68b78174a19b1aec1f288f2a1971aec5d250c98e4622745d590b385ee234a84ec185173942661d1915ca1131d2487a5083a21216347c690d68c27184c46146058c0a2f0a83dc605118541e63048edaa0df067c0ed4ba18d7a2e82830c4930aea1b0caef47c98f92230a82dc737001d0bce45682f29e7b06e479e908ea0af25f485c503d8fb23562291c523050a24c26e8c4671ba2150a819c2d10aa61f646698895103220845ec8c5116575db40c185371eb22cac2174e6b97b620645b78d8111d207546b849c5938a39aa644c6cf013a3222815c66b1875408e334965d2b29406e9398d3718ee45e4801cfa711e13fae89b97af12e1203e407839f0382425c5754d7787ca35da7f2c8431f670f8c4784f9f8d3e1724ae088ee9eeb1ac45d24f6b8d6245bc37e403d807a456a7b4c2e100c20c0a79ec89711363cf25e0c0b3120d117e5e0874f0e9a06e422f4f4194521eb45164f398e761cf4aaf4f2b8be2308a787cb41214101e630385a900f201ca781ce530c362342775c029283d3b2e3918f749d6f0bd49f84e3d9176067246dc66111b52af60068abc8b7f056c2df486f8f5a21ba423c72b108d0d4e2bb835281f703ec93447a18f425f32599d4492c2d2b662bb8b328af715bc71e41098af62b6207ac56d26e101e62b88f9e801f01e400740ef81ea003a044c0ef001d01ce039800e80ab0154007404b8096003a023c047001d0146028800e806f00dc007400b80160222082c00b0209029600580a4801300240844ea780120412050c009014102a600480a89d1b195c4f74e6586fe293a71cc64d2b691a2603e868908f216ba56dc0590b211bce56d86f29c3f22b470bce7d19df33bc01a4da3a46602926cdc12d02560c7a6bfc6b51445105e19f8416962710cc589842c9ad7313c54c4d57a4be1abc62b8f0e9a9b023416c40f781ee003a66cd21900ea0c6a64ac5590bba16da637c5590bba2e8a620c8e70ee214761c5851c987b11b49844c0f830a49ba250c5f709412e2630185a484d304cc6b9867d00f209a46b54b6191362d6e2f3858e8093124c2ff80492bbd160e44b88d10b061d325acc50b085a10ac0978273004d2a1e2d886ef0d422a1ca794b5197c6142c4704b1d83b201c2589c297286109162f08e2504892c0e03f8be3067a46f49d58d72822f045c08f8e1c950f007454349b9915e49b2176c7c304120bb404dc09b278526260b08c1c84ff262c4ca89611262243400f827f0d4e15a47f548f980fe437a406ca91108a2a62375c609232915f60b6870089cf2cc43cb4425944e10065a88a2285db406c5e341f798de28a2079ce5714461aac51340c1914e0bac1764039807203cc00e802909ce030451687651a4d03ce0fb80f30d0219dc581864b0052139c045801d0182310461e8b6f04e62e2c193833f2f8e29a454989df142a31c47c8950c864f10cc2158153236507de079867703ed03ce01484e7011622bc00e80c101e60c9c3098b61118e30441a58102864f03cc0fbc02909ce022c457801d018232dc46498050eca55cc693967e81e700a4273801d018203cc093c7651466349c51640f381e615f4273808b003a30f45c588e31afe00645b78b1d0a1214147f18cd91716483c8cb86ea81e7139c04587c30052139c04588af2786203400e80c101e6310461e8d8321f622ac2bd800f11c62dbc2828b8b17c65ef40fb8127006a59acb36412780623dfcb8e40f389ce022c9e1880d115e007406088f90f6e03cc4be90fb2a9a239c3b588ab2f4e35a2079c4e7011623e43db93c3101a22bc00e80c1084a262400680f31efe1004607864503525ea40928127063e59b2079c01d09ce203447c808b131230b43db88af278603044dc8641064e22a4079803503ee074406149b989ce0074060984a884b00a4273808b003a10944c4d2030c8e049c7b444258f6e22bc0e5842503e626241be93810946219c82e823291f300a4273801d0182) (ReplayFast.packedGroup 6 0x31225e1c60f11961a2c00c92111db62f0a5e9ca1d24b228ca5e1c13d1786184c244958325dd2f0e09e8b29919228b2345c60f0a69181630788cb027a1814264801901a228b438f868b232e23261a18a308c0b008c30788cb0a0e529c38a909501a214d673d847d8c1e465c46188b1245504f63ea85530c0a04f4012850930ad04f63028535027a183c3ea88cb0aa62324716871501a205ec0c08e7b199600d42238c25105211f2464c5350c1e1f5409e8553005201545e18cdf01161a6c0c088c8951b009428598568c0b4ca42a9860f0faa232c09e90c101a21c74299853500aa2f0c66f808b0dda00bc43494468a6b04f430787d51196154c87188a10a6a16ac06590c08a6b1f547938605027a183c465855300aa14d466580cb01a22a34464c71d11922636019802f0dd92326a238ae710d114d685880330a6a511a09ec5530faa183c00c8ccb0992111c09e88c908fa18147938be691931f5430787c917a65f5230acb290b02263430a8b290b022634519821b1192289459cca1f0c76346c50e48c98b021f3c65b8efd01164c4cae646158c2a2a2c045863b115e23248729580965334445104ad7ab9a28c24c6ca2d248a28c247dc6a50971231610d88ee8f27289c01c8a251466086c6d9427f84fe424a349c68721a62bcc363850921750246048808f15ad170e4588dbc8437086c8cb8b3889f72634233421b8f26007410d8a271f6a28b463a821a85db00cc017813b0b85086e41888fb16720bb44578a3119061e4c59488c3126618240b088c5027600cc2998f7f28b613ec294873d03f22e2c10d8db909861a4c85b847c99072ce47ea88fb10621cd47668491146622bc594898912651446453873d0e76003c28842ed967220c417688a520090bb63c98b3910620bb47498ffc85db0bb43c98055167223ec00c84930bfa35947fe47939faa28ca176cb3910620bb224cc8a528921e4c3ca84992d5d2f0619f981e97371cec39e800e967328ac4198a2c927324e450f4b179ae647fc1398326957f20cc55548fb945a1f0c47d49f3955220cc55749c7af7e2aa2489ca2d19e628aa0f8c03303e254e2480c3a9208e425a463c3c911072c4c18c4875867a38ba432c8b30c4e2f0241fd0cd12623e9c48943cf863a076483285ab063611cc8ed431d863a0f3c19046b78d421aac71846b38d661adc49a47ef8d6a395a3e8c1b31f490bb63e18bc7114a0bb2382cb0119c90f3e4538b9b23b5030e6b983cf01850f7639c905a81871a446b9897d03b2030c18f88a723b611cc3b740c39ae60764348897d0b461dbcbaa905a815b17b43509177015a3872031c35900c600740614063871a2afc1ac960f18f20c0451289cd144e28b403185ed1c423d840b783dd082a320c73b87010e061a8c32791ca8da71b3488a41a989261cd445b87b90f3230640d48b168b8b22dc10485ff013a36b4aef4579816633ba077c76d0ee21ce439b8829103a0edc07787bc86e34a7496b8b32869f44f45574343943e27a451595a92b9d015630780550f9e359a179c65d1251061e41f95888207009c7ee87150a02169205ec105160101561a18a03115a183c4638d670f3e171402a8103069e02cc42f8ebf10b61b4436980bd145200743f79211138e28c417986c71e461fdc0c3857911c635c434584df06e2487c2ce88a711521d3422d8a2d08b24d845154579a17647fc583437189361c121a1c3430b8a0154081834f0166216c5148371143a3d2c70f43718686183c6b3879f02060d3c059885f1d7e216c51490ef0fee1224a9a43438b8a27a214cc6571441015630788ad177a040c1a780b310be3afc05e912500aa2334bbc83431645015605e8103069e02cc42f860f115a4494aa48bbd053e0a6442d89010da60074475882700aa583c4328a2280ab3afc02a88a905b62c04a2b83710046060cbb04371a53a3c6423485ab1db901561c08389076e04147538055194d0d3e081860f115a0d3c46390e31db6241cadb854726050d3e0818eb30c1e22b48718edb2f123acc08182a50af20dc43078d670f3e171476d88ad21c6231c51483fb09124c0c75f834f16721fdc2a38ae701a2130422d874c8af3183c6b3879f1db622b487188c71d66040c51485792a660fec75f854715ce14d45f280d1145a130422d9243146115e6456860f1db6438c08197891d6502f6081860f115a1b3446387d10062123c2a384a115ce348405e857917c91f467eb87c30c1e040c3e890dd130a00d23e8c6cd10b6216444180350e3a177e0a98dfe868700743e882f314fa15845454103915a183c0818bbd1ace1e7c463834321c61f0c3f789f31452271c594869f242200745158a2d13d2287c4e68a231462020c39182b50d8e0bcc3fb8a210bbe20cc2db847f0e9a116c6cc887493e722b41fc9320938f28aca9f8a2c91b339c446c4103915a183c6b389c7232e0fe447587d513e624cca308903162a00d436683f51d7e040c3438edd851622724f9c5c50c1e359c3ea879f232e28a475f953513d243bc50148658b8a183c45688c706462874514801d1406219475f8edc90cb21944f94e1f94ae27044fd49c7915a583c1fcc90512060fe40594865938e2a2a1b8c3710c1e22b45de8db9005202cc481919710c9302603389dc8dd705f42168431078a0b522e2c60f0fb6359a15fca29057e41e451585c50f4a)) (q (ReplayFast.packedGroup 6 0x1fa43a0877108b62fa46b390c7040243e41cc88d509ee00fc13182dd14c6274c6fd832f20d22bfc48d895b129e05260e2910f02912fa63308be913b1129e4dc88cd14c243e41cc88d5007e1fdc0d98e7f152a129c7c08a6b1f464c42530c9b914c228ba616c7f718f92986377839911aa0514b1f89019be217ce16e803f0732235487c84f70e8e227413186ef060216141798f9c828b00fc87c82630732235427b82dd1c7a0cb4a8783011be235942c2814485e700fc87c82630732235427b8a6105e5129e25386a30be62a7a182cbef0ee1051630f8f9c807f0b741cc83051a9243e446a84f7023a00fc690891b129e250c480832f113a1f9c1b4836f028a00ec61680ea9acb43e44dc82dd113a0674705406d85ea01b47424d21901243e2036ca27143e4274b1f403f8fd20b741cc830511aa43e46a489b9101200fc2c28557023a192c27b80591236250c036832f1e8e29aa616d15d00d92d1e3778f9c94c30e6446a865d21f213dc16e8d210e8e2272432c8b310ca366442e935282a305448054421873243e446a865d1b8105466b2801d07320b7487c88d50fee054473889011ba62d1c1808df115fe370c21082dd185a29842c280611f1510862108c2d0b0a29826e1cd6521f21fdc0a88e711202370c6e9c2f506463a1416887cd225e223442d803507ee46126e1d0f90b0220241cc88d509ee1bbc5a38df11f3a370657f8c2d89ee0e6416e8c2d1a4222726decff5016505460a88901937228ba0a8cdbd02a20e6446a90f909ee0b741948c79113a0c046f88901032e24a439887e706de00ec48a4dbd82a20e6446a90f909ee007416e8a4f113a30b63998809185905461cc88d50c96359400e88cd05ba36f47328a4f0ac2187c526836b0d9a17bc5bc83db0dea1c64722854b02a24cba6dec39911aa43e427b8d650dde00744dc82dd1b7a3b041948c79060237c413185851b8136f61cc88d50c9635942c08dbd0d9a17bc5bc871902a24df421e4dbd9aca1bbc00e89b91b7a0e6446a90f909ee0ca463c8df104c637067ce8d21125136f6544856114f5366648294091205365632b8a649aff1f349124d678f9a3e8a6b2cb2f07322d945134c2d9e3e1f9c6164d218c3e3c840c99618985b038c1b749b993721fa23a3c263288a1d1a4c4cf7f13110d261a48e22937334443dbcc2d1f2630b469083990f6e1d04bf147b7873243e43fb808b14ca1edc39a876b0366352419189b8985b30b4690ca25144233be1cc915c8cdb31b41f0950f02262b7c27b82dd218e2274377861f0cd9332e3e09224996f016418281b31fb21dc23a3c74720e92c3e5878c6c994f197446a4c8385920614b9d843123fe5132615c02500421a6a2c9c4671e02121a0a3c1470b253096235929d0b5530860ea8fa297cf1eac5004987a7a219fc4c34bc389263062545ca8b0ed1129e3da84a696c30be45b046a38f82129a29ec53d0d461bea26ac8a924ca5122047c4d5011e5ec243ac60b10e92e660468bf496db34ac5b1815f01410d0e47f85f128fa409c2d58e370032003c013848b06852ca67f1813b0c812c7e3b496a310592c3e32585ae95af1ee42534a8b8e6e5c8a506c08112f924e621b90311d7524de4e28479018616b41ee80811731243e2438f0108c9232e3538e3891931ca4437c2e311391ea629e883710dd1e4e45382db161d1bce48d8929129e245421c81468d2701cc2d5468b900e44d230ac2750262009a302ca331faa18547c8860514661a2c2e1c5c311dd1a2e59c8a328c2b0344aa9460581a20cfc302860f232e2ef477595528c0b034430287c30116184c58f94952a6a2344379461387923c8c2264605867e2db4652449b9ea62aa2068c7cf01a2126c30286130c2a2c7c56b46158c1e374a309c7cf0c0a126c19f92191c4e28cc0459197184211fc5118a27252e2882302c605011618ec3098a1c8c0b034430a8a331e6218143458a09141a4dec920468b944227345128a230cae42b2309d197021918165458aaf231a29f224dca331faa2ce4068849b0032181459488b10f9e1cd46154605946653fc2e1cd7f144914d62a684770991126e30a80d18f261f3c62a80d0882f3f54b4543cf9b82476a1a1c5030981073e0e78026827b01fc1e740d18c1e03442a684171186227c09e84890d8e42e4464413d80aa28cc09e8a2d027a3f548cb80d10a760d0c52d89ff15520ad43d48878868704f48cb834288fb457451042a1870224dc20182a10f29105e09e84170c1e606c068854d00aa465c46192ef08fa14d4451805511924fdc415826d10c2395223ec055027a18545018de72acd105e068854d0c1e232c09e805508fa465c46197d51146468441684172db209b413c890e88fb47fc00c80d10a8e183c09e919711865f5444f88a3116211f4262849b0b865a8c0b394508b8700348ff8d951ea20c7c90f8687104d11f6451847d23fe0034236846b1b2a3d4490f831e88fb465c23e86930656312223ec54d104e3444045955b0d35034630780d100321a2c5f2803108f9034609e860500aa034429ac615104d034630788cb01a21c5438f8dc30a69034602a860f1196606c30988a30b8618148ff8d710cee059c13688c9080600cc017847d0dda034438e48c992722872302c60f119604f43028bc30e2a1c746e184c9098e111c8cb88c3113e28b446486872172) (ReplayFast.packedGroup 6 0x36661e48a31052a0e2c22b88d49a7b1ecc5148a2b1b9628b2641c1850c22331459f84bf20c2320caa94cc58a9a19d438b4c838c22061419e8319063607640e897232932512439b84690916153422c84fd0e2d2dc632b95cc849f288451195130ec2497c6378e2521be093a14ac0490c2212fc518829514660cf40c28c830d3e34f45168f3b10ea331c21648758c963312028c18528ba01fc8628875078a057c5b8942d0152014269ecc830d3e0a54a7e4c83809218440c2801b067a1c743ab854d167e220a14ac0490c2212fc518818500360cf400e82950f3a4d6c38c854d167e431470f479d867a061405983f5085a0e2c59f854d07be192c46a4295830a36f43ab40499a1a28848ed843505d2287416d8049052a289c80b85e71c5e156ca898a250bfe369c82986eb803a1a7c7e08a32852b01246868a21067a02ac0c28611052a154c3ab8f3b19064ccc2c28a250ec200f214ac611030a006c0248e311c720cf45168e27079e1ee4514880b1b3228cc14a88310dd63c141548d3d08511bae4059112852b28b400d83cf0f7228a440591db091a0bac45188a9114e0cf43ce81f928ee0a542148b3f0e4a20d43f584690996342a25ed1db091a006c1e7818505d6228c453833d097a1e740fc9477230512f63088185067a2b9c25e82a521a112f6308818500360cf401a86eb02c24c6c25e871c9b33228c88c8d990c4e2b9c01a4e278c2223346868a21067a28ac7138a292aa658b4391801d210e289414587610cae59e2713ce27030a476c453801b067a11b43b7830b1625389e7138b3f23fe15341ef4e27830a006c19e8e2280933434510801b067a28c41e48049144e0614a518e269a1b476c454860b1a1901263778e311462006c71c82e9143a0b6c45485811c5a28cc71e83cf0f721efc5148725113a156ca898049144938f688791db086a0b6c515885125a224ec4ce872b113a15642af84852d0938e63cf87ab079e28aa718c01b13d138be330858d0e8a414c46888d509ea09947bd4e2d803a0cf41e4844d11c25be40bf83c71625389e4708e23886609cc7cd4e21a3b622a4686c07f1a19387e6158f9a918f11b44538ad7163d16162a9935b19063b1225fc18500360cf42c288c684c71844131855326b60b2499940cd88da1cdc3dc848d18be12fc06684c29c174e54630831e9c133d6438e4df3ae1600d266cd1db19b137c616887c11cd5374e3c287989b971cd41e78ffb306252626e1c4930f8e43a456e409b8f8e124c2ff809a9b8322d41d982e921b6540c73e4d678eda1dc445387390e6e20a403a831e9acb0cec4bf87cd03ae2cfc40d8e089ab33e8c0ea8d72978f01fc95c85f3002e0d040bd91db16e2036a349c7390e6e1a4a4f0c7b90e6a22dc2498bc70f3212fc622819f0a5651244f0435f86be23ca14bc7bf188e0a5c20e4d218bf64d6a65bce95141d2fa60178402976f1f649124b9d846e08e40f993c69673109484d45c39672170a5a3c80b151d2ca63348e9a959b40dc00a4a81916615e2530d4490b8b124c2e24a4f8be211e42b98e3693af030c2d6847b08e642eca5049bf9b962c924dcc7d90aa635640598cd318fa0b4442c803502fa357c8ff871a8af344b46ad88590af126de2b98ac28fd30b443f4497f8fa6075c18c88a729c5240663e9033103e2dba3f4c34726dd1f9e1dc88a325c61d1e78e88e08cdb1f4c9da45f38cda17ca351c7cd17b519b696781c911fd187e23f91488be701fc96781d3285916167f08f3a894f1a94747442196623ac21b7c6cf27290da65c682b6867321cc5658acc85e7458437e4263867a5cea0ddca990bce29ba0cec33b17e505469e88b288293052432e865b1259052646a88d1074e205449641458596009a089c60311422eda075c0271fba2ed2036c829103a59a201fc6031e7500060a88a3300da080401f9271000101b6075839900da235417a93a91d0e431c0a28900807f03ac1cc89b900da235487c87f720120b741ac82010002199c0898df10cba0dac1978329149e274452b8a4b14a21a8c3038c87037657ea000d0f90732235427b803f04c60b7448d894f000103ae4dc806d21f20e6446a84f7007e098c16e8a5907c258c4a8781930226246c63b89b70fce227479785f3040219b2036c06d029200fc1cc90f911aa03ac0ce9631032617cc10087e7007e43e41cc88d509ee098c63b815105ba0bd4210889d021a3cbc5a3419d807e43e41cc88d509ee098c0a4806d01d6246c4bf8943137202ac20382dd033a1d1c19c8301113a1614bba40eb93720e6446682dd05ea0d640858667022637c454a836b064606141ed94d080db101c1cc82dd11aa402c0758667022637c41b583db00d903ae87c839911aa13dc01f826305ba246c4a784a7218e0804000c2f30be600040c9836906de0fa407545f3807e43e4131839911aa13dc7d544a7807e43e41cc88d509ee098c63b900b02920b7417a86ef030a05143a385f3113a3a145ce83db2c62543c0c9861f1e5e3e720ddccb7137d052601f900913720e6416e84a7155a277c0dd90f911aa0bcc197910d1be641a413184f7123624a40a48f9c894f298425390c704021fa4179839911aa431c10090f909ee00fc13182dd13ae2a041978df320d2246c4948149929e256c64381488fd329844dc84a7218e0e6446a90f90fee00fc0d986190d46)))) (q (q (q (ReplayFast.packedGroup 6 0x20b6b5187690992317c4164e4393664cda71ec4b1160138e617491108b7f00cc017813a817b00743f38ed3070216fc05e4e3182f64d2c06b485f9166217c9644e2fa5ae16b262cc52318ed31367568d2b16c61efc42a8c4c872331641c84e2d90420e42713c69f0c8a3a02711c533272d149e0b0933a898b11e426284c90a4e493c85f8c229c431fe452944538fa61a442294d598fa632b4527845392fa3562116c5f108a61dec1168e429b4b23fc2d646df9b4a23fa07ac6df01e9387e2b690249be70bac39e88aa9bd3003c2d4413d80fe04f4a1588fe9b2f29d46cb8a4c950f2a1c53c4dcb8ada3caa6ded4d52ed5367e2398b009b371a5c09d80352ab23aca6ccc5af0b5635ccbaa88fe9a8301fc1a093cd245d34f639d8d0a863b01fc1a081d706392a2e23d8a8a844f11e42858503044e3e8a67ac021029a09bc59d4ce981020f74bc88026998b2294a0b88fe9987075c3e98fa2995b11e48134c838fae1dba621c68f1f1d09d66b9827518571f2c7d14c0d91be23843478b6e9803057c6304bf9951e276c7198cc2979b0dd44984b1d8f4e2c7441d925511dd2c765f587a715ae2da40a58ad51076394cc3988d311a2047c12c84e915f12b5e41d8b8d10e52ad62b98f469517206c3b84a89838e0b2c11849a183920672499c9db0bca29d2491cab5154652cc55548c78c1616ba1ecc00d005e15bc9e8824d1fc616b487684d927ee04c49ff83d881f7616c07d48bb9012201c63b48b1952a29eca7486a1003a2a22457ce85145d1f9e1f987e6915b228c60081d7105256cc6cd871a9107344406847e38d3e47b23cec8a11fba367c01346eb84ee485a35bca510d6e293234bc697146200a451688b11db222b4519803914463d4c51246978d2e1f8c3758a2d057e1a5a375c697119a3b644568a3310d61f8cb1646979db222c44568a33115e022c5128a230d6a2e922e9cfdd1ca22fe22c2cfdd087915ee4998389097f056c7db44bd948a28e464a8a3689670074309444d8e761cf404f441ba43e557a1e3c33b12fd0f160c285ff0b0a3cea14ac7ab15490a4e2e58df284c717fc6068493134247eca5b424f87923e6c7118d40841b0a4c73a41fbaa3629e20dbc9ab05e501467128d7919d101264f887b314f1004e024801b067a101c4f48013146207ec0db861100a223541c5820d049e007451982630d3e1b0c47788f31c4a288ca898761052a3e5c1afd0df1805098e127801d146606dc308801314620cf40fd804900a223541c5820d1442234400d89e905ea101c1318757145a320c4088a230ec20a5488293de852b23541ce8a2111a209941c58a232a261d848848c6f2046437c02c8ee315f20c844788ad503662f32131c1b7049e18440c28cc5002628c402888d50716083451088bb05b6476c6d382632a261d8446387451451093e512824f036e18440098a3100a223541c5820d1442156c17a84070d3e1e74311862514660d7c34b424f836e18440098a31067a014446a838b041a061400d824f18564d6c2a98f9a849f43fc0db420d9c424312028c1b70c2206140098a31067a192c1068a250cae288403f8e2100a233d42d784b3181d08360db8611030a192c79d8013146207ec00d89e9003a44ac5198a210cd619a410686c31b4e320a106c611030a3cec51680ab1446093c35e86bf0d3e303c29d8ecf15aa413457c41b7802628c451381b70c96194422b922f040715bc51241b7944e004c51888d5071606dc16d82e923b6343450e843514420e742f38e2f0ab6544c51285ff0dd6369a0fdc01b13d21e7c3d587b11a7906de513833d002628c48628a2108ae5b845138a210156179c01e8a2519221fdc45d81fb1515004e1e4833d002628940db8c2f218a016451081e5144e184425f41e58ab619345ad41b78026006c68681e5036e289a0f2ca251a1a28842ad82db0792059ca5184bd2c5506de1e4833d0dde1134470817f078e388a009c3c9003627a402480ab117600746568c431466289c51687b30406229c45482db11460ba48ed8d0d143a288471e83cf091a2b5c514910f18ae440c49a8ad512461c94009889d2a2611142ff8da70ba606dc7cf81e50419080e1e4820284fb179c5104049880e012414a8a2704fa182c2ff8a211b32288c212841b144a007451982451462080e2bd820284fb0a54024801b067a0f14862827d083628944418c431176289c0fd8a210bce28c422b8c910fee2a2e18d80590b2a116c73892191515220e19e88828af70cf4617831900f606cc6e5857a883701248628a210ab60a54513864d0bce012419e80ab007a163c5188059185d09f614a8a2700920f148628a210bce0cf40bf827d146230bc02c841b145a2f6462188e9144a192c2ad858e8837012419e827d146230bc02c8295144e0f148628a210bce106c76f8a24883738c402483c5067a09f45188319036630bc062817f003a28cc6de8b1d1456372c5148bd708363e926e5c97d1bd12c766de833d1dee2c740d9857a9b7b06cc45d8ad70af74ab4514427d82f2059414a8a2700920f148628a210bce02ac80b86fd084a09f45168049218a0a54513911d144109f62f386fd0e06145429d88bb10d600f4512801d03f628cc3588c9111aa4a441328543135226ac4988af904fa046c01a8595091e4bb21e2c295144e0e2c1e483c5146236642bd8b651449) (ReplayFast.packedGroup 6 0x18ec50f460d8162288414d8a3100523b6c0f3808b144a3bcc2ad86131bb90d365148a21053628c401480b101163b6c7798a250ab6079c34b85fd043651ec1a68a1f177a37721a6c32513d2288414d8a310052362451640b19f22465c212860d003a02c450f834d0c77289c0f389cd1de6335a058c60d003a020c0f3907914423bcc0588ddc8c1b28cc306886b084a2312306ca2d005228c414d834da0f22882192c69717020c921a5c86b01e50c96192869706961b5c501434b94420c945c58a1f170a288c1a58a2703ce27346398ef30c76602c50e434b9db60c9414d8a210f8a1a5c83d4325864a1a5c5c0432583ce2734510808b0536289476d855b144e3bcc192834598e2280a192c7db0d2e32ca155c539144d079e0f3860d0d2e2c6c60888c313d2280c3ea82ab1a69079e34b81e7180d082e58c8a2483cf1a5c0f382ab1451079e510829b146200a4516834d13d21ebc1a28a03037e0d2c50f83231ee628ac39181e70ea2118c23083250f422bc20f3c1bf03ce082a01cc0391461356e4148c849a6b28a47a58a2c908f289c3288ef487330154513801d144a0a6c5108399145109fe729884709a209fa1ccd2b30731337e6bc86fb11a223547e084f127bd32163058e9498d74fbc8f745cb916a172c6ad8e169883124c1254bd380063dea09fc40f027e10525e4c8111d552f06b80948496e31a8470e471d8aa6180ca9b80b322621c74167817d225e00d25b5c5ad00b2310246cc7cb08f2180c2a988010992075400c485992fa01f46cc48018f9611e430185531fba26dc60a47c9955236fc54847c3865e234c64f8e03075221344258835095a32ba3dbc07b2e022cea307c4cd0caa188a302c3471c3118063d1924d22aa2d0a2e1cba513f115ee34f88f2895b199469a4439a19a1ae44984363801637aa1a4c6b517463b64312833f929603a214dc5810536015451986970c1e0cfc3e4834906c628942568fd50b850d8e14d860f067e1a5c3e48b70867f0a6c34b90e3119a160414d80550c1e0d8c19f8a1d146610e42bd8a071faa346a2bdc581067e1eda21cc8cd0b020a6c02a860f06c60cfc5e48bd30af50cfe14d85810c760cfc21c457b80aa465c9a44439944a28b46358a2886c71a5c5b58604867f1a5c871429b887228b42bd83631dbe17f4bbf8a1f144e198446a8a271dbe007451285391dbe1f0c1b184390af60cfc34f8393143a17f46d3869707164e4c51485fd0d2e2dacc0085770f9e00647dc848f006a0a6c04f8f6e867f289c330833f19ae216219fc9cd144e3b7c00e8a250a7223641b1857b0c02200476f833f08721f0c34b90e5119a5f7a46cc3630d2e600242cc36310023b7c19f8a1e900315ec1b18edf100217f4bbf4801943a3b7c00e8a2526d6287a2bdc801144e15ecbf6480186c63b7c5e08a27003a289421c8a2d0f9e178e29c8a288af70d8c76f833f05d2109400e8a250ab6289c33085810d2e60fcc0087cf0bc6163c2c6805908b62004330857a90030064908939e8af716042f186fb0dfe14ec642900688730d8c3e18edf0d2e60f4c1487d519be00645e0880105d221646ad84391c0e058490d83bb0af6153cc2b824d0a12003472f84c290030d8c76f87d51782200221cc6971ab621643ea8e5b1f6e1524a23436386c63cc421c45dba52a23421b1c36314523b7c00e8a25144e0e6629c8a2c86c7280c21c8edf144e19841b18a1d0732236221ccedf003a289451384250bb6288c50185390871176e7818f6d1dbd10e62ed855b0cc249c42c691331576188c21c8f7a9e07280c4e68edf003a28947998a269e03116c96e403b8076043c0744efd80ce00f277bc7f71b7d3b7e51387c3146616040458ede9deb280c76ecc6d143d1f0e3e18a27307e1cd47988edc9dd739c46df4edf91f628923dbc7b714391f7e3ef88ee92ff25fc68e8477167d3b7692e8a2295df0e74771423d913a1fac3f682e309a2133411e8aee9db728c40148a2d0c1e1a5c46187db1db627a4307869711861f3c514860f0d2e2ef480a4edb80aa1a5c30788c30fb61f3c5198029143e28b4514976513d13b668668e2515a936d67d38c7697732efc6da4883a1ce1d42349c69318450d2634b8bb90692220a14dc2e90d2e1ce40e895332d42242a07ec29b01f93b4e835842c8aef1cdc2bb88b52da10bae17592649d9b206cc104a87950e2a4a760c7fb1e052bc60308af090b31a5c42c4d9b8ff62a4a42cc90712060fec42c8d9a861b0fdc1864bcda7a60a04b5b8465179a262a65ac16b060d2cde03e8b5e960f34ac45b84930db23c4a3cec3c91dea239a1e9c687026209e40138b070a0a1c540aa85090b4a15c447f879d07a651045f192d687a71c540aa8131004e0f7c03f80c507a632d41fc8b371cbd3ace5518b0515613ab66cc8059114a16643b7851d11cd3a6e3478d730cfa4fdc9f485b49d2b11e4a588e93914a1a4a0c4c739031139fe45285a89cf71f642a784c896bf0d1c5af48f9802e0d047d888f894e329f453a8a79083214e453841578922152426340dd829e055c06e4b0f87460c1c84b80590ea2116c587427f9066394cc398f5504fe21ca73ace7b061e04ec0aa80dc9cd71e8c53a4e65874a4a4c4694e518c9656526e0cd77203512fe3df8853052e511a0c3c187213d0cfe19f80550d2e2e0c86d8dc1097e4062722c84115a9)) (q (ReplayFast.packedGroup 6 0x3bccaca41258366084c67e847f018a049453d8a6b1162401a092c125196e31e435b40c5818a28e2092c4bd0b6e282c63c8a4c82131ee439a88b31312240a031ca03143e0e3403140c5897a28f43508a3a80c7583ca928063145d0216062839908f234743dc8735010a308c3058609188a06cc60b8bdf0fee04249dc8ab500b23f6c092818900ee2c04038818b07060e2c4698ab3196a28620c5c7b90e6a02146118479018a347460b8bdf02124ee455a8399031201dc092982b29161c145198f2b0c163f6c7138cc6831304943dc8735010a308c3058479018a34745ef8c1702124ee455a8fdb073231142468d0b253a06240c581a1042a35d429883851a1223d2092c125018a11e468e83990f721cd45ef8c1702124ee455a92f5010a308c3058fdb29161fdc45588b32412062c03b8027305601c49c689b11461062e06287b908f231142468189042a1e5a092c0c508f234741cc87b90e6a2f7c60b810927722ad497a812482a310b410f842e824b1ee439a80851846182c23c80c51a3a2f7c60b810927722ad47ed839929161fdc0928027305601c49c6818a824b03143dc873517be11e460b81092772556c0d088e2821303141cc84791a3a1ee439a80852916305c5ef87f7103220a40d081511146084408481250706062e0c58a30824b04a40928ab4831709442cc41098f721cd45ef881902a222cc042948b018a20a423c8d1d07323cac60b87f7130e062c55a8e4700ee04241ec835b146108463dc873517be20640a888b3114620a42e380c5073211e468e80851846182c60b8c450fee18f455a8077091a342c108911b09be05840c54211aa46478c31d41518f721cd45ef80c51052021461184791032171c1cc860b29163cac60b8c450fee47ac30685970922123425284051b4601dc0448151156a192c097821110a61b8c0b183db1d91084631982111125183606287b908f2311439a8bdf10fa33f443f8e108b2f2cc49fd41a1826247fc55a40c58f721cd40428c230c1618242ec948b1e5611e462281b317be1fdc06288190b8e20a42cb81d10342067c0d18c290c1a18ee31a85ad23fe42ba31acfdb0c2a0e1a309c69f1d024f440c5460d821a55ccb3286128b2f1ee439a8bdf018a20a440c80850fee11e478680810c7a16b22b7cb310c6503c680e824c818b1ee439a8085184618245ef80c512fa11e460b8d730b5a02044578c450366280c9f9960f0c19031607880c483130214a4584790f721cd45ef80991a161494c0840f18f7211e462281d1010a305c39a8bdf2772556c2d6982b1a16003a062c7b90e6a0214611860b08f2305c5ef8f0d2772556c717408588f2305c3dc873517be031407881890c061ee439a8479188a15cc04288a1182e41bc3cc85d908fe15bc2ab93eb1d8e289a078c0c5114215cc23c8c170f723114042906f1af626cc2b688ff115206cc39a8bdf0fee2064414907918524ba42cb85af0bb2180c3059011021a184c0788635070d184e5228a49140a291c51c89cf0f8628f22cbc8a90fee192c7ee91ff025204341c388d1148d06269dc85ae818b22842b98479182e1ee4622808520de4b2439a8bdf0b2e031423c882910fe01f460a40c58b2e22842b984790f72311404289b3115206cc39a8bdf018a216483c8fdb115e06241c4960f1406183602c8302818b165c2b987b908f2311404289b30ade22a4450873517be1fdc062882d0032032c81081890c19031630980550189184e2b988a10f7202142cb856f11fe22a40c48613018b165c450857308f2305c3dc8c45010a41bc9648d7b0ada15bc47f873517be219caad8b1f131a4b5c29a80c518cd184e3dc8479188a26cc60b906f0e6a2f7c3fb885f2ab62c7c96b8c5f0992031430680b318cd1836518859991a60e2c1c089b08313165c2cc80590ae611e460b87b9188a021483792c91af622bc47f81b30e6a2f7c3fb8989183a0a9430684c90032216403e818910ce0fdc1fd951714b62864523838d060d18360a98c5f10fe1c642aa45fd8676608a1ccc7391cd1072e0e587bb26890d3647f8de8868b005c119837b03e600d40398e30864b3dac7b88c0280a33dac028431d8e6a3c3c18e9420857f0b442158b75244a054c598429b8bb2180c2f8820b884a289c1058083945a00740418a23144a0a6c6ec8a30853728b40148a2f003a2894a47847f22ee160414d889d057e28a4a3d92ad0f52065458284372d6e2f3448742bf8e2224dcb07429b8e421c943958a29145611e4773893711661ee43b696a3277225f43cc906f199a2ad2105c01d01060a6c518820b113a1c84392938914510a6e5138a23005228bc00e8a25084a020c068c6510c461334068423d913a0b9411e421ba80a02ca105cbf72c1e079e6358c6481a319446df87e5022d022e6cf8792807322cc3194029807228cc0148a3101a20e62014c32513d203445148029145a022c50f821b28f63622045c0b11456022c34b860900520344514832513d22ef4a3d8c04807302c40f38a31005228b476d8a2711d6082c01c81e781a2022c0588a2b119a0afcb1640d19a22022e1928a21053628c4014834d01a202c41928a21053628c42fe8a1f0052079c4e68edb144e022c7798a250ab6350c1a245fd869a288414d8edb0162022c34b87cf118617f4212863a869b288414d8edb0162022c1a684250c1a) (ReplayFast.packedGroup 6 0x6b25fec2792f912fa6a1e89bc81d7180c075463f8f9a18fa3e7c0c30f9d13b62768dd08c1f156c3074be58f462d0a262c08509892f1e3088bc6921f10dc4874bcd9df22fa2546c50315191e1639e8784846b1f4c11a40538f8e014a1bdc7c706f52ef601290b48e5b47c43964b378c162cda0abc7bf02ad07c601781f0971715b460f477b8be21dea24cc8a10931144639a851096a30f245a84b59a3fe2d62344c60b0d112e163dc8c3c970321547574b4d8fa6600a584c33b161102663dc80989267181c664437d8e720df2160c025058111c62b6847083130d040c4403990a600e2373c93312810bbe17786e6809301244d847618ec2240a221c73d0885222645b888896573d044814ae5991e272a4c3ce83130d069e39a81a692ff3d0c4bf4a1795ca285a10ec21d13ad2c7e9fc89bc963757fc4de4b13a7c626f257ece3312812b16562898695973a144fe4ab988da3fa2559c4830e562e945aa86bf0b663ae460146458c8a2892324c64914492ab66288714953f321423c860b0ae638dc4144a958f4e1de2542cdeb15f900a60149604915f00a44574637805218da491c029124522c601488b0950700a4b254045805201122f4c0290bd10136014804c94f700a4a784a6b8052591a52cc0292cbd291601493ec947700a4a5c4a2f805238a21abc02906ad27f601489fc942f00a454a49d78052296230bc0290c2d0d560148354939700a455649bd80522aca4d8c02914f526360148ab8930f00a4535497f8052285a45cc029117125060148a9e8fbb00a43ee493d968a3894498404180821892493c7d9002e18449154925805250845174903805228ba416ce71105923e62a684c291eb17ac2c6858f00ca435246dc7f714ba2aac55b8a0117b2573c55848c58776091c7af48c38c161312460c0c311c521febf38a7490cf3b4c2184327864e23a23bec77d06e5217e8ed8da7091630045a6422384462c4a42dd7570efd2166525864d14a120f629b852b0e2d20b66df88d3141e0e8c52841b5836a244240fc3dd0f9d1fc619490f6830f20e4c17413f856a1e9c8b18415027e05b473b81868f9f16b44eb847b0ece5c92338c7a7107a4da22dbc6fb0b6e144c81a457d87460ca463688d30cce19944048fd115f22d141f187ce89d342f417084e8873f1e8c391832927b618040e082e111da1d44488843717a902be2a186fb0afa19c204bc0af1e7e025c1cf93c4881b3994498840d1af23f7c63b440dae2e4a44bc2436d975e406a12ac3e123ae10344a58af904aa0db23f3c3e123ba3c423afc3dd0ebe5a62238c5f11f410c2e45391db061611c2107c7b3041d13ee27d8ad48e93225c3a4859080d724a486a894100d51f9603f95548df31cf437c438f856a17b40b79043137a0e2c1c7887b0e061fdc6e24465ad6e11923edc45b16491f560d98c2a8f9f1f143578ad48f8b249c477477d8c4e39f21b9c62711660dca396c3b907e61f9c48389051f6e3d644408dce8d231de43be872d090902f65c383b907e64b8c4708d730d1e1a4413680bc8f873f2c63b47af9e2a41b23c9c28d18050d4e1a98dea8f1f0ea440988da8f0f20f4649474b8a7e407a382c3b305d20c7c18d833b03b90f664049044852722d41498e7d10b64782149c8b523ca0a4a11fc23f07b11b9e3488e9a8dc75d047f546d7a2de104a351d64f00d21d2c2274697a0360e947de463da32218ee6378dc08c6739c492d460d8bba44246fe859109e6118463b891505c22eb2304c5530bee2f922ccd21b08f61dbc0e883171b49165e3e98c20897f154c25f434d91fe519c1a645658aa61f2c44944ef938a3272274c565113912f63d087a71e961fe458287eb10e63b2c14089cb2251129643f8881103e2f645b7868d165511be16886a288a3154c3e5888a88971eaca54872b109e2d548b58ba4880b437c7d38ad511de23c414483d98fda1fc439884e90a3624920a2cb6f1d7a10ac0c1814487ab15345b743778a96154401a8b3f2e160fd4164967086df2ff4261435b85a20cec21542d7867625fa128cb4917c609dc62842159a562d8c1b7843c842323fc237834c8203315c49881008037006c0d0c60b11f235020c4c1d7178238aa092c3410fa61e1a08dc4ef03d1042608d83ac819b1cbc48a40c59f2e2b2a00ecaab003a2a12058ca83003a2a8a035c5912c9e01aa031cba3204625c202ac0850f721cd400e88b31312042442992e702ba0fdc1fd812500aa2b3c0eb90a10dce11dc23691db1156012c18f90bb04f2556c1ea4055810a1cd445987b913120424973815d024a0fec1fb885d10a60f6c066806300aa583c5178a211406273450f893d1439018e0588085003a23040c4847f00c603120c4c0850c2e1ee4c278d09042a311422d8a211406417c4e641258886035e24994490bad03363dc873502124b9c1fd83f702a6057442e8853019a035c0928188831729b46368a4a824b22cc00b83fb0e6a033c0e592f51155035e45997f910a61ee439a92e707ee00744c4815d02a6005c06b808501362ae4475828b07f62174152931b309e04943c7837705ae1daa06bc0850f721cd4bee86110a6a035c09990570d35033600b809b003a02143dc857f0312012c2258451013203347f486110aa90626475808501360a2c45997f9002e00743dc80d501ae17643088125188a116c5178a231442))) (q (q (ReplayFast.packedGroup 6 0xe1c3e489f309362ada3e4c7c9155e28546a99084893717043398085044e27cc24d8a7c8b83021411387c90f7a11e42e049f38c963f742cb89cb8fee2342458c9cb146626c44588beb0d6a19ca4dec085044e1f24349816a91871f243de8085044e11e430185c18b82165c51986131d1d170632587f70b8122c64e588b117d5170651988d10b811f263e9857308f2330c56788a707ba16b42ce94508f7b28c42b9829b2b525bec56146938fa6021400b88c286631f4c2b9847912060a6c349963e844f1f4c6e5847107ba0e6439b85f10cda15ccaaf85d10d3e0cc474789030f7a4c5428e85f10fa6372c23c8e932c7e089a28ecabf1561089e2b985f10cda0e6423887d31b961cdcaaf85d11666123c6ac84791d26409c02c8a4f165e4d4c5bc8e7d0d3239bc162850b044e1dc428e84288f7b35643e98dcb0e4211c42f883990cda1cdc599847f0ae6557c2e8869f1d1e28b43de94ab155600745bc87fb0f911ef64de8aa913e652ac55743318ae617c4336839908e21f4c6e587372abe174434f8e8f1ab217c41cc84710fa6372c39b955f008e11e474983dd114e409c02c8a4f06622de451943318fa628cc5978a030d3200942858d61124a1ef43b8960f1de1081e015872b0a3e146c651877f0fea42940cc839307c207b41988207081d33f660a864297ff2ffc67e486f90de52226e2c02500421a6a6e0ce25107d369e006873b092e512422c4da58cea19e40134c13826a1ed46c08ecd1825152e0be8b308a6f152c29b888a9b4701bc228489185920a7c4484d9f820a011a6c3c6750cf2436470a88952e061c4a6bdc6c902fa524a6bcc54b0d8a1c6a65ac73119690b0e33b898084cf099c16184029abb5b1c01a4d178aa6345a5edc7cd05a205f45ed8ec29ab720c42284cfd8f9660c42a99856996b1ccc5784c5f8f9a33f243ec45b0ec51f5e47384a98fae16b20fcc31b063e075c1ab4039834e1cd445987b51b0200e4429876903a207e443e905d09512af639a87b5157a1da2135c26b16021ee460347df960200d4974901d196912763ef889c83eb1eec39a885703ea0b1c3cb888f093a1da21c2c7cd112a43ec44682a5053e0e141c080f9114e317c31f46318c6230544738737270a4fda6a1c2cd029935069f988e10d024fda69ad7031c85344639c8d5c9a1708ec71c4cbd851232f2239c73708e61da2649c4e319263d5a680d17916a933f60eb8bff0ebe1dc2632c68318c9333618d83190d5b5fd462043438ada17c423c9027045638dc0618343004a1a621a9d4490ba21ab41a94cc98e6a1ee445b8a611d62124c6e94cb5982a0e22659c57504d5324e11d93f70701323e5d1893c98e7150c37d4c718d4a337a635d75f05d5319e2658640987b23c44268c3c98cb1a040134c419b0e3d7a61ecb45175e2b52593c02f1b0a2f323d2cad512f61c945938c81000a10fc651877f0f4a48a2462c575116e26041748df311561a0c340873b004e30545de88c51e721b545fa4c3b8f7e098a553c8b70aea22ac39d8df31bd659f479c864315061a0c34090bb154e009a36ac6d90daa00d2614c8e111be1a045b746638cc630ea083c15b020d3096320960d0c8d30867a28d4f29ae190a5dac60b17692b1e39e95f0937f48d44adc5bf0c85251e7908928920f2f1462048d991b2134431148d9913a3a7c17180e2903b388452b46b3a8da29e22dccd3f14d1086e459821b120d0dd63dc8735137d02562b0895712b624c435985b9201e0dd2020c5130ac2121c4ce894700820252314c64f158d0d9e44d88990fe60d9c31441eb890a26644ce891103d624ea400c8010d12356a400c8d91002207461542759032343c13a8e90958f194c8e5474782d642744574339917a0ce22b7c2db2c1e0ee43a344f1864643cc0b540d18ac203421bdcac712050d165e2856e83c321cc2788878815329344eb85d9043a58f42f280850aa6274466d80170e5a132423a81c71fba009c0c089330e2e057c7c180a9058e07841bd41c799b6124400b8553172a0b341a28277038e223c0398e311661307e0fa84e6983b060433c871686d329349ee8a4a857b0da415e4759a9461d6215fc7c1057d0f4e1e9940c848b1aac1224c179132422237fca2f0dfd2c7e58f954a90bf17c442f431d8f760c72113c7d3044d2c5e3438b16835b00840d64bfd80422ff25e3c0251a011f3e4e287ce963b1fec58e472d978e006a060c8a301811bb6149872c8c33186437646998c321a62374c6190dd11a6e30c869a8d2b186434a40098c320022512c6191d4d041630c81048aff18642bf44df8c32137a270c61909c1041e30c81068c8f191c51246418c822892321c64314493056af48a2481ef03dc51244db89b6289233dc67b144919fe33f8a248d071a0c51246318c62289207cc0f9144903fe07f8a248cfb19f451244d989b22892340c68114491b6636c8a248d931b2451246c58d8a2892361c6c3144919e633c8a248cef19dc51246758cea2892339c67314491b5636a8a2489af135c5124c11a40628922bac5751449301e39d88b7001a125c60c478d86821e32602c8cd2b312fe62ff9858857f0cec15f43d387a62bca583cbf9128111262248e6295df2494b31485f9a1a217a4dbc39b15dd089e11389b6901f2c1c78342638136098a2b8c57118490ca6194880e980317ac81541ad826a) (ReplayFast.packedGroup 6 0x58f40838a271466288c3e3801706462884a898023044e2ec20cfc903020e05ac0058a27017e28cc457801700520c8c59b8a210bce05a40cf87c70136288ca898b3900462ec423f82278986023422d8adb1b91067e05f890302d6002c5138029115e2cdc0838a2d146628a400b83231456554c58c883b17ae1a0c23f96770bfe15d406f8dcd0c8e31a498584c082d3240c0b58029115e041c51680bf1466005c19187d316a6067c51581690f4e20ec15488790a76089c51185ff05b24d5c2634227920605ac0058a27020e28b405f87bd1465067e481816b115e041c516800b144e02fc519809b033d088e3d3883b10e5067e6508a22820f240c0b5800b115e041c54f8029033e20643fb9738833f057c6bf4107805222bc481816b06461f643f4801705a208e40cf93c730c2041a0afc7e90fb20b44151816910aa014a08dc7d905a200cc2a490e102d1041e3f4801705a21f6411c819f184e10cc5db97c102f22cc205fc90302d622bc00b8029064602fc16887d90fd20c3461a823925e637945e2819f244a258c40c9860817f2cbc481816b0016289c4578a03145a02fc51881070bce288419885e2820f240c0b5800b144e2cbc05f8a310ca200a408d817f145a22bc5018cfb14522d3419880271442138c2ad865119f61e3c938858d003e2f4c4ca800108ce163c00286f2817f00a4481816b023605fc0b28a2d0016289c59788af002e280c19180bf14522cac0838a210c1651ec0af82231cea056c3e38a2a84472e2c62182c507ea44020afcb2f144e240c1b9815d9456056e95693d3037207040a2c28104fd041e59789030052179c32686fd16e21a7c06a8373145502fe0bf8b2f002e2d343e9906d046a25f401380711a22140c26484c31b9e227c45288a70e6e032405f8c53020e015a08dc9030016289c597811b00b205140f28a20828b0514481800b165e22bc01483230c160b64046815b2c7a288c2128e8882b72e2c62182c507ea2dbc2144145965e002c513811b145a22bc5018a310ca2051419886a8828b289c5978a310ca201644818a210ab62d6a08dc00b144e240c45783231c1e37242ff808d258a288a005c8af002e240c0148323030a184408d815b01be002c2a6814509e210b4165813127fe0f5a0adc16b0236002c4578029030a0c8c0ad82c50861056e00b8611186606140ad815f1d8a48c20adc61126b505066b8871e8017184419188af002e00a40c280df1866057491881410446130400586cb1d8a2f1416294a702b5088e4578029064615342a38035058a2f140adc237045e1854111400b8c22005c60784c7098204cc2d187d3001631220a0c8af002e18441918029030a30cc0ae9231091e172401a8bc5058a4ecc11b411b82d622bc01487470eae336c29387e881ab1c8c0b58a230bfe22bc00b8a030646179c3d08f8d01aa046c381853b0a2a14fc0a0806905fa609c00f875110da2674230848517a905062c785950ab6116c59784c11e5a28ca08dc5e702d60c8c0b2814101be01642c7855d0ab62cbc5198f7103d62f5a06ac5e70dfa059406f80590b1e156c92f8b4a809703e43234023944222bc0b586ef00520c8c29d930b023600c40bc85550046140c00b822702be056c06a92bb0016012c9938646844f28840b585e10b620cb4a5a82ac8237089c2948a210a761bbc985811b115e05ac2f08017065b28841919327165e28cc35591a90e02192c0b288870c89089e510853b0dde4c2c08d88af02d600a419185b10aaa00d409d80250a06005c162822724fa12ec06d8dcd055b4c9c32242278dde00a44578035058a05ac00b85550a02140c2d8813b30224c2c51683230fa608dc1518bc5115e1f4c3b4889f114a242c3208a330d422faa08dc5e10b621bbc04684251ec502462b085e1236e389486f85211f2e2d5a047c5f1204e51f42498d2b0032130428185290aa9016e04280151206016c048808f14663a3c08d87c929f5023e51787f7044e2a645008ab1155629fc4f2851d11be1eac81f8cf30ffa1cac8d3867d09064b146fa86a1011d089e10c88df1bc219f2048c05b002a240c00c8407010a11e43018c55098a1acc3cf8090840b19cc1018e4c8123006408d872b2ba21ddc23f84c10a76024439587770ff621e44ff8ab7055a2aca08dcaa50ff62aa202dc01512060064203808508f2160402d86ef0c063154262879f040a2aac5528a7713f22aa410c88d3207e21c48db811b11a1081639595d10eee11fc260853b10e2024655889fb24b2112a02dc05b2afa2aaa02dd5d100b501de17a832d1595016e517872b05ea043403b8a9914022ac453f89e50ce21eac8208a95234e21cca548091040a016a03bc72b174a3954c3987eb02960a2428d8c02802b22c41cc849b08a62ad42e08e1b12fa01dc21a84790fa61db40d98acf00b2021411386930ae6327410088c3140628bc18182df05c22444490801515dd230e24d845320d922c624d84530fa611e42e08acf20da00a23dec6ab24bd170624d84530ae602141138693103e170424d845307322ad439b807712fa239c1c587d308f21dc40d98573103e01641838a028937021411385730f7a126c726890314663a3ca7d94f70f932c7454345c182d6240a24dc7d30ae6230c6118085044e1ef4458857311863e8402c8399114e1cdc02389bd0b823f742cb826d04f2)) (q (ReplayFast.packedGroup 6 0x371c07a88b50aaa217c45583d5237a1a7c3fb8277148a0c64100822d001e063c2778b0714a513be3a7874d038625744c990930c4615a42b38918890b2cbc4598b9b1be64b2c00782e907220b120a2c9f9028a27ea1c8c4df0a5e14c4bfe41ff811e2bcc517820a811f023c03f8d0d03fe1f9495e88c1247e0e4433e8435144e2dfc519443587b6488c3b24391811e343495e807f03fe23043f2923f290648bc1018a3310c210a2047c08f1182238c6b986df072217c42d5846b085b476c25d439191c6023c0ff867d01861212177d1b711de1a9453942698c8e3d1432141ff8d0e180c277834d0b5216bca03847529464aa2047c39103fe238c33e85a3011e09a4519842d17363132134cc630b4619f40408c43004e17c42b682e905de09a46de8a45001e1f64245877b0a92137c01a84591c0e227c68f408f9466023c13fc2191b66289a047c5f10ada124c0478b9b0f8e09fa216c4352a3d0e4604081ff1886009c2f88687204e0d3423591db085a134c1c8890309de1a1c813845b1d6608543b28e5489a709242da8bcd144910b634390271886009c2f8856d0d8613c42da8641210212846a7423394e6126c37f41ff885a28bc471864b0cfa07fc5138765093610a426941ff885a238c33e854718c6167c36f868f1ae6016417482ef04d2099c6de800f148a1f6428081ff046600442814547946614a63f78a228a0728bc5774501972a0b142a484de885b10b4343860309e2020428180eb29461402281ce2d0d0e180c1a6800d23b60734522842d11ce07343b2826d2db200348ed8b9b1dfd13c61018c2518421692216c9030d0e260421691f10c060d3404084f101d6080c280c50127d5025604a81c28a031fbc51944f1801a476c01281cd049216d45e68403144a00cc10184dd2d621694320845b0d3e12e475944d3acea1bf2262c3fb020912ee18f81cd0975030e061868f1ae60bbc26244bb89760c7a262c2e92af212ee0e98a8289371a843528a7e890b1d942148a32886b1a948b44433886629348c68a56886710cc53c8fff147110ce35a8f11231a290a218c00d214604140178e011799027626d809c885b28343e7442996fe2e7c53944279b3a488a108c211004d0f7e18f831b03920d5a1ebd08119fe31821ead2fb1a0d0f3607a90a92a6639f4a3993168763030c4e287cf103e1c44040897d2e4a239c23d8c8286f701fc23a88c686c713640074331924a0cbca40872c865f0dec56489d6865b052c93a430d94a620743a642fd8062388a098c82b004e35cc2d4813111cd0b6624985f7116e215c3df855311120a9c7338499098e2a1400c41418d1e181c0c281410a0a237a165d74d06d628e2162c46b1a790af6b5b890e856f237c47182790c8235f432142ad8f9a0ec2151c7350f722f0a13fc8b71896173212fc7f30fda212c26942318fb208c211cd1db2836003a11bc8a9283623fa0e5c73d1a59021e0e5808707aa0f7a117c8431c89089e34f864081bf061430880de8237014c018811a83975cf447482cb1ae1067e10184731a2233f20afc15f176d05fe4778cbf0df505e63a687550e520984b2841718cae35e205fc2d1017e2f620b5c0170fb249f413b823882d3210c15b4107830a209c06a882b0a0a050206fc0171c1e0b640e5955f091a2ae206ec0170fa64b5206ac2cb04f25cf205fc3cd0c0902de39a8c1a813b1b143204071938601f42c240518d621abc476887904be2e346c682bc80471a9432880508017240c0b588af00520c8c00b80b7013a28ac3e3800b0046109c5ce400b920605ac00588af013a28ac04d8425144658f43e380b7020e28b451380bf1466280c1978029080e2d3439a8085144201c422b88ef0dfa5acc421884122de05c2038c3cd00e1027605b8903020e28b40b5800b144e02fc5198029107603545148db32cee05ac457801700520c8c2ff809d033e04c45af409d813a05e498d80dd0db2058a06ac773144e240c3a087232aa62dbc1dc960f017628846218226817720ec3d38777113a497c2ae85590abe147c35881ea816f240c0838a2d02d6002c05f8a33115e005c01480df02f205fc0b4809b0bfe28ac3d3883b033e28a4aa98723016e035422d877708fe02ec26040d5820e02fc481816b115e05a404d8a2d0052037c0bc817f145628cc41d819f14d502ee05d8554816f041c05f890302d622bc0b4809b0016289c516802901be05e40bf8a2b146620ec0cf8a290f4e17fc2d88017091e08bc260930b0a52173c05b93cf144247d406a85750c961902117c107017e240c0b588af02d2026c516802901be05e40bf8a2b146620ec0cf845b14d5067e3d3816b0bfe22bc00b802906461f4c11a8fe925d611fc01a82c51f9208da0b4c90302d6002c5118107145a289c05f8c3681bf240c0838a2d02d6002c05f8a33004628ac41d9677020e02fc01181692aa6067c481816b115e005c01483230bfe0b6406f822f0546409c6b9978f07b609fa151d2bb06c509fe0838a2d017e349c519422f8646240c0b588af002e17fc06f802905b2041c05f819f145a28cc11780272f1e0f6c693422f88ea11a495d8dea844f109492f4023920605ac00588af01361094511963d0052008c23f8b390b7a182c6a64023920605ac457809b0f8e041c00580170646008c30592310062613a011c0bf120605ac00588af0136) (q (ReplayFast.packedGroup 6 0x244001813f1032023c0048029031e11e4a5887cb190a30ac45288a70e720adc5b5864b08a608cc72183db173e28ca15bc471188635644d9863483cf0b7c4d2418f8122000c09f8819011e00a433e820311ce0e2c9fb847b028716b402c87d5060d024604780091436283c0488a0519520244001813f103219f410188e708f212a461540918012023c5078a1b0122050c352815dae5a23ba0a1c009000604fc04788190122284c50d820329620e3c45383c307b62d5209fc091011e00240018a330e22005410c8a0324b228f44778db30d3e0c4c15b4091810a000e0018902800f2444486813f2f05000e5148a1f028615b4048808f2c1e057400480290006280c75f8a272c561fc459785670ad2160450e838d18f2270418081b91e42001c48b896d12ee26544a1818f256e0a6c0f3418f82da2f820a1c08f00060244b078143165d057604780090122000c0ae82bd031e28a215ec0031166090e20e885317962c54483418fac1e15b40148a03165e16040c785d90666225c2b48567144e17b451687ad19ce06e4790890d12da262c0f397eb013627420f3c7ad19ce06e40e08581160a1fe422d9093030e16ac3f980591e36090a0c7d60f1d4a289c50f8a2d0f5a159c2b492ad0f522c143fc81b9030e3c84486893513161a9c232415d811e000c0488b2f2c1e28a40a1ced11445024648183c111fe2284452800303ce2cbc00493eb144e523c23f80910f3e371c569863681230f042b680092c7a023c9f58003165e079c2ab88ff144e063c1ac8a030b020af4048815d14510246a4786a1153a295c552809110c6120474c82e1121a050c3278c76857b28a4597963d145a1dcca4786a10b022c143d482bc8783000c1e08c4327ee03d42f888b503ce2cbc09884df079a2c04235848b1c790f061e0890282bb371ca3d815c87830024b1e80030782289c0f380828783002421240af94ea1eb4a37815a812305b43298b70800728cc05780090006404472e40039206023c00480af0006024472e869f0d4a34acba58a51151e28f4507833115221c8c44e8621199d024600185f1015e19f41164003811e0024057963d07820f4c21482ef2bf60cc41488003146a293416e83e9291e15847cb889d126a1c8c4cd900080070a444768f11219a28e4a4785611f2e423c001850101210f06057867d0012023c72e869f196e1adcb32864307c25d42057ca3300120d6405790111206080c47f818f0ada155c9f5963d1746389447988ef21be37bc7448ad5126a000c488899b0086121c3ba889c815f02bc519438f8be2023c33e84f1071d02be48180af09de1a941e08b7f11de0f6c4188c430972395c6268b6323fa1cec840862e878302bc00483c1144d10fe14888ed0ac237bc1968ba3126a266c00185210ee61dd49d3908f09d1000e001843f0c550f06004963d08520bbc14888ed06b2288c2b08ba3174a158404880030781140639184e88783134431540af811e19f427880af0be20e3e813838f0b5102be00483c1015e13ba278cbb509e10f0e33e808f0a024fdc1e18475176a16b47ed92d7137d140633e88e2815f0024b1e88ef106a212c50f867d0b02233449e89a9136a02bc27184f1a7ee238a277c009144d0f0633e808f11c60f049fb84750c2512c61468922892f06e47904485916e577c2e88497158e37aa219ccdd11bd0cc61988a50885b1f040f9879685971ad45268a392bda0e341f08eb90c420b2a1e9ca0b0d6a54521e8c5a508d611d47ed83d0876303e44be40739416286c8c68a1480131a1c0048af311be089c0398bd9025a00fa113c56d116a17bc36683d480e7002434388df1976180c1e985af08f211d441540098d0e0ec430380090aa61c7c0c08bd911bd002648183b10d0e089c70f902708d601cc03e8c430ada181c219822d001210b2219c02716024fdc12484d307021b0ca7c84dd0c81089e51983b1044e181c047800b193a11e4344897d1d5a280a113c3b10c0e1a1c11384330459089e11385290405089e1d886070d0e39045da85a500fa4fdc098846b11ce09dc1368b0100e62f3420184d300665ac46a7822709710ec634386030762154c84a871f025a238a1d8c9030c06023c34383b111ca3f6c216ccad204e11ac22d8c430ada3acc1e887651cae4a3472a43d1a7ee2c0409890ab11cd0ec6301808f0a8e1a1c10185a519620e3e7ed8268856f080c15b41ff997a2cd2047c08f21761a3c1bd81fe86632a641f08a3c8083403c0204255881e104412a945513c9095647988f1175e45bc14286c102de05b412a89ce83ff023c85d838b12060cc41c78b2f17ee07fc6218a2f143e289c4e68a2d02de10542128a2319d615846fa8d6d0c510e3e04783bf0eca42ec1c58903066207fc6218a27071e29748e189e4871f39745d486b71f7627521bcc8b71be508b610184f10b5107fe04790bb0d1e0f443018378818729545528a91148227e41c789dc811f023c5fb83b115e6030c03f860b1a1a006c95e81b303fe1b7c95f85ab08b618dc72c41ff9a1a01fc1bd88e7178e20aa061c1ff011e0ec45fb83df045a35cc34780c30976228c8ed846b072212c469e847f1b8e244a1c8c391165d08b61ef88e7045a16b21efc8a907be23fa116c47508d610b441541ff811e2bcc1d88bf7165e0bd42c088e30c9635cc34786df0b3e094c24281ff1d7e) (ReplayFast.packedGroup 6 0x33e519897f0e1e28545038a0f26721d3c3f691031a4e2d1404981931979032e534898703fd01ce1ac8095146658f425484d30ab6032c9f98d510c96163c1778073085212ec5c788ed1f1a01a41f28f711db20cfc74f40cb8952134c2ad8095146658f41ac80030982192c06584e909623e342c78429097601a41f28349060e033a274c3bf11c1032e2608d830a16032a269c4d309c74fcc6a0868312f9134e26086830d024fdc47080cb8982192c25480952c7a28cc00187f7019e009c13b93f700060ba418f80cb00b2163c8848d972a19130625480951466000c260898111d24fdc27197b52c7a12ec51984b1019e16ec18385592d661aac4028c8f18ed130600187f71816033a25dca331efa5852258d339196e23ba254c0951466000c5318a691942297a243c32d07da0a4425844839916218c7ad8c8c88d306fc2ad87251d4a0b7c17088630ea2113c86a44638bba104a22fc86318ed113e2ad86592f9d10c63fb8bd90e9e1d340858aec882f28dc8c98a5e812b28cc04a84310eca5752165d3751421025604a91f71466025416591f1103222fc22842cb9466105c04a84310596113a229c72514c9113e33b855311c6237c5ec812d2d061c6a165c2cb1cb910c68f88094884f03fc3648642882f528c04a44139cd628aa165c2cb14050fe68839076812b025409343e183ce3a6204acde701290f4e0a587928787104c94584108627144c28a8c9483c3078418943898ab223c486f87928337066c0f643698aea2b7213ac493054e3b146e14095812a28ca0e1c87b1a8e0acc0e14095812a105a0eec8352d15025651980950b621bbc00181dd04ea3afc6e38219078620742dc959f00520da43fc88ef11e20e247f28a9b07ca08043bc884f0d8224d4914855b1d3200140f343699b8e086475f8a9d154a0da47bb88f11e7a498c100884f07ca48a21e1c003012a077413a8359145a240c6e381ff0432371c75f83c314a62a6c43888ef16d22b5c83e896b0fda024cc0b43c384320f0c52a8a07097a156c0c743c38dde08644788fe507ca0f064388b05177e118c574427586b21bbc13a86370586240c40e85b92b3e3a1c1b48389906a1fe43fe8d271fca54ec1f28879177e2ba21b4c637153a27ec4028725037e3cf47b4875121aa01a422742c38c6e29ec1618941202a27f2161ce8703fe20d4b6d88732fd60acca9d829f9e7a030a13ac4930bee370c22187c70d9e3b1456c90eb054e2c04b3e829f22960e220eed47b000602540ee8219145a349c104c3db244608ecc398a2a83bb0efc17484891b0607748af8319012202e464484a104125ac4a2441dd8912360c1df82e9188209dc593802719ba153428482751c2628943e381dc812b000c04a80cf060e0b0c55887f915450c1ea378a788587025446680030dde033cacf80290b72207416187f9120617740c687ff0ffa46ac6378fe512e22b544989105175a01a44ac89a9060e0b7c2a0909f03890b0e48185590bba2a744028803211e420c3518c770cde1ad46e040cf86b2033c481418fa11e218c06140cf9466033c53c8a752bda282c3d6818e819f28b40678a4b14a6281c2ac8ea52e1e1eb416f81c10185033e5168a290f5a033c0ff8559050321cc15982238f5a4ab475281950185033e7e7933900521eb419485591086210479e8d77045e24d4498860d00d2018422f4095812a240a065c3bf05d2088a04ac0cb1b8e3afc17a8003019e2604161864b1ae2094c1b48a5d14de2ac4551828b14fe2afc55585dd2b2a1fe46c492ad0eee3a940ca8483050202521b4c2191bc1033e06583bf05d2000c4668d83019e2ac455188db255a06cc111d15f06320d0404840cf8fee032c6e38ebf06b2000c0678a5714a629541b4970f0446065412d80c2819f28b451182191b061fdc6e386ef019e0f6c1f283e3244609b401384e3144217742ac8871018a2ba2067c2191b8e1bbc51085dd10e221cc8d5910b220e0abc57440cb8912240c0018d83079a1fdc1df82e9078229745378ab1154629fc2ee87ad255a06cc8af83191c96024406380cf0196116c1a08a011a8e14ec38b84c10d3e34921e0c3c11efa295c52983c307b6109a1e0c7f7078228b4514927f13d10f361df82e91ae219dc2ce84d308625c8c04843c39efa23c215bc9a9056d0f066c183bf05d2000c1e0809122be12ec62081c9004e337451187ef182a14246088d3c87831f1c17483412aaa005c18c9497188209dcb91879b091a11a447c438f8d9200d2189d07710f10ade2a282b6857b156c2319066856f15048e5887a84eb1b0c33b82338aea19020ffcd3f14ca2824392818f95d6070409fc1b901872fac693883524aa052c0ff4091aebe5fd4851408f982233f2004c8b32a6621741fc4007a08213a2001c903143e000c0478009005202445978a03027e09d40c78233002a021423c8741143a0b741c68c79060201646cc860b1e3e030c41987a715ea1cac74c809322ca15a400340c393f21ecc061418f802a02145218aa505ba0e3475b80591d3211c40c74233802a0214ba58a3d15220e3475b8e9900b215842388a72841758f4105418f8ac229e2048c08f0012000c0488a0714ba04fc51a90c7010a356435b9168827f1c44001409180060024047813f1032024423c94b1190a30ac45287d70c96114cab9810d062628f467589ce8123)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac3a0858d012621ac51186a1264e403c18984ec8127156c2c68a2d143a10945118a2b0e563a6404991d1201e21bc25b41c382da0a040878073165e0efc17481e500b2457c62080e117da288a0dbca1f00e601ac195828102da043c59780030ee6156c2c688cb084a2ce45118ceb0df60104744416d80d60cac513410f80e601ac1958b2f1dda0a02071c44306ad0326392889d11920af42c786250c460b946f688d9021e03947518805047a212485e40938c9a0b941b382e3099a024a035ca2901c6039c06494190c960bd41408a1f00e62cbc2ad872510d6287444e81c311920af42c682e5100a118451388f500d624440b681b683872cbc2ad8725113a0b942c6846105c624544d68367099e289c15e81dd0d3e10941798d1902da20c411e40e7a8320efc17484e917b256cc0948c4081c728a40648073165e28b4140855b01c6232451387ad0ab619342c684610a7a1fe475282e5143e245407340e381c62872073c187119624d2071c0c900e62cbc5168281255a06cc8af805903ca289a064ca29143e01cc597828129463c8c0608a1d0d8e1fdc37780c90386156c2c78a2d1192163415e8e9f0f5a118408780e701ca038c48682b3056e21ec28b8872838701cc59782810ab6528c79180c1143a1b1c3fb86ef05ea196432a8a2d0e4a08f441b8b0508c2070a064c073165e0a04a518f230182287436387f70dde0bd434f80c90ab6163415e8461145a1eb492a81c38f5a232439292ad10de255c4d48541038503260398b2f0502156ca518f230182287436382f50c96196432a91a111c60094282838b0eb21c6c0b2823b145a0cbc49292ad1d4a03240d982db259908ee4648415145a0ad41599651255903063638b2f077e0ba44718d7104da16749118f5f07f628946cf40958cbe34ba039c073120500ee2ad8623007613440f3894c8077156c01d4073812a000c0ff80731465024e2688eba80e7030404a8003144201cc47d8a2680e7156c0398093103202543b1845b1dda16320ffc1ff1441068e5288a4d174e2952060ca330182024c0398819145621146a0968a8197109425c40c1850201cc0498819012a3fbc3da87350ec606cc22d80cb018208ec2ba8cb3116e02dc0d18d4f04821a7c36c86d5131239745988ed70c6218b2120cfef03461cd440c86410c921a0c340956f0c7e2af211dca1f00522d1421288ef1c4a288c501884b1762417c7b48d4a818301cc40c876308b61ed40d380c1012a109472e8a231ca22602060c0c11965024e049890284130c1c43187251e7a035e797889d05c243542c882fb29b1025e392880501ad024e0498a328077163c01d8e9e8127025c049807310d602540018e250412292c52888590c1e179c37d8f6b1771082604b80931c4a23bc039886b107e212c4d482810c1e032c0eec64d0bce31ca04bc097012612e20cccba51521025e50f8a290502032c049809681af06f43a7409781ae15d42d8807311de389472e8b45109608244958ad514062514131809719ad035e039886b0006179c39288ef1c4a2d14511884b2a262ec444e8e9d0086352c0b78bb90e01024e04986a50195024e00180cb0d5e1ac40498ebf01ae292c5298a55108a1e8c3bb8bd12ad20a3483f8c030f4a0d9412084451139035e04980cb0006035c0148a211452574c5158a030f46066206bc09301961ac435795d311e20f8c5158435145208ec3d24093943e28a40ee85750d3e01cc04a809301ae0a0461d82c2860f322c22f42c39732610a140c0031441035e03982092d15024e0ee857501961ac4357869f00e6000c47680d70052288447686b10d5e21347d38c3d12e61c942f3886b01261ec41e1816f04c730ec4e640d780e615d406b832f124a1f0413140d7909a2b547d38003144220c439285e70aea0de445b807310d6024c3cf888923b62a9c06b40939352322c3ad8543012508262ba8379118a0efc5ec80f92145077604a842483331c8c2f387771e7a23c4931907f088a0e7cbed8e9d2115024e57d8f3f0e0501ce4818093146601cc10c80cb094e138cb4540cb812a289a049c0731d7e371c04a8a330432000c0498a4b14ae294c40e8a55061a0b0c7478b3524425c3c56b8a9506b2066412b8982812728cc51681dd012a28cc0398a2d060e0a042d882191a36371c0658db30bce2fac0498b451fca440c56a893b12f63cfc4ce8121153633cc22084ab0b1904860908b04819701cc5198219000634fcade820901950c1e10c8d1b1b8e2a3c2dd965301260ca2140c003012a28cc0398a2d1b8e086414082191a363afc6e388ef01263284a6f94f7060e2a54194d2af01850a0668d8a8f132216ec14042c394a23df452b8a53146a1ea459a910f18ae23c41b2824115aa1114752407380e6049a090d12911b901ce03993f3024223849fb85071649048604a807327e625f4090868283ff179c5134121946603b651680cf9a62289a039c07306b20254519800303fe13a406580cf0b762074acf85e70586192c7c69479153a1ffc5f587fd1fca2d1488186a512562bec4b8894f074201a407681208587237c0ffc073116e025400187f71b06033c1df82e91816142c34a80270aea16741bc88ab01221cecb9140cf86b228cc16180cb06b228a40148a33019e07fc52b970f0f5a070414f41ff83fe0ca43d6829e83ff0804549809b123d) (ReplayFast.packedGroup 6 0xf6c6858b34831f15b45cd8e0c811b28b40468a292b22280a072c67d0406063a046ca2d03d600dc0728e57144e1a9434f8a29011a08f411b8424847b395c35786a51caa287411dcfc512f6048211bc57500061e742218bf50d061a0420d8b0883d7000c046833b01ca07aa046c03701ca395c5138a2914061a7c3528a21145a08dc0468424846f395c3528003080e086475f84bd1455086e3fc821a811b15d4005804d0f8e124c5fa808d2102192426588850022237483989da8437218c14f41eb80060f241748bf30d5a30ba072c03701ca1764b1e821b026219f40f5822c81cb0394098867d045a17c4111c03701e5086e0018c43033b162c09fc8a310bd04c601b80ec81cb000c1dc80e506762d9c0ce89a105d208dc6178d7308663104593800f1ce61e7408282191b621902072c003026219f410188df1b0604fc58080e5145904fe235929d0b5904c601b835902620bbc21484b1171e10fc5114131806e000c1dc83590be215b4621813104a600842b88b010436371c2538a93027e283a10dcb631a56420434f8cc7070507ae2b685f10b620f445e7413f906a36cc54785bb027e4ab20cbc003067a093a09ac33d030a093a043c5d90006021c52c410781362b9206fc34701bd00de0018c55006d01ce41a92ad160a23746938beb166a3a940c9828904ae0d944c14037946628a401b8a2d00e6155c510855b020d01ce039833300e628b43d68359026a1eb499c959f255a21cc12d822280e728a401b8073145a28840cb8e570d761bbc50e8c570f5a51ec41a83c080e7000c03992e2820f19dc0c74087820e021a0cbc0030cee2f8a0c7cbeb11ba1a7c63341679412156450541358ff2063a096c55b1c0903965f58d270d3e0f6c32095c719b901ce34683cd09d100ee79c8e7e8013002431b8e4b153900de0018c5500061a1c9718037145a583c5148b051d4a116c2ab8b88806f000c3438be280132c145144003806e00240728d0f1d22206409a812d001201cc0728d0f1d2204d401d8037165e000c4c686950b9635a2096d1f11aaa345a072c9030076000c0ff812d01ca01cc01d80030ec222d46ff87091b724c0a096c03b000607fc6f380088077240c50f8197001201cc6878e91026a192c096803714062cbc475800302ce1bbc34a8d6906b2172c1458a21119628ac74c84250075065e096803700e6280c0048741165e000c0b386ef032e292c42c8a5514ae156c7c6858d0f4e3a644198cf305be24e20cbc073165e0a040cb812d0ab6070e74c8a2a832f059c14081971459059e513828100e62cbc2ad80091bce00dcb07889d291a04b6004873502ce04b46874167943e01cc597803714060a04227855b00121d040b381e50c9a232c030858d145a14f40cb8f1f113a1ccc488890d15aa12dc157883910ee14fc75d419780e62cbc01b8a030052193429e855b0b1a079403088cb089e23ac16d88992c1e0b7416f8b610076065c1578839082a103c37b83db10ee324c3ff86f2832f3d941f6935c82cf0394513412d9d22206460940e580e6086c1ed80091bce00dc0b3838b165e2874b0786ef140600a4475800306ea25f48ff810b025a1b4c1458a21113a36ec17f8301032e018450f836b01ca10440b98ff912a10026004890282b7299c5348a650f4616e40ad40cd889e082204acf09019a2272049c64d0a7a1634350948f201e02542c9404195e21d2418140098012000c0ff8073165e000c01b8a03001201040e182810ab63afc44e80930b96583a0e1ca21005228a450f8a271456288c21287a323a60822020c009000607fc0398b2f00820a0445980371406090c049c029089e28a4595820880831dcc0048073165e23ac001828b1442287c5138041144500260e185d9001201cc0f58093116a1b346ff8709130a36e45bd93028127024c0e141eb8bb201cc597800323e21d8445a86cd1bfe1c2458593b107aa54cca24852b15ce122437a81811ae247fc51285b48387002403981eb116a1b346ff8709130a070c6dc83fd2606054c5be41c380e607ac0048ebf006e280c59780030b9628842ad81c283d7002475f803700e6280c59788eb00060a2c0f591f1164507ae75f81dd9442070e227816d913a371c51482e128f60a1c515400980e605b4004803714522cbc0dbc55b066505b60398009006e583c475800302da155c71a828a82db000c03540c1a9463c8c06040098012086a087c2e906ae3332056d0812abe2ef48384037920600dc00180ad065607fa056c0ad006e176400181ff00e622d4a5186c70d9a37fc38489851e461d641ea80c104f209dc6dc83fd1cf2322498140ad806e024e001876080d73a945324041919619342c6858f0d42523c9629327015a010201bc03702da01cc04985b1165e0a042ad810f00d60cac2c6845b144e06dc6878e9110320ab485d87cb151906de50f855b0b1a232c5168a1d14561e9c29e8cf31d3210dc17281ea806f05b40398093116a2cbc140855b021e01ac19582f506b20efc17485771a1e2b042c7805922be0bac26a81b303ae00dc4558a270e42287c2ad88cb145a28ac4f488330f4e14f474c91a320820b9c56a416d81260a04087806b1aa201cc45a8b2f0ab616342c7845b00b205b47bc91db1b4e0e4441184fd0616239a0b6c2eb1f0a08aa049ca1f038605b40db8073165e0a042ad810f00d6)) (q (ReplayFast.packedGroup 6 0xf245dd8b748107000c01b8b87006e000c04180bf02bd020e01b80bd146600dc05e80af010601bc410800305a21f645ee8b6f01823194471406f80060b443ec8bdd16de2edc87d88e900de0a940d740c1806e020c05780bd120603045318dd71b6503060578083006e1b6c2ad8ebf00062274514960f1b9e03340608a0e819b0b8421840c1a3ea284a05ec293000502ee00182d1094a43ec8ef82a50aa22dbc3899508815f00dc3e0800305a2110c2498bdd28922dbc0468b310127224c1539122811b30e47ac8bf4810f30a44108bd918ca30fa041c0371202000a02dd703085d00de4818021800600dc475804917c6192c02d802110ca315406086871ae23afc50e825301060a2c09a889d05ca0b8c5148a2111ea2732041c003004201241e4803716922f8c6b882731abe3154128868d10ca37fc45a86cd0e12314c981852b1a4239e470585d6804300dc4758083010e0a2c01081c3000600dc04180490966016c5f18b51165e1a540978197010e185c00c83c916920b6c1cb95b30ece3fda010c049006e000c5f18b4916a22cbc04186950966023409983c905d6008402d862706e622cc16a8f591d2d021e0248003006e2f8c5a88b2f01061a5409983c9169222d425984d5011a22ac6ed8086811b229c3ae95b2810f000c01b88b500922d4459788ab23b6122c22c84490a62137a041c037010e58f45978a2714461a8404140878092000c01b8b4917c635cc13b82730dbe2c0c5a883c90efa22d40438d1918a60f542eb90dd0b3e3184abf40879cfa1b841fa961c80b7000c01b804916a22d245f18b2f0676016c0438695004e03545fe4087800601245f18b49079204cca578d8280b7000c5a48be316062c5a024c003006e012402d906d0f5e2cbc04380032c1e0fcc2b740879e52070a024ca2d000600dc02d87af18aa189c3be83730e6a021c04683f7009102364598b2f006a3edc74b85330afe33da024c037165e280c001805b0f5e3154836864b0efa23ac14583730d3e289cb1e86fb0a7e1bf431388b3010e023405587730e82101c48288311f6e04e4510844f01263aa44f88049207d023634f963d0e6a0d5451386fd0f7205944c48866810f000c01b83730d3e016c3d788eb0efa0a2c62a963d0e6a22cc313906d0c962cbc3dd89891efe00d40aa938716b247fc2178151042e1db4684845b08fe16346f68a5e80b7000c01b808710ca023402d87610175016e0018037010e219402d87dd181a2bcc65d8b6f0282142428280190143180c264408d806e021c00188651bfe22d411386cd0e120fdc05d8c53260617642958b770b9e4d6c9d74087945a28a402d80371406000c1148637010e02bc60687f70b023afc597874f1c9643c40e081b90289021e01b8a0300b6000c597877d28f628b443f85610baa22641788a2880b728b4001803700b6023405780bb0bb2021c6ff88b50d9a1c241fb8c5307aa173c9818ae72892061405040bb806e02bc75f8a03165e23ac05d828b03b902ee0018b2f1bfe0fcc510960f26c502be0ff8037144e3afc5018b2f02b6156cbed816c811b016c00580370006280c59788eb0ee621943be963d0516289c04687ad130e024c53a408dac7a28a40668a2080b7002c01b80031406303402d80bd1d7e583c0468af30d0e0e2c5b78509113a0c042ab9028811b00dc001805b017a583c75f858114062cbc513889d0aae158404680af14ed02360018c0d1b0622d407a85f118864d4c1ea96951055016e01b800310ca1df41054051916e0a8a01bca3300a200dc0098002806f00dc02d810d143a04c4271808c80b7016c0988051011a00dc0018209169a319472b869f0d56288c2ba85ff0c8619046e6930b16be08d406e405b8262014404682030cfa3efa028ca2d011a00dc028805b009a02ec0768a271aa2395c51091030d6203cc0678219143a395462b89e91f8a24c43d989cd1456410481f84450cc61f0a067c575116e0de415140bb806e2fac2128209006e016c028810d17d61abc358869f017602342ba80cf04322874111864b1442280c0268f8d1bba28ac4f4855d0f4e3c5c5e840cf817615d40288037021a02341358a1c817700dc067405b811a24dc0468037000602ec042805b2d2d02ee04680bb0cfa32b205dc0bb006e09fa05dc08501190146046800300a20f241e34051806e0d2c10d8a030a3208240728beb0d3e086c00584a70aea023402881b303aa3194111960f144233544e64051806e0824072804d17d6086c00584a7043208040468003080e138cb078a211caa014429f86f10fa608dc3b587710e42116c05d8c090b2908de00184070fee25f4439810b0506375412d92a68447000c1dc86430762239a10dc2091a62002c04687bb044607546328a03011a088c0d98cb305b615d417f830307160164473897d07ae086a116cf670095088e2ba87350ed631144128c6504d2420410dd66717e9082601b8a2681cb356404640c386ba349a046ca2d1452023400180130f5a030c04680370016289c72b86a501ca28842f38a03143a3d6c10440e5844619f42fa822c818728b4514808d0006004c3d68359006e002c06180e51442086c50140c39a621eb45c785bb141e218c59a8d150326030a046ca29145a023401b8e57144e440c3528a1d0476349a090c9a702410236516808d000628a40f5cd27106a) (ReplayFast.packedGroup 6 0x27c13a412f8ac21ad43f0403b989a2d8c2f8803a81e7000c501802101e62a84097814515be294a0a8cdbf151d05160018a9d15422344325865100e62a3a097c0031ce22a82079ca03004204bc07981450c6e1ec40aa815115be27b2098d0cd026105566df89f482a35bec03941458b0205064688651165903ce001812f01e504d68668c7702633e9c7d9883e825f39c4035411b8f7e01cc2a98fa91fb902863df85530141041e301855304061f0400b81c7099211d4b34802681eb0f6c6ef409f96c6027c598403f807e152c66940e58306016a06eccfb1016234c08f941520c614e432d80dd075a31dc7f290cd126103763d682b1207621ea069c61d0fe5025608f874f0b4e09847ce40738f7e180c7f6961b00322cc40ab8fc71b1d01062a98ee08043240c001802100e603740208a6314ca29b453493770a722cba020c003004203746e3807300822a8465c8a8f14222a7454d85e70f1e49c47c688d515762d844948095165e034a04ac55b0129034e0018a9d1542234457c878713322a8c47b8f6b16d2440c4b880c1851a1a42020c02101ba01cc069800b000603046e380f500822cbc2f3949481bb288403980dd0006039206ec00b01b903d632b8cfb1526179c77e81e481bb000c069802100e6030406e80410f5a447c0fb40dd809a26342f3809b01b9034e0058003004201cc54b85e701a603060018a19141e448450a407380e629940108987000629b40608a0880e728a4010807300d62cbc32b85da80e7008403980e681db0fac0158b8d03c1039e001955280e7002c0398a28817b156463783f91d9e02ea039c0730042039c076808300d6195c67d8107017a27ea079c43b17d103b600180e70bba008458d81fb19f6162451d40e780e6034e010806b16560102039ca1b000628645088021142a202c4bf858300e50326069811a808342440648899008103965508cb903ed037605e89f48043008406bc06b01ab405c0fb4041912e1ca43938b290081034e168834702d5033e63e87f724822344361864b2dbd0086010890280a7328c64d978716a900860108a0900a6299453380030f4629b4060c6ef16590086010806b165e195c0fb4021804228a203bc64b03ed00a636196de8043014c06980c1004201ac519802900a63cf48489271017a28ac89b97af125a259c0f68d6308fe336c4f44029805201dc3ab8cdb0fd2149c84e40c99e7a0322010c0c100a6002c069806b004228ca066c723109e3faa010cf3d212249c405e80210bd627744e48723109e44dcbd7892d2e66259c4e881ed1932334a010d09124e23cf4064889711321c8c594874500422772064d09124e2247406b8c768183286c02980031422284c50c82cb2f5e44dc20f8e71207207dc5f288d311e223bc3bb866b211901be325817080a7240c037805310a61efc3088553052e224c44580b304e62ab2029c053144102f63d881bf1e7a424493891391ed231dc86a88828177437c031405380de014c05f876080a702f4005806f0156014c2fd80bb1ce2030487c8a3f007a0322060c06f017a002c02980bb0136030205dc09b00062a842fd8b1313fe02ec2348a4701931b0c2ba848480a701ac73880bd00de02ac0298aa314ea156481188d307520eac01e8c6f15f231dc20281f680a701ac05e8e7100de030466d849100a634cc46940c19ce2234c1d181f70c963fb469d89ec817b01bc50d80bd0bba282c05fcc890f7e30ec5988498817b01bc05e8a0b02ce000c50c8a1118de07dc86f864b1fda281c8c8901a80df47dc03740bd80062864738924101071b0c1b44021804231da037c06f1205016e1db805a80df280c5108a5900d639c400588d307520eac0fb866918ee28a44e6802180ce46647978591182e0082035c003146101260018a531b262a8201bc0ff1af6429c6d24021913a300416f82e121a9000e035800318aa240c03580372946008201bc903006e01245c38002806f00dc037808281771c9479e84831d7101be514806b23e206dc510406b920601ac0018b87004101ae481800300d60f24010808301ce01bc4758be3017a343c325828b2c7a28a45108a1d14461094064406f80de01ac0018bf1004101be010808310d601bc51940af80260132037ca2703fe28a451086a50c9a156c8f9406b920601240358003103201bc8368d0f16de0f2c28387cb0ed2344c3b8406b8092000c5c3806a810f1ec44f4406b80d6020c024406b8092000c05d963d025a289c04386ed1406583cb158373083a0fdc09d850f00d6193444e95ed291e3a8451440879466289c05d963d010e0d6405740bb83fe012405e8a33144e012405e806f021a02be001840714421a947128b7f0c9a0c92043d63d00de000c203810d147202fc51b406f800600dc03788190f9a0b445ee8b6f11c101be01b8003120200dc0378087144600dc05d8003015e1bb4b07856105a21f645ee8c3516de58ac31383731eb200d2057c0af146502ee5a580af806e000c4808903006e01bc00184072c7a02bc05d8359170e28845138a23017f1ad43268b9f1c4a0c9205dc06f144600dc04380af1452583c768408780060f2419d8b7523722f6404340af810600da043c00305a21f645ee815f16de0c9a041c087000501be0018037017a02fc04188190176057c057806e8177000c3e688191afe37c405d40bf8006))) (q (q (ReplayFast.packedGroup 6 0x293c238866d0e6e20a44dd8b330b2e174417e80272e0619ec07d86e885ab34e463b42cb80022872163cb55174a0f4c64d42c38ca22fb215ec0211205000e0018dc48573000c34c42b780061a6a159c0030d650ac600198348317000c0c542af800629c2156c003138d0a960018d6a853f000c2fc428f80060dfa146c0030dc90a1e00195be850b000c49f42838006313a140c003083109d6001845684d7000cc064263800659ba12dc0030db9095e00183fe84a3000c296424f8006556a121c0032e35090600193ac847b000c9bb423b8006525211bc003163508d600194fa8453000c88f422380063f9a10dc0032bf1082600190c283db000c62e41e18006296a0eec0031431071e00189e28387000c53641c180062aba0dfc003155106e60018a96836f000c55b41af800629f20cbc0030d3905c6001882e82db000c550415f8006209a0aec00313fd05460018a4682932c74551414580060544550414191de234430d87ea82371f8c4774021804228a2064c6a502bd008601f8a2b004216040648b2f14061e8c0358e7102810326035811b019228cc3d1872302aa00840a28dfb1eea03320a2c7a3028903260648a0f023600fc03581490cce07da0a4ca0f14361e8c3918155019a1ac40ae40c9807e00842c086ef01922cbc5018a2b0f46065c0db806b1bf205c48488a5702922b7c4b38815125206e40b68a790bde2c3c24b81ae83731e8c0df8603161d06de0cb8021007e03245018a2b0dde160403581b7116a1b3486d80010372290a0dbc06b0192065c010803f140628ac59786ef0b0206e453c8561036d06e63d18170836f000c3d187232a6a1d3c501889d05ee551a0d7ca2d101643220cbc03f019228ac0cb806b1ce206bc2e59516835f280c59787230f462d0c859889d0ac231fc5264197819200fc5018197137239c4be18a2a832f03244dc80c9004200fc501800313fe28ac67187f70e3905c63919091101633ec8648bab11a6169c0dc811f128e07a20b6c7a30e461584847889d03ce12046b1828f03d9056e3d192ab226e1c8c0aa815b22de0f9493d8af70785056e3d18723109e4aac066802d074e25e4ba488d482ab205c46982610e9d052e090839d194d0486ba087a30e46213c89b8feb1dc6461a064c06b1ce200fc75f86ef0042160408d87a311a22d0c2d388d304c207a408f80c90f46432c066411b807e28aa064cb2d143502a621c8c7700e70e9c65340498c061efc2a9807302363f7413c827311262cc40be8e08807f000c01f8b2f01522a840248eeb151d0126054803f1406219402440a9807e280c59780210b0202a43d6806b0a722cb2054c03f165e01ac05480c91dd62a4a064c0c9007d02a6516803f00d602a45408e7111a626e4adc40a980d600fc0548121019218da090c0a900d600fc501815b01932cbc738882d1b7e37dc9a140a9807e02a431b8865097d02a6377806b02aa280a02fc853199500fe519803f14060084054805f02da160409080c917d5048667d814b0cca199c8999103003e04820b6c0210b02280c01f805f0dde28a40a5c7ad1659032634f8d2b29bd017e054803f00062a844358b1f069e23745f58d270512146c02f814b1d1502a601f80a901920aac6988a8e82d32044083c65b11a102a601f8a03004203242c086ef14521eb405440c9804200fc0018beb231a1a7c7e640a9a26637e4a0a8ae1101633ec32d892d15f224a44bc89ab131e15046c58f9910f606fc0b4403f9466280c01f8049145a032401f80a91406008403581070b0206bcb1e90911ce207dc4698adf07562934528816d2e8a1c947258753032e31da083c1710042080c33984270f82041c301855302ca1b1401a82c7188d05c601081070c06154c3b2857b02cb19cc10187172e52190a079c00314b6291cafc82dd071a346c788974f12920a14291897322ae0ae2064ca29000600fc50180c902ca2aba064c03f004202a450187730b0203240358e7102d605c2064c6ef140600842c0806b1ce2021c4688adf2122234c4f6913903d100fe51480f30152280c0358a2d004206bc01f9091036e5d14b1e8e7111a60eac10080c9159a10944e688f31c4a3eb48f441b7807e289a0d7c7c1189a34ac2498b63089a307c36a403f945a0084339803e81e728a40018a0301e618dc557815bae3227ea079c0f300d605ac01040f381e602a45018773004216040ad8e7102e358f446988d1023e42440b887b113e227d40b6974518ee265c0cb8753112e1c9c290419783721d0c17b962282e358f446988d1023e42440b889f1037e44e48278d8a82e3234c468909102da3d243a689f5112e5d145d48c9f21be0a448f4416d823e13cc0f489290d56263c807846482b7000c079963d021a280cafa8a7d29f623bc71288f302b61c945f4415b880e200c42583af11360d7a079c021015219cc039800300421bbc50185810c6e2cb455740a9945228cc03580f31406056c0b280a91059059652b83a32a8d02a6010809f0f8242446fc8e7115be234452680a90cb615848db8b9f065a36d20adc06b140603cc0ad816525062a4a0b2c15b004205940b5c5b1189a17c45b181f71e72192c5e7416585a21f04177963d085223b4513815f9b7e19443fb817e82b7056c59580211ce22344325803e82b71bbc0aac021028b1604596409f8f82180c2a98b950886) (ReplayFast.packedGroup 6 0x259c0cd41198dde21ac08c811d074649c456f8c6d24c6252427b88451a722e943458aff11763404496891b0f5625944b0897912aa081c0b992b6823b293410e90230e5621147ca93dd05be0b849388d39071231dc4af877e82331bbc4358a4b14be0e8c56f8c6d1a723e549318d7709ee00b47ce8979023a046418092b705be0b843d58052835b28ac035800701f604ec02d8a210b620d6437792710972287c1d18adf24c625248a386c111da146c28f872b1a7222ec42d87f48257154c493405b827603ec00382bd0e82016c0df8a67021a29dc2ac90230bba31bc9388d3921be31dc00f80631f4e2654478828902862774033d05f167a119c39887f480b70af4003813b00b6050c07d812b14b20d64203828d0e82019c225828d0b863fcc4f88f890d7e1af447885910e56300c59e82890fe9050e3ab81851fda1b143648da5058200d202dc46f0f9a016c9ff86791052361a09dca33120604ec07d8143035307740c5c1bf050e50040a84143859628245098a051416059c2ee8f4d21be21441ec8062827701ac09582cb1426281c8c48a04825f1eac4f4412b800e0af4086c6c32dbe043433c8828821b1b0cb6f8d17059e369207dc00701d3200415e40c9993629da034c82902561c6202dc2d108de4ffc1c28829030635e402d40079206289c0648007057a062c08680fb0d4a04bc0ee81e10386179c0f2864d1ed601a40308e9f19523dc4074894b1db104be3528651025e04ec0a18c6d19d600f4504412f8ca258f408b8dbf18da04bc505418b8192043407d806b000e04340d680c9057a06a4163818b0cc20b520c5cc6d0316091452641a98aea06a20d6c0c9021a06b407dc0fb036d06b600380c9021a01ac15e87b50e6a0aec0d681db058f28245038409141506b60d688b7183615d48f586d5006a04e407f86430c96234446a8f7104ca3b7417b8a088577570c17986610441041e45d810718ed0a0e32b855b04fb3bf42c740c9944e0324035417f810a0af2064c407000e0af408680c9028604ec4c64143822e29bc13e8a1a8277013477b8cc881930af400380c902fe04343da8735035a050c09d8a6f0506286c145858f11aa234440382f904ca32d444e413b880e076c09d8a0883b706b480b8f6b08021f120a1c8b71836301cb8187df005e1b640a141ad931a01342ba8c3a82ff0324b3641178ca21a947b587c519bd0326003810d14660af408b82d1080e1ed439a80c9011628843308c91048a1fdc0fa817f0d3e288c0a1cc1b0aea5c0c01a80ff0c92190c0d684fd032d045e4c6804d08862982086c2bd010a001a045c2cb1405001e48180070286022c0db8a9901f70a0c50d8c6d14b9022e0a180fb000e076c0458a91141e06e452889f507461eac46a866b022e5312045c00701f6050c0ed810d00d6179c0458a1c83b70b9c531414381f6001c435840702862aac53781b715320a0c50d8a010f5649c446888d504ca2d842568e99295222ec57c8f2f1e6a25d415d4143880e03ec08681db01f604342038143037e057496887ab058d050e00380fb021a0bec20381431426112c4f341439456198446a8b61080e07bc0a1406780ce0bf622589c885f7101c533828d889627ba07dc0fb120509f6799803c81f728cc513886b000e03ec146827d05ce01ac045c66119223dac46a8f7104ca022c17bd01b140d022e33088d51ee23dac1ac915116c22954ab4872b108a36dc04542e79412070c16ac57d14950a361468a0f03720cc47e88a50851b080417982212ff603ca110c1c3000228da0cfc657215a00f207dc0fb000e288451382bd0f9a01ac2f3835905a2101c0648a030287198446a85e71ee23dac5b08a2b0e5621145aa808b9d32022c601855d133e0a2464040fb81f6289a09dc245141503ee203800701f628240ee8a13140a19842f38c9119be0f6440386af20a63b8c5aa40fb943a3ebc0354007800e240a045cdfb095a0b52003c2bd01f6001c0db8a99143629741d188d50c9619441018adf0fee11e40a1400781f6022c09d819f1522283c5398a5113ea498c6bb87ab0e5621140038ca2833f068c11a819f0afa284a0cfcba70afa282a09dc2bd0ada11e43e585f108e20b9c9da8e3713765c142e84117a4c61a2a07dc08b057a03ec0cf8aab036e2a6453f95730e5612b408b88b90275045e08b8dbe83b72a4422589f4833f022c086840702c228aa09dc7cb08f2080cc2d8f0d114e1cdc0778c151366076c1da838681f7022c15e80fb027655ca07dc08b021a101c15e813b01f5058622589e8827715b423c87cb0be211c41738dcb276a38dcc2d8371114e123c69a80ee81f7290422589ea81170884b4b822101f60af43e682f7036e2a6452e8001074631b456f8a490c9619443fb819f04063444239808b182a191c297813b061e0584146805685ef08840654235837e08d45d2422184420af2179ca07141e077450295b90fce570a110c7cd08f217c46568a4f1052165c7d180271cf60884bf740fb81f6280a178c3d9095a2be207dc0fb00d50b9e2b685f51d2638dcc2840fb94660af416580fb11721f3423c839905a20bc417388a70e6e03bc60a81d50eba184c47988ef07b620c41c1888f0a9e4ffa178d63d0192203417742e78ae611e43e68bdf0eda22ac41481b305b619fc1818059156903ee1cc8573153e1f342f88dcb195a)) (q (ReplayFast.packedGroup 6 0xd646fd80d1226628ac0608b6881eb2fb48bb8eb516e1030688187a71076497c3a58c9f0d622be46018999018103a65108245144503460008a2c80ab022c035400180160002015d053221e0332001c853097e154c02a829721ad000603580030002280c597802b025a03a452c80d081d300045978003005603d2001c00300d500ae0748146800700040a386cd0056000c033c5530c12177c03340038002051c2e5802b2b721b345018b2f057a583c07487cb2dbe30c4001818105fe06cc0674147805600040358847165d050e3288a628267006407dc7cb0be211c423c8cad026613242a782b8819f20a4182402b920601ac067802b0002280c59780fb023a04b451080a9139904760c285530c223fb43ab90cf23fe1b4405993532d8903ee07480cf80d600ac0678001165e280c096963d01a3288432b827c819f0004105802b85260002003c6a101a10006519800106b203ec003802b00d6288407a865730a6296409680cf0d6a2e8c86f8b9f1c4a300a07ac0ab00fb1d8402dc03d1441000607d80070056000402d960f025a033c35a807d093a490403540018056001c07d80ab00d61d8401e80011411033e09689b1035e282c4ea8a5f0153195c668407d8442282202dc1b70286286a003c2bd00b61ed4003807d0d9e02fc04ec5530bee124c6e1943680fb108415e400180020a0c51b405b80b6240a036c72b11a21fac30d8ba480c302a456a84f509d6252c0a3405b94060af4003802b00b620040358a212132287a02dca3300b600ac00382bd00da0774509809d00c101b6036806a809703cc025406d800e0af4400805b005601f4079806d013b001c15e8bdb06b2027492087f71b4502764008407051901f6400804b00c201b6533806d14ed01860258801080e0d64510806124821fdc6ad91b7089627c2030c46f18fa0b4466993ff105220c407a88f080971f2c0258061013a00641e2807d27fe108cbf7409d809617dc40087cb0aa6131c29a848f056e00d416480e480fb1d5c0c296c71d89018602585f7100211bc1688cd3056e060c57380e480b7240c03e809d03ba287402d81e1071a086c0df802b000e0af440080610385027650e805b0056001c1658a07057a20049b58a0880b701f402d802b000e02740ee8a13140a03a450480cf141603ce0be855300cd033e32b9023173e3e544db88d4813b016c003802b057a0274400800102fa154c033818a813b05f40a880e9146e154c0338a3900db17740cf40678d9e351202dc903000e0af4400805b035200ac00382bd1002016c033864b0e8201b450d8a13140a282c50486b520462e7caca8c9507ce0fa47ca848109f501b6036805b000e0af440080670c9600ac08e88010f9603cc3ab8619139614da02dc007057a2004015805b036e286c5248cef14dd016e00382bd0056027402d81dc80c31044207855b05ba0c040308eb91e121cbc48891d6813b001c033864b0596284cae182bd10022824502864b013a1eac06789e6813b234446a839d10a21a2a033c007057a200404e81671436019c502416782ce0274003802b02e601b603681b682e70af4400811d00b7016c0a8411dab7204720b3c09d000e0af4400802b1fda03cc50d8a0b2e5a46da079c0f3036e050e52489e5222e29ba079c0f305ba00040df81af1fe2070a079ca392e2246da04ec007057a2004015804b013a07745028a0926d6281a04ec2bd000e00ac50e82cb00b70b7440081bf03de070a025c5f70aa63cec38a81831d8a20a41648d168057240c15e805b000e00ac079804b01fe1b2401882bd0106154c042809d0c9619d433c8da504862354414838b0b6a304432481430032026426e41438f6a07546a78770813b03fc36487b50e6a109c32288a108aa3fec1a8404b81e62cc43da87350aa602740258cf51b4902764508b8102cd012e2a98b310f6a1cd404e801901323fec67a802701f2012c0a18642813b2cc404e803503ea0a9c414881b045902769ec86c5013a07cc04740f381e605ec07f86c900621ed42a98611170a307438b88290cea369426e86492aa230420b3c8a125d230420b1c27104cd03ce59887b50e6a154c3088b8501e622847fd8cf51b4a009c60e804b02871b1426e40f38e6a2e0407940a58106050c0b3817d0d920fc407f803702c6029458041678f6a2cc40b9818302cd05ce3da8b310276059e414888b111a154486c413b8cf20edc6bc8d5c81e71ed439a83450fbd00ae015807d836e286c036c001149100ae02d8007057a00ac5028083010a019e5058a090bba07741ec8a0b1412059c8118c6f1e9a437c0318ee31e6d00ae02d8007057a21ac015806700fa07840d78151043603cc1c68f111a3635dc16e974f0822148c8eb895100da071c2b18d4920d206d2036c6ef015601b40b98bad038501f6033800700b600acadc813b057901b62e382030ce6181c03685a91b0201e403e81ce8277021408ec001146e28e408e8a3480cf001c041805a805701ac0bf8083057a1d04000822124e2541c51c8d371a72177400f80bb132a00ac42688f111de0a2434f875700ce273a02dc05b1205046646887eb0c96319a02dca33140604ec1ac80fb000e016c0d68119037e29545338a770746047681188d3101231bc8bc8cf0823304640f081c3035e3e5439593dd05be0b849318d7700a642f401687ab0efe) (ReplayFast.packedGroup 6 0x2d0c64381b3071629120a8c0211ce201740978553207a02ccb7d91ec805700ac000412f80422cbc08ece7111a219445288633147901765158021025e05440c58b2f1452047450e89cd144227a47e1805c823b0474010418b937200820a8c12f004239c40b98b2e825f04bc515408b8536022a097c0211ce22cbc468864b0ca2289ca098a2927a6116c14d85a48197299c2f589dc804328cc51580210195048649593fd1cc9032e3b28b548043008403540af91a2234cc398e530e560d8430e889c804328cc010817c80df00040eb916680430084057806f019604846f18a21106249043fb84508243200401040cb880e048203cc12f145501be0578a1d0196288c01088010aa6288403c902318de05444188d5b0aca1fdc41482c911a2060c33c976d00de0e3a0a8c8f107b23b8a065c0af019504ce28683630b5902be50e80af0316000409980af82a202bc2c3410d852a27ea057c00102a21e7c50e8021021a06140578a2100f2289c887866111aa3dc469b839b18ee26dc80141858002372c1ee847082a328740a881850317418c516418580020544099c133004235940c2818b0032288492087f70f9617dc2a98d1708a20e54263418b9df600020c2c001080e02bc0b6415182a205f65158b1d145905460a8810d004105460998a1d02a22884513825b1aae28b20bdc0130001054651580010266008450e80131aca00643e5857510a205ec0a8810b144e443c96882f115a905ee3e584770a9e0dba0a8c00110522cfc013819703b260c43b888a72e8e09a2099c001004215b40a881330bde028c4e1802501bf000423c8cad01be11c2099c13304fd04f60008cad0a160d0a099c001004204f46b2813282db045c51341518236008209ec001067a17d409e411b800211e46568471017a037e674864b139500ae68685f28043037c0b681bf0e4600ac0d781b702a20084143823700a7227446487a305ca437c029402181be00ac0d781b70042088c8db40218056037c0b681bf0f4606dc391884f02f6054442881af028e24d408d82ad0382469c010889d1192524208dc6730446046a0bdc235036d052e1cd88d681bf28a45198a2b01be052c50e412180aa58f4177842911da289c3288cde81bf28ac09086ef226e037c50e41758002180c1a64121945600ac89d40798cd64142015ca2900d600ac03c8a4914ba0e4c643407980d600ac50e876500f228840bd8a1e805728a401586ef00f20484515802b226e05f4377913702e905f602a87230f4605542038079146e39c4468973711a5042602a915d0212456a015ca2900f2512c51580790e461e8c0aa802b2f710486555812114dd05ee1c98b9124f619a4ba08f111a36252462c840e82eb052c06fce7101bd01762f5855b0cae456c464805d11e904865248e710e461e8c48e88d10cae037e3d1872302aa234446993d3073a07a42308c770b0621ba03cc07900d5034600081d303923f7410840798ada01e42f780d11556037c55140d18ada01e42f7812101a228ac0a58a288243290451f80df81be01dc2d240df88b639c49e940d180f219cc06880291b8d03462b685ef0ce6022e2d2845b2a8501e60358079143a28cc9f28a2914565d04015c02b144d01e610080d100f20e4c04580010726101c3b285b11722192ca41925b09ee0952068ca1d143e034451480df25062a6206fc14b14550346000819d017b19ec7c740b580aa2a8c5478afd0ca231c2054d2870001022e46a86510cba2a4454c8121151d01e61588a41149228fc435815a80ab0bd4000403f9fca0152000c06b1406000459080d08003000450f401f9fca287a005c8ff00f10006481801f00022194045400180d6002c5018a3301a2022c054801f007e000437780852266288c4f4876114421ecc93880bc8153280c51980a90002007c045803f01a208043778407010a29648998a2102f62aec9388953159a05d405a89cc8153007c01f80df0115000600584070002062c0548a1b02fa279c3d9906302d2066a054c18b030a007c054803e82fb007c01f808b116e370c24986cf1b5902a64e680a9010a2882000c01f007e000450a818b030a05f44ef41858002007c01f8735116e022c0c285fb19121ee475884930b8a2784664863908ee093c0f6883c8337000499c935f04c6403432e83ac8317007c041808a82fb02a40428a688117022c03541739b7e4904531408b8016007c045803e81db440c56a905515f1022e000801f144e0214b708a2080ab50540b48970803f007c0354021837e1e9c12b85b311dd007e0058a031456015406887a72266007c0b48df91252022c51185610041022e41980d08043469c1f0401f965e03b402a8a7f0116280406891330f4e00843a0817314de49c455d85dd003e26544199041234e2bc423381aa81db2c74068408b965e03440108055163a29fc10091330f4e1d040b98a6f1576177441991a71e9a24b4494895d03ce4f743978af1038a0c0a02aca2b00aa022c0bf817d06b203443778407146637e4899816901d905fe1f98dfe82fb28ac02a86c30aea034458e8b2f00021474ab8872b023102a62ad80a881db31dc4b480ec82f744cc55d927115f103b63d3883b16d223bc35d80ec82e7081402a41678d1604620a3c6bf1dd1030600a8ae480ab01ac51380d100aa376459740559406289c519840700aa)))) (q (q (q (ReplayFast.packedGroup 6 0xc0448a1c80630004001800702f6002402280310082156c32b81f70fb61632020ca6f008228da018c001001205ec003808d0e6a1ee416b8b250ed60f3c23b846d03b207440138c1100ea03dc02b80511cc2029c0188d4f0c910236001808d143a0224519408d800e020c06a404f83ee551c50e8cb90452030c89e40098006001c0428e710012151c00085b1116e17c442f818f2df62f3a004c001000e0214738817b0006080c046804f0c0619cc05181750b4a03ac04c845b00110266000833b0f8e07cc544408d800217c45b696fb069902265118147145a2e840808a20809f28cc516830911a2234c08f8a1d1446412c62b814701da289a020d06314d1000e00387bf011a154c09c804f10a6000c14b8041112602cc86b827307fa054c6289492809f04e40468553000e027c0d580890fee036400c835711a60e2c468804f00021efc414809919b1036604487f7000e027c09c808d017e03640cf88d081b3000404685530272027c0038089017e18443fb81ad10522e140c0807b0cf2234c1c5813705d603da044c001000e1efc0d583cf013e04e4044804506ae06a40a887632432116c7bc812d033e03620a8ce71143a05443c041a9800204e4003809f011201140d58357003202342a987bf010606a451987351ff606d404c92191cba009c6d28c1101ee1a7c3214089800e023409c809f0f7e02fc04481b1036b000439a9830835339c40d44089800202343088007017e04e40d5809f0aa61efc0d887351ff61d8c6c08b85004e116c0e881b5025a0224325876101b3163446a952f146d022600081812e461c5c0db82d3111e2cc49a5808901b20c4409b41b7806600bc30c41b59b4a304407b8268836306b40cf8780835b39c43b081a991a623440d48ad0835704e40d587f703bd05c600085530c2206241a080172b8a132428481708357000404f8139011a001c0d38e7101a21e04027c1ab051e195c02741ab800204e4003809f008a023404181a91465034600085530f7e18441a0801719b6525c0ab848d03565c8c718409f800204e40468553000e1efc0428603172a476c04f80d1041206b400c8357014211d43758170835b00040d6827704f24af20d6c0011fba0dec01340d18002001c0468139013e021473885530f7e180c5ca91db0eca06c400c83570142348c288847501a2223c3c588ab0b36444c1ef40d18002154c3df8603172a476c06880010f7e3f740d685d28363154c3df81af03c6223a0d7c00100fe154c3df8603172a476c6558fdd285a06b616981751142316a0b2c0010aa61efc3018b9523b6080c33980a302ea53342d280eb039a0d5c0b28475148a485c364827121c10346138826f1489027e0008007011a154c3df8603172a476c09c809f01a2378c41881131fba074c166888f04da16745cd8eff001d044e00085530f7e180c5ca91db02ea1cf40f9842d0396228408985a50ba6128c67641ab9662509c01a40d18002154c3df8603172a476c2f982030ce605942d480a302ea1b245cd80d101d607cc59881b1059a09b444641a991a6047c0d4925b0736293452581470ab2018c712884d047d06a651a8a37147218f451f419f851e195c20b8a6e82ef180c2a991ed212a1c7c0bb86188273023400388650271052e00087bf0e6a60c47fd80270cf2067a09cc001000e0234009809d0092154c09c82d7003202640a587f711a2192c14c819f80021efc39a98311ff6009c0c18d7b1af22cc401a82c90ac9052e00087bf0e6a60c47fd8027167e33640c1845121ea360441881d1062a022409b8de31b4904e60008007011a004c024809d080e39c40fb88d30c96047c1c580f30032052c1cd819d027235ec32b865b18ee29bc7d38de2833b1efc59890f51b1e082416482cf004e00d42848c7a8297015451b8a3913d628fc8118b73037a0eb2079c00119a6152c5ba409d8f7e03cc04e82d91d8901260008049168231f2046c001000e0234597814b02e61fdc01c8e70833739c40b9414b811a001c09e820a81d3109472e408d81d2023413540e9811a1d94003808501d2052c738925b14ba1adc479414b9492599472e40e9827a001a046c4070296023405bca3301d2289a046c0010296001c3df88b70926035439a8eb105ae02dc7fd87990c72306459f87850fee22040b985750119052e0008007010a04f4009963d143a27344358a33144e28a421297412cee5d148298e25109632ba09ec08502d5001e003806a815f29a40fd803c8043288432b9692800f00840038b2f145a287451595a9106602ba06fc015027a037a097c00108f201fc3058fa10b5e23fc66291ff05d501e65a38a9280bb00041a085530fb2184466d8017207a132422395c5016644c487e400780d6001c02e807910020084597828508f901e60038021165e289c1428b64800f000402e8d6500f228ac0008021000e05ec02e8d65165e2004149812d14b228744e6872b1d32288c17182e516ba37d451089e90cae4424a5480651262117445d814a800f04bc5138021165e001c5114197800e2752097c2930041017636d805d1ce204bcbb940678d9a019a097c12f004201747388b2f0317062c9208a36831723440a8d25b051d04be010805d025e089c000805d02a2062c1ab80211d7e2cbc5118561113a0b6cbd0418b800201740a88e711a1a2c340008e71147e) (ReplayFast.packedGroup 6 0x9942ad865700060d641f18a2b0d72018202bca330002000c003805100ae154c30886ef031205ec56487cb025e02ac1748a210ec2030c93980d111e201dc47940d187c60f945118c6f0242029a061c17b143d01de34f8831183a20a444782a902c6103c1c5878880af00042a986110f961b0c2ba8c1d17f2227c39f4051800e05ec001812f0156014402b8a6f037600f2033c9f50f562a4202bc007025e000c0bd80510012234451080c3144d014600087cb03120ba402888a50e6e1ce4b808c15177a015c838934b1bd6486c6708a8d12b5014600087cb1ff660c490d802701f201ec1759070800f001c0354023800219cc10194cc800f01440468001000e01440118611000601fc03b806715462804555922d000201fc1bd85af2af2116c3e84077800201fc003817b0046154c00182e90f7e06bc03b8fdd0b3a225203bc00100fe1844174837b299a39fc90d9579114248fc150406780ee2f3c35a84b880a3008c0038a33000600ac02880bf03ee1bbc73888d300ce021c51440679ce200c4514817b143e464402fc63b144501460fb805527ca000c1ac8a291ce23afc51085a711a6055433583ad1456213c680404f93de1ec453240239466013c0cd80ab00a258f421482ef052223b45138a231b7e28a432880230ac246442db4051800201fc03b8e1e809f000c06a802b800201fc101860b245e16ac33f867b08d6009cabc81cd182a2ef2003c00700d5005e0988106800f001c00b800100060ba42f980ab0056016a00bc01700d500c653284530129005e000800305d2001c2f98341002e1f6406886110aa65e5cae284c9004e3694634805d0256017ca5a80db00b228cc0008e710fb2005c30885530992116c068800305d217cc018804f00a22e4c209405d8d8608ca028c00101a2000c17485f3009e051c231403181a23afc3ec80170c22154c264845b19b611fc3a68a9b274e1dda015c00100060ba42f981470ec1001e000817b03420352001c0030062001c492401b809a019c52c40078062000c5648001031200c40018ac9006201ac0038b2f00a228b4514880b003600ac0c5401b800201ac0038b2f003605ca028c03100d6001c597805d0239013e53387a314c900c6001804f000e00c40358a2100a2000459783c7013f0e2c8ae4051800e2cbc035808d006300040188d65002900c6003803100a228b4514886501ad00c604f8dc7145601ac5168a290e46202c018800300d6001c5978323144615843c1800c80630004003856d01ae17bc3669087014600c408140d780d6001c1558b2e813f000c1918ebf145601ac51487a31ce2000416888d30e9e00341c581b31152228c1ad82311c765f02006d2850001001e001800d1592000c006892500020624006806b000e027a04dc7a72875017e33a86c509ae1912006c00d0006013e0bd8336802715b42f789c2801b101c0038201009e1bbc009800d146601ac5108a1d145a017c514880b19f61eb4469866b0cd20e6c62b8dd515f221cc43d89ab1082150202fc73501b100360008003009e01ac0038a2d00260c74514880b0646000446888d30c960e2c0ba97ad001a08e2009c04f000e000c02f809b0002075c19180130fa60f1c519806b25be3c2c51085fd167e1cdca4284770a9a011c10c805900de13fc8ff864722b623bc2ec869f0e29026e00380e680bf001c00a80e6809f000402f82d7009e001c652404f80be001c519806b009e00043e3849321d217c407b880f17363d742c5405f800e000c191806b144e039c00081d70fa60f1c2fe8b3f114a521423b806f0fee13fc2858dbf1849001e001805f000e026c564892501a31f040b880d08137017c519800700062b24492809b01d1017e00080030202001c06b806b00be39c488980f281af001c02f8003064601ac51380d70002014c02f8b411ce204cc59f82be8267000447f854f08ea36fc33d8132824b2cc471f4053800207cc77740078002000c09b8ac9124a1d945198007028604943b08a1d1456288c51495130e46014a0a1c001124a1cb456440078002000c4928ac90646050c2fd81510f9a075c5e098310f6e0c8459d82410302001c479415180d655a43198a1c828f000466d87d90f19050e03598070002000c49281a1159104fe52585eb13a104de0358001000604dc08041398d8a0e3a09bc2d1026e000c1918a33185a154c3ec88d30716224c694842a826f00040018101000228746b28a33144e414c8878a2b14524b4437141278f9636aa080c013066d03de09f800081b300043dd85fc813b02fc04e40c38ab61a9432687e08007000c035400b8016000201cc0010fee00e2005c07f05d6002a05dc657119e404a053c5590175017e00087b50e6a17f2028c0011682017a010ca6f022e298a004c6570285001e34f87188007001c0538051165e021400180090041029e0018009013f0a14aa340518012000c09340098002014400380030012021416b80130bd22cbc04f812d2b52234c468865d0cae196c51b8a6913a6297c4f7839b1bea041c3d98af90671027e00082d70f72021439a88b3165e124c75882a30f321e143fb886502e50266597808d853207da028c007000600245978865145a0c24020cdbf144d00c6012858a8013000401887f70006001c004815f049e0b5c00988d30716022402880411465022663580008083)) (q (ReplayFast.packedGroup 6 0x48fc3aa81df07022a74a9d89f7296a05641078a25002224ca01fc7fb00e1007e01f801f00e2008e3d989e8803f2cbc5198003005605ec003803f1592007c468802311a601c4377805d1576047c03b83a515f227a492882b51082016c117407786b227b40e88f7d2019017608f8a4b13de2f24c0a401f800e2cbcab8817b0056008c0388a21102601742ee8f4d003e029a02ec007006a0aca02dd1790dad00fe597803f00e2016c519805d0bba15644698c6f220a2aec86f809b0185017601a8a2280b700ac0118a20807f000c003801d028e036410c947a803b0174510801d00b6490200ecb2f1466001c02e817b003a01c44f4803f00ee41247c3900c80c7299c58e8a6e80bb016c015800300fe181c02e88d10c96002c2d7847b035d0176015860700fe00fc02d8003028e234432585af08b6234c1c5822903661d54514401d80b600ac001814703e6035c0c48b2f00ba00ac001814703e6080401f805b006a1bbc0bd8007050208f42ee88d3220a01f403180b114ba007476583a508160fe443d409b9fca26ba03ec17b000e00fc597803505022aec02d85dd11a644142ac800306b2031403180b114ba00742438723175618049ee807b832a0762031c05b02f6001c2ee88d3220a1564b1390df1fca0e94031405d8006051c01f805b006a05ec0038ab114ae2a9453c88d307160e941d381151aee033454e403f800e00fc6e3405b80b6017402d8b2f00e2204c5198077806a05ec0038e8f1442288c2ee8f4d0d7e156400f806280e3001c516405d8ff600d400380ab015d016e09780be807f06240304035800600ac02d803f00e205ec468864b11a60e2c14c85fb028e1b0c2ba803500ba190c38c84ff01f207d401380c7023a054a01fc05b0fee332401f40618136043201fc0030056016c038817b0fee00d403b829911aa0e2c2fd8147007e22d4366939317f20d4c0fe88a503de040411596ad00f62fba01fc00302f600ac02d87f7006a01c414c88d514420994030817b143e28cc1d390cd007d01860038061156101de0c4805a806b17ec0a38b2f0d8600d433a8da5035e07d408e8dbd038a100c05c82090492173c3b7844703c500d62ba86c30bf6051c02e8643084e1c6438a80f909f214940d781f5004e00d4063811d048e075c13d405b80ee016c05f80d680ef00ac361857515ba001c59780e6805701dc056817300ee02b40158007015601f2015c0ad00ee05cc01580d10fee3322056c0030056051c0688cb32c7a2cbc51980770159034605f88d1202e01de0978077000e000c0a380bf028a36fc4698a93071608a40d98d14817f001ca3d40798cf619fc0e2811d004d00f60a38203115500ae00380ab007a00ac03c817300fb1fec0574079805600f4b1e8b2f015a28ca015c12f000605ec003803d00fa58f40158dc7017e2a3c4fa8a51152601e45488ecb134502fe003800306b219441578dbf17da03d446a86a10ac204444a782650c4613ac48d40778056000a01ec0ab00ee02fc510803d000e366c0b940bf80ee2cbc51981ff015b05ec0038a1f144e28b451082751ed641247f2927301d901de097805b0336016c0038b2f047a08ec3308c0480b7001ca3d8076800f01ac00180bf000e05ec02d8579113e18442a982331ff620a40d7807b030207ec38f81290355016e0038b2f01560344b1e805b025e02fa01ec5e70079015602a80dc800302b4000418f831e00020f5c1eb0001043e087800082f301540bc409181220002115c22b000108ce5ff80008463317c000422d86f200020fcc1f9000108a695e8000844f1d7c0004115822a0002112c599000106260c4800084470d3400042218e0a000210ec2bf0001086e567800084333b94000421186ee0002105c8ad00010826b808000840f2e6c00042059c7200020fdc2eb000107d66d7800083e717cc00041ef89aa00020f6cd67000107a61ee800083cf144400041e59706000203ac0750001003e007800083c75c8c00040a3814600020f0c22500010116022800083bf3d7c00041dd968200020d3c1a70001076e2f4800083b30154b2841d7995600020eacbbd0001074ea85800083a301541d641cfa34a00020e6d0710001072eb5e8000839356cc00041c7a99a00020e2d579000106f6522800083770c6400041b7a5be00020d8c05527bd06be90d8000835b487400041aba14600020d4c055125d06866d48000833f33e4000418b9a3a00020b8cbf300010206040800080ff01fc000407b80f600020b1cae30001054e18f800082a30c6c000414785d200020a1c3bb000104de1de800082670ecc000412b862e0002090c315000104760ec800082070734000410183a2000207bc1d3000103ce0eb800081d3072400040db8676000206cc3410001034600185cb000d02fe0358007000602fc068809881af0a6446840d1800215e445082e900fe5334a16859d2d7a32aca9988fd172d02fe0358007165e39c40b98001000e39c40018b2f05d201f4469838b257a06cc6df814516e627d203ec00102f6068203bc00100fe5bec70f4007800e01aa038c0010bf601fca3e856d00e211ecadd405794ee015c2ac90de80af29dc533855917461a5a003c007146501464f787ab14cd001e02b8007025e02ac03e800700ae014409780bf144201860bd924122ba099450f90cd06da49cc866924122ba) (ReplayFast.packedGroup 6 0x4fc01f40139442004c02e8005000e000c03e8357004a288c51988b9000a000c25c869f005a1ad47ee8203007a616c39b808e805b068c01894f7202200b2036c84500d900c600381a305de01c403c880c805b00c4b1e800306b2498c0458a73033220346bb8f950d3e1cac64d91a7023200b449d880912de269cba94031800e27744ea8ba713b1004e02e8005000e000c510807d006200641ab802501f615b42f780a300250096012811d0359022e93192d102de2d14206407d81e61f341188a8b105202040e2406da4c61a2c03640798ca235ba038c9dd1b6e276202eca331456001400181a1080e0d640b0405589ea06c2021c1171465010610188b9007a089c0f4803780f216b2018c11b000900ae003800306b2279417e89dc80170f8c79b400580d60014597808d00060014005802b165e001c0a380372a8e0e2c020820106ae06f40f38151247e36449658081070200c447f4041800a2cbc001800b005639c4003803711a2196c3259547023e051c020804300aa276c54e86e714ea294c6fa8561018a0e940c3897080ab001473888d100ba2cba021c18f087901060028b2f1ce2234402e8144806f00140058e71165e2194020403187f62892015c005165e002c0038003028e2a046fb8e7111a20514054872506ae0804015401f833a00461f88036800b001c00f80112a8e0e2c002800300aa043a00ec147053a04e43214005803e08040fb8005003a195c2294005803e0044aa381f700aa010c7388201000a1bbc0188a33012a287a02ac011003e000c1ac84071442551c0fb811f0cd2074412e8261249206346818a9c8087080400f81f70532002c00f81f70022551c0418004803f004400183590b0239c400f807d00aa101c02188d12a8e2a8c32e865b0e4a05540e8405580aa01f400f8e710022001c001835911a2551c32e865b00e20e9457c8c77026228044f28a7f156233042b085e51bea22f202ac07d003e39c42c080110016001c468864b0ca2085451989f5151e0154549407d803e39c410088d114520176392802a803f001c0018147003e01f40088e7111a2002c000815f01160174519408b8c96080c001860302ea028c39e80eb02065884a5e81710272449a02ed7b5000607ac516405389b20b12000c2030006001c45b822d007a2d8c05e873b035e0002021c011145a28a402a89e880230044738808b11a607dc08f80430cb60a3c32b83a5026a29ba021c0971ce2001c005808b03ee234c02e86ef006219a408f800306b200440298071074a31dc00c8095154629fc727828b1d4a492422d819503524674021861e812f002c041805d81160352029c00b011607dc73888d30402001437780310cd2047c0418053074a0254551872500b9025673888d3074a017a002c11f1ce20a9465c92490e4a09842d38c7703b2267c002819304bd01c64f6807114a5022e00181470022001c00f807d86ae02a4514401f840239c451488d11c961c94279801e80a7287c008c00b000e000c1ac84070022011473881f711a6047c029807d007e196c532807113dd01f6003801100a6006400581f70c9601f46bd819c80fb004406a4053800e002c0228e7111a607dc08f80030266101c1ac87c101b62884029803f0cd2074412981cd2fea03fc60a81cf16621cec71f80f10f2a12545e2820480ef055cb8140118016012400580631ce2101c003800306b201dcb1e88d303ee047c008800b00c6001c00c80030266051c03e970307de01fe3df93d902ae15242488f25098616840a9407d8006002c0318163040a48fc07e807b81fe1efc9ec84e72d62123460a407782d6002a008c65b002202d4038c09703a1018e001813303ba0872006c13d2c79002e738800b000e000c75f814700c6101c1ab800d1451018e5148ebf1ce2000c1ac88d111a605542d3811f03a1016e00380ca8023280408b89f48017004404c800a803b39c40fb802b1b29002e008820100b639c475f800b10d6018c00e80712a8e234457583a7074a19a40ec81950b06227202ec28b00ee2a8a005cebf1ce2016c0088201000e249446888d314520174005811f0b062ca40aa80778e9e01ec44e4071853e297202ec00b000e04fc2f589e513b6056c4ee400b800e274c5258a6f14ca002c533405b8022101c5108ebf1ce2000c1ac88d303ee19ac334805a807f195c01f88d080b707440aa825915362a8c9d39872807f156c32b800306b223542c68265006b13d4084401180222cbc73882011d7e2344514802b8cba196c3a7815503b206540c980d3113900460088e7104023afc2c088d111a6047c51485a702aa1d3c0ec8191032a227401586ef012a15840648a7e8057234475f8a270cca28a400fc8d111a6047c2c0815502f21d3c49484b503b1004673880110ada2344325808a803b2a740a48a9a802315b47388ebf0022007c468801d0ca217bc513401f9d7e2a8c9d38140803b23443258f4e80233afc2d88e710b0208044688a2911a6047c3a781550b4e076448d856b032a2272005c33502b5001e03580070156000c0a38035003a007c005879f002200fc015873503a602bc46887b31d1900ae005800716550046005802b000e000c0a381f3025e18da005c01f007e035c01f801f006a00ac0bd80070006051c03f81f30c0e2b24468864b038e16bc46988ff08b60e2c114800b0366))) (q (q (ReplayFast.packedGroup 6 0x2354648838b0fee054c01acf0100dd00ae0088025000a00d40288e490072195c01588d5074e01c2015c02b000900e60088035004a001c0098003008e00e4021810e8073000c00280510026001c0a3804d11aa23441c587f7007200fc002879f000e000c0a380592fea16546c8845b03d9011e001800500a2004c0a3864b0cc2019c014804302a607ec6c880f9182a20a401c40438aa600143cf8003035e050c40d98568053001c001802914b200143cf814700b25fd4021801d1b22155c27281ec808704ac02040358086004c0798003028e01040a98059006a011c2ad858f0bd601b2023c025144100d60098003028e03cc0208153006a010c01280050f3e192c32b8a6f1bae46dc52f85f7008e1ce468881f11d8a01a2023c01301e600143cf804103da11b42a98003028e054c03a955f1052033c25082cd1b7a21a40a640438026009401a800301e60044002879f000e051c2a9804102a607b402c97f5053a067c02194f91b4a21a46a1404388b60094003802914b228845a78268808300143cf8003028604dc0674035800e0094026801301e600143cf8003028e288401a88d50716054c78081ec806b009480b402b97ce2aaa008c007004a001400980030342018401a80110096296402886570ab6101c1ac858f0056019481688d5006f01544684011800604cc002879f000e051c00880371052022401c8d871822305400e4037830604ea01ac013004a001400181a100a20184203800706b2019c026866111aa234413287f7007200dc01a902c806f000c0998147006e00fe0fd8153182a04740e64037800604cc00381472fea00dc6c8817080731cdc0934037800a1e7c001814700b204842ca845b01dd00960098005004a00540304025804a004c002879f000e000c03e8e49030a11e44008067005e00dc328849b19d6065a01bc203006d00be04081e910520782012c013000a1e7c001840703420184400818500ce58f4021804080271b6c002c06b002600140018147004a33940038b2f005e00fc023857f0072015c1c581f9021e5fd40d581a68073000c009802f004a2cbc0028039150205ca023c03f000600bc0128005000e051c7bc80e3036d00fe0178013000a000c0a3802519ca001c09981e507e621941c097f503f6072c0f782ed049900be0028085004b01ac0018013165e00140038147007e00940178057071607e402c97f5033e0feca99939500ba011c2508a58808f000c0098b2f004a00bc01f800700ae0e2c0028147008d0176026800922b6094202bc8d50176234a017c03f000e000c0098025165e00140a3801b005e011e0fc805922b62882017c013004a000c002838b035e00bc2bc889f1ff500be0098b2f00122352012c03f000a001c0018147008e0094452822703d207e42d68685035d00960238003007e00bc0028057002a009202bc38b035e234c34287f70449011e009803f005e01e45978a1f145a01cc82481691446246c4a7805700ba1a847608a90805f000c002807d004a001400181af08f60e2c04588d5114a07a464b402580060014009800706ae0094597814703f206f40408101005e36442628046805f2cbc0a3838107060934023802f0209022e00280031ff606ba03cc0070006004c002814725b215b411381e90b5a21d40fc405d80262cbca1f8a2680af58f4003800306b227544ec865101e900fe0018013165e00140038147026607941f981a1040a006401f820d00ae5fd40fd8153039636146ba8033005e01740bf80e5085e242408280270e1a1c2c38384e11fa648aa02ec0030026015c01f8407165e001c1ac817300122884b40880711aa156c60081b080af001400181a100260fcc102803f041a07940998b2f00ae357c2178123144a041447f800f03963f748df802680af015c001801303ca03845978a230586289a02bc0050006004c01f8b2f02fe037a01fc00300260fcc10281e5026600140038147052600fcbfa81fb02a6072c6ba8d85121200cc16496c70b7e1c3407288292a6d00fe009800307e608140f28b2f000a001c0188123029e36844148a25020a0844448824d001e072a018c133028e10bcb6382cf1a0a36140a980811cd9004e009806a805b02940014013802600140168007124900b6001800703420cda009c05d00ae004c0168a6f248a2ac2016c0790061004e02b803f00ba001c002801303b600b4039807114de195c468902d0fee21f2016c02d149501e603980718262041c45d918e806300c40b4800306b22fec63a8835023e01e2018c03114d100fe02b8013000a101c02e800703b600fc510405d946601740098005010a001400181471966287c0058a231aee28849398c6f00e101765198013000600140a38cb3080e001c0ed835900ae01745168a211576288c7a68bfb106a01e693381d080bb004c002814b0026001402b8003028e32cc20380b680af004c04280048027004c0be801300060d6455595711562147446888d315ea61cc729926726b100c60038ae5007d004e02e8013006228cc00395a70b02287c02b800b24e61cac5aa884f07ca01c2018c01300ba00c4519407192622b5445d88d111a619a49474031806215d425c869f143e49cc0058a2b0e5621140b3406d800e2732018c65722ba4904132802d24e600c42f5902d09ea04d2018c00700da2772016c581000e) (ReplayFast.packedGroup 5 0x2a3c3d889f48003004c0068e71000a28cc31b80110006051c000816511a60e2c0de923f145221843d881a4801b004c0028a330c6e001c00c80110006051c2038133009200340fb816d0c96005400d80ff003a00cc03f401d8022000cb8196b1247e081200dc0050c6e000c0998011000e00640a38163053a01fcb8140158406000c1118015044216b40ea846b182900561018003002200143cf8207010216840078d3d091a526c26d80272e06058c10280ff1da9004e00a8017000603cc00881a7031614240e28007002606bc1278090802f0214008401580263d0400240138006004c00881a70fee2344079881b038a051c39a80050f3e2cec0e4807d202e28849208028802700440018013165e2a047388173000600440098e7111661be40a388ff1156081c0fb88d30c960e2c11185ad02a2054c24f82130495004e009801b002a39c40fb88d30cae0a3c32e83a5002e29ba00ace710036004c0fb88d30c960e2c00a8a21143e0e9402f8a32802b0044002879f000622dc2ba84430926005407f81251829006e06d8013000604cc003814702e20544bfa8d90802707dc00d86510c96004c00880070076289c089885502ed006e0fb8e710c96004c1018011000a1e7c001814711a60e2c00a80ff1662006c2d4815102a616b4257821f1125006e10180110006081c040803d003603dc074802700a6305200dc011000603fc59880050f3e051c0dd807b0f22085c0494015828e0a740cf8bb30c85004e0318011800a001c0018147002600445978015037e1e9c3d581c102ba01f407981c30082054c00d97f50c9a0a740dc80b30af2154c1054015800600445978005000e005400e802500a2027c0874025802a001400e8007000600440308b2f00261e7c0a3802f100207e4033838b16c90076008800500c2000c009879f000e051c09981e507e60a4c102801d2fea054c0fd81cb1b0a35d4164970b1b1e16fa00ec007000620046d08030802b00445978013000a000c0a380f3003a0054562803f0ab6195c8ae838b0049005600a8012803b0044597801d0cae006e0088b2f0ab6004c00181a1000e01f400d80f3028e0104012cb1102a50076001801300fa2882008c06b000a00940158ac50022195c468817d2ae10046012802b007e004c002806101e62b140088007000600e400e864b0cea19e40d781c5012200d200ec00301e600143cf8007028e010c0d781c52fea0a740cf801d027253e445286451a9e1db2021c003000a1e7c23b821b06fa01bc4528737182a13fc323403f800a0184009800700b61e9c060403980260014015806101e6009456280070006051c50b804d0cc2)) (q (ReplayFast.packedGroup 3 0xd6451086570b1a00dc8ae4009800e002c008800103b605cc00487f7004240bc3b1400d800a1e7c0008011036a1cd47fd80270016001c00980190006051c659802d01f2185c03b81628017005c000c01300220014001863700022cbc540801a8003004c0028011000e28cc7388001008a013c0078c9111a607dc006811f0cae020c50f8087074a29d400580a6801f004c0028001009e001c0088e710c6e00640018147192207dc32b801f001b005400240018026001431b8007003200443cf8003028e00341ab80010c06154c0508b9508ea06bc0d681510102166c007810301d500060008013003700140fb8651002b) (q (ReplayFast.packedGroup 1 0x600080110e6a3fec00181af0016004c003810e801300143cf8001002206d439a8ffb004e042c203800d00120274005812d000e004400081db0006) (ReplayFast.packedGroup 0 0x481806b002600140118a2d0022000c0008df70011))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h53 h58 h59 h61 h64 h91 h100 h122 h125 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u53 Z2758 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4047,Z951,Z951⟩,(R Z1583 u91 91),Z2259⟩,⟨⟨Z466,Z2889,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2363⟩,⟨⟨Z625,Z3257,Z625,Z625⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1944 70),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z778,Z3602,Z778,Z778⟩,(R Z1476 u125 125),Z2117,Z2625⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2794,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,(R (R Z4066 u27 27) u91 91),Z989,Z989⟩,Z1621,Z2289⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u121 Z2937 121),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1153 71),Z4151,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1828 100),Z2383⟩,⟨⟨(R Z656 u142 142),Z3352,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1321 u122 122),(R u7 Z1977 7),Z2488⟩,⟨⟨(R u65 Z824 65),Z3663,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2158,Z2648⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2814,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u53 Z1022 53),Z4084,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1655 1),(R Z2323 u125 125)⟩,⟨⟨Z561,Z3098,Z561,Z561⟩,Z1191,(R u100 Z1847 100),Z2404⟩,⟨⟨(R u7 Z695 7),Z3415,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R (R Z2033 u8 8) u36 36),Z2541⟩,⟨⟨Z863,Z3823,Z863,Z863⟩,Z1516,Z2202,Z2680⟩⟩,⟨⟨⟨Z431,(R Z2853 u117 117),Z431,Z431⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2341⟩,⟨⟨Z580,(R (R (R Z3206 u122 122) u125 125) u128 128),Z580,Z580⟩,(R u57 Z1226 57),(R (R Z1904 u69 69) u117 117),Z2427⟩,⟨⟨(R u71 Z732 71),Z3498,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,(R u57 Z2076 57),Z2579⟩,⟨⟨(R Z896 u66 66),Z4029,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,Z2229,(R u53 Z2703 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u53 Z2762 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z972 u148 148),Z4052,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1590,(R u100 Z2263 100)⟩,⟨⟨(R Z472 u66 66),Z2901,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1124 7),Z4137,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1773 100),Z2368⟩,⟨⟨(R Z631 u69 69),(R (R Z3261 u125 125) u128 128),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1298,(R u70 Z1950 70),Z2466⟩,⟨⟨(R Z787 u72 72),Z3613,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1480 u125 125),Z2128,Z2632⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2801 u117 117),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,(R (R Z4070 u27 27) u91 91),Z994,Z994⟩,Z1634,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u121 Z2944 121),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,(R u100 Z1832 100),Z2387⟩,⟨⟨(R u70 Z668 70),Z3375,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u71 Z1993 71),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z832 65),Z3689,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,(R Z2166 u122 122),Z2654⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u53 Z2819 53),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,(R u65 Z1673 65),(R Z2328 u125 125)⟩,⟨⟨Z566,(R Z3102 u122 122),Z566,Z566⟩,Z1198,(R u100 Z1851 100),Z2412⟩,⟨⟨(R u7 Z703 7),Z3441,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,(R u100 Z2043 100),Z2551⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,Z1520,Z2214,Z2684⟩⟩,⟨⟨⟨Z440,(R Z2858 u117 117),Z440,Z440⟩,⟨(R u70 Z1089 70),Z4119,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1720 100),Z2346⟩,⟨⟨(R Z601 u5 5),(R (R Z3210 u122 122) u128 128),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1249 121),(R u6 Z1914 6),Z2432⟩,⟨⟨Z749,Z3517,Z749,Z749⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2083 57),(R Z2588 u122 122)⟩,⟨⟨Z905,(R (R Z4033 u27 27) u91 91),Z905,Z905⟩,Z1550,Z2236,(R u53 Z2712 53)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2767,Z141,Z141⟩,⟨Z978,Z4056,Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),(R u100 Z2267 100)⟩,⟨⟨Z481,(R Z2909 u128 128),Z481,Z481⟩,⟨(R u7 Z1130 7),Z4141,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1778 100),Z2374⟩,⟨⟨(R u6 Z641 6),Z3319,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1306,(R u7 Z1962 7),Z2474⟩,⟨⟨(R u1 Z795 1),Z3637,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,(R (R Z2141 u58 58) u170 170),Z2640⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2806,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,(R (R Z4075 u27 27) u91 91),Z999,Z999⟩,(R Z1638 u128 128),Z2306⟩,⟨⟨(R Z551 u140 140),(R u121 Z3028 121),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1176,Z4164,Z1176,Z1176⟩,(R u100 Z1837 100),Z2392⟩,⟨⟨(R u70 Z676 70),Z3382,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u71 Z2000 71),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z840,Z3697,Z840,Z840⟩,Z1506,Z2170,Z2662⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2824,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4094,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1681 65),Z2332⟩,⟨⟨Z570,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z570,Z570⟩,Z1207,(R u53 Z1869 53),Z2416⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u91 91),Z2051,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z880,Z4019,Z880,Z880⟩,Z1526,Z2219,Z2688⟩⟩,⟨⟨⟨Z450,(R (R Z2880 u64 64) u184 184),Z450,Z450⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,Z2354⟩,⟨⟨Z609,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z609,Z609⟩,(R u121 Z1261 121),(R u6 Z1921 6),Z2437⟩,⟨⟨(R Z760 u8 8),Z3525,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2098 121),(R Z2593 u122 122)⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1563,(R u100 Z2251 100),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2790,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z984,Z4061,Z984,Z984⟩,Z1615,Z2276⟩,⟨⟨Z501,(R u57 Z2927 57),Z501,Z501⟩,⟨(R u71 Z1146 71),Z4146,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2379⟩,⟨⟨(R u6 Z648 6),Z3325,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1317 u122 122),(R u7 Z1971 7),(R Z2484 u128 128)⟩,⟨⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2150,Z2644⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u53 Z2810 53),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z4080,Z1003,Z1003⟩,(R u1 Z1647 1),Z2313⟩,⟨⟨Z556,(R Z3050 u91 91),Z556,Z556⟩,(R Z1186 u8 8),(R u100 Z1841 100),Z2396⟩,⟨⟨Z686,Z3388,Z686,Z686⟩,(R Z1400 u27 27),Z2005,(R u121 Z2523 121)⟩,⟨⟨Z854,Z3749,Z854,Z854⟩,Z1511,(R (R Z2193 u59 59) u171 171),(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z421,Z2840,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4099,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1687,Z2336⟩,⟨⟨Z576,(R (R (R Z3183 u58 58) u61 61) u190 190),Z576,Z576⟩,(R Z1214 u72 72),Z1883,Z2421⟩,⟨⟨(R u71 Z726 71),Z3489,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u57 Z2067 57),Z2570⟩,⟨⟨Z889,Z4024,Z889,Z889⟩,Z1533,Z2223,(R u100 Z2692 100)⟩⟩,⟨⟨⟨Z457,(R (R Z2884 u64 64) u184 184),Z457,Z457⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1733 100),Z2359⟩,⟨⟨Z616,(R (R (R Z3237 u59 59) u61 61) u191 191),Z616,Z616⟩,Z1275,(R u70 Z1935 70),Z2450⟩,⟨⟨Z771,Z3550,Z771,Z771⟩,Z1462,(R u121 Z2106 121),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4042,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1575,Z2255,(R u53 Z2754 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u53 Z2759 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,(R (R Z4048 u27 27) u91 91),Z952,Z952⟩,(R Z1585 u91 91),(R u100 Z2260 100)⟩,⟨⟨(R Z468 u66 66),Z2891,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2365⟩,⟨⟨(R Z627 u69 69),(R (R Z3258 u125 125) u128 128),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1946 70),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z781,Z3606,Z781,Z781⟩,(R Z1477 u125 125),Z2122,Z2626⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2796,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,(R (R Z4067 u27 27) u91 91),Z990,Z990⟩,Z1624,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z522 u67 67),(R u121 Z2938 121),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1155 71),Z4152,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1829 100),Z2384⟩,⟨⟨(R u70 Z661 70),Z3353,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u7 Z1978 7),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z826 65),Z3665,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,Z2161,Z2649⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2815,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4086,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),(R Z2325 u125 125)⟩,⟨⟨Z563,(R (R Z3099 u122 122) u128 128),Z563,Z563⟩,Z1193,(R u100 Z1848 100),Z2409⟩,⟨⟨(R u7 Z697 7),Z3417,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R (R Z2034 u8 8) u36 36),Z2545⟩,⟨⟨(R Z866 u2 2),Z3854,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,Z2203,(R u100 Z2681 100)⟩⟩,⟨⟨⟨Z433,(R Z2854 u117 117),Z433,Z433⟩,⟨(R u6 Z1076 6),Z4115,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2342⟩,⟨⟨Z590,(R (R (R Z3207 u122 122) u125 125) u128 128),Z590,Z590⟩,(R u57 Z1234 57),Z1905,Z2429⟩,⟨⟨Z735,Z3500,Z735,Z735⟩,Z1434,(R u57 Z2078 57),Z2580⟩,⟨⟨(R Z897 u66 66),Z4030,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1543,Z2230,(R u53 Z2704 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u148 148),Z4053,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1598,(R u100 Z2264 100)⟩,⟨⟨(R Z473 u66 66),(R Z2906 u128 128),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1126 7),Z4138,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1774 100),Z2369⟩,⟨⟨Z633,(R Z3263 u125 125),Z633,Z633⟩,Z1300,(R u70 Z1951 70),Z2468⟩,⟨⟨(R Z789 u72 72),Z3632,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1481,Z2135,Z2637⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2802 u117 117),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,(R (R Z4071 u27 27) u91 91),Z995,Z995⟩,(R Z1635 u128 128),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z527,(R (R (R u121 Z2945 121) u122 122) u125 125),Z527,Z527⟩,⟨Z1168,Z4157,Z1168,Z1168⟩,(R u100 Z1833 100),Z2388⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u71 Z1994 71),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u65 Z834 65),Z3690,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1500,(R Z2167 u122 122),Z2656⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u53 Z2820 53),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1041,Z4091,Z1041,Z1041⟩,(R u65 Z1675 65),Z2329⟩,⟨⟨Z567,(R (R Z3104 u122 122) u128 128),Z567,Z567⟩,Z1200,Z1852,Z2413⟩,⟨⟨(R u7 Z706 7),Z3443,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,Z2045,Z2560⟩,⟨⟨Z875,Z4016,Z875,Z875⟩,Z1522,Z2216,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2859,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1721 100),Z2348⟩,⟨⟨(R Z602 u5 5),Z3211,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1251 121),(R u6 Z1915 6),Z2433⟩,⟨⟨Z752,Z3519,Z752,Z752⟩,(R (R Z1451 u61 61) u157 157),Z2086,(R Z2589 u122 122)⟩,⟨⟨Z911,Z4034,Z911,Z911⟩,(R Z1555 u27 27),Z2239,(R (R (R u53 Z2721 53) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2768,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z979,Z4057,Z979,Z979⟩,(R (R Z1612 u64 64) u160 160),Z2268⟩,⟨⟨Z487,(R Z2910 u128 128),Z487,Z487⟩,⟨(R u71 Z1139 71),Z4143,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1780 100),Z2376⟩,⟨⟨(R u6 Z642 6),Z3320,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1307,(R u7 Z1965 7),Z2476⟩,⟨⟨(R u1 Z798 1),Z3639,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R (R Z2142 u58 58) u170 170),Z2641⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u53 Z2807 53),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,(R (R Z4076 u27 27) u91 91),Z1000,Z1000⟩,(R Z1639 u128 128),Z2307⟩,⟨⟨(R Z552 u140 140),(R u121 Z3036 121),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1178,Z4165,Z1178,Z1178⟩,(R u100 Z1838 100),Z2393⟩,⟨⟨(R u70 Z677 70),Z3384,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u71 Z2002 71),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z845,Z3703,Z845,Z845⟩,Z1508,Z2181,Z2665⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2837,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,(R u65 Z1682 65),Z2333⟩,⟨⟨Z572,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z572,Z572⟩,(R Z1210 u72 72),(R Z1874 u5 5),Z2418⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1424 u91 91),(R u100 Z2054 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,Z1528,Z2220,(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z451,(R (R Z2881 u64 64) u184 184),Z451,Z451⟩,⟨(R u70 Z1099 70),Z4124,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,Z2356⟩,⟨⟨Z610,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z610,Z610⟩,(R Z1263 u91 91),(R u6 Z1923 6),Z2439⟩,⟨⟨(R Z761 u8 8),Z3545,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1456,(R u121 Z2100 121),Z2594⟩,⟨⟨Z928,Z4039,Z928,Z928⟩,Z1564,Z2252,(R (R (R u53 Z2725 53) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2791,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z4062,Z985,Z985⟩,Z1616,Z2278⟩,⟨⟨Z504,(R u57 Z2928 57),Z504,Z504⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1798 u67 67),Z2380⟩,⟨⟨(R u6 Z650 6),Z3327,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1318 u122 122),(R u7 Z1973 7),(R Z2485 u128 128)⟩,⟨⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2152,Z2645⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2811,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,(R u1 Z1649 1),Z2315⟩,⟨⟨Z557,Z3052,Z557,Z557⟩,(R Z1187 u8 8),(R u100 Z1842 100),Z2398⟩,⟨⟨(R u7 Z688 7),Z3390,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,Z2011,(R u121 Z2528 121)⟩,⟨⟨Z856,Z3754,Z856,Z856⟩,Z1512,(R (R Z2194 u59 59) u171 171),Z2677⟩⟩,⟨⟨⟨Z424,Z2841,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2337⟩,⟨⟨Z577,(R (R (R Z3184 u58 58) u64 64) u190 190),Z577,Z577⟩,Z1216,Z1889,Z2422⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1429,(R u57 Z2070 57),Z2571⟩,⟨⟨(R Z892 u66 66),Z4025,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1534,Z2224,(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z459,(R (R Z2885 u64 64) u184 184),Z459,Z459⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,Z1736,Z2360⟩,⟨⟨Z618,Z3254,Z618,Z618⟩,Z1277,(R u70 Z1938 70),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z772,Z3553,Z772,Z772⟩,Z1466,(R u121 Z2107 121),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4044,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1576,Z2256,(R u53 Z2755 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u53 Z2760 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,Z4049,Z957,Z957⟩,(R Z1586 u91 91),Z2261⟩,⟨⟨(R Z469 u66 66),Z2895,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1768 u3 3) u36 36),Z2366⟩,⟨⟨(R Z628 u69 69),(R (R Z3259 u125 125) u128 128),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),Z2463⟩,⟨⟨Z784,Z3610,Z784,Z784⟩,(R Z1478 u125 125),Z2124,Z2627⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2797,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,(R (R Z4068 u27 27) u91 91),Z991,Z991⟩,Z1625,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u121 Z2942 121),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1830 100),Z2385⟩,⟨⟨(R u70 Z664 70),Z3372,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u71 Z1988 71),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u65 Z828 65),Z3668,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1496,(R Z2164 u122 122),Z2651⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u53 Z2817 53),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1031,Z4087,Z1031,Z1031⟩,(R u1 Z1659 1),(R Z2326 u125 125)⟩,⟨⟨Z564,(R (R Z3100 u122 122) u128 128),Z564,Z564⟩,Z1194,(R u100 Z1849 100),Z2410⟩,⟨⟨(R u7 Z700 7),Z3427,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u100 Z2038 100),Z2547⟩,⟨⟨(R Z868 u2 2),Z3866,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,Z2206,Z2682⟩⟩,⟨⟨⟨Z434,(R Z2855 u117 117),Z434,Z434⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1715 u2 2) u36 36),Z2343⟩,⟨⟨Z596,(R (R Z3208 u125 125) u128 128),Z596,Z596⟩,(R u57 Z1235 57),(R u6 Z1909 6),Z2430⟩,⟨⟨Z739,Z3501,Z739,Z739⟩,Z1439,(R u57 Z2080 57),Z2583⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,Z1544,Z2233,(R u53 Z2706 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2765,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z975 u148 148),Z4054,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1601,Z2265⟩,⟨⟨Z474,(R Z2907 u128 128),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1775 100),Z2371⟩,⟨⟨(R u6 Z635 6),Z3317,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1301,Z1952,Z2470⟩,⟨⟨(R Z791 u72 72),Z3633,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1482,(R (R Z2138 u58 58) u170 170),Z2638⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2803 u117 117),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z997,(R (R Z4073 u27 27) u91 91),Z997,Z997⟩,(R Z1636 u128 128),Z2303⟩,⟨⟨Z528,(R u121 Z3026 121),Z528,Z528⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,(R u100 Z1835 100),Z2389⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u71 Z1997 71),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z835 65),Z3691,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1502,(R Z2168 u122 122),Z2658⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u53 Z2821 53),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4092,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1676 65),Z2330⟩,⟨⟨Z568,Z3158,Z568,Z568⟩,Z1202,(R u53 Z1860 53),Z2414⟩,⟨⟨(R Z709 u143 143),Z3445,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1421,(R u100 Z2048 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z876,(R (R Z4017 u27 27) u91 91),Z876,Z876⟩,Z1523,Z2217,Z2686⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2862,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1722 100),Z2351⟩,⟨⟨(R Z606 u5 5),Z3231,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u121 Z1252 121),(R u6 Z1918 6),Z2434⟩,⟨⟨Z755,Z3521,Z755,Z755⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2093 121),(R Z2591 u122 122)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4035,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1560 u27 27),Z2242,(R (R (R u53 Z2722 53) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2770,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z980,Z4059,Z980,Z980⟩,(R (R Z1613 u64 64) u160 160),(R u100 Z2269 100)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z2911 u128 128),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1142 71),Z4144,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2377⟩,⟨⟨(R u6 Z644 6),Z3321,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1309,(R u7 Z1967 7),(R Z2482 u128 128)⟩,⟨⟨(R u1 Z800 1),Z3641,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,(R (R Z2143 u58 58) u170 170),Z2642⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u53 Z2808 53),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1001,Z4077,Z1001,Z1001⟩,Z1640,Z2309⟩,⟨⟨(R Z553 u140 140),(R u121 Z3037 121),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1181,Z4166,Z1181,Z1181⟩,(R u100 Z1839 100),Z2394⟩,⟨⟨(R u70 Z679 70),Z3385,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u71 Z2003 71),(R u121 Z2516 121)⟩,⟨⟨Z847,Z3742,Z847,Z847⟩,Z1509,Z2188,Z2674⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2838,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1060 6),Z4096,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2334⟩,⟨⟨Z574,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z574,Z574⟩,(R Z1212 u72 72),Z1879,Z2419⟩,⟨⟨(R u71 Z721 71),Z3472,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1425 u91 91),(R Z2061 u72 72),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,Z1531,Z2221,(R u100 Z2690 100)⟩⟩,⟨⟨⟨Z453,(R Z2882 u184 184),Z453,Z453⟩,⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1730 100),Z2357⟩,⟨⟨Z612,(R (R (R Z3235 u61 61) u64 64) u191 191),Z612,Z612⟩,Z1269,(R u6 Z1924 6),Z2440⟩,⟨⟨(R Z763 u8 8),Z3546,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1457,(R u121 Z2102 121),Z2606⟩,⟨⟨Z931,Z4040,Z931,Z931⟩,Z1569,Z2253,(R (R (R u53 Z2726 53) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2792,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,(R (R Z4063 u27 27) u91 91),Z986,Z986⟩,Z1618,Z2281⟩,⟨⟨Z507,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z507,Z507⟩,⟨(R u71 Z1150 71),Z4149,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1826 100),Z2381⟩,⟨⟨(R u6 Z651 6),Z3328,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1319 u122 122),(R u7 Z1974 7),(R Z2486 u128 128)⟩,⟨⟨(R Z814 u145 145),Z3651,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,Z2154,Z2646⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2812,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u53 Z1013 53),Z4082,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1650 1),Z2317⟩,⟨⟨Z559,Z3087,Z559,Z559⟩,(R Z1189 u8 8),(R u100 Z1844 100),Z2399⟩,⟨⟨(R u7 Z691 7),Z3412,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,Z2019,(R u121 Z2529 121)⟩,⟨⟨Z858,Z3756,Z858,Z858⟩,Z1513,(R (R Z2195 u59 59) u171 171),Z2678⟩⟩,⟨⟨⟨Z425,Z2849,Z425,Z425⟩,⟨(R u6 Z1071 6),Z4101,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2339⟩,⟨⟨Z578,Z3204,Z578,Z578⟩,(R u57 Z1223 57),(R (R Z1901 u69 69) u117 117),Z2424⟩,⟨⟨(R u71 Z729 71),Z3495,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R u57 Z2072 57),Z2574⟩,⟨⟨(R Z894 u66 66),Z4026,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1536,Z2226,Z2695⟩⟩,⟨⟨⟨Z460,Z2886,Z460,Z460⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,(R Z1744 u66 66),Z2361⟩,⟨⟨Z619,Z3255,Z619,Z619⟩,Z1283,(R u70 Z1940 70),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z775,Z3555,Z775,Z775⟩,Z1468,(R u121 Z2109 121),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4045,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1581 u91 91),(R u100 Z2257 100),(R u53 Z2756 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u53 Z2761 53),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z958,Z4050,Z958,Z958⟩,Z1587,Z2262⟩,⟨⟨(R Z471 u66 66),Z2897,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1122 7),Z4136,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1769 u3 3) u36 36),Z2367⟩,⟨⟨(R Z630 u69 69),(R (R Z3260 u125 125) u128 128),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1949 70),Z2465⟩,⟨⟨(R Z786 u72 72),Z3611,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1479 u125 125),Z2126,Z2629⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2800 u117 117),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z992,(R (R Z4069 u27 27) u91 91),Z992,Z992⟩,Z1627,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u121 Z2943 121),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R u100 Z1831 100),Z2386⟩,⟨⟨(R u70 Z667 70),Z3373,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u71 Z1991 71),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z830 65),Z3670,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,Z2165,Z2652⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u53 Z2818 53),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,(R u65 Z1670 65),(R Z2327 u125 125)⟩,⟨⟨Z565,(R (R Z3101 u122 122) u128 128),Z565,Z565⟩,Z1196,(R u100 Z1850 100),Z2411⟩,⟨⟨(R u7 Z701 7),Z3430,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,(R u100 Z2042 100),Z2548⟩,⟨⟨Z872,Z3868,Z872,Z872⟩,Z1519,Z2209,(R u100 Z2683 100)⟩⟩,⟨⟨⟨Z437,(R Z2856 u117 117),Z437,Z437⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1716 u2 2) u36 36),Z2345⟩,⟨⟨Z599,(R (R Z3209 u122 122) u125 125),Z599,Z599⟩,(R Z1237 u27 27),(R u6 Z1912 6),Z2431⟩,⟨⟨Z746,Z3505,Z746,Z746⟩,Z1445,(R u57 Z2081 57),Z2586⟩,⟨⟨Z902,Z4032,Z902,Z902⟩,Z1549,Z2235,(R u53 Z2707 53)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2766,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z977 u148 148),Z4055,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u100 Z2266 100)⟩,⟨⟨Z478,Z2908,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4140,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1777 100),Z2372⟩,⟨⟨(R u6 Z638 6),Z3318,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1303,Z1958,Z2472⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,Z1483,(R (R Z2140 u58 58) u170 170),Z2639⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2804 u117 117),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,(R (R Z4074 u27 27) u91 91),Z998,Z998⟩,(R Z1637 u128 128),Z2304⟩,⟨⟨(R Z550 u140 140),(R u121 Z3027 121),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,(R u100 Z1836 100),Z2390⟩,⟨⟨(R u70 Z674 70),Z3380,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u71 Z1999 71),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z837 65),Z3696,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1505,(R Z2169 u122 122),Z2660⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2823,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4093,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1679 65),Z2331⟩,⟨⟨Z569,Z3178,Z569,Z569⟩,Z1204,(R u53 Z1866 53),Z2415⟩,⟨⟨(R u71 Z714 71),Z3446,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u91 91),(R u100 Z2049 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,Z1525,Z2218,(R u100 Z2687 100)⟩⟩,⟨⟨⟨Z448,Z2875,Z448,Z448⟩,⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2353⟩,⟨⟨Z607,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z607,Z607⟩,(R u121 Z1260 121),(R u6 Z1920 6),Z2435⟩,⟨⟨Z758,Z3524,Z758,Z758⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2096 121),(R Z2592 u122 122)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4037,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1562,Z2250,(R (R u53 Z2723 53) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2771,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z982,Z4060,Z982,Z982⟩,Z1614,Z2272⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u57 Z2926 57),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1144 71),Z4145,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2378⟩,⟨⟨(R u6 Z647 6),Z3323,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1312,(R u7 Z1968 7),Z2483⟩,⟨⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2147,Z2643⟩⟩,⟨⟨⟨Z368,(R u53 Z2809 53),Z368,Z368⟩,⟨Z1002,Z4079,Z1002,Z1002⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨Z554,(R u121 Z3039 121),Z554,Z554⟩,⟨(R Z1184 u8 8),Z4167,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1840 100),Z2395⟩,⟨⟨Z682,Z3386,Z682,Z682⟩,Z1395,(R u71 Z2004 71),(R u121 Z2522 121)⟩,⟨⟨Z849,Z3746,Z849,Z849⟩,Z1510,(R (R Z2191 u59 59) u171 171),Z2675⟩⟩,⟨⟨⟨Z417,Z2839,Z417,Z417⟩,⟨(R u6 Z1063 6),Z4098,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2335⟩,⟨⟨Z575,(R (R (R Z3182 u61 61) u64 64) u190 190),Z575,Z575⟩,(R Z1213 u72 72),Z1880,Z2420⟩,⟨⟨(R u71 Z723 71),Z3488,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u91 91),Z2064,Z2568⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,Z1532,Z2222,Z2691⟩⟩,⟨⟨⟨Z454,(R (R Z2883 u64 64) u184 184),Z454,Z454⟩,⟨(R u70 Z1102 70),Z4126,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1731 100),Z2358⟩,⟨⟨Z613,(R (R (R Z3236 u59 59) u64 64) u191 191),Z613,Z613⟩,Z1274,(R u6 Z1925 6),Z2444⟩,⟨⟨Z769,Z3547,Z769,Z769⟩,Z1460,(R u121 Z2104 121),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z937,Z4041,Z937,Z937⟩,Z1570,(R u100 Z2254 100),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2793,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z988,(R (R Z4064 u27 27) u91 91),Z988,Z988⟩,Z1619,Z2283⟩,⟨⟨Z513,(R u121 Z2936 121),Z513,Z513⟩,⟨(R u71 Z1152 71),Z4150,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1827 100),Z2382⟩,⟨⟨(R u6 Z653 6),Z3351,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1320 u122 122),(R u7 Z1976 7),(R Z2487 u128 128)⟩,⟨⟨(R u65 Z821 65),Z3661,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2156,Z2647⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2813,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u53 Z1019 53),Z4083,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1653 1),Z2320⟩,⟨⟨Z560,Z3088,Z560,Z560⟩,Z1190,(R u100 Z1846 100),Z2401⟩,⟨⟨(R u7 Z694 7),Z3413,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,Z2025,(R Z2537 u117 117)⟩,⟨⟨Z860,Z3757,Z860,Z860⟩,Z1514,Z2201,(R u100 Z2679 100)⟩⟩,⟨⟨⟨Z428,Z2850,Z428,Z428⟩,⟨(R u6 Z1073 6),Z4113,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,Z2340⟩,⟨⟨Z579,(R (R (R Z3205 u122 122) u125 125) u128 128),Z579,Z579⟩,(R u57 Z1225 57),(R (R Z1902 u69 69) u117 117),Z2425⟩,⟨⟨(R u71 Z730 71),Z3496,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R u57 Z2074 57),Z2577⟩,⟨⟨(R Z895 u66 66),Z4028,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1537,Z2227,(R u53 Z2701 53)⟩⟩,⟨⟨⟨Z463,Z2888,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2362⟩,⟨⟨Z622,Z3256,Z622,Z622⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1941 70),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z777,Z3585,Z777,Z777⟩,Z1475,Z2112,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4046,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1582 u91 91),(R u100 Z2258 100),(R u53 Z2757 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
