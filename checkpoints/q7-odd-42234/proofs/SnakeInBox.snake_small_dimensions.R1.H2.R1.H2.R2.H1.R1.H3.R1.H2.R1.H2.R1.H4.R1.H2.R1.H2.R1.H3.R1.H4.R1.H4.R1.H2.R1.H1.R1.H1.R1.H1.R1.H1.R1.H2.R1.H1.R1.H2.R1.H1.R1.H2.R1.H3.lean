import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2464409 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 55531042086981) (lf 8389500973)) (node (node (lf 1433759) (lf 11274616837) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 6375989319) (lf 140754468831452)) (node (node (lf 87421443301523) (lf 12214255633) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973036711958) (lf 118761685827734) (lf 3326229)) (node (node (lf 14832345237) (lf 12214648886) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 1144036915530088654) (lf 3350935))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (lf 57727649128487) (lf 56630687948871) (lf 17114718415)) (node (node (lf 3422724115) (lf 819205) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 663631) (lf 140754603065566)) (node (node (lf 13745439023113) (lf 16643981329) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 12765696389844702937114) (lf 3490077)) (node (node (lf 10805829783) (lf 819272) (lf 10805829783) (lf 10805829783)) (lf 4228341807) (lf 13134568226422339960868) (lf 3211591))) (node (node (node (lf 684626317392527492) (lf 3539321) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034123400) (lf 1486230763086635074) (lf 2039929)) (node (node (lf 46732801122323) (lf 11274616839) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 6107586579) (lf 3326211)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 32439015923739) (lf 139103053717709) (lf 3457321)) (node (node (lf 270361) (lf 138552827412566) (lf 270361) (lf 270361)) (lf 140200551866551) (lf 7047274537) (lf 3391821))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 14832738507) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 819207) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 120960574849172) (lf 3244301)) (node (node (lf 981886983952629915) (lf 102266661453876) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 8523603999) (lf 3522869)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (lf 175925887369248) (lf 1958125) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (lf 56628540203047) (lf 13691822212) (lf 16980484301)) (node (node (lf 1187857) (lf 12214255621) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 14027448519) (lf 2089087)) (node (node (lf 118208171548823) (lf 589841) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 136903762043033) (lf 3277079)) (node (node (lf 2214846491) (lf 12482838586) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 1144036915261587614) (lf 3473729))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (lf 10920940892388331929636) (lf 13826056326) (lf 7449976881)) (node (node (lf 5570224147) (lf 16643981317) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 663625) (lf 141304359002361)) (node (node (lf 1261025489527685128) (lf 17046683665) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614182553) (lf 122610379350171) (lf 3391779)) (node (node (lf 12819095707) (lf 17046683720) (lf 12819095707) (lf 12819095707)) (lf 4228309023) (lf 1612349146718330918) (lf 3375433))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 1342104577880981547) (lf 14698537163) (lf 25233924200)) (node (node (lf 46732801187861) (lf 12214255623) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 186922681647172) (lf 3482023)) (node (node (lf 10404224882845128286226) (lf 100066832859176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550600218) (lf 1135028616763703452) (lf 3195179)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 8121032805) (lf 3391829))) (node (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (lf 7315365933) (lf 14832738501) (lf 8255135803)) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 52232641470487) (lf 3162383)) (node (node (lf 4093878299) (lf 119858847760436) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 69825364451407) (lf 3473719)) (node (lf 88253503491431971867082756) (lf 5033746499) (lf 1941675) (lf 3342687)))) (node (node (node (node (lf 9798992004) (lf 3309933) (lf 9798992004) (lf 9798992004)) (lf 100617059377319) (lf 47833655337027) (lf 8523735143)) (node (node (lf 663569) (lf 589829) (lf 663569) (lf 663569)) (lf 4228243495) (lf 14966972615) (lf 1720444884832075838)) (node (node (lf 118209782145171) (lf 14362001425) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 136354006220952) (lf 3424537)) (node (node (lf 2080595991) (lf 12483067962) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 193520355377184) (lf 3391811))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 92919941079177) (lf 12101532530700077023300) (lf 1657385143260479568)) (node (node (lf 10134659219) (lf 17046683653) (lf 10134659219) (lf 10134659219)) (lf 401455) (lf 5839167571) (lf 3162371)) (node (node (lf 119307817394327) (lf 100065759117336) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424628641944) (lf 999920078253801626) (lf 3227941)) (node (node (lf 14966841503) (lf 14227914836) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 1612349146650951718) (lf 3490121))) (node (node (node (lf 630829) (lf 3375485) (lf 630829) (lf 630829)) (lf 12550791339) (lf 5167996997) (lf 141303956054201)) (node (node (lf 117108257235091) (lf 589831) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 186922681532436) (lf 3178761)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 6376087639) (lf 3391789)) (node (node (lf 3422871587) (lf 16643981412) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 66527500738601) (lf 3539285))) (node (node (node (lf 647199) (lf 1089543) (lf 647199) (lf 647199)) (lf 12684992683) (lf 1695823) (lf 1711436586065690684)) (node (node (lf 47830836387863) (lf 17046683655) (lf 47830836387863) (lf 47830836387863)) (lf 103366241058964) (lf 1540282755446358038) (lf 3293455)) (node (node (lf 10478020867438799962132) (lf 138550545711156) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723570860077) (lf 105785658223678075989245982) (lf 3391803)) (node (lf 94569275629700) (lf 46734143692867) (lf 16040681643) (lf 3473761)))) (node (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 56630687899719) (lf 8523735087)) (node (node (lf 1712273) (lf 14362001413) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 1712209) (lf 141304358887647)) (node (node (lf 7896026205551489900678) (lf 819217) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107974297) (lf 67626341195803) (lf 3162395)) (node (node (lf 6375596055) (lf 139650460008506) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 1603340847951945796) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 12101532530700077006856) (lf 1007699)) (node (node (lf 1220629) (lf 1105937) (lf 1220629) (lf 1220629)) (lf 401449) (lf 6107619411) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 117657945423896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399003) (lf 139103053766869) (lf 3309863)) (node (node (lf 270367) (lf 119861129461846) (lf 270367) (lf 270367)) (lf 69823216672799) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 1679505) (lf 3473789) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 7315497029) (lf 140754200232120)) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 121510330671253) (lf 3293449)) (node (node (lf 120409073901723) (lf 136350717116456) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 6376054863) (lf 3391797)) (node (node (lf 55528088969251) (lf 16912449638) (lf 55528088969251) (lf 55528088969251)) (lf 175926021685296) (lf 7047028777) (lf 3473751))) (node (node (node (lf 1695889) (lf 1089553) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 7449747535) (lf 141304224653533)) (node (node (lf 47832447049751) (lf 11274616849) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680279) (lf 122610110881943) (lf 3178773)) (node (node (lf 10805813397) (lf 116560447045686) (lf 10805813397) (lf 10805813397)) (lf 8389107765) (lf 140202699612367) (lf 3277117)) (node (lf 30239321546787) (lf 55531042021443) (lf 8389501029) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (lf 30239724199971) (lf 97926090784102505085681668) (lf 68726792429645)) (node (node (lf 1695903) (lf 11275378728) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 7449731143) (lf 140754468831420)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 122060220711062) (lf 3162391)) (node (node (lf 14832607389) (lf 136351656640566) (lf 14832607389) (lf 14832607389)) (lf 95509714816837451367415836) (lf 1004422578034032798) (lf 3375425))) (node (node (node (lf 1613957) (lf 3506545) (lf 1613957) (lf 1613957)) (lf 26940786647049) (lf 98530627489893313900199942) (lf 17114718383)) (node (node (lf 5570207763) (lf 1089636) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 5436448841) (lf 140754603065534)) (node (node (lf 18143619768329) (lf 16644186232) (lf 18143619768329) (lf 18143619768329)) (lf 101716973658265) (lf 12765696388194831515674) (lf 3522845)) (node (node (lf 12819112095) (lf 835656) (lf 12819112095) (lf 12819112095)) (lf 4228341791) (lf 57731273252903) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 3162491) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560118009301034107016) (lf 1486237360290627659) (lf 25233924200)) (node (node (lf 29139004497941) (lf 11275395112) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 102157552558725185994768402) (lf 3350935)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 94902964506261946789871642) (lf 139103053717661) (lf 3506473)) (node (node (lf 88521290514576) (lf 139652339056726) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866543) (lf 66527500755017) (lf 3195219))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 15906480331) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 1106020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3260685)) (node (node (lf 1286173) (lf 12080185396) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 52232909938767) (lf 3359031)) (node (lf 55528357437477) (lf 4765294659) (lf 16040960203) (lf 3440987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 14228693124) (lf 16980484269)) (node (node (lf 139273) (lf 12214902838) (lf 139273) (lf 139273)) (lf 3154468903) (lf 14966989007) (lf 69827243532351)) (node (node (lf 118209782161559) (lf 1187912) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 136903762026649) (lf 3326231)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 6376005665) (lf 3506497))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (lf 10920940888539839889416) (lf 14362927238) (lf 7449747505)) (node (node (lf 3422773267) (lf 16644087928) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 114912791199888) (lf 17249059068)) (node (node (lf 1261025489527668744) (lf 17046839422) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 833265998702641304) (lf 122610245001371) (lf 3522851)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 8523341879) (lf 13208364209916567142438) (lf 3408201))) (node (node (node (lf 237573) (lf 3277179) (lf 237573) (lf 237573)) (lf 102816082665643) (lf 119860593524939) (lf 25233924200)) (node (node (lf 83417800140907063963435012) (lf 12214919222) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405347) (lf 186922681647124) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178115550791936065562) (lf 1135028616763637916) (lf 3244331)) (node (node (lf 2885984291) (lf 138553095848026) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 7047258185) (lf 3424597))) (node (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (lf 90673421238059478307651620) (lf 15906480325) (lf 13946306041455445753914)) (node (node (lf 30238247673875) (lf 16644104312) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524836) (lf 47834326425623) (lf 3211535)) (node (node (lf 2214830101) (lf 12080414772) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 69825364451359) (lf 3506487)) (node (lf 88255274378863047984037892) (lf 5570617411) (lf 15906463915) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 95668787273862) (lf 56629748359235) (lf 7449927759)) (node (node (lf 1187977) (lf 1089608) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 16040714439) (lf 1720444884831944766)) (node (node (lf 118209782210711) (lf 14362484822) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 136354006204568) (lf 3473689)) (node (node (lf 4228112411) (lf 12483084346) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 193520355377184) (lf 3424579))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 128104447402149) (lf 12101424440460528091144) (lf 1657385143260479536)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 6107603027) (lf 3187075)) (node (node (lf 119307280507017) (lf 102264782405656) (lf 119307280507017) (lf 119307280507017)) (lf 1116994424494424216) (lf 120960977551514) (lf 3309861)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 1908841) (lf 3539273))) (node (node (node (lf 9887797121271134814212) (lf 3391869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102266259734699) (lf 7315497035) (lf 136904835801273)) (node (node (lf 99516339626131) (lf 1105992) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 121510599237829) (lf 3211529)) (node (node (lf 120409073885339) (lf 119858042454056) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 6376087631) (lf 3440941)) (node (node (lf 10699336765825203077155) (lf 16912449636) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 4228358177) (lf 57731139051561) (lf 3359063))) (node (node (node (lf 9961593105864873607174) (lf 1106053) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 5436465227) (lf 208915598884924)) (node (node (lf 47832447000599) (lf 17046757502) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 1540278906820018198) (lf 3326223)) (node (node (lf 10537361557) (lf 139650057355316) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 122610245099727) (lf 3440955)) (node (lf 98967322140804) (lf 55530236715075) (lf 1663147) (lf 3490145)))) (node (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (lf 22542605918217) (lf 47834057990211) (lf 69826438291535)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 5436465229) (lf 141304358887615)) (node (node (lf 7896026205551422750854) (lf 1187940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297269) (lf 12765696389844703002698) (lf 3195163)) (node (node (lf 6375858207) (lf 14227767368) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 1603340847951945764) (lf 3227973))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123428) (lf 1663051) (lf 1007667)) (node (node (lf 29138736029715) (lf 1187975) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 5839151171) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 121510733455517) (lf 3375401)) (node (node (lf 2214830105) (lf 14362116182) (lf 2214830105) (lf 2214830105)) (lf 96114251522628260181950494) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 1286277) (lf 3506557) (lf 1286277) (lf 1286277)) (lf 4094009387) (lf 12249124497688531386436) (lf 136904768684216)) (node (node (lf 117108525703317) (lf 14362402902) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 120960776315076) (lf 3326217)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 8523604055) (lf 3424565)) (node (node (lf 29140078338083) (lf 17046683750) (lf 29140078338083) (lf 29140078338083)) (lf 175926021685280) (lf 66527500509225) (lf 3490135))) (node (node (node (lf 1302663) (lf 1187973) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 5302214727) (lf 141304224653501)) (node (node (lf 84022336846697872777953286) (lf 11275477032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30239992635415) (lf 122609976533143) (lf 3195157)) (node (node (lf 12684894365) (lf 117659958689846) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 140202699612319) (lf 3309885)) (node (lf 56627600613411) (lf 46734412161093) (lf 7315693645) (lf 3391845))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (lf 56628003266595) (lf 97926681079912863791333380) (lf 68726792429613)) (node (node (lf 1695919) (lf 12080021509) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 7449862223) (lf 140754468700348)) (node (node (lf 118207768879251) (lf 12482723857) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036613654) (lf 136903762043093) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 1144036915530088606) (lf 3408193))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 57727649128485) (lf 98531217785703672605851654) (lf 139654017433774)) (node (node (lf 1812127763) (lf 835589) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 5436448841) (lf 140754602934462)) (node (node (lf 1261025489527685140) (lf 16912449553) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280873) (lf 104576584825607806998102042) (lf 3408159)) (node (node (lf 14966595743) (lf 16643981384) (lf 14966595743) (lf 14966595743)) (lf 8523341883) (lf 61029808136231) (lf 3260743))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 1400875) (lf 13893214411) (lf 25233924200)) (node (node (lf 46731190542357) (lf 12080021511) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 1744981) (lf 3416479)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665770) (lf 1135028616763703500) (lf 3522857)) (node (node (lf 88521290481808) (lf 14630551642) (lf 88521290481808) (lf 88521290481808)) (lf 140200551866527) (lf 66527500754985) (lf 3342675))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 14027432133) (lf 8523833435)) (node (node (lf 7822230220957683957892) (lf 835591) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136010772) (lf 1761367) (lf 3293453)) (node (node (lf 2214830107) (lf 116560312827956) (lf 2214830107) (lf 2214830107)) (lf 4094124077) (lf 69825364451415) (lf 3408183)) (node (lf 55528894308389) (lf 5033730115) (lf 16040960171) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 116561924366468) (lf 138554371571884)) (node (node (lf 270353) (lf 12482723845) (lf 270353) (lf 270353)) (lf 4228243499) (lf 13893198023) (lf 69826438225983)) (node (node (lf 100615985488019) (lf 14227767313) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168998) (lf 136354006221012) (lf 3375385)) (node (node (lf 4228128799) (lf 117660227125306) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 23623090256) (lf 3522881))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 44535120453701) (lf 7315529777)) (node (node (lf 5570256915) (lf 16912449541) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 14027440272) (lf 17249059064)) (node (node (lf 101715094462613) (lf 92369177608216) (lf 101715094462613) (lf 101715094462613)) (lf 1116994424628740264) (lf 122060556427466) (lf 3178789)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (lf 8523341871) (lf 1612345848116068390) (lf 3424585))) (node (node (node (lf 368645) (lf 3309947) (lf 368645) (lf 368645)) (lf 11745468587) (lf 1679437) (lf 141303956185305)) (node (node (lf 83418980732527781374738436) (lf 12482723847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405331) (lf 1531270608053633044) (lf 3547567)) (node (node (lf 10404369013426501156891) (lf 11274879016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 94905178124557991190806554) (lf 1135028616360984732) (lf 3260715)) (node (node (lf 3422855203) (lf 139652607492186) (lf 3422855203) (lf 3422855203)) (lf 1144019321196232862) (lf 7047258153) (lf 3473749))) (node (node (node (lf 647185) (lf 57349) (lf 647185) (lf 647185)) (lf 11879686315) (lf 15906611405) (lf 2072701)) (node (node (lf 47830433718291) (lf 16912449543) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524820) (lf 52232641372183) (lf 3244303)) (node (node (lf 4093911069) (lf 12080431156) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 69825364418639) (lf 3522871)) (node (lf 88255274414894044026257412) (lf 11880072519325024026691) (lf 1958091) (lf 3408225)))) (node (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (lf 100067236438150) (lf 47834058006599) (lf 7449927727)) (node (node (lf 1319057) (lf 14227767301) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 16040845519) (lf 1720444884026638398)) (node (node (lf 6715326495144419672198) (lf 14630469649) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 1794139) (lf 3490073)) (node (node (lf 6375596059) (lf 136351925076026) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913260) (lf 23622975520) (lf 3490115))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (lf 128104447402121) (lf 12101532526851584983048) (lf 1657385142991847472)) (node (node (lf 10403111059) (lf 139271) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 5704933443) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 10201137176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 122060489179290) (lf 3211559)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 7047274597) (lf 3162443))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 5436448837) (lf 140754200363224)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834789) (lf 121510599237781) (lf 3227913)) (node (node (lf 102815008776339) (lf 11275108392) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 8523604059) (lf 3457325)) (node (node (lf 1351717) (lf 17046683748) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 8121032777) (lf 3408215))) (node (node (node (lf 1302673) (lf 139269) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 5436465223) (lf 1711436586065690684)) (node (node (lf 47830836371475) (lf 10200743953) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 1540282755446259734) (lf 3490067)) (node (node (lf 12684861595) (lf 102266795671606) (lf 12684861595) (lf 12684861595)) (lf 4094074925) (lf 140202699612375) (lf 3522875)) (node (lf 98967590576260) (lf 46734412128323) (lf 130857723052202) (lf 3514795)))) (node (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (lf 57727112241189) (lf 56630151012419) (lf 69826438291503)) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 5436465225) (lf 141304358756543)) (node (node (lf 1253401) (lf 835601) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 12765570287405265141786) (lf 3244315)) (node (node (lf 86441664369572614550798358) (lf 14362001480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 1603338648727093284) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 43435877294147) (lf 679987)) (node (node (lf 46730922074131) (lf 10200743943) (lf 46730922074131) (lf 46730922074131)) (lf 97318457409680) (lf 5839151123) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 10201366552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 67624059232283) (lf 139103053766861) (lf 3408169)) (node (node (lf 2214830105) (lf 14362132566) (lf 2214830105) (lf 2214830105)) (lf 105015911309487) (lf 8121032807) (lf 3293515))) (node (node (node (lf 1417349) (lf 3539325) (lf 1417349) (lf 1417349)) (lf 7315234859) (lf 14027432139) (lf 1153058409375531192)) (node (node (lf 117110136316053) (lf 14630469639) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125476) (lf 120960776315028) (lf 3178765)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 6376054815) (lf 3473717)) (node (node (lf 55528357404707) (lf 138555109113976) (lf 55528357404707) (lf 55528357404707)) (lf 1441185969645944864) (lf 2031849) (lf 3539287))) (node (node (node (lf 1433735) (lf 10200743941) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 6375989323) (lf 141304224522429)) (node (node (lf 84023517438318590189256710) (lf 12080021521) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307581975) (lf 122060287959238) (lf 3227925)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 8389107741) (lf 140202699579599) (lf 3277119)) (node (lf 30239724216359) (lf 55530505183301) (lf 7315693613) (lf 3424613))))) (node (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (lf 56628540137507) (lf 97926681115943859833552900) (lf 13429788191944442740780)) (node (node (lf 927837191354318982) (lf 12080685108) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 14027448523) (lf 139104060407996)) (node (node (lf 100615985504407) (lf 12483436602) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 119311441764505) (lf 3227927)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 1144036915530023070) (lf 3440961))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (lf 10920688686960707141640) (lf 98531217821735768159698950) (lf 7449976913)) (node (node (lf 3422740499) (lf 1089638) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 663629) (lf 140203706269886)) (node (node (lf 1261021641035644936) (lf 16912621692) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 122610379350219) (lf 3522847)) (node (node (lf 10671579287) (lf 16912449608) (lf 10671579287) (lf 10671579287)) (lf 4228309039) (lf 1612349146718330950) (lf 3342663))) (node (node (node (lf 368657) (lf 3195259) (lf 368657) (lf 368657)) (lf 1342097980676988962) (lf 14698520779) (lf 3080313)) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 46734814781461) (lf 3449251)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665754) (lf 995415378645057692) (lf 3162411)) (node (node (lf 88521156264080) (lf 14630568026) (lf 88521156264080) (lf 88521156264080)) (lf 140200551833775) (lf 57731273269289) (lf 3375445))) (node (node (node (lf 918828892453732484) (lf 3473791) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 14832771277) (lf 8523833403)) (node (node (lf 7822230220957885309060) (lf 1106022) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447573) (lf 52232641470535) (lf 3326221)) (node (node (lf 1946378261) (lf 117659824472116) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 52232909938719) (lf 3424567)) (node (lf 55528894341157) (lf 5570601027) (lf 1941707) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 1630279) (lf 1957999)) (node (node (lf 401425) (lf 12483338298) (lf 401425) (lf 401425)) (lf 7449468971) (lf 14966972619) (lf 1720444884832075870)) (node (node (lf 118208171532435) (lf 14228267092) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168982) (lf 119311374647448) (lf 3408153)) (node (node (lf 6375612447) (lf 119859250413626) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 23623090208) (lf 3547567))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 40136939708425) (lf 7047094321)) (node (node (lf 82814444134824463330082835) (lf 16912523388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 14027423888) (lf 17249042680)) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (lf 1116994424628740248) (lf 122060556427418) (lf 3195173)) (node (node (lf 14966579351) (lf 14227898452) (lf 14966579351) (lf 14966579351)) (lf 8523341855) (lf 13208364209916567142438) (lf 3457353))) (node (node (node (lf 368669) (lf 3342715) (lf 368669) (lf 368669)) (lf 12550774955) (lf 5436448843) (lf 141303956185273)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 1531270608053633044) (lf 3383707)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 1826911) (lf 3309867)) (node (node (lf 2886000675) (lf 835684) (lf 2886000675) (lf 2886000675)) (lf 1144019320927797406) (lf 66527500738633) (lf 3490133))) (node (node (node (lf 385055) (lf 1105925) (lf 385055) (lf 385055)) (lf 11611234469) (lf 8707854109071898132676) (lf 208915598884972)) (node (node (lf 30238650343447) (lf 16912539772) (lf 30238650343447) (lf 30238650343447)) (lf 101167217803412) (lf 1540282755446358086) (lf 3260687)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 69825364418591) (lf 3359035)) (node (lf 99517413531813) (lf 1613893) (lf 1958059) (lf 3440993)))) (node (node (node (node (lf 172037) (lf 3342703) (lf 172037) (lf 172037)) (lf 1384489) (lf 56630151028807) (lf 8523735119)) (node (node (lf 1450129) (lf 14228168788) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 8781650092566125297862) (lf 14093884496544365527102)) (node (node (lf 7895918115861830975622) (lf 14630920282) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974313) (lf 52232909905947) (lf 3522841)) (node (node (lf 4228112407) (lf 138550948364346) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913244) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 12101532530700077023240) (lf 1657384043480219696)) (node (node (lf 84672462880915) (lf 1187847) (lf 84672462880915) (lf 84672462880915)) (lf 401453) (lf 5704933395) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399027) (lf 121510733455565) (lf 3227943)) (node (node (lf 2214846489) (lf 139652204838996) (lf 2214846489) (lf 2214846489)) (lf 69823216672815) (lf 66527500755045) (lf 3195211))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 7315529805) (lf 140754200363192)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 119311307415701) (lf 3260681)) (node (node (lf 120407194820755) (lf 11275124776) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 6376087583) (lf 3375413)) (node (node (lf 29139809902627) (lf 16643981414) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 8121032745) (lf 3424599))) (node (node (node (lf 1433745) (lf 1187845) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 6376005711) (lf 208915598770236)) (node (node (lf 47832446984211) (lf 10201735192) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 12617996332616565440534) (lf 3522835)) (node (node (lf 14832345243) (lf 12214403126) (lf 14832345243) (lf 14832345243)) (lf 4094074909) (lf 122610245099679) (lf 3178813)) (node (lf 1368103) (lf 55530505150531) (lf 1941613) (lf 3539297)))) (node (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (lf 26940786663433) (lf 56630687883331) (lf 13503584176538181550126)) (node (node (lf 1812111379) (lf 14630821978) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 5436465225) (lf 140203773386943)) (node (node (lf 18143619768341) (lf 1187942) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 12765696389844703002650) (lf 3277083)) (node (node (lf 10805829787) (lf 14630469704) (lf 10805829787) (lf 10805829787)) (lf 4228341815) (lf 1603340847750348836) (lf 3162439))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 50033081294923) (lf 203417839091762)) (node (node (lf 46731190509587) (lf 10201653272) (lf 46731190509587) (lf 46731190509587)) (lf 97318457376912) (lf 6107586627) (lf 3293443)) (node (node (lf 7969822190145161560200) (lf 10201382936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115739) (lf 139103053766813) (lf 3424553)) (node (node (lf 270365) (lf 136353804124246) (lf 270365) (lf 270365)) (lf 105015911309471) (lf 7047274569) (lf 3342667))) (node (node (node (lf 1679493) (lf 3359103) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 13758980293) (lf 8523849851)) (node (node (lf 117110136348821) (lf 14630838362) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 118761551593620) (lf 3195149)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 8523604047) (lf 3506485)) (node (node (lf 55528894275619) (lf 139654620758136) (lf 55528894275619) (lf 55528894275619)) (lf 175926021586976) (lf 1908904) (lf 3359067))) (node (node (node (lf 1695879) (lf 10201636888) (lf 1695879) (lf 1695879)) (lf 8707709976289488486564) (lf 7449731147) (lf 139104127525053)) (node (node (lf 84023517546408279781031942) (lf 12080783412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711974) (lf 122060287959190) (lf 3277077)) (node (node (lf 12684861589) (lf 12214632502) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 140202699579551) (lf 3309887)) (node (lf 56628003282983) (lf 55531042054213) (lf 8389501005) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2464409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5041ed83df000222c435488ad16260da41e0888c8003012c43a800110da1a4c348856d0aca0a2458740ff838203fc35bc017002a2c6207fc04b0322000443686eb05ea03fc38286b70e3605240e080e9115229ac1ce833915ce2ce44424b3d8d1e2cee54a87ea9673006400b801502560b94593870e94d722a40258191000221b437582f501fe1c1435b871b0296052444c81c114d52cde1528086966b1f2c599c59516631b1c3f74a27944e217a535c01b002e0054095870f0e221b1436387590f921e1c3f78a75110a2cc4596850514d52cc61ed8369115a1aa445885550b1d2cbe20785a6965b0c6c32c4b2b964e1e12594c4790d1d2c9e42a8758964b29c43474b23803600542d98b21895210e258fc5c30c912c7642a87fa963722a458cc647025620fc58bc7f50e292a664f6861115311bae3758898962b287c3224b098ec62c1e430878296071b1c41c4a71952e27b2526c8450e31287e41c883b0f0d1bae44481c1023a03a400d8017002a04ac386870f0e2a1b3c36286cb0ec6217c3e4883f143e0e74375864711522934458869305fe153c31e8b02949b0e7417f887710de006c00b863d059213344468895149a15f452c46eb873a1c4436387870e1a1b3c42f819105f629c4456839d10ee21bc0258875000221b41ed83df06d20a1444681490e361adc375807308e229344588b058d2612143484a718e2a1b2c41f87110d8e1e1c38786c50f921c34367885f0036005c5848647115229c42828add89a2225250fc7150d9620fc38886c70fde1e1c38786c50f921d6438686cf10be1d8c0c88b05143e22b4074801b002e2b7445883ab0d260bfc323854f0c7a22a4581c4cd14b2225256ec191028203a443b804b10ea006400b800110da2c4c1ed82e5074e0e7c442888d02921c6c1ac86b7070e1bac03981c709422b742c985531139287e0a08b03143e22c41d582ff05820b244428af311192c0e58188b107561a441ef8289160d2c160c882fd160a22b438886c70f0e05041ed8b1386c20da4588c35911192c1638a86cb107e1c4436387870e1a1b3c42f804b10ea00044368b09143e22c41ef86930d220a145824b0f80e6052c3758b0d90921c6a538c7130d921d0438786c50eb2006400b86590caa2c2c440832514e12c2e2d98019002a0ae41174a1f90ee21bc35186a50afe287a584c3df050a2c1c58188b0960f012c43a800110da1a4c3488b05890a01cc37586b70e3615540a54b038d52191c4544a7b8096000453d4b018bf216d42cd4aff95f21d5a57ec55b0c8e2a5c3494afb89de120c3474af98d9e217c3494af78cc6197c44683c111612bd618f822711012bce1c4835895e3006c00b8ae895df10d420c88a495db18843504aeb948616a2574c4b109992b9e18d830e95cb0da43394ae38d921d02570c57315bf112429a4add90ee21bc2ba81b3143e1a9a56dc64915b319cc56bc83715ab21544294ad38a0a196a568c5050cb129a600d801714d12b3e5098756959b1fec2d486c5100d2b2e2aa86929593153c27f4ac78aee140a562cac10ec52b0e55c82dc95831b3c55fc8350c8d1d863668760957b2adc3e44abb85c22ae63ac8ab78d8a20dc3234ab5952e191a559c649106e21543ac82e095630c5c1884aaf8d961f3a556c4cd15571ffc41087cc95530b84553c7cf154b1fd43af4aa38f562a8642a87c8953f184421c8691152a1ea254ec3250cb52a6e51d875c95331a4454bc835152b218442f4a938bf22282548c5a7151f297441a4a8d80360064545c59d1513292c3244a87907220ec40e4a858aea140a541c6bd02952a0620b85a694ff1ebc410883c94fb1acc3a38246841f21d4001886d00e6083c376873790661cda53dc1490cd2052a3b7c6cf0edd29e643b886f077e0ef40434a778d9e20d43244a75858629ce00c801705c129c617088848f631b2c3d84a6f884213bc24285a694db1f5c41d88648f4720cc3d145638972158c21084ee94d72254534c4b30999299e3248a4994921d623a6c4b311291af638f86bd0e9a091a532c31b0621298e161836f05b92986160820105c216b452fc75714bb21844024a5b87fe1672527c461149d296628284fe94af0b0442f88650d9e1b1c3ab87830ece0b7c1ed811f0601295624982a9010d118e231853294a716d415c820103ca16a4528c229100a218439d4a4f88c61a02526c3c50786021a525c7fb1493215441b4a4781f203dc5004a458ed2290e410880a948302e42654a3f82b614ba51ec83d0b3228ee36487fe947303cc1804a378c7228d61ff84c89467080417f4a3181e6031c27884cb145f289c3e94a2d8d8a1d6416f4a2b8d8a1f242654a298182132a513c6cf0f8d28963ab86cf0fa613ba50bc00b03ce285a511c53d00cd28861c68a0c943f188c3108086943b1bac36fc0530d6e1b7a358c6b10015286e0648a198016285e02986b1108a1b7250ac2ff106a284e4308762942317242cd4a0f900a169a506c60b0c12019a505c449141315e42964a0787621a42502c5f914070de43384a01840e08244ffc00b00e61ad442486ea93fb1bac03949fb8cde27e6363885693ef209c430883493eb103c2d649f3821614024f8c5c90c8927be06e84de93db16f432149eb81ba0bba4f4c5bd1361279e4f289d10b6a275a4f2c5c90b7a273a4f1c01f016605cc0ae807500cd) (q (ReplayFast.packedGroup 6 0x17642e5895496eb26ec2da89bc96e7224c2e388a696e300e40954b6f938614144db4b6d8a6a14b428180b50a7e0572511c53f14452dae283850094d729ac4444b698cca2d7a5b3c7c90d8a1fb42c74b6590ca2d5658186428f5f20843d74b538aa2163a5a3c3b10e352ca614483de96472a8441b4b218f9e1914365883e96171a143418aef8a7e2832566c3270cb11d66193865680972d4c3ac88a90cb6012c31c801b002e000443e88a90a16225426687c90d8a1eac2848899112200545aa84a909da10ca3acc8a9009618ec000887d0032005c00a83270652221444082e10eb21b1439e82b9045e17644484a7b8cde29e654a885094eb142432d404b9152012c000887d159a221453a88991646006400b83210652222444082c105c21d643af86c50d961cf43e78b0b0caa142c5774a75800221f42848659000221f42848acd110a006400b83210652222444082c105c21d64362873d16161952025c8a9009629d2113c8570cdd012e5668885000221f400c8017044e142c44a889115e229e402587cf0d8a22b436587ed0d521d7c45882e509522d1c2ad83d30b25089e53d8889044e2b34442865b16421aa459488b096c71b3c42f871a965303a4187839d165129ee56688850032005c16082e10eae1d6c36786c710be215c5a48b62844f2b34442800110fa006400b83210652222444082c105c21d5c3ac86cf0d8a209c42f873d0f0a089c4588b5f09d218fa113c019002a0ae411382fd0d5229ec1ec4b498ab62d7a53ac8a9159a2214000887d01d222642848b6514e92c8602588ac94eb29d444a8a790d8a1eac00d80150cb616cc5904a798036006400b8b4880970de40254a758036006400b801514b2140432d840f092216cc44884350f561b143ac82e114ea0b044444a7594ea223453c830e8097006400b804a96cb000443e8509159a22140748019002e0c8444482c105c21d5c3ad86cf0d8e217c42b84ff0a9e2d7c5b1c8b10d5222b45b0c3790ce52d7e1d5869296bb156c38d8b5b94da13ba5acc83b0fad2d5e43087d296ab142c44a889115e22d4625487cb16621632591c6570cb2142c44a889115e21f243628b22959b2b345a88b538b66228444880ff163a2c8a5a8c00110fa0c9c00d80150cb6142c44a889115e212a43e486c50f561fb421984ed0b192d1e285889515e2289c38d4acd9132000443e83270a1219640748877159a22c43548b47115a225437987cb0d8e215c549866e959b2264000887d064e142432d80e9159a2224573839d11222a7c4524acd8b662ca445088a505fa184456680fe969f29743fc4b47864e142406e8a59027213742bf817d03852ca62d988a1114a03fc30887ff0d221b244334af7836a04f256ec0ff11411df637788150ef92aee20c85a694f70de44564a6b8032005c1608aba8e2b11dc59446f38036005c2684001800222a400b80150c8e20fc365871514f51b0e03986c30de500060748add01e600044448a6b110a18ec00c8017002a2d3a535caf7002e00545a387af14d52bde31d8019002e005457b8885169f0b845a7875895ef2b9c57b88ad0d5222c4573839d002e00540e0855b02561c3438886cf0d8e217c3c387ef0d2a2ce61ef87418c56164a389c4a90b25083e40288610f5100060748add01e6222400080f1041e070400d8017002a04ac386870f0e261b3c36286c90fbe1f243d78a6b110a2ce43a08361115a1a1426888950a72227457ac4b90aa2147a3a0c3791671083e444820f0ca2070400a801702561c4436387870e1a1b3c42f830f073a0f6c38d88b10d520f0445683691119083e0e08015002e04ac38986c90e821c4436387ef0f0e1c34367885f111200645a8888516720de445686a91162156c34985930d1e0e741d683d109421844187820f15e92d4600c801515ce299418d839d03ee196c1ed85b306c208ac175823311012d3e362870f14f52d361ce8ae6966b2cd42684b4b8f9221543f64a9f8036005425485bf153d2d263ac87c905c218f42664b238f562c8a5a3c6c90e2629ea56ec89901d2006c00b8015038204ac38787110d8a1b1c3e487ef168e296456e4b478a9e163a590cb2111212d162548b438a9e164a59fc31b0cb52c6e36287c909a129ee0e0812a8eef0e24343474582b60d7a39fc6cd0e891c6630d868e867b20ec39f404b85ca2c44339400181d2005c00a81910382000459f80f311122c6c53d87190d661ddc0a0863b009a012c00c8017002a04ac38787110d8a1b1c3ac878705c22214573839d07b60d8419e888d070621b432f88b0967f070400b80151636000444c81c101d22cfa5a0caad14b52cfe31c801b002e0054095870f0d8a1f24266889514b2153c38886c70d6f1fbc2c743398abe1a52000c1c100021adc45440ff803600642ce4001838203fc079888901d200041ce8ae706722212588c9f90eb50ce61ce814116720d8419c8b10800303fc0798889038206440004b1993f21f2a589c6110b4d2bbe578889490eb1844375c5b50b51000608e8017002a04ac38687110e261b3c36386c910be1e1c3d786eb14d6221459c800110ea22c2535c01b002a0c6c32b85b315de224243ac4e502820d84436888d06d20d8c456888506362cb434282ed09aa143a436c3c106b1000600a801702561c34367885f0e221b1c3c3800107bd1c6e2ad86928dd7) (ReplayFast.packedGroup 6 0x31fe36488bb10f600440ad891b0a6a17e42f9867706c20d7263ec5f1073a015402c854d124e1b2445d805710f61abc008815b123614d42fc85f306ba0d841cd867718fa214c47b86c503821e141ed46c78d8e02e43ad82de8be317c436486a70bde0d5a637cad70ced300e2fc85988be319f4364805900aa152c3538bf102b614d42f8835e97e322ec43d80108d9301d445d854f17e21b246438c951246300c4818c7f063631f4644869d15ce30c408b87ed01ae1b14176885318dd3226601890318fe3254491831b190e2fc464486c900f201d402b8055165a13542c182ed0a520e641e08c410d4531fe6018903190e322402c805700aa0e6c63f890710da14a42a54c7f9912249c2a78c9f15c9300e5f88c951246322464386c91226153c03c807518061a742c18529124e325c61887eb0fda1b3c36287d310a631f447b8bed0c7231fa63ec09501260c9c2858c7c992f249c02b80550736327c5728c3c98071b244898c9512462fc464489270a9e01e403a8c970caa142c60188f70b0618e431e80f3038214a42c787eb0fda1b3c362876310a60c045728673073a241c64cc36106b1325e2a78bf10d92244c6448927117621ec2d98c9911fe325c1b08c9d0d8a1fec008891b01ae17e41788ca183aa166a64ec54f1939327e42986c5193b1fb46184c9b8952242a64cc379192f16cc45b88770112246c48f890b0bf2106433b88510d9e1f4c40284ef09ea16b42d384bb0c26291a601c50b180531be1b08c89124e31bc33b4c958a9e30da572c66315c9324e3318b6099230f043514c8f96ae1faa646c63b05fd2ade55b885299171b14429866e99131b245f8807900ea14e42c14c878d9201e403a8588990318443474c6793e217e44fd4c5d94ba2142364cc670d9231742a7807900ea161c2948c80990b18c442f8c8390c22062640c927120624ac32f807700ea0f3c5af885f0d9e214463fc67306c20da461e4c7d81ba04fa63dca790ce531e653c868e98ef27ec3224c678d9231744938c67124624ac32f8c7110a61b1441b8c75921631ce2ea864498e319bc637c5f912352c963088b2498db2d943474c678d9231745f8850518ce31ae355865898d304440084c678d9224ac62e89270cbe153c03c807500ae015418d839b11fe0de433988510d9e217c349839d074a241c2c3852906b131962c7867318c72b543f64c618d56195262fc321027931765f8807900ea14e42c346c980aa01642ba854b17e2153c3648c371245316e313858c98b30e7c48346c980f222ec35485050cb21b2447d8329063e315c214850098af01d445d805910f604540588c558812137a629c2c105b931461b08c438bee1a0a364c5050a9e1b225f4c0b918851b2648584a90d5219542d982b917d2207c36487f10b191b2e36587f2989f0e74626863297d31aa431b86350bee183c5f44c4d8c1e1a8a625c0d705e131260858b6a988f0f4c2c74c45865a03741984c4387de137a609c1e50b352fc602c805518262fc42ba8546988317bc1af4c3f8a122b3261ec359120d2fc6495854f121e242c61587eb0fda1b3c362885f0f922fc43478c3b8c22247a5f8c63917e2132261cc5f70b3130de4858c358baa30ce6158b310c8530c6615890a985f031c1704c2d840216a2615c4a90b1930a61d58b5f05fe309e432876790761d9a612c865184720ec4044c2183ca0b7454d8a5a983f2af42654b7d96fa192260ec05900aa153260dc1350a1d306620c84a909de305e3e986cf0fd61632365cbbf0d96208a60ac7db0fea1daa609c54f181d30463ea88551051303e48f890f1226246c4858c0d896210641ff84ef145f28bc2644c0b8382191c2c78b31966220e2604c3610ce5301e0f282e4980b0ae41164c0391ee300607981c117ff13c45fec7d30d9e1fac2c74bfb818e2f5c3e486c50fda2fe60e0858e97ef031c5eb87c903821b143878124958313c456087d297eb0c0c100891e97e713244858bf187fe246a5f7cb5710692fb607984f097d71f1c07986cf0fa613c25f4c07700ae1a8c35086830d022fa41a7825297d301e402c85f50a4e112a5f3c07700ea0e2459683ca97cb0ae43194be386c20b725f0c4b109912f7e29c852c97bb183c3504bdb863e0c425ecc3250cad2f5e25884ca97ab2a242cd49f78c7e27dc3244bd38b9e242a5e8c1c10e252f3e1d28bcd83820f6a5e5c86b07b61b36366878c9793156c3474bc78a12242c47b81c116e12f160e0812493f327e43fe4bc386360baa5e0c4a90c612efe2548636977b025c049831f04852eee2db8642977310642d64bb787fa16625dac3f3082210d25d9c0f317630e7c1804baf87de13825d6c5f70d0d2eae25a84b714312ea63b188610e192e9e282890b07fe243a5d2c1bb018604925d1c00b0e6a1ad642486b4974307041f04b9f837e287650e8072973b03cc2794b9b84ca097c1f04b99883212a43188819141f21845074b9785820c025cac1b907520f7a5c9c4b112252e4606182de95d3031c5744b8f8382164a5c6c36307b52e2e161836305b91b7636e805293f727ec41c4b8989622e1e06384ca970b173c5c1c3ff0b311ace55685988d631acc3584b81883213ba5bfc643018e2df641f8aaf09952dee06382de96f30ffc2cc8aab0991103642287b4872f117c2064395872e01841ca4b7796ee25342e689a096ef))) (q (ReplayFast.packedGroup 6 0x316635786a097a7048c491891b17a617c43628539121e12c40918c59124533860f08375058a0b72667c07301f61bbc40a8708999317f415b863699730b0c16e4cb389922aac2ce4c7f8962316662c8cba981f0f0418a4bf398aa13ba3e4c5b507fe10c455184c88247048c36285f10a72243c2588c0f100e21543e48bf298b30ffc4854c1d98e2169a607c6c90be2048c607890b0d5232e448d4c0f92561b1409185f10ab614e42728c0e97eb1aa43504bc98cbe2f2245dc65f0cdd1eb62da891e8247307449385f1123e1b2403b807510f622ec0918c7f1966183c3088bf5125631f43538907073a0f2c1b48c5910ae214c41d88550f5a20243c28ccf1992004426f80b1062231c40fb85ac99b30ae431b4cb38be2247c4858419123e31fc2d3880710aa214c62c4c7f923e16fc4854c718832242a634c5b50b3131664938c71124e1b143318c7f120d315e40c87fd857218d2091c927183a17c448f86c90a1623dc48584a9083216fc09186390ffa2fd42d3880510c21fac64e47fd8b7e025c04986510c9a31c442b883b0f5a202421b85ad007207dc3fe4123923e307448585bf0be21064254850b11ee135449386c900ae015462b885510a6048c62c86510b4e18444958c7d120e0e643318b6105da23fa62cc5bf08322fd42d34123900a202c43088210fd61ea43ec812298af1eac3ea87ed024710dc27981230b292fd630786110d4224aa3ffc5f907fe19bc58c84c88f9720ec3e547fd848223ea3b1c83b0ff917c636486c51226315c2f8892319b2140c48f80e918d2242c28488f70a72243c43d88bb00220444058891b12062e9c2dc8c590ec6296c0ea87ff11fe0b040638301196613423ffc9130d9217c44918cd90a0603a4634850911ee315c17882ef06c20e24192890711f607041ed82c916122fd23b1c7f90ffe218441087630f9a132431e830099bf2194388c83b0e21329e653886698d31b244898cd909f9315e62b85f11246244c02a80590a0a153262bcc690d92244c27f8c1d10f622ec62b81050021315e62b84fe99b717cc29a4839858220e45b04c758c7a132a634c9130be2248c364805510f622ec02c854d18d22962599c83b0f592cbe0b6858e9073215c3b383008edb1e3c3b645f18be2244a3f9c40f01d2140a2f8c5f10fe6242c25485d50a0e23dc3218b33107117c62f88c1d19b601dc03a8b2f079d2db62f9835c965f22ec3648079165e10a42814b2f90f622ec00886c50d9201dc03a80b50a6a0f2c2f685f30d4219f41ae45f18d8a307466d890318ea20e441d8865107a20844058c590d9201d466f892b0d4e17c4307891b0b9217b448f8b2f16d9337e43d88bb18761a4433389070022056c29a8cdd8be60d7a62cccdd073a17c462c4cdd875624aa2f8c6c90be21a9266dc6c910f622ec66c8c690a05336645d8079085133462ca862b07bd29fe53f843099470de416f4c878c722d825c1c5f917051fce3648cd10c8620e441d87ef09fe1fcc0828bf08fe7328c47b47d7873a0f7a362c05500b2151c48b87f31246321c48f86c90fae245c48d8cd90fe6248c66d892b09fa103c27f85c910f622ec4f6883d1042202c2d3860f0d4e1a8433e8c690d89336e2aa8c36993719946364c5594861f6253bca7710092f9e54b868e96cb2d94349485f87120f2a3f9ccd90fae1b243f9885f12561a8435286590c1e0e7402b805510f6016464d85f70d060d845f3839311fe333c1e08787120620ec160875b05be02e462a4c9b8caa19642d9890b0bbe12a4194863111ee207c0e088210fe2165261ecccb0f11217e66c87f30fae245c2aa8665187a0d8464d890307562d7c42f88610f061964667c3db07b2070415c88f7065223ea64dc65906420c7c47b88fb03820ae41f0878d8f1a1e3c3fb858e987b245c2aa866512361a0c2fb8c3d073a0e9448385e906ad30f648f85b50c221a4c4338821103e326c31847f399b2246c3eb89170d9219f4354892b0cca15543f98913199e13f4207891f186316d45898c250d251fce66c89170d5224ac2aa867d186212e42aa86650fda1fcc42a87f50fc221a428f871b028230f266cc05500b2152a66bc83719ab21544298b6099a720ec41c864696ab2b945aa885699a317544854c3d873a0e9461e4ccf873a01d402a83a5120e0d640af80b509fd333643386351997208440f4cc987de242c663c5bf198b1064661c4a9086133062ea8cba954b12e42a88c188f9f1f3c55282de997f0e943484cbd8b9e0ffc65dcb21099132e6350860f123e32de20c8cb58b6a169a5adc61108322d6c3474c1581e62fb41d58c15060132ce50987c698a331441ec4cb186c21a0a652c301148e0bfa376c6ed00e52a4654886428f6b21143da84408faf245c02a80590a8e32943eb4caf8fde30aa652c50b1246141c643cc8712251f5e65289230a0a242c4898551097212a42c687ef10761f5c2778cad8832247a655c419195313bc3ec8ca79042202c2d34ca591ee31d441c883b0fde328e4858c9f895232760e08594992f1f4c43087eb17f1325659d858e966707045994c8985822b1656283008ff71654367c7f50fe51b16481839d0d92191c41a88370d9e1b143b187fb190e244c27f80e906020b0447f8c8909be0bc41f781d5123617242ce4c8980ea22ec06e80d70229321e2a88c3698fb016402a8c7d0a95) (q (ReplayFast.packedGroup 6 0x46a46fc5cd0bae2742021c0930085236e5fc893291af137c0c084da91a7044418748cf8cc2198c4c748cb8cc6324c33785f912d5231e1b786630bf222fc588867089d708043ed85ad09d60c0a461c92f0642257a45fc1e514c522e62da8956915f25fc190893c913f035c439c2ef05da09e40f8486f888e149c430c40909b5215616181e505b9213e1cf83d8909b0b241cf820105fe212e58483d8909308041168bed0079211e0f1859a908b0b046ae48438b7633aa41dc5b5162520ce2db8a8c8023226c0084831912e20ca417c88b106120b6457882e905722ac4164829916620aa413c893105120864438826902b21fc41047f5914e20523f3c8a30fe91f9644187e68fc3223c3f247df913e1f82043c87b010d1e0643c87de805f0074017402590e2009214bc0130f0107d601081f484db0a5c1364043803a010a020c01d008100f6045803c8077022c01d403f811600fa01ec027007900ee013803a807f009c01f408790e6021a007c00f010d004646d80109067235c008483191960042417c8ef002120b64758010905723cc008482991a60042413c8c70021208645f8010902b239c00847f591c600423f3c8c300211f9646780108fc3237c00847df9172004203ec07d002101ee03d8010806b00d4008403380660042017c02f0021009601280108f0321bc008407f80fe0042018c0310021014e3c0805280171e04005470b8f021c2a36dc7810db51c063c0870080e71f9c03946bf8fce1afa3dec7e70f791b663f386d88dc7205437146c1902a1b0235dc8150d751eee40a87ba8f4b20543d246d7902a1b5a35cc8330d711cc641987308e0f20cc38346fd90661bf236ac8330da91e5642487948987212426147b790921eda3a4c8490e911cbe424872e8df7212437d4793908a1e4a3a3c8450e8d1c0e42287028ea320ec3a8472590761c923edc8551051116e42a845a87db21541f6472190aa1c820e9c85503a51f1642a87e08ee321543b8472b90c21caa3c7c8610fbd1bd63c786f4833b1e3c0ce41718f1e05c2057c78f015d1dd63c787748e2f1e3c38b47238fea1c8a377c7f50ddd1b9e3fa86e68f871fd43f247c18fea1f6a135c82104d519ae425866a8f2b211c3354793908619aa3c8c84f0cd51d56426866a8c7f20c431f4753905e18fa3a8c82b0c7d1cae413863e8e5320b431f44c38f86130a393c7c50985116e3e0845a87db1e441f647258f260fb2391c79507d909ae3aa826a8e431d4413546f78ea609aa0e9c72903a51bd639581d2833b1c9c0ce46f18e4a06720b8c72302e11bbe3908170815f1bdc05746e78dea02ba039c6f100e51b8e377807280a71b9c02946e18dc2014a360c6e300a5002e360800a8d7f1afc00546bb8d76002a35cc6b9001530862e98c2096f316e45bc4a478052291a500c02b140135862df8b82968f199c5a34c138b76304a07ec02901f9033600b80cc940f199c50341ed803207b20f4c01903d107ae00c81ea81f700a407d420d80560832105c02b0415108e0168422884f00b42134425805a1092202c01b0809100e00d8402880f006c203403d802a00f201dc015007500fe00a803e8197005c06544ad8cbe1a420fac26f03e909b604b826c81330264256442b806a10aa214c0350851102e011840a808700bc02144af813212ba255c0990955038600f80e081c7007c07140e5803e039215fc097057d071604a81c4838f02540e34041805e010252ac03514a904560188114822f00c408b41198062046208dc0310235039e00f80e6857b025c15e41c3812a070a10ac0330429084e01982128813008c2044d5f804207d20f8c02103e107ce01081f2872f008c1cb4d5d859607a42cd426d84da0af26adc1830a9a3566032839a9aaf112424b4d559676164a429c8530c8d17ae2f585328eb720ec3ad4d538aca26b2429c853106d35460d583589a9f28343414d4d849e0d5a374c6e900e5352e1c086729a930a5414982fe9a8f0ee46a2c5610d25350e061838105bd1b9602987e70dc9207e40f88210fe1350632f86708efb1df40394d3f8da61ad635a800a8f3720cc3cd4d3d850e0a1417f4d3b84a20d5a69cc63d17d91e6642487989a6f19843374d3581e624da429c85510a619c2699c26f06ad34c630786a69a5f0a7c1af4d2d840e16a264dc555193534ae1f7859c9a53153c27e4d278aea1a9a692c2ad1a4707dc11c4d218bf23472641c631100b320c4024d1f897226b268ec6330ce2346e56a881a9a3301cc37486d08f3f21143cf4809907620242d44d178b9a2f9268ac2c907620d1a689c5390d0a3446297852d04fa05d45278066960f06b40d88a588fa707045f683db160e1f4a687c5c30832190c5f784f4965f215c3f78b2f0ce532166428a069a1b18ec6538690991b16bc405c809101620ec41088650ed232343484d0b85720e941ec4ac38c762b0a684ca4905b9341e2a1854100cd341603180650725340e0d883cc9a0316dc3228a8f0b5933fe17782eb02fe038a67ec2c919f70e7c17f4829905218fa67cc42d0b1933de1ff899e966f00cc59b4cf5803e008c26f4cf3931626244c78a35896628d2678c2c3058225d2677c50509b933b61e4857f0d4933ae0f28ce5182533a6475808699cf06b428146e9908a1ba2672ca9b05b92d3e2d38b4f0b31304631f8c1109dd338e00f802309c1) (ReplayFast.packedGroup 6 0x27fa6fccb4b099137de367858c967b184459e8c2a9beb060c2a34df394da1a3a6f8c71b179a37be366886a9bd733ac1d882011bd537b65ab87eb185537ae6138d769bd32fe44974de79aca379643586cd1bc70e946f0c3631b25377e432886310d61d6c3b886cd1bbb0b7c1a38bcd07b6059404f81891bb7052c06686fd0e39374e1d8830099f31f6c5b1c8630d1d29f615c8bbe8f3b033453e86f88a4b36c46b2433f9af216046d883350f3a0cfc4aa896b13aa0b0c6c189d11aca2194435875b0ece1b341d28363179a32e41ec893d0432142c17f88af0cb10cfe67c8d791b62374c6bc8db116c625cc4a38885118a23f44b789690ba212e43218c9b106e20d43e287db16ae2a5416782d109de13c43498483032e0ecc19f86ed0a4a0fa435c4b639af236c45b189df1bb325746ebcab910a92d8e57f89590c8e0e945b1883499f335e46d88cf91ba7270c4a88aff12cd370e08f858e99f336c467c8dc31399374606686bb0dfd33e66d88cf9073a12e46e88973110a231438d886510c621a45ac87510f8a1b3c27782cf05a2374c35c87b90a36163423d8dd5889e11026e9c41112c537461ce84b905861cac3ed875710c61a4c42a895c9b9b1ae43a582469b83142c6dec3210cb133e625c8db119f225cc1d2871b10ca21a45ac87510d9e13c416480e912be0c3c5fc88c29b7703a41874dad828e286267cc4b91b620b0c67c8dac9b47033416f4d9f90aa0d8c6cdcb270f0a364e15c83d899f30b0c25c8db11b3d33ce37e86e097c712a421b4b7f873e261a46dc091011a164a3cecd9b073a36ec3ce898b111a2334482894b132225844c7898d132e0794259855111b626542e8864719762dfc41b883d106a20fc1ff840107f22c745508ae316ae1b3c26584ef0b1a032406084750b362f8c56182690dc21b543d186b9007a10940fd822a97c71f146de851e91b7263c4c68551131612cc0f28bf50c1e236c31d89930b9a33cc58e8b27182617dc5f1868299e732a420f8421120a233444687d50fda201c278858f0b52062c0ff81fb13fa1ad404d87e091b733cc4c7898d0aa2262c25981e50faa1fb427784f10b1a163c6c98cf111b60c8432b85b3131233e46594d9388ea262c4c784b30e561d4c3e387c30992147c28d840107f236e43ddc71f0f7611023cec79d1b1a363c6e78da31b2619a44a989c903ca37326c9cd8f1b2626e42588dc89b2712cc2a88d93137d368e6c78da30cd2254c6e089ca9b9f26ec2a889c49b47363c1618dcf137212cc6d14dcf858612c42a88d9f12a51e763ce8669138a254c4b489cb03ca37044e48dcd86c62b0a6e0cbf5055218844e38917079237044be4917922e003c3ef4dcb896236426e4cd93139137061b18c97857221323cecc97135e25ac4dd89c5058612c43ed8dc0880b1014005879c9b8312c416187d50fda13bc2c684750e561d4c3e387c30992146c1f1842d08aa10146dbc7b50f2d325e64b894f135a26ac4b284b91b41325e64b89b912ce12cc1618da39b4636d639587c69b4713241ff899c992f12c464b89531b4225a264bc4b11b4622144628db515421f143ed84cb0992147c28d82cf05a210041fc81430d6236dc37c84ef192e032a6dac8c5110a12c43ea87ed09de163423a8dc10f8e2abc3c7851f0a36051c1f4844f1b6a1d4a6e0c4c907fe258a6d1c4b10586368c3a98aaf096213241ff894c9b7737046dd4dc78c8e27426e2c647139136ee6bc8dba9b8335e46d88dc1136e26bc4a78aff12c937066d88d791b82270c4dc89670d2612cc6cc88629b8336c46e089cd138a370e4a98aff12d137062588dc112d627541618da50d2537062588dc112e62214462869310ca218c3e58b590f8a13245eb84ef09e2146c20083f9013a36da6e0cdc10d26368c4ae4dc1858636fe2588da49b371a946bc8d9b1b7726644c8898d1b7633ce5508cf29b7b13c40c887db02920b1435c871c9b77262c4c784b31afe241446687d50fda218c27784f10b1a163c349868f08ea062c14a86e30e3e36e428f87e30f9633ca6dcc18b014a05940a44da98642195a6cdcdb11af2366c4b9896512d62214462896912ce12cc6d48aa10f8a132428f851b08020fe40a38db709de1f044348693067e1f6a6dbc47b0fb636d61678d949b671ee42204db18cce19a44e64d9b9af2366c4db89af15fe253a6cdc2c31af2366c4ea89bb138a12e46d54daf8e0e1bb26cdc2c31af2366c2598da31b5b25746d5c7db1b53218c6b24da799d636963ed88629b4712cc6d0c2c31b3f18fc3b088549b3b002c3d34d9b9af2273457f89529b330b0c3ed4d97880213226cac4410d721ee26c9c2c31b23362c3234aeb84022baa6c7c9690aa2259a6c6c9ad0aa226aa6c5c7db106d2bfe1d28aff10a9362658689fc9b0f1edc2204d85897213c26c1c6471b0320d454a8d6490ab0d8c42a4d7f8cce19944c74d7d8cce35726bccd791af715542ad89b89af3270c2a889cc9aef0b2417f4d75849a17d26b9c4a7094228726b8c0f309e935be0d5815e9adb00e41174d6b806a00c42804d69835e0462245c48b0131359e66c892c9abb35746b2c3a50d25358e0d5815c9abb2d7c4ba4ceb87621a4a589c4a9007210da546c0810c4923ce24a862511df02042c445858042007c17745818b0a020c2c048eb80fe01ec2c448e78cc6197c4cc48e3835e)))) (q (q (ReplayFast.packedGroup 6 0xacc1b58d9b0a2a0acc1b58ce30ac20e9421e869103c2371a6d7c3011a9236bc07e4dc786c60e946e38761164e21043c286471c09371e0eb8363074a0b0c28a8d8905be03046e38773068e0d140a5828f0d79371e0f28b031b8d338e28a843d1ac91c5638a858c887b21943ad8e011b120b0c43586cd10c61dc41d2836308b60f641a3834519720b7c1578ce286d70b0c28a88f9118225641d2836306d6191c3488693106e15842af8b270ee2362416f8347068a030458742b3887a38d41598e3d0d1a38ec3c38de09b37366c65c4e3d887a0acc71d88651ac92c2e1ff85a085670acc0f283351aca153c71e856115de2c2a71ec05500ae048c1c9868495df228c5778d1096171a0c1b0868d1b361a0c1b081e103ae0b0c28a8d8905be030415c861907b21e143b8834715060d12159c2b3076a2c2a159c515056538ee3ad8b8a9c6b32fc6f2843c85672194431877110d61b343ad8d8905860e941b183d919720b7c1a38345055e0acc0eb80c1150510f64418e350a9e156c4a882c3087a1a341b18e37125a38e60638bcd16560b7a71bc50909fe04146b5443d910623ec28a88f91102230471a85610a9e34445118255074a10f43484e35874a1a4c1b5c86b0d9a218c3b888650eb60d8c1d288c1110223e428a8cb908b60dac21e4e33874a10f43494e31896213c2585c86b0d9a116e1b181b907b50dae1b582c304b20e941a2443d90ca1d6c6c488630ee20b0c1d2836316160d1c1a28cb905be027c0e5814b0e3a1c7c39886b90d8207ac1fc843d0bf6129c22d4e25837e163a6c4c2c306da342e06482de99c703040e58a82961721ac36688630ee221943ad82c3074a0d8c1a3834505be0f6404f814b050636220b2c225066a0594333892b1a1627820b2c2251616338c0b289e09c1b003c0194e0985be059c1a3416592b6277428a81649bbf2c343a482470696027c0a54d13807210e20b2c92511da0e946c186910d2612142b081651c11338e671895d136e277c29c868506c2299c4ea4ce399c6344c4d94dc98bf6129c3184dab83ca304c30e8e249a27253c46a890d1b5615842af864702cb20dc4208b270ee21b3416183a506c60592671cdc90a721a14340836119c6376c6b2854f1a26248c48d8a6783ca17445338cb89bbb07942d04ddb8a2a360a6e4c959156a14e467188fb1a22153c6b24b0b844a145458589b512b627846e4854f0ab627042828a5901d2274c32c82c3074a21541b18757164e284c3c28301179a261419089429b9335946c1c86b0d9a218c3b888650eb60b0c1d283631bb92c2e19a8b0b1256342e6b189b69617360c4a78b0b135d2c3e1478b0e82cb0b7c1a383d9179a0f6c04f8165055e033437e86ec9617243c44b8dab0a9e344429f8b0b0f0e283434183611a1534463428d110d012c2e0f28897121e1d6c65c8361161536ae1618515074a0d8c6ef86929b23027c6ed4d83866a358c29c86850d0209f419a80550725358e29c86850d0209f46718d131b0605fc0338a4f0a6602cc6b14d838a720cfe270826b88d61022112cdb1044a0cfc4b9894712ca25a4135896a868321a436782b59856258a135c55511fa23144428d831aca0b4416784b310ca218c43387cb0f8a132428f83f908020d040a1833b0d621b740f185fd056a09aa6c1c5551aca12cc6d245258eea21aa19fc2c3044a0cfc6d88525136e27342598d831b22277a6c1c9b7096625746c189d49b3f031c7064d838586079455489450a1219641908987073e367a292c225067e36c46d585251b0615544d68dc9138938061618e009b93191c41b8b27163a190416181e50ba23724567c2e1098f131c2ce45259bca14942aa89ad13922b3c4e24e0d970e1f443b08e0c9c5f1cac3ab4acf8aaa153c1618e2f1276142432c84ff064203a44be83a506022b3c42a4e2f83ca031c170875f155e38b667b84d09553031c5548b868ffb12a43fe4e2b9856267a714c4b5096e1ac2713cc2b133536ae4a9894f096615541618daa9bb3153c0748a58844b0cfc6d88dd9044a251c4b5897112d215541d2869310ce21ac66586cd1c4e25bc2e88d809c4f141432c8e1f0b66389c0e088c312c60ae442783610d0617dc5df4e2785720f7a710c4c10d7122be2548962844b376419f8db1058638844578dd7138a15541d283630d262194435875b16061b3416e82250c8938962ce89fd08b21b7a457cdb11c4a27144e885550a0a359432c886510d61d6c3b386cd074a0d8c5e683d9197222bc10c8d769c4b36c457f82c30a9e15544e485050cb2296407483a510aa0d8c3ab8b2714261e141808bcd12fa0c8449d4e2387c6109a710c2c31bb2131419f8db112aa254c2aa83a506c61a4c432886310d61d6c3b38b030ee21b341a38345179a050c0a3892d0a0e38844ac86450b9e2532710c92d06c60b0c32c832107b232e416f894904be34f40ef879c9c3f141432a4e1d923a239450e4e1b83ca2fa26ecc33f12e625744ea8dd913be141432c885506c6386659387850572385e5d0884f128a0c844c34be9963a2c9c2ce8be905c137666ec89d49c2b141c709c10b09fd384625f87da9c1f07fc0fd89fe9c1b0d8c16f4e0b8a0e136a704c6450bb6269a6c0cd810c89381e251858c844b08941ec4e059b262562701c10b061d38061b58dff83c20b726fec2b9174137ee26084bf028a) (q (ReplayFast.packedGroup 6 0xf6430c87870f0a1d6c3b88e0105be32e41a38345013e059c0eb8a829d5f19e42964af7897213c42c980e915ed3ab63c787ea9d333a642964eab81922f5a754c4a70b193a762548e9c9d4f21ac3668ea5874a3a8e1b18bcc9d4312442c34e9f8286147a74ec5d91a2510d601c84349d3706ac05b4e99835614ca74bc17301660382711c039086e388c21c4be3805a009c5f188d0961f0b0c16f8347068a03040ca8b0e9d2b1b341ef4e9386c60d1a5c8c2c306da2e42748c3a51c330b0c70c4e8381220234045859502561c443f74d65807610da24ec6671ac901be356806e84bb0dc4338825d0689059624e8415086d01be0378165066a239c74189729d1f18144234dd38592374a746c5c50402285650a86449d0722fc4b783a515ca214442e8ad5152a1b3438d869312ce153c741892f1d130da45e64e8395de14244af82c91591390647f800f104122fe323883715aa2b92037c1651c8201bc0b2833511ce22fc4a983a51d0122fe037833502ca239c1d28e771d0222fc4e24e818aaa3a02730ca790d2522d630889b08d7b11043df8053116a002a037c6bd1d06257428a81651cc201bc73bc76110ba324a6dec191014a052a037ce7713be0cd44738e09125222c4161836f1972380416f81d71926215c428885b0ece1dbc3678347068a36f4746806e9b7b027c4db8945019a142c6de86f9130e293418081910295398635e8e83136e1454161816506de0cd44738e7713be324c42b885110b61dbc3678e89128a3a346a182c30eb6257465c81d71c0224a44588e610dca0d2c3a7828c9d1b26a42518c9c9d17066c2ac89fc9d13142c6de8b7e9d0b16ec2ce4e6183263982146c28d048d2ae655c82de9d0714540b2833511ce0e947418e849d0f142c32c4e859d02382446088f905860dbc2b0855f1926215c428875b0ede2a5416f8347068a1a4404f8b0e9d070cd44738e091d0501be372806e9c130b0c1b78e0880df39843a7806e9d071454161836f1926215c428875b0ede2a5465c8e0105be0d1c1a286910d26075c04f828f0ac22a0a037c06f048d38266a5885710a21d6c3b78e089cff39fc740ce7b0d2539fe46a890d0a2a0b0c2ad8c931cfa26ac56a89370a122b226a1cd4b1622350a73ec55f0ac20b0c1b78c9310ae21443ad876f152a0b7c1a383450d2202ec5874e7b9cea218a679ccf3019939e66c186929cef191c41b8e7595aa324a739c1cb04b2091a738c4f509de02a407d4e6f813a12f42784e6d893a164a093c5050a1624e2000c017002a00040934e6b92f224dc57789aa9cd3042c09d4ddf9bbe27f2733c75f162e049a732c1d71431398e25e80a509e139861618e0105be1b0404f8e5f8e3e052a35ec1650d7a3906720895c9cbb06342c74e419926215c3ad88bf13a91af60b2833511ce0e9435e4e37858631463a888568d7b324c4288a950d26157c2b0869106de0b0c3b78345051e0d1c42b875b0f9614543798a290d7a23e446086e313fa1c7c0a580c905c6132c0e58e5095f703241714aef8a12384a35ec6930ac21a44147875b0a2a32e47008aef03ae1af2577c2c31b120b7c060814a945312dc51447158ada2bea112c55f0e29059619a822502ca25cc47f897115de358c4b24aef92e2251c577896f074a25ac3338e370d2621943b18867199621ac36688690d9e23f4462888518a239040f182b90c320f641ef8367037235cc2c64c518572314468b4e419c7a258a71bc8ff110e153c2ad89671a22288c71b892f0382182c34183611c81396e308896c9c6f221c71b4e5990d2070472bc6cf0b1d39061ed878b0d9e22be457859495df199c4b888fd118a22144a383a515de17443218837107a20d44208aa10f5e284c54a86cd0d221a4c38d84850a9e15844b38e4103b2078c72b82af05260f7c6bb858b12be39640e0892e9cb3042c4b1850307fe103c2184e578dd227f47288c1f099210041fc86dd017e1ad2720ce4112c539561ff843499c70ffc7288cba95df23fc4a38647106a210454a86cd0d26153c577868306c2364a159c55b1c610596161822502ca0acc4f08ce312860e9470c4e53970e394625a84b70d69393e3ae8a3b1c79392637486ed0d720dac36e4ce38cce256c161851519c627741d28e4910aa274a724c757164e2a5438d86931382153c28484ff1592042c4c24ac98eca218c180869301d22b2271ac73d0451338e333892511da191c41b8b27074a38d45c542b382ca0894159866712ba0d8c1618ce29c5f032406086dd0dc21ac436a81fb007a08aa671c9a918422752159c2b30586392467189451c330d8c71c4ce392ba338c4ef8e2f06c614244ea86591c322152726c4b1138539264ae8ce313be3924717c9c3096238bc0f289d49c971f3c5eb4e2f86c60b0c7178cb89c930b0c1b1839f130e391c4a280c703820b7c3af8b1716e226a2723c5091b7939160a5834699c7191c41b8ce313a9390e24e858c9c832c7471e4e3f8116023c1174e3d8ba6296a71dc289052608a26cdc647106e2a846cd4e358c8e20d454a86930abe15843488837164e36243b881d700320b0c21e8e35096a1f6a71ac6bb0d721c7c376814b051e0d32702c36102820d1a6e3c6e90dba10042684d9b8dd21bb436e836b087a1ae2671cb27163a0b0c0f285d1159e366221ec4b70182307a1b5c4b507ea1322159c3a506c6) (ReplayFast.packedGroup 6 0x321443285fd0ec6308c3a8859d1a5a3dfe7148f7d8e5a07a27bdc7b10f153de602d801f003a3dde09f813b0212070a727c1e51c9e0b827bac3ff03823dce2548b349ee314247b7c3290cb13db615c82289e4717e47914f6b86f219da734c01f003a39a27b4cccb177d213e15c884e9ecf07942e682b91e1e1e1c1ec4f65827e04ec0d081c29ec72fec4104c19896230627b0cb3b18553d7e1ff81e519653d7631080869eb7216c7acc6cf19393d5e2fc84a903823d561bc859518c619da7a9cc2b0fde1fb45ac8ad509de18e43374f5188020fe450c4f4f85721f927a6c623010d28c62588a309e9706d42c74f49891e14ca7a3c1a907953d161ce8f438c461a8a7a0c1a30d493cfe3548659003e00740068f3f0a12238c09a81a5834a070a79fcbf50d4a0aa41e581ad034604d279ec60506f619da79dc0dd05d93ce61b082f098ab13cc62a85ac841f083c21b4f37840203cc20c85c700722e743ec87dd15c61c5c3b6822d02520f541824f35883e10844ff4f33871e0e440334f3186023cbe3b6863e9e5b12cc5c34f2b8ab235c2794c17706b928b61808a2d0ec93c9e1ac827106bd3c961608f2386f2210a790c369192d3c7e3188f1d950e191278dc2b90bae18d278cc1e51e1d3b9e77385989e2f345c78acb1d10353c4e1be81bb07c13c461808ef707521ba2787c7630b353c361e083569e1711442014f0987fe12cc769ced30b313c1e1628750942f077c50b437f86fe18143384a7b858a1f6a143c65f0bf216d43088a7b0d220a1c2d3880718462b5440e867107a218ca143c65f0bf23c1c1434f0586360c32216c02d1e090a1e32f861114f61a3c240842d005a1a44143819b0b6a17e476786c30f4e3c0c24083e30ab6108a53dc65f0bf229ea216c42d0cbe17e4783cc8b10353c1636f8efa885b18442da865f0bf218c42168f038b323c0651d88590cdd0a1e30885b50bf20a441438875100a18ca77fc2df154f2a9c2654efd834e045277dc4811df3066c4fe4ef786020a441814ef5897610442794ef381760b1c16f4ef186f21d6c3b182e505ba030c05d82c50b361674301860507e62862777c5d10c893bb600f802309c53bae2808ee9892210a2773c3ef09b53b96048808b08722422771c4b30a3d2ae60638ab89dc3292416f4edf8b922552733c017002a012c5398e6710f93b762fc86309db721443c7851a8eeb1dd442e4ed985620f6276bcc2315753b5620c899a9da728ec3944ed183ca08aa767c091011e18d2766c667076618643484e3f9c7e079448c4ecb805a00a42794afb85860db457d4ddd880217ec6ee4de78cce379a764c85513893b1e2ff866e9d8b0dcc339479b880e1e6c3704ccd86e21804338406f80de25cc3338947074a0ae44b185d909523b1466686909d8b396c4b94ec383820f7a760c2011aed3afe2fe86329d7b07ec2d44ebb89b63ae622f84089c2f14bc6c0ce9709c109662aa8d8080df096470b806e9d6f10642184e1792ba0ae41b189d503ca21542e6875d164e2b8c3c28229109e385c1ec81f7130e0e741864eb58daa1b82750c1c101993a0e36687f69d031b345d04e7f8b1a39f60c785949cf3129c22c86309cef12cc2644e3381722ae2704c4111bbd364604e80fc9b07141c26e4d438a721372171c75b05bd096633382c304b219b41b782e311f223046c88c9310ae21443e5876f152a0e947408347068a1a4c5828691032a0a3c2a789fd161a254c0a0894f0a5e14d4230854d02c628a40a5430788be14ca171c25906de01bc33382c31b220e947408d431b06324c42b885110ba1d9c3b78a950d9a0d1c349871b160a1a440ca854f060e0b8c047884f1cf1360e6a186671d0226b46c18e090d261c6c73f854f1cd50c1e014802b117a23641838aef11910b8e16188510ede0d14147834710ae1d6c17186e313fa1c7c71b84b71ca2052c0eb8afa9a87199c1b782c31cf61a4c6a18e7716f5350e71986670586350c74088d51cf939e647a890115de2442588cb1105bd38ce48680c71d05364612c836f0cce0b0c2628e330aaa15841d28e791c12324c42b88510eb61dbc16f8d91068d39e6649885d0d9a3a22653c61b082e329c38c4e33898a199c1d28e811cf1377e25d84ee85c7005c00c82e29bb7324c631858c961f02446b94af796ae1ea23cec6030c0a1b7a12cc06f0cce0b0c6ef88f911820e941b1879d129e09642a785550abe156c4a88e19125a142457784ff129203a45648301164e1dc43b68d89161e21ac3484259874a199c161869310ca09644a984b30ea10966460888111f2145416183630cce0e9434988630ee20d1443586cd10ca1d6c65c845b04b238ca3cec06f1bbe256c19a879d0a9e15542ad895312a214e42828a590a5e13740d380b51d2e036c0ae479d898a377c03783a50cce1a4c432886310d221ac3ad8b590d9e1b34752892d0a16376c4a9879d12920c84021894d09522bdc4a88e151c06042c2808b071d411e76161866706c60e943b88347028e050c1a28c2919720b7c14581cf04b21e726edc667098a376a759c32114e93ac625884ee9bcb04341874ddf8cce0b0c6f283a506c60ae41ec87870f0a1e0c3ad8771152a0b7c65c8e01068e1a4c3488b0502ce075c0ca85550c32237448a8dde9bcb37947584c5f8216142462f4eb18a2a199c161849d0ac20e941b182b90d22))) (q (ReplayFast.packedGroup 6 0x7943b28b1d14b6209a219c4c70c72222c3a088b30756016c0e184e50e1a21fc16082d3003e0074006882b087a307c32380c9106e20f441a883f10822a843d78a130d9e1b3418082ff19c603a41ba813508660cb41eb8893042e163c2b08426898f222c3a088b307561c3443d800d11161d0445983ab00b6070c386887f0582007c00e813701d20c043b287670eda219442086930a9e3e3458e870d10fe3de444582c1001a0ca427e87e5081e1f6c45187f503ca16ec2638a6090f7139443f82c110f221c400685091056191c21e8835152a284c6a38691160a36ba3a0c70d10fe1d04006854f10f614244158c35112521ee386887f00b6070c011801f003a04dc26f80e910f6225a5fbc35914ab1aa41cd487b801a1d042ba87df1f4615f4043805b1ade222c7fd82c1073e19a479847418e1a21fc802805b038621ec5fb83611eba1d0445585090d522fd43528a5509f91d061bb83750e1a21fc384889711160b04219864707ae20d450983010e820bfa3d2ceb500751d0611080e90582191c41a8a131a7a20fc367883d148621e44388013001a140c20784290fea11c410385a71b3606643a047098a0e33d2219c64109ca1c3443f888b05820b4c00f801d0c8e20dc41e8835107e210455087af14261b3c366830105fe0f7c07481b9026a0cb44498217087a109e43c8871002603f438287090dbe1b5c3d284a31c0e0fec1b5803b0d6a10cc1038481084d2fde802805b038600347a7839d17ee1a9c415860f0fea3f047d74d7393da20fc367883d148621e4438801307aa0adc6b98d9b0b26401e24085a69f5f3ebc4f64f4f8e1a21fc44582c1003e00740068f4f060203a409b85091056191c42086cd19c53d3e00687670eda1e1c42083d91f1a00342848f7906523d3a671c88b07b606e41ec84e50e1a21fc16082d310e2007c00e8013001a03a409b81350a12141c196882b1126225c10b8647087a20dc41a80fd164e284c38282dd05fe1cbc12f81c90442338c0f5500580b6070c272870d10fe222c16082d310f20174009800d105a0e6c1bc8f5d200a1424283882b1126225c3238837106a210421e8aa115aa2c9c50986cd16c219dc16e8d0b06020f6c31c82670372132407e83fb0dbe1c12802c70d10fe222c160801f003a00347bc813701d24014562882aa00b0de4386887f11160b0400683290fca0c043b387871b253d76445800d073a0e7c3f083571eba1a9a66accd50f09400e3b28ad51f15400639b820c9fff0aa41e74ffd8546021a7fdc7e11ff309441e1835e9fef1d443c34e6585820ea407c830083c321e4438801303c23992685c3771a153fa6438801305fa07247f44221855a07dc00e80210b66088411e88829feb15b420a84ee9fe706d409b4b8d873e2e327aec2a31eb93fc644584e505820034074811b034e0c040d6839f1fdf0d643f04fed8c1e153c3504feb803e0074006813b027e06860d0811a9fd33bd435a4fe787360d627f2c25106bd1c36006870d10563eb6323883f0d9e3dce0e08fad0b292e262a88bec8e1b222c160800d0e1a20b46438b891061321e1bc80c705be1d7c3ad8aaf10ae321c2654b8991162e241d483a7001a1c34416837903823f3444d88931ee61fbc7cc4e6d8ab239b27b9c0f3058221e443880130eb61d9c5ac8ef305ba0c0c77a81c90d6a3a2c4fe84151ae12e26006870d105a0de40e0888b058238e41ed88310f0e3f343b38a3911351c3608e888b058221ec02d805f001a2e240088fcd112e2fdc38688b30d5238e470c83610fc21a142a385750d421a941e28a55022a140a386c00d171200444498bf71f9a225c06381c111160b043868e3901de03ac1ba83770952165444582c110f221c400987ef0fd61fdc3e5875b0ece2a5436682e105fe0ce41ef81c9056239225ffc3ff1ee52fde445805b001a0e741cf83ab0fc222cc35486a30d4a15d42be857f1ade021c151835e8e1b00345c480111f9a225c06381c111160b0402d805f024a1c3c3868b2714260b7c180836106c60e741d587e111660d6435486850d4a14a42a34b898382222c00680f3171220c47eb87df097215445ff4b89911603cc5fb442d86ea10b23e7c0c70f9e2e227f1c5f90ced393e0638e4e9fc3079471e4fdf962219c27eec7970da200f4063840287730ee418081990d253f6e04f81489fb30ee4077830097df2fbc2794fd78046007c7eac53909c13f4e2aa86650d26147c1ce814106b11de636087789fa310444ff4fcf90623f362828cf49f9730241ac4fc98eda0c0a7e3cb810fe939762ae8e5c9f8b03e42784fc38852140a7e0c5bd114d3efe60482f09f47003425984b11f453ef600685bf104d3eee1ce8fb98a9e1a9a22dc3a308b50ed633383b51a890ce630b83389f6f0f7c0b683d89f6b0ac46a486349f673ec41ed816b17ad3ec60b78bd69f5f3ea47d6c00d1f5712a44134fa9907e1b3c41e8ccb0c6a0f542ca4fa78c2e157c3474fa58372163a7d1c0110aea1f7a7d0c2b11a9218ca7cfc3690ce13e76649882c9f3715446154f99895216527cbc3f909913e560f3837505b93e4e1db8d490d21335e66b86469f23070440a4f8f87560bfa65fc667197d3e36323882a9f17197c5b04f898ba207945ea4f41834a3d040e14f8780b6007c00e8f649f0b03a47c1c1b50269334e1ed8cd30f0d3e061ff84a9140e) (q (ReplayFast.packedGroup 6 0x1f84057814d0212226c386887f003e007408d8137026a142c328889711261a94258854f1f8d086e169800d03c21f84057814d0e1a21fc445801f003a086c09b81350ca20ca43f285e508661a8c352835906ae12540d58ffc88670b0421945e585a600340f087e1015e053400f870d10fe007410d8135026e0ca43f2850b0ca2222c160805d00b60e6c2168433873a10cc17f442d8d461a9424a8f4d00bf016c02f857b0356151c1af85e50d01086e057800d0212226c169805d00b6046c47181ad1fe22954352414d80ba016c0e181a3033e2fdc7a040af801a07843f0810911361c3443f82d300ba016c00f801d1056191c41a883f1082284c36786cd043610441ce80af1062053409b81b50386067c2c786d706b1053610d800d015e20c4776882b0212226c3238835142621043668411073a0b4c02e805b11c63fc41cd867d0d4902be00681e11056222c084889b0c8e20d450988410d9a086c2088ce316ae20dc5938aa1058221e443880130962342c0a683031c6213cc0578e8b17ae03045f08fe907f610b416e414d8212226c006882b1116191c41a8a1310821b3410d8411107e1b3c386887f003e007407482fd026e05347a5441191161c3443f82c100b6007c00e830101d2104409b4ce391161c3443f82c1003e00741d38d3d1dee0f7c0748ff297470dd46ff421b8212086c2864a6188362e8c106442786ea0b74196c25f07b105361ce8647107a290c2a784ed114e34c42d840af91160b04084889b0c8e20dc5938d0b096220d45098e6510822d5c550887910e2004c1818e3109e615447458559161a1bb40a687a3015e2f841f18a01084902be06080ae8437222c084889b001a20ac3238835142639945ab870d058221e4438889302ca0e9c10d832d000a12f407b830309e213cc2ac841920021bb2196c647107e1b3c41b8b2710f221c41968e8b1c8627f2196c4c50df63e640df83d31b45086e445800d02ca0e9c084889b1056191c41a8a131cca20fc3678b570e1a21fc169887910e2007c00e8217065a086c74589fd082a39b47c284f484370b4c10b832d001a07843f08165073a1314084889b1056191c41f86cf0e1a21fc02e805b003e007437d842701d2086c09a81c3033e0d6471286d7873615447eb87de884f00340b2839d1116042444d882b0c8e20d45ab8a13058221c400983031dea07e435a84bd09e2153c2a886a50fbe3f5c357421b9116042444d8647106e2c9c00681e10fc21c3443f82c100b6007c00e80e901ee04d406681c3033e326416f416591160034415864710821b3441a8a130e1a21fc16082d300b6007c00e830101d2086c0b28217065a04d4208c1b50386068c110c19f0e81086e1bb81bf19a50596084889b11160b04323883514260c0407b82ff098a399441f86cf16ae21e44388013001a05941bc8375105a3f5c3ef84b90aa2381c27786df0dc2105420889fd04061ae20b2c1091136222c1608647106a284c18080f705fe399442086cd107a1ebc41b8b270e1a21e443882df02ca0f620f0c88b0212226c386887f058221e4438800d073e0d8c0f088310436142c41588930c8e334c41b883d106a21040df81b9164e1ebc50986cd19720b7c6bb830107b2027410c8165844234f406686f90dfe1ba436b803b02c9086e00681e119ea20c20f0c88b073e042444d870d10fe0b0400f801d001a12c40f0821b105a198c41c8ff701d23fcc5c6421b801a1c3443f810903c23fac10d88ab06521f94169805d00b60cd41c9836311160e7c35486830bee3d9c451421b85a6017402d833507260d8c445839f0212226c386887f003e00743238cd3106a06d45098ff1026d0786084889b00b60cd41b1870d10fe222c160800d0436191c4558893084e1d945508ad5164e342c65c82df0182324c4168f3f06521f945f083fb07e20782213c70d10fe042444d821b0c8e22ac445839f066a0b0402d800d1aee109c4168f3f06521f94219c201114d109e258821d8cc63144649421b91160e7c084889b001a20dc41e883515422b5459387af142639946bb842711263e7444583631972072416082df0182342c084889b00b60cd4386887f10f221c4009800d1e7e0ca43f28e01043a07f410d81651c91109e08484c50a190426386887f1116003453085091056191c42086cd0212223c1cf8363171a06d47a74109801a1c3443f8a610a1220ac2198709112e191c41b8aa1112604240ac87df096613241ff88a28213222c160870d10fe10cc0848709112e003453085091056191c41b8b271a162104366883f0d9e20d4509883d0f5e2a84449818709ca0b4c00f801d1a8e0e740d1830105fe04d41968217087a338c1ba84269a8f222c1ac83611ade0eac6a388b29adf1c3443f888b0582003453085091056191c42086cd106a284c3a08301036a338a6a3c70d10fe10cc0848709112e222c160800d14c214244158647106e2c9c68588410d9a20d4509883d1486332c44981870afe1a9c0d9860f036a1fd47de84a90e820f846968fb51ae52986386887f0866042402d801f003a04dc0d284fe90f7017402d800d06b20e6c3548f8c8e83222c00683db171a0d847f744c78a0e137a219c70d10fe00342198709106110ce445874111660eac02d81c30e1a21fc160801f003a003421985091ef204dc451832901d21fd43f283010b76) (ReplayFast.packedGroup 6 0xefc1de8086803b10b4006813110561adc44b88a3003a00842e783ff0c9620dc4208b1d0d9a1614441823f04861fd41568a5b1636031c16d887f1e723cfa7a7c56509e139a602f800d01d2042c6b788149c5f228c1fc840103ca21e44388013018e3f747178263045d28be45181e510f221c400982e11746031c71745859fc2228a216c5dd026300342c2882111461adc44b8131116628bc43f8e691136224c1ff842d105a0de45f087cb1e97215c7f1442d912e12c42c288a300ba016c354842d07261a0c2fb8b79114d10b6354805f078210b2517c131116600342c2882100be1adc44b811d018e0704517830f01d204943878aa11e8220b435486590d4a13e42874a2f80be0e741e08e19111d04c645186b7112e007c00e8f4b113612c47a7887f1f0e04c4449813507fe03a451782b29e9f3d2c44d855b0d6e225c00685851ec53d2e00685851042017c35b8897114639a440a80c703823d2c3f7871118460494074831103ee21d44534f4b801a39a47b988149e83321c31e8b8690f703a47a746b7801a3d2c7a088151f9a226c2c2882103821fec4168fd70fbe12e42a888930d6e2d6443d47fb86f2224c3fd8f838382059442d4f79875e28727aec6650aca1a4a7a5c00d1e9620aa7a7c39d061d3d2e0068f4b1f5a20527a5cf4b114d3d3625c855109e104c602f805b0262070c0d1830e9e97016c00f801d1eca228c5dd883516ae20f45218837164e16dc0068585104221e4438801f003a004c28388931136106468085a703ee0a4c7a5813501d23bd468784f30aa215742ac84bd0fbe1bb47eb86b9105a0de452a4f4b80be016c09881c303460c4a7a0c05b003e00742858f649cd3017c2848e689e7f228c2dc805f061e0c34074810b03ee226c258841918a93ce602f801f003a0e741858f8307b93cc625884f29ddb0bbc4434ad995b2191a745c0871c8718842bc86a69c0306340c786929bff0a6c15e4da38d9a1f426b9c2a5042535be0e080c70249352615382129a8f2b543c24cf58c9620f46658be499c707dc18a4c8d897627fa5fbc21306292dce02f830d062a2ca6085833291c70a444714a5583a2072416e48e3850a0f62445c2cd096e1f6a208c8870213007c0108f3880bf0034084882b11c6222c02f8887003e00740108647106a210450986cd08220d841ec83db055a0ae40da81c1110621fc1918135047203a40fb830491c7017c443801f00423ce400681091056222c02f8887073e1f84110882d0c8e20dc56a87fb9fc6228a3a0c5950e1b18b41f041098212017c443888b003e003401082ef05e20c94193865106c21f9440a82b90e1a0e741d588b303821a941f0854f0f191c36006805f110e007c01082ef064e20541788361112610ce0e084a907b61fec3c5414d86c22f32084c00d00be221c445810905921f84110814d1059104602f8887003e00841784221803e00840f0c38905e10536006805f110e007c01081e1021218ec02f8887003e00847df410980be221c445801f001a0084084839f0fc20bc41c4882d04420534451422180be221c006801f00420786178836105de215c42e8b030d9a191c4558325064e1f946fe8814829b0d847f1410980be221c00f800d004204243b3876d0f0e2104323814c82130034084878716063e34084805f110e007c006802105de0c9c40a81e11125086e330867283c31e2c0cfc6cf193d05963678f98829b22ac17782f1064e0d845e688148213222c18080e900be221c00f801d001a0084178836107b606d409b8f90815f12cc265405f815e1c3443f801d003e222c16081091136017c45983ab029a0c040748137036a156c3c68410829b02bc0a681091136017c459855b11160eac386887f00b6007c00e800d0ed61d9c80187c10f0e21944168b490cca1f7c7eb88971c6203a40b28136815f042444d805f1166156c44583ab0e1a21fc160887910e2007c00e8013015e078432388ab0a16225c44984b1033e1d943b5876715422c9c3e086cf0f0e21947d98e311fea381c213869501d203e436f813513fa06d4594419f91160b04386887f015e017c459814d0756016c00f801d060203a409a81b50386067c10d886b0d9a1d0210dc05b015e007c386887f003a222c16081091136017c45983ab060203a409a81c3033e06d407b82ff1cca078432388ab0a16225c2588893029a156c43c8871002600345a386950fc235241ac874106c21e1c3ad8b5905ba3fd427781c91fa107860a6888b00be22cc1d5870d10fe0b0402d801f003a20d44208a130d9a0c04074813502cb06d411081c2829b05940d1870d10fe007400f81ad02990596084870d10fe016c00f801d001a070c08d814d826e04d4057c8931116017c45983ab02121c3443f80af11060ca40b2850c815f222c02f88b30756042444d800d16e61fd420c82010c22323202fc10911361c3443f82d3003e007400681e10fc202bc0a6821b0ed21dac66587c10866225c02f84b1078a046c09b81350652194444987e516e61b5c350854f10f72e0445346d78c1e1ff22f2c4a90c6910ce057870d10fe142c67a405f88660b4c00681e10fc202bc0a6870d10fe007c00e85e5026e017c09a45e58866086c3b68841001a07843f0810905a6238c0d3887b0d49017e02e805b0ca21a8c352805f03563f9a219c21b0ed61f04169800d03c2))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c4178c0f0fc107ee0ef82c505c10676079812482cb2c8c266405b818e016a098c113061d045e15c83e08213192c41b8b1d00bf17e42cd400d801a229a02ec1a7022d016e1ff8aad1fc1008e1ba81e705c9007620c801389721544277400d9126003400e805f00260c7440a81c111460c7c4158bbb02ca20fa00fc1f701d20c52009c023113600343f288a3003e04c4009882b177620dc41e8b1d0f5e017440a805b104d004e011889b001a017c00e8321102a007c18d8821018e07043f281090e1e049407680f10962228c2dd88070faa29bc0f2887910e2004c5fd8cb309da0fe470785ac803f008c44d800d003a017c418801f064220540e08893083206744168fd70fbe12e42a88bfd09dd0676006805f003a0c8440a831b0ff62082010c8571f15007e00688310046226c3f2801d1146017c43c801310562eec41b8835107e210458e8ad5164e2d5c36786cd033a1f7c7eb882d003e047418c882103ca304c1bc86030c0a0b9456182dd1a960b1c679401f801a20ac3f2801d00be0bd443c8871003e008440a8333038216541788c0b15ca11dc1b0855b0aba2e841ed82af03771df41dd419d801a12e42a881719702209a098c8a30b76007402f800d0e7a2b8c41e864b11560c6c1908821102a031c0844087828a0e8c0ce405d914600343f285bb003a017c1908319105620845dd8f8903ca20dc7428a5b164e04c202dc5bb08320ffc21a402380ba22cc02d805f001a1f9400e80230c3a186c043882102e222ac1908fcd102a225c0e080c702121c3c5b8882682e3228c00687e500b6017445980230c3a186c043882103ca16ec00e864117763e241998837107a1c2458e8b2715c6225c74285850263042422c83f91c5e10b45174087803a228c02f887910e2004c006831b063208844158815105a2eec0e0865f106e20fc56a86cf181616543378f3d0ce6158422b837d1439008e02e88b300b60074451805f001a021c2a7802306360884415882d1776197c5f3402380b6008c04385730262228c00687e50b76007402f882102e2079419087091056225c5dd8893106e2c7452d408780ba22cc02f88a3001a1f942dd801d010e0e741848503081e169c6868893148620f432588ab06360c847e68821102a393c44b408780ba22cc02d805f114600343f285bb003a21e44388013010e0214109831501d2042c40a817103820c6c110882b105a2eec32f883d106a20fc4208a43152a2c5c36685a90b4e12b4347812903fe3bec10f89fb1e261e72043cb1b00ba22cc02d805f114600343f285bb003a21e44388013010e0a040dd881502e2070418d8221105620b45dd865f107a20d441f884114862a5458b86cd0b52169c256868f03ee3bec18a89fb01d2181430181290dbe087c78941bb80be042c7e14171801a208402f88a30fca16ec40a83331f9a225c06381090e1e201c7348ce30b51042645181e5163a2c9c6098e8505ca0b8413483771a5d0176011805b00be228c00687e50b760f042ba8b1b0d4a1a9c3078d49062a042c40a805d02120d8478682a31d150176451800d0f0e1e245818ccb0c96345c45585f90d5220b202dc88f00b6003400e805f0fca0174443831b10560c6440a88a3177621043668109801a37f43f2405d911e228c2dd8855164e20dc32588ab001a0b0c02d8fcd112e308441340239456223c011805b86c61042011c00d0fca1f7c515888f0212228c00e805f04b2221c18d8319004620ac40a826317763a044204023801a1f943ef8a2b02e2228c2dd801d00be0c6c18c882b102a2eec42086cd0046225c2598cba8047223c02e805b0046007c01081ba82e3223c08488a3003a017c006859704b2221c18d8171105607ec5dd883d15c608ac41342598cd2228c00688550586299c3ab872b115612cc7e74171911e017c451801d00ba016c011801f001a008418d8319105620545dd883510821b340b888310377138417883990cfa302c0e08bcf0a9e0f6c0dd88b28213228c2dd801d00be00345b98887063620ac5dd8837163a166c423859903b20424776825911653bb6451800d003a017c18d882b177621043668835063220543348023003e0084429882d05e205c441884e10cfa302c0e0854f07b606ee1ce86a482e319a4451887910e2004c259840107f21cac16886b90dc2050c0dd80c502e1096645185bb001a007402f8b73110e0c6c415866904b12dce1b182c3108528ae00687df00be2dcc1ce83c1026222cc2388eed001a2084332801d00be3ce41908fcd102a225c0638a2b10c62b2a515c4b314553ce60068665114620ac5dd8835152a2b2a776c665003a228c02f887910e2004c006831b044220ac4168bbb106e20d456a8a950d261a442b5861d0dd227ec30286030dba32661be867293f7228c4fd8bba96e7003402d8b1b02be1f7c45187e50b76007402f8c9910422dcc3af8b27155e20dc32588ab06423f3440a8f2d112d326600687df003a228c02f831b044220ac4168bbb0cc220dc56a8fca96e700343f2801d1146017c16981e516e60c847e68815112e031c64c82e49a5f228c43c801308b20fe421686dc96e72dcc5fbcd2f04252c6e02f808102262fda441c113062915b62b6871890ff12e47a7422b8b9e3404217822a8d6f0fcc2ce442d90e2004c16382c50d61007600f802111260074776413180be) (q (ReplayFast.packedGroup 6 0x247c09186a9125630ec2ad8f6310ca308c60e4057923e217c48584a90a0a243c28488f700aa23fc02b87f910022a54367805f1ed23d3c307861112561a840e08b4280bf048c2fb85f9124e1a0434386a9071224ac4838c3b197d015e42f8505121e242c5d3805511fe048c04b80930b3216746b085f703aa249c34086870ca21934354838905de090c4958907017223ec61d8cbf19be2f1a02ac85f0246025c049805705a6218402a891f1abe14145d3890b121e16642ce8d610bee079449388fb0d021944326824280ab244c48f886105a6217c45b808900ae21dc02c8d5f17e2026c485840908321acc02a89270bf234bc02f85991826079c0ef83f311f61ae453386e103ee0e042d68c5d0ced0156091805700aa1a0434386a912560e4c61d883b0ab630945e546b3923e10645f8805705a6357c42f812300ee01d403c85f70bce166460983ff11f6243c533850b09c207dc10a8e97016216b45de831f061e14cc52186b3073a245c4338f5d1255218648580590246217c4308b93121e20043d883ff1f0e23dc2848913095232b42184f8780b2048c4308b93121e0ffc40087b1155e1fe452e82d300ee01d403c80c7099a12c42598913122e12a42188d13081e23ec48f885f00ee015c5f88d5f14ce07dc10a887502222a144954b9388121382430c8010f622abc3fc8a5d05a6217c02b891f1abe242c43085050a16244c47b8419095216b421b81f70072299c47d486180aa0b4c48580b9121e039c1ff85091726133242fc0590246217c4304f739a8e0f6a481c58709fd217e48d885f1206242c48f8f698b96278c7a789270c221aa44954f6398761a3c3338bcb120d240e48d885f024601dc03a80790bee17e449386a90d0e24ac1b0891f17e230ec481883b1486219c65f89071796153c2aa8a3f122d2f2e5f8807700ea01e434786950cca0e7448b815b19ba14ca481c40f18e2244c27e85010a9e0444082890311ee0eac0e08bcb0d293d260ad853290bf048c02c8861123619540918f49124e1a042fb885f125630ec2d9890b1e9f12a41ff86311e2b3c542cc4f4990be24ac48d8287123d3c06612869093c70ffc5bc85990c723c0242fc6590caa217c4f188fe90bf246c42f89270cb219542d9812300b23d2447d831f0652240c47b82c1190e2186430890e9e9317e40f2859b100628ec3b0885906f2280c31d82dc93c70c942ef485f8cb2048c03b80750d0a1a042f086a313c60c6c42f49e382461a1432c86810bc21a8c1ce891b0bee0d8403b807500f239044f189031ece0b0447d832911ee09ac71c84db121d3cfe3ed876514713ce625c8da51eb93cce05c8c1e83f30b2c0fc8f8e9e3f18e43474ef986a61a1a72ec9fd06f61b7a597c13f027a02c408d456d8ab6197c45b808910ee2eec41b8835107e2c0c56a8a950d9e2cbc45d8bc90ada1c6c30286030c3a397450e4eed81ba1372760c38906ad3a2e1888d73061d39a617782eb02fe39a2740c2eb070f0e141c380669cd309f403348178d86205a729c3c31c5f188c3534e218f8621a2706c50509b5377e236818300cd11fe25f8e2083271f14332851b1dc61a4c23f8193013e059c14a86e30dda1c7c35c8149059e1f6a6b5c89b07221a126a7c7630b3934be3018bb69a23240c007882e9a1b006c00c85a09a13222c16586b89a0f035c06f815e99ff3d242974ce3819238945a58bd6984323dc007881497cf0b0417f4b71894e10b2591c94712da257c64b8960955b26f4760898c8d6707dc48f890b0b662ab43594b1b8cd21f6a359c1230c9a015c02c860d0d0a08cc48d890b0ca616cc03b86a30d6608544f1c05700aa0f041c946b38bee01dc03a805700f201641c482ef0172278c2f3853317e2245c06b890f09660ffc3594aad8bee183c2d48c23103a2f02533c097012608f43298238945f0adc50e4a2b8a9e302a511c3e31bbd00360068f32944300346a74a0d801a34424fdc00d1c1901f6006807c91d70034475407b801a01ea018c00d006101fe006807e8067003401948b3801a35aa01ac00d006922ae0068d06914f003467f48a3801a288a033c00d00cd226e0068a0c912f00345104893818e07040fd812b1ca61b4c01f435b830605dc1ad488f8cca1594347488788be112a43cc275057921c613782528ff70b0468486448f3b11dc77c47098fce1c2441589f110821b343f38709105617dc438882f0ff61e72438c00d006600c4558831506221f941ce831905723b0c40a47fb801a1c2441587e717e228342fb89f110821b3441f8b17106e2a8458e83910b92058c0128781052e1fd42cd861303aa0bc405c80d901be205441881c11736185409280ef1b8d1e762e48fab1e3d1c260068bf1141a0e4430587090d521a143bec1810e1f0bb4178832503e11c260068031006629944178bf1141a0e4430585f700f601f40178829079e0af41d5870905da0bac0b981f115e609043f085b30cce1fd4413861109523212384c7e7064e0c9440a87e50572173476188271ed21e222c2c56f075e1a52216c55b0b19104620083f9142d08ae12c822b082210b221ac4f3090213c2115c59b108e08aa216ce0f13fa08a413186de882307fc71d85a8861303c4278818f024909660f1822b83b22862110c4b1099a07940fd83f905c20b941638fb10b361ae413486e0843f003401980310582) (ReplayFast.packedGroup 6 0x25d26d1c05505d21a0c1c48d6b207635fc4cc838f1156262c006846106c240f41548621207e06b40d48da29d7f0adc75f4da3873a18e43f080b70172033c49981c10996368c1ed503f80aa003c3f0503da07e17d26ffc39f194936c637d870485d301546b5903b1b6219a481e838f0cfe003423088ab135a0ba435286a30a9e12544e38623122e15fc4dc87df9832267a174cdff00aa0d8419a87df138e40fc2fa82a90c42003c1e481ad035225f410a80b7192e0ba417380cf12a6010411c503f8542094a81ec0550cd235ac81d8a210a8626b4341818102c627142fb8639207a25f482089c9207e0bcc32b81d50b6633dc659503f8cd218e419383251276254c1cf82b90b9a3b0c3c387850ec61f2c3b38c7d0b36132c1fc8401207d410633488dd113a245431d86390b922f543218cbb03aa20dc41e883510820fe420082f3163a2a846658a130d9a132c81f8953064624ec1cf8fa11816070405e82ff060211dc5cd8bc70332392281fc66911ba245431d8259013a2ec281ec2f105da075418b831b12a627242eb8bd4a077015429e853f001a28826b5c0551ad61a0278fca4310ce20343e086110ab63c7c5c050398402171c2d64e9b835e3a6a81bc48d0895400e0d39002a06b054c1ae433b8676147a819c4a10c6140c61e483c71c8140be100820703d140b61bd82b707b1129625283fd086140ae36e86e10dd21cc44228fa0a0531d1c36e4fdb8a46146c0ca8fdaa04f091413f502589621ffa080c10100f5408e0378960a04306e4587501f92c20b244af501d8aa2163280dc5f9203312c480bcc510cdd40564c8894b1326313c4ba5013932207944a5501192c20da4591500f835a0f2a806c5350a5a05dc0ae500b80c21532804c5f91321401633786631ed62582801c0b502b940064af892f12c23ff61cf8e889987172c1ff8cc2943725944b68d6112c512ae02a800f0061121e25a81df14351176243845d09553fee0e08b67170d3fde108830c9feb05fc1cd4f43878e3d0a576c57d15d93fce16080f3018e070451c8ba902493fc602a800f10593fbe5e589a29fd70a6c1204fe983aa2c02791c9bb1e4625427f3c2a713f53f86643893893f701544fd44eb8b7613aa4f1c2171fc115262dc89e28a8b151403185489e9f172c7a74fe18d1201ba57fc66715fd2f2e2e58bca84b3006412c44118032104279ac02d1e690976331825c9c1f00ac7074e1d914a38726bec3351af93b163318ec49bbb17346ee4ccd8cc6333274fc6691d3d211e2dd88469ecf198c7b34e8f8b763a3a3cec0910f393bee0168efa99d7199c6754d158cce3452785c3e51e153f7624684289dfb02d477e4fd780aa003c3fa4fd18ffe25da02ec0b500b92cde02a8b369f9f0ae4593878517413f3638b87d09f970ec46bb4fc981720bb27e3c3ab04022f9a7e0c4190862283c3d44b9f83722e7a7dfc5550b19315e5078c569f7b0f041864fb589ea29b438d4faf82160c64188407780ee3a2a7d6c65f16913eae42b8f6a9f47198c1b78fde9f3f0da44274f9d8756295c5af4f918abe1c627c6c0dd1f0f0c8c1774f6981ba14427b3c36f0ce13d8e2858f2b8652196a792c3ab17cd3c0e7e4880e9a7f207466c4cdf873a3d9a3bcc7790705107620e85a6995b0fbc2cc4c7f81ba0bc263ecb1d0b3131c601d80c11a7d313e2fc8f24987710847954c37873a3ee42c74c1d8bbe195a5f8c62d0b292f4e160830297970ffc0444bc78392166a40bc7ef1939187e40b861e977b02e41b082ec975b187425682910b512e9e0ea8bd496db0b0451c4b69984a1a525a1c5d30072070415c84a90b261fbc3f8833d1666332c1178d130b2e2efa55ec4011975299e131826907c128be22b859492571b4c01e49278bf222ea491c5fd0db9202e1d585bb0402202c2d448098402202248fcd5f0485246e2aa8b6892272d644328b48921f0b0416f490b852627f2483c039180923fe34988fb832e13c247bc4b1197522de1fd84c890ef0ac451748618c020adc319485f83ee2f9a3d6cabd17c11c5653283ce8d930dec30088528d8b03c42b784f08d672d5c54a87148be317642b645e18cc63e7a2b6c2b91ad911de23b84850c610e4e1d58a388703313c1ec412387122eb202ac055123d01662e783ff1515015602a892300b230da03cc2c9176101de17780b1114d01662a7812300f210a427e812300b2015403c851300ee2fc2091c91b00aa248c2db8059121e31fc489409784c60f6203ac0b917ad016602c840900ea249c5e984e11236136c5f880d111ee01544918079123e2eec41f86cf0162242c2888fc30a9e2f4203ac91f1236015449180750d8a1b242f8866d0ada2eec495883715aa17e433786770cc60d844838c7d0d422fc42f7809582b60d7203bc1051f8501d648d8055124617242fc8643106e2b545f8807700ea01e433786770cc2198c1b08917120e056c049cb6d0a6502262fc8f0280ab015448d405f9846169a02bca4310ce2f2202ac7ad0246016402a88ff0812015c48784e101ae2fc202bc057124e17e448f89e31215015e02b805511fe217c0918095012601dc03a807900b2017c34086850bce17841c48709011224ac5fa86a307960c6c2c18533016a02cc09a8b930a1d022602a88ff0246017c3428389120e015c489891f187632fc4328c2318e220ea02fc0571226))) (q (ReplayFast.packedGroup 6 0x3fc47eb87e70bf241c28b4c6770ce6198c804516782ae01ea8b2c1ef05d5458e143897ea2c30a1c4d8515f875625d28aec80b1a21456e2809159822200c28abc52d22a214ca80fc9c113b22e044d34cf199e2407a8aac031061d454e1d88978a2a306ac87b489f883e13ba34bcc250d2d06864cb83b1130904ee09f889f034204ea8a7c3a51321453675c840908d214b28a5c3a5132d0576007815ca2930a8414d827e9807275460189e0a28f27044b8898516da250a8a2c5790c42355a8a1c57509f945060178238a02340444b8513f80de266289ec9b50962270289dc31705dd44e64c680f3126544de15486a0a26b0c641774307a2560c1a899c363224544c605b807aa25f2b944c8512d801e40fc45f882aa25711a42044b2d8d562cb2891c997130a276464b895aa23f200451d8aaf107a190c4d98be1137d42ae1c382f0860f448c855868707160e341a8830700cd42ae896840b224644a489785b3220644742a7839d1d7244ac307849521563fc432f8827223e3f5c34b886518462aec88890a2a25b448c894869f225944be89182a9225b3ae4895c5f506aa14ca88fc00f223d449e3d787f11855287e3258a1f1b25448e8939103079a44a434f8eb922461022894ceb90a59449e75c9120a24b27444ef89dd050e275a891c065207944861548d752079447e414854f16ca20aa88ec00f091e3d2288dc0d109b942e616190b8a233140c27e85091df9445e3088992955b25ec5568950a22b26544b782c3068d0006000887c9d270b0c7495113810a0f2a888c5051165404e8098960a21f15cc886c00f1165442e19182eca1ef02cc87b51098b323b4c51d90f110b217824fcc9f90bc1441e0318065073144161bc896aa20706c40d4852ea203239c3338996a1ff1a4c348861121d143f63669088a1f743e40378996a1f301bc4cc8991050e264a87bc17302b92ee64e189db177226a287ac957132637844b6416582ca190a072c13b027a05e407250f3932625b4751893ea1e32634258898aa1df0c94175504f8582413a876c9e10ab62702875c55b137543a62ad89bca1cf25744ea89db12e6313c4c350e58ab626fa871cc87127943863668802a1bf0e3403350dd8c221fd286dc15302fe0d7286cca0105fd435e14387e6a06b0e1c81a50d5835a069c1af50d3854a0f3a08dc1a7016a046a53bc5b714ee16a2868c501219f3ba427f448794b628a42688487099138ce71984e0a19b2f8426484b31371432e168872a821f043c28150c98baa0ae478e50c78a0e3bb2862c5072182037426e846911560034861c1ef05e51e960df81c10f491dfe3c7883487771dfc1dd50c181ba131a810d02107bd3c7678e8bbe9b5b050c6d650bf8afe15f44fd481380a6204c30350bd8bae2674254864b150e3c6a85dcb13128542e61b78f670eeb1dd41a350b784220c52070c4df11ae038285ac211062542ce70c893e91070f2444150b186f20f6a857c31d008604da856cb67099542ae0d88495055242a60078828a14f044428150a58e621b82851c00f002142861b38b0ea13f1abc3524b158bae2c54844508b86d23a248458784a13b090411f82730579426e31086a6a1330c5c7fb5097914e038c03081f0a12b2b5469b509387821a9a5f7c4b117de190a623c55b0cbe2adc3398647106a20fc54a86cf188e1c6a848c52f0a5a054c22380668eb3177c3ac508f87b22cac16e508d8a0a13f2734c38b1a9937e618b8e6886e71a0c340854100190dc61ff8df920390d261a68349059e0b441b983711431422e56a9076a1130ae4761508798562672842cae51319420e0da83daa1030d740d4815ea0ff0e341c58066a0fb0eac4bd507b8bf234da271c3ef09c531161758c4505e1025e1348096865b0994196507991361a1a83bc515119e19ca6efcddf12aa17144e74ddf8b6e17444ab405580aa377a734c0551cd13a0602a8e80801b01540064a2180aa2882506c0551419358e02a8d62801f015400748ab80aa22aa451c0551145010602a804080cf0154033489b80aa226a44bc055112d41d625a84b7140141ce2db81e70b3609a416e50718b6e1662837c0550a7614dc033506d82f63cea835c2c31b1627b2834c2791abd419e18e8e02a0cb09ec1784ce980aa15e42bd8ce899c31ad467086de88d711ac23684e089f713ec6b4438780aa0e1a831c27920c3060c1cc505f84fa09ec179505d9a8e178282dc055071a0e2c1a880671146111c29850598a9e30aa82bcd1b0c61415629a8a850a5a400e0bb9002a0a713fc828c0b102290a8e1e1835705461a9a6a8c1b11aa1413e10085bb03ca16743fc880314261cfc3b082ff04520f4416e504d85723b0c4a183270b9a0f641b08fb7124a23b445682011e760bac4da81d504521cf439d8b1d14ba284c2cd859d0b5a0bfc2fd85fd07c61b84684c63b1a11412e34a9049984a16a25b4c61116d221d2823c5370a6541161d58694a08718ec31c8c158ab630525f5c67f13c219844e6467f8cbe19944e542e980aa35ac5f5867f113605dc17485e906b941062e48bd49d37015400787089b4730d44c442e980aa0ba46b58beb1136150c4c589910bee18e44c98b7913112fae02a82e91ad640ec31c8683071e0e244558d7f131626646d186a50d461f842a784950c46003c74d81af0afe02e417380cf061e2634265893317d6) (q (ReplayFast.packedGroup 6 0x28720bdc17902f60bb28d9d1b31265499614389b4a4c70a1c4e052618146033292fc4b70195432e31d8b609c5338a486586b0a4bb094404a525b8b3a2a6c629525985420d6292bc2c30e55092e1258356959f2c745938acf0fb5495636992409cbf0e2c127835c9c8b199c348886510c61d8c3e58c230ee2167426884c90b52028c31e84b51cbe072435d82db01921c7c722525386c60f62928c55b1339493e24e8960a49b02440458911083210da925c4191ae1492610889fa9c0338042c744878ec61f2c24342918b520a44348524787fe2c745508486a48b134426480c91755490e1c291649cbf18f425b8f7f0392072c2d4868d0c3a0d341a286e302d2397a920c03b087148fe5728992a47b2b944c4523b95ca1f8291cc4470302019a81ad03500cd48de0ad91ed15c20d7c91ac57704a2003a7bcc3ad1ef148ce6f7849ca46306e42c8522fa0de4242916c03d045d48ae046808f07bd48a60378990a44f003c3f2521b88ea169a86fd21b1cd2437a912c00d0d0d486e1ac835702a6486a6a0c83f0d9e20dc58e81c1145e165422a90708c0b18141bd8d40a44703a40925221812202342ca521f8cbe157c2b089fd19321b7a90ec1ff0c3a16a290dc24f00cd486656a86031175485e016802b0b5948564519090a4271874908c3ad0d21483e223846e987316cc1f78c3902b948360df8590a41709bc0f84f7999323de2904cfb10ce5481e20086030b3148160df859489cf120427383eb084536ae30d8daa949327b45248b8aa407035c2705201997e25820c8c2c91d262ec40c880a5140147fe0768f34a3fb040c01851fb80161c9a6b2c6d51ac936068f7906f1b0147e65868dbca3ef0dbc1618344a3eb01bc4c951f3a3e2197c4ec89850c2241128f8c6930d1e184469951efa0de14ba88ed11d147d47b60ad8a3f1e4e0d6429a906f030611842a651eb801e20aa8f4cfdd0a05479e2558fc29ed3136c7b484e0a3cb3c9c837500b80ca402a8f1c66f0bf244ba8f0c5e51351477e3b187eea3bb0de44b74307860e084a8edc3a516fd4766254899aa3af253c100897882bb44ac0ae51d183de0bba8b7cfdd09f945ae4c4898b1832264a8aac989129a268c8d78976860f0a7c1834e539e32215a627c50b1dd920561cf89908c4b25940f2894e860f0a6413f417189622e020aec15d060e05c451f852d22aa47342f686a682e32054312815d02e20e341c5868100ce1aa4326845f1e92474a0b8c15d0a9e20541b083ef0b66394c2ba91d70fea004441687e70bf216643fc8a3b16ae2164338863902e120560ae83070d0e20546a69090902b0c1c0ae8625102a394c8eb87f5104200cc018807d005e20b43f38357062a07d412785ef105e1a8c627864f23a21f92729c15d1d723d248e6462582ba0c1c1f78e5322de33747a485331d3220ac03e87f500fe0d4c4f685f5106e189458e86990d0245aa8b7c30702ba394c1f785b319ba1a1c7a4916e99bb14ac66e51d78af6056c7fc911c9ca705741f7852d0a5e45542248a3f239a0564729882b1fae45ac52589eca2ab05748488ee787161a1a699c3ab130120560ae83070816205423484d920de2d3e1c38d3321552056205815d060e0fbc2d987770bba2054282864d1d7245347a48e99104e01f43f3882d00fe00444758fd70d46106430785f9169d205620584dd01ae3bb40ae85dd060e3ae4204914d208e205447585730852455477e8500902b153c26e80d71dda1ddc2d9914322aa209c3f3882d0fea2054008882f083235c43ea8b1d1dcd475638b8802a3a722cc47551d1857a08e28b7c82b00fa01fc03d916ea2ab0c6c8aa504f9322252c4c9904f12e923be04288ee82bb1774205815d1d7210240328469239e14142968e9911e645c42c4425384a617d28e7d15709b9473603e807f00f6435a8e5c9d913a6256c4c291c98c22202a8e3c287132147164ea89e111ce02228e1c7670d9a2ec46f0894882bb0c1c2ee815d0815405680a896082bb3ae4204914d00c611a4823857b0af2455c0ae84dd0c4619343514855939e255c42a896ca3832554790897ea37f0c6c43951bd873e26028ddc94f12ca46e62fc8b72954726244c9898b154626328dac369236946de33191aca36b325c4bc4a7995ca29e465f51b38c2232fa8d8c8e70ce60da44cc8f8b12c146be1008cfca35b19cc1b48b6112c1450e8a18d27092610a28d5c9d9138233144d351a986d20de44b051a79bde32fa8d2c3a51311468e4fd84ab0625468605a803096ff2dfc4cc519f874a264a8cec1af2339439687289dea33b069c2984e4d9c9a26da06dc0db09b9466e18b82eaa333116c4fe5197882a268a8cac041065e08e28c9c9bd17da24fa8c8c3430ede1ea2131c63504c618c28c7c9371bfa253a8c6c11712ad0a361a5828d068d2a8e254841917c22a8c218518b9926263253fc4a9083229fa8c4ca7311093ade4bb897b09523ada8c3c41920712ab64c6897b073e2ab28c2c9771702260275bc9771d6e26028c1c9b113562e044cd5181932a25644eb8f211305429685281e8a2ff0e7c4bc517d857225528bdc2c913053b867708644a2f302c40184331866221ca8b0c9af22c226d28bbc991140e25fa8bac61122e7264c6758980a1af003c7f88fd721ae42a28b8c5f5010a094a8b7ca8922d545b63118d749dcf17e4773516b801e) (ReplayFast.packedGroup 6 0x43ee2fc82170cc6178442b885910a21d8c611928d0ede343458092171a460b0c0ef81e70ea212ec25e86b90d6a1d2c39a820b0b5a16a420c8483048e242437683a323ed348e42b87631602075442c8ccb18462ccc2fc896309522efc20c8437055a16b401b8d22942f285c778c9d3134e27844e08e6d88323c7c41d4a1794f2285c8e385b31cda33c447385f9050e22c44948973138626a44c38f670832215c5ac8c230ea22aec5dc84bb097a184c5238a010aba13d250bc5b3142e39b64d089d5137645c4646cf1f1575285e2ee8493238e239c53c85b306d21aac6e085f9050e178445888f1125225cc4e189a9128a215c42d885d058634840e08ef10eb61d4436786cd1cda116c0ef8ef31919124e24992a1142d2a8e55191c0a1c744cc4cb4aa3a02233c480a85f90bc2215c3b1876718262ec44a44a17a60e177c98b8a7919e217742d98a1712d626bc71b832921c5285e98b8a790b66285c4c58aa31311285e87d86630bf233c444a890d11aa25944bc899b140a1dd442b91091e1e3e8c04f816707e60ff450b53178926177453c930d0bba4b8c32686a51e862bb41e491e6a62b259c1618f22a553308c90b8b5909621d4416882c3059e251c47e86b514de096495489fca37746ec4c5530d8b66177c18f93071c6f4c344d7899112d626ec89784b10cc638da986d2fd1a4a17e487d92578a92262287dc5f90bc2198c42b88510ec6358492b4d259a4a262a249d0fb09264c3287dd0fb26294c362ee930d223314bc2968fdd22314c5698690a78a5a3f7428190a7006143ee87d8492a4d70a9410a51b18c2227828b8c61113a92a360418a8c8927177453c900b261a4c4c971850909263f7428180e922e2265c4da89e1128625c48a58e18a2e333c48e391b110ae1d9c4fc8bb112fd124e80185030852124c8b850fb8bba43ec18f900b261a4c4c93591cd214e3f7421484932079286e50d896aa62711b4306530da60e239c97889b713aa26a481289c2a2430c1c8908314a1f743ec53cca79253b177c8a685dd064a474403d8033005e4a74837827522c94c068a685dd064a4c028e0d1c113214c068e691d1a406035c8e8906ea38b46d44c5420f841e169a7c0cc23157626aa53cd30114f226d42ef89a7042e274c95089e10c22440447688ad132e0b4c2d9930d130a0b247c04a79a6024a848e391c513aa18449508a7913a94a862ee92e30c9a1a9435092a115da0aa48f35311a2f221ca8e2c5b3050e47144db930f87fe26a2986c5dd239a429c0888fdd0852299429a8083046643dc89d49f98bf20a1c4db89f913514c2e4028c2ca613415c33751c7a38e2662980d301260f274c4da9305938212c44d39303883212a43e453018bba16cc2ef92f9131626244c88aa387fe2a8a97cc32525f226844d789bb083212c4254912f10ae216c3e58b3316b21b3c265843709e6165405c803701d204840da813512794bfe00787e6a5f30c9497c92fd933a26ac97dc5f90a914be633192f51a4927e64fc8d609a4b266c25485f90832178442b88590ec62ccc6118ccb160210dc2d68bbf03aa00dc69252f78c4240fa8dad1b5129d4bd68f188570ec61f2c5808bd725e7075405c82eea5e30a1c4d089af21d630644dd52ef961246ba09dc0dd064e142c09d52ed8a0a4b8a5f4cbe9100d4bae3e0875296830ffc17682eb017207545a04b5d88322d72974c98d13164b944c452e3a5c613fa973c31b237e45e4745405780ae2aea972c55b1819454e8a9898aa5c713f47ee900296432c845eb52d5a5aa137a801c52d200614d28b3d1670a5d4b86158820907b216a452e8782a5bf132c96ec0c9251528b607b80c114594b6e3b98346a23f447c94052d987f22f823bac2c90cc60da42f0839f0ee9348615886151a414b5e5f2894aa5ab43dc29a52d38a724a72968c975131a4a7c49951138106444a967c3c70d4d2a0e13c817500cd0a0e1ec83db0506062454152cd873e3442965c98b1b962632813c2c317160d8c92981d5068a0ab481352c9914619f4963c1ef23354b1613e82f0a587459c29a52c188424afe20f8a469bff0b246ff413d834606b409e52bd801e17e43f352bb8bf2178285cc66321714ae6236852ca56f0f1495ad1ed00f54ace0ba8398a3ef198c8fb52b18a5e13840d490f680bf017c42b52af897a157450052ad85921f6a926c91d249a2422955c60f21254a9695289a0a3cb14a48f252a98aba3892953c5ad05f61caa952c9cf135e05c44dd5257933626744b184b124ad4a8e4d889ab1576266a950c575035a06a48f48534a53f07040ce5129a2524a7629790f709c1336e0ad8cdb01294a660079298a53720d45098304a10b42144e05299a47620b294bc6e11a12329294ac3c52527003c4185291a47a269a947c10500614a365218ccb0c2a16a414286329cff18543138e7f13f94a2e0608410a51317ec9224d9d9b3a108a943c63d1a154a1644d853f2507225c34252818b3610442cc527f89622d8a93ece9709b949ee1278094a4f314f483f8682a4ef0a7c10a4b638cce36645b15275984a20ea939c15b00fd36663338d9884eb09e413a8238a06b111c83f45eb82a617ac81a52718d0e442c06c889aa07740ec6b5526f8bf2190c6338109106e18e45508ad509960b6c33b505fa0be41ba936cbed130d49ae46991cca4d317fc45d52679a16)))) (q (q (ReplayFast.packedGroup 6 0x4a8c49b880f10bf1b34751420f86c21964287811d10be26844d789bb083212a472580b9183600dc107485f86c2095410b885f0f9212c444c891111b226744bd83ff1e9e12a492d85fb03be491c72887ab24a91f2652f8899122223644ce897b07fe3d3c25484c90bf61f2497087d1082e1d849334a5fa6062244468890912ee28b472592e10192297c79a92290b4d217e4cd89ab23b225e49518419041e203c01b876d10be09d294ec96d12ca25ac4b38963228312c49814a0d8bba0dbc3548a0d0bba0c7c1b786a90d4a0f245fa88a30a7e0aa43108a2113f6003c43c82792281178e3548bf50d02178c29850f5a1ea49fe595885494bf077c6968a5f18a548a665488070ab22a8472451f5992e0ae44bf81e5211d453e4b58d17128d124e35283c905520e7424986212062003c6108e191061306e60d8658a21304841b785dd1bf31aa481d4deb82223a2a62bd1f5227e1844037898d1296262420c84a918ad328650788190c6904866f5812106de177465084e51bf2446497188a30ca619342848e9123ee44246998993216726c4859896ca213453c8fb861122123f064c5896522fe24dc65f836314ad37e62ee8ca1024216cc97185091bf132866f5812119e216cc65089931362276c4c089bd0cce12c46d28b4699433f044c889a113aa26bc4dd897f0cce0ec46504deb8bba177c18f82f502420dbc6f584e515de4b8c3268a0d1146453c748c99112d627544d78e911279453e8fb914f132648064d8896d127e467c70c51f792e626a44db894523570ffc25480c703822cd28a7c6111cd644260209109131244ce4b191a51c3224d2884c61107fe3d3c2fb868304ea07dc43a880714862a8443384d12402031c8d94e6b931625947358ea7197d37ae8848deb139d44262ee85df063e04842d99109132626c44ed896d137a43a44d184b107fe12a48cf849d1c322194434893f1a471f2c5998b590d9e13346918438a21316cc7e0d1091f0b184478f914f22663e142fe85fb07fe12a47e0898d1132244446c8cbf248e218a8a7c96725ca258a899cf1f1e9e3e164c4899d24a249fa78fc99b13563c7c9514df99bf248a26dacdb5099137e603790231316252c4c4901312660ffc727863d19652dce4a68b7312c504862ee85b30242177c1928df91682264c4d889db139e26044d189bd0cce43a41d883ff095212c438d886510d21f2c5998b590d9e133421c91931a470acc2c980b9006e3e125a0c217217504862ee85b306362d044c989b113b6273c33383a51a46268c4de90e921fe0ffc25484b110ca21a43e58b3316b21b3c26684390566164c05c803701d204840da8135127d42ee1698deb217644264e189a91c9a4c0c4db50bb8c223dec4c68c8d13113dee3088667197e21943b18b3316b2308c92692172546169c2d480ff1ef649444ce8977258238c27bdcb330ec60ffc52d8eb70b32099c0e482c91efe1d426fcc5dd064a0dbc88c853d114600348b24b418bbe348c2058b411bd726444d089d5229e26bc4dd8667194312c45ae4b4186de177481d92c9064a16cc5a08ca125d12d064d48e4d136e2d0453cca790019328681d92c90c2232fc4328763184616a40fb8a651e0a06b41e68085013237342fb8609194237e26e6d20f2449348e2ee836f25c6193481d4a79888e14b2363c9d521d625fc3338dea86df348c2ee8a7906de27644c985b3139e17e46e6896d05863d9c42c8ccb134612a4318860f0d8d373694e8a789a470dbc4ec89db14f2264c2ee89cf0bf2348c4b68f6710a22a5497690e90939348e53c93010bbd30e64d189b1204a276253cc36f13b226c42d989cf247e215c3b18b831345212e4258be6942f0ae44a190bb1ef62e82249c6a50d423d0c1e492f686df177424992ed14f216cc1b7899713a6269c4e08971095230e44c28363142e2aec403880d18462c9c3d8881d18a646ac2cb8630942f29e41b78971187226142d985dd0926285c4cb82c306c60e7c4d389c113a6249447688ad0c1e184c35086a70c9a442489584df01720b7c3ae87570f5e284c6e691aa98730dbc4d384a9138210644e98925115a177c10b85b318722aec107880d18461ec4367881d094a098c3d2859498730dbc2498a170c1e1a9c1e383c922123fc429b8449095e10ac24b436f8926285c53c836f134225ac4dd84a9187225fc40a89910586198c89788391bb6215c2748750987326844dd8c390b6644bc76b88569873183c35383c70792442429b84af0856355c97f436f8bba124c50b85df098a29e42d985150bf230e46788d23131a226446c896712f6198c1b7867110ae1d8c3a88775160216641f380ad2253077c8fd4d2399e217e42d98d231312258425486c70c1e320a363c3790d421a9c326910922563f8c26f86c710ad442688191289b9b0fcc6524d238cc633c42fc85b30bc2215c42c88510ec61d9c611875119964a343b78d0d242e12ec25e8d231576169c2d48ecf12ee258c2108191873e0642691c8570ec62c042fc85b31a1a21443b7860f0d421a9c327839d1a4647dc0ef81e71b9930e62fc85dd0926285c2ef8a790b6644244c6899d0bc212a442b88590ec6332c61c86310c1e1a84353864d078e0f2426f90a321ee2b7a884c31f05ea17e42d990fb131212a48848c8399062aea884c60f0d421a9c32683c7079240fc8a6844925a9) (q (ReplayFast.packedGroup 6 0x278c0978993136226f48cf90e91346273c3338bab095212c487f85cb07fe0c9c4328d2310d104be03b849324ca04844f1903b16c62eac62b812f25ce29e49384c5796c618441698cbf10ca2ccc6118c150b7e3d045a090bb0d8e0ffc6168eb6982b18444bb89a1101616d47bd4bab8926499409089e30c822eac7444b63931626344c492e51321278e60a811d238a2d8c4c988a511ca26c44b6919f21d2268c4e786670962278c87f84a907fe172c43287cb16662d6478384cd087238246384b63a38a184462b89af21d625ac2588b631321315e2da8f84982b143c60a865b063e2ddc62b4e898cce476c21690ff136226f4874898110ca12c45ac9192975701dc81d831b25ce4b24297852d01c6111c00682ec885b18443338cbf10ca219c43587671846332c366923f085a226448888d912f62dd44dd9255059234b46e4836506ce2eac3a8442d8c2210b260accf1182a199c8ed8e8921fe36fc1074a0d838224a4458899916fe261c08b80f30eca1dac3b38aa1162e1e1c6cb81291f660f6c8448a0ca4cb124c8e14525874a32fc2928e92a4af464c4c05255979e24e291fc9ab126e045c4bc412f864e19f4964865b05da04bc745523d8382165425489a1245321d441d81f7081e13f4328804122aa07bc11f442d997e21a4367886518462d64258855b056610b446d858f09de012c25081c1127e24c449e85b5257e16a28e2c9bd16ea3e144dd51c3936e27544e189db1c9a4c0c4d446c78d8e255260ac98d21e226644998c1512e9124e03b86a9207601dc3548121238636a424951c380ee1aa45fa86a5055246ee1e5912f8bda4b0a894d12912f1083e1078966a25326ac4b2893722473a8c5848b6ca0c329340a54d359a6a26aa812c37904020ae442550198bc2215c8e1885c9fe716fc2e0894c9fc31aac32b4f8188522a127a0c6110b7e3e023e7c36305861f3a795ca6f1d6b39944fe4e89935626dc4b28937074a38de7528def0e35124e24986a09b770e7c4984bb3a2fe26ac4bc89371d122bbe58481168f930c6c32b411785922eca03bc077132e27644da87c9022e25c418d8325064e26144ad8943073e2a8e9779088822f265c1b1811712860ca41909122822f0d8c16181c11c32031c1cf82df130a2c9c18f8785022e256a3e4c07713a626d455180770242196c4da89d31196250c3e481c113b216d47f089a7201612a41ff90610b2a2cd43f780b90ec60bcc0ea8a5a95474c144ec4a0d807e0d9475a48cb93b2142498247c9932e25c41b182c3136a3864063839d073e0b7c4c2875f162e36ec6b740778f9201dc18d8325064e283446591c0941b264c91f893f130221743668ffc91971f2403b831b064a232c91483270636198c8f1885d0d9a2f2c49a8ffd12ed232e8e289b080ef1f24090865b00ee273c4c888cb0a1226842df92f925ce4702465d12f10b61b3c453c93d0382165425489a080ef1f24090865b00ee142445388cb132626f44d186632049232e97e84b12606262433192f4914f1f24090865b0a1226c44d585b51a4a4b9c8e2407780ee48fc49f81c110b61b3c2ca885f8952268a03bc85f24521f2433191e310ae1d8c03b8fe12016418458081d505d501de42f866323c6215c3e587630f9201dc31e84cb01723fa4177407790be198c8f1885d0d9a215c3b187c90ea212c4580893903aa3ff44bd8f2b00ee43bc805906090bf1f244c589b1126e198c1b485f90ce2215c42e87630d9a2c048c781d510be466c89d88a7220e034c2a68f2a90bf45fc74447c99c6e232c3e48a0d119644a442f4a0d9c6e232c5778509065213fc0748aa29197264c4e7896d141a231c19489568f93217c3e48991137625ac1b482c30f9e24f4194832123811f2642f87c906520c8467890150bf2198c80c93148f931f24442896112ce232c2fc85b506d2198c42b885b2032348404487630d9e33c420083f916020c7c95447c986f245a442b87cb1e8224cc33182c30f91217e4c589af12ca46ec3318a05063e0ca442e917f10be24da71bce3725c614247f98a0d932626c44b68a0d127d3fce71b92e30a123fcc894d129132225ac506893ca253286c42b92fb2479286e3b187cb14363d046b089349fe738dc27285151316225446a89af12ca0da433185f90b6a28141618ff310ae24dc3b1875b0ea23bcc580859907ce44a271bce371326273c4de8663187138de71b866313162644914d00924ad38de71b91ad10ae1f2c3b192290c7a49544c8896116020b6426552558586286a71bc9af237616d471b5229a35a215c3a884b125fa26ea884c2c91e5e46ba7f9c12114e90b8e93289ae80430b8c0104d99893a36644314a8381c60bb4177910715053f86090865b0a124464795c52f01c60bbc17691bf03de4aca071c0b302e6038a60dc5091e55290652082ec94bf3cd42774a0d8586321a3e4d1ad10ae1d442588fe08bc7251470c897286df0ffc6da41218bba0dbc0908d630a72193426e852f09b605cc44d815c841f26344d58e1912710486884836f0bba04845fa86a90d4a0aa41ce860f0b66177c9508a0d19e20f2c8078187034606a42f1853f114628841b0929d041e26c44e78981137a268c7f98e4b07fe12a449f80b917c20ca460d87cd006e1ebc21c420f86c2095410783290f9226444d78e1912791f2652f8e390f9212c449c4a5f9316) (ReplayFast.packedGroup 6 0x36644ed4a2d937a15ec2bc89b10a9e24744c988a511ca1f3c49f8ce3096208744ec86a91fae0d8c16182d3139e3d0c31189810d460e7c5168b37053643d41948657134616cc25483ff24b607540ef81e7047200dc21c87ab0f522a845ab8d971c122862733d26d1289124e8439084841f464c107854f131a262c4c88c0d1311083e8c991290a9e0b4c1078493238a270a249c4b11b3226a460689d4841f464c894916b0a9e15e42bd820f0926270435490a313762dd47338f4312f5399e1b186a92146325c4a88329133a12a41ff925b03aa188c3518b37053608e401b91270871124e28a84928ebb25dc64b894c89270b4c249875d0d5230647a18a25801e209a3aec32113a64c34465865a8927399c354875d09260b0c68889491e8a447a249cce306c612c4161839f192e28b447c88811182489c4aa82810b6a466451284928ebb0ca432b85b31d6a1d7460c89a09e57109c3d2475d873e0d8c1618a2d19c612c4606889112122344249875d0eae1d7c5938a3b1486284c5ab8aaf0f0a47a44f18f2a892712c48c5836305860b7c16e92dd03be079c249518b8bf6365c55592809d6b25fc60689769ccf274c60689a6841f464c8b5857b0af244a42a7918b0d520b4c733820f1e8a428a733c6a91cce1f3c7a18c209ccf0b0c73387cf127a16d425888f5117a30846dd89310502466465484ef0c261f543ee8b1d15421db48f48eb4a33316d425882c30842107c86c87650ece2c74550878723d246628c5c9c10f9e250a894c54f22523d064db849d10ca3d044cd5129a2d626d42a79129023a1aa42bd8579135e462c34085f71136058c9148f43252548a64d5899b083216d446a8895121a0b0c8bf89792452460c65487d50fba184c58e876d18d20fcc86c52298b6a0d8c1618639097612f46e8875d0eae290c509876f141e16b430981909ba3314c16f81df1ba1462e2bd85790a7e149c451889b22da4a4a894c6a906c60b4c49b91290382462c3c6918ea3170c7c2878658a25345fc894516b8a9e462c8b5898ca43b153c8b551f794524a028c5c54f243a47dc8c5908790b61b3c843521d8a9e47646ed52018b26318c2f051f7896208728fac4bb083e30428f4cd97235a1b7c8edc0c9099546b62fe81e70b35464e03b913393ae26fc4d289b3228227420c9c4b3032536ae2dd8daaa23f0d8c8fa508b866a422a79cc6651e71443e2bb910e8f4b02343d250c58646431285dc4b32175436618080f901ee4362815cd0d205508ae2dd822a8327005c0c9422195e2088252fc08d14bd3de632f8f7890932e0442443498cc60d222f5c5eb00cd0dc6258837099eb173467a4c858cce3212422cd0d1089149633385249a4316d469051018b6a4a327bfc0191efd1e9600a87a49e3b175478e4bad8b6e2eb2874c5bb24392d3e0328b4e9597199456550afa15e04e2084c5c9021142ee3308522894b172c25250558aea41527d1c2c31f452ec61608bb0a1670cd48ed50a78a72136a7e4c6892201015613e80549f0b1b7c36e89fd040a1ac210ec2c304393dee36e8d9b0d62157444f4f598c6a3ade2c583de9d13097c1338b9b0b1618da669c3a30372334a722c9ed106e2c9c5c588410d9a116c41e8a43163a0b0c2de83631dc2032406088d9122222644f189bb083b16f4839928103be17ec6cd86dd0c2610743584d23811a023c1f04c718192392a52fc1b90b16297a62bc55d1f49081630a82050b511c961b182c3136626fc25889d7124223a445489e713a21c9406082df0eba1d5c3af8b271476290c5ab8aaf0f0a29bc266845b18ae166c2fe89e31b8d315e0f38597251a371a392c36309621c943ae87570ebe2c9c51d8a4316ae2abc3c2928114de365c22d85fd0dba1ba44f1c61511c616a2392c363058612c416f8cb903ce077c94584930bf6447a249c3630dba1b7c20686b1083e124c3c3845b088620342d685a711c61c8e30989fc88871f0439184ef0ab2110a249c41f16b2308c3928a6f0885088e1d6861d0d2904be62891ac80ef01dc09789e320764b8c28486511a46446433e8223131624cc4c48c571321088e03b849313c604bc81d92e31a464464451867d18e214248ed8e8925c6194428482231346273c49f8c5787fe12a40e08c56844704843088cbf10ca21a43b38c230d9e088c91e893c8447184465f88690d9e219c665886518462ccc3b3876304aa048428a85b501fe48a441d92171d9e0ffc2548a5b1856105c21c86350ac2088c7224e89936224dc8ec861103821654735cb3b197d348e81d92e72592429a638c07713c640ec09792e30ca2142424989b713aa26a41ff84a9128a0704638852d0a5e20a405a91e898e340ec33e8c579f922cd24f1c12f09264b8c2848e9113c6262c5d5c93312c246ac4c44a798382031c1ff8b3493c7278c09792e30a12480453c82f5092604bc971850913c63a4427286111cd62a7e89983a50c2212a43338691153e21a47ac892e953f18447a785fb0bfa0ffc2da86670d222a7c432886316663b945f1924694f301dc249812f25c614244f18e9109ca44648ed806f1146085c12a90b319e2199c30885b5197e2194433886b0ec61f2c611875119961b3407f8875242e3b3c53c8b6307fe296c2cc81c90bf649147bf4b6392c63a9449a4a799f8239aa4f1c493025e4b8c28491f71d2104be249812124ca))) (q (q (ReplayFast.packedGroup 6 0x2dc4409809714ce2e8c1d682c714bd1b462c2822314523cd2117cd2510ca411434a897f073a0c7c73490df061e0c3445184470fce467488e422190ee3a520dec1bd0b1d008e78f918b0046226448888d9137a270c2da8611044212a47a785fb0bfa08bc266c7ef103a18d418485610abe481443b430990ca20743f7890b0b2508be1ff85b5090d0886011899c807b0eb41ef40239e3e462c44988a511ca276c2ad8ce3099a255c15c85cd004600f43f7881d17722dc45df86190c2e315201ec1e50ec638f2011c9570b9a0ae40f289db0ab6338c48e88e5114a12c411087870fde2dc45dc86190c2e31542cd87f91002200c5ab8aaf162e1cfc3b0822f0da200f406383090046371a368c91d11ca229436886d30dd21b7c0dc8375231931562fe8627246238725dcc865103a173415c855b0b0a1a5431a8be5075a17f458742218b9a0ae40f284b10ec61f2c19e875b16b23774110822f09de0304063803d0da633841f1859c899b276c2ad8ce311ca229410b89a30952172c26687ef103a21945b885930372242c30c86171c3a2ba615b85fd177d242e34a83d50c6913361ff84b10ec61f2c5998b5915d2133421c8e09018200ec36886b103be296a449c5b51e3e12c48c58c55177238fc485855b0c22338c60688930fde236c61c4e3f95e22aac07f48938b6a1d8c19e80ff112624ae71f88f89127308c43a81f716b20acc07487670b6a12c42ad86111952107c2108c55232624ac4498949125a0c84188492b857224aa8dad2050dbd24ae0f284b10b6a31543b187cb067a1d6c6ee822123d208bc063892a97733c7c25885b518aa462c8da87ef1216156c3088ce3181a236c4488c38921712c42da8c55116224a44d48c0d233215642ae87ab0f522c745508a5d23d22ee44858cb6a36b16d4258876316662d6461180ff249a29bc8cc89a9056620ec43a80e9083e07dc5238bdb12ed466620c8cc2a23b084488e4f1fa31626c44d789b70b6a184478f4f179e2e304a8c9c2c1075643628c5cc030c82083c8b6c6a918f34a1463c48938f961c443ad8892a2d70ac43194c55805a00a40158c5498f349e43404c038c82083c601896d12d625c41438973223e44a47a58e40980731e4601930713b131e6320820f18f2458e894911f1e963fc263cc641041e31e48b0d12922673d2c97f911f80fa056c7fc4ebf87860f1497f4c7998f23afc4de83790bf219dc42b87cb17c20ffc4d14ebf8bf23afc7d54f4b8af64ada75fd2fd16b21f2c3b184b123b628a4765911e98f3190410789af06f244a47a58641041e26c463c863916b23afa894c5791c8611243108a090a6a402c989912786aa17d275fc641041e346475f91ed10613afe2a791829a330f0c94a4c798b6a17e41bc89ab11aa243444a8a051a42215c3b18c231e322c044a781df1e0e25e418f8fbd03ee3b542d64c39896216d465484210fde20744328b71044616143748ebf0db9300e601865f22c230e44e790eb22e231e47c54c398cbe346461c89bc9a3334649314c0393b626dc47889291c9a27541bc85f90b6a19dc42b87630f96300c96f8b00a23f0de42fc85b51fc64a0442e86cd1a4542d61608c509e0f308c3b382c11cca1d4425d84bd1e6a1ae42d386130dd939861878315063e084a6d3c75b1ba134965ac92a49a33156c258865f16c2215c428885b0f962d647838a950d9e1bcc51482230b1a297c2c74d03a5ba0b7260ac65f1cc2280a5d9d26313752ea68b1898485c70b8c4db4b418cc6199c4f04a0d8cce0b246d34299848608fc14c821491d7228c363c67d22c906760e0811717520672249c527114619e48b6420f841e44ca216d09926220c3a107c0770a9e083c21689b1137a264c4b684b1092623bc4ed8d030cce1274432886316b20acc0748ae7255a2602249c9b1132601dc2a789bd12da3ad46fc89d8885b10b44c6921d00ed10b603b854f041e2ecc24988ef1a0610b4363896713863c1424e861103ee219461185a90b7e2672363c49300ee23bc68186c71e0a2b9c0fb80e90962153c27887d916b2290c432849d135216fc5dc46c7896225cc33383a516ba258a216c20f1766124c03b854f085a259c4e1897b0cce47c44328767235e25445ba8b40885b305410780771766124c68c854f0d8e3034216832710e6033c475442d896210b45068944982b083c03b8bb3092634645a085bf182a26a268cc4b10a9e25cc67886671b4a493a249c0770926153c3548d192076259a68cd03b12c630344b5449380ee15ec2bc854f1a32124c4b88d251fe1124e03b854f092601dc2a78eb58962198c572885710b61f2c5ac87510d9e2bc45f08bd71d96288c16882cf1c4a163c35881c10df2032a68cceb5138224944768ff1130a12c414090b5203e269c3ec87dd16b2106425485bf0f5e1db43f78ca9086e164c08b8613007606e468c50b58b820ae48d787690ed61d9c5718a430f821e1c5378849172a346275aceb50925421e6318c2a9d6b198c258908705923ad2843c72b1822214420c92909e833c844a84bb380ee153c10789651e822ecc6fc89b49e8b16d49858d16976726bc03b857b0af24a4c5d98d25878e3d125d9c5b513562ecc8da83231a493d1684c92e68e4b0c7485a420f841e26cc4df8995232614542a78ce30e4928b62df8aba841f464c10789bd136212c44c9854f145a) (ReplayFast.packedGroup 6 0x32141698ae907d645cc5d889a287d716d46ad87f9152a35f41f54d5b8b3616742fb83ef1b992ba649f85b515d12ffe4e7917117fe24f2618c033090e01dc10b87f50a9e178c54e8c3113322dfc4ed89b7116223c44948987128a26a44ea81c105920ffc25485930fde1fdc3b1876716661b34634830119860f6c1ef85fb01de105c1b38876986330c4642c93712f247644c581c11aaa33aa618cc3122e6268c5d8893e986316cc1698ae90b6607041f58c951af92ffe4d09177176307042548d5495d3184449991b3117a24c449e89351b762ba22f1cbb113322dfc2f189b697632ec44d889790c223f025d8ce91175616d454fca9f07d5121e01980770fea153c01185090652121c53a4829972e2592243c66d042e121c4db89a913aa30ac3f78b331986103c280810510512ba61ff84a92096321443282070bfa28343b18f7f0b39121e2d984871362273c8b989a310ca219c43483ff09522ccc66586cf0b2610e47038ae90f49121e2439153135e262c3338c31081e14040828830890f16cc30883eb0cce35f41d2886710d2332c36784871862103c9478500890f3b3c450897f134212a47038e25190a098c40943eb8c2226244c8897507fe12a482283091e9e21a459985fb0bfa1b3c5d88438815b121c4d8889511aa454c4d7897912ca262c5b486110cce3664103852518620fac05691fa890f33c424389cf22e6467c4d1896d10ca21a443583ff09521d6c59986cf0d9a164c21c8e071e55121e678861117fe35f4432886310ce21a4435875b0ece2ccc611877119961b3c3668ecf090e258c4b583ff0952381c21c826317631e942c94487874a199c30883630a4a0d142438b8d1762314c69681bf014a0cb414144878c2225fc4648889090e25da5ffc611111a2334482898912c2121c4c84b1393121ff44a54a1b93f642723fac03300ee153c01187f525ce177c7598e9100de26244a58b4312651fd6011803300ee15dc2b9831f0fea13e492483108feb0c7c011803300ee15cc2a7910f0cb608443fa8a1b156204460888fee94373a4450d8999136e25144d4897305860d8c0e084a916f6164c367875e9437286c4d8898b0cce2c4a50dcbab14362c4a5d5d19f127e25b470c8992962716cc308868f10ca308c2d3840f22b5286e3338baa8feb042c214850088c70ef47fb40999dfa14d2019c023006617ac8e6923702b6183457085771626003c7ff8251012a0e1c1c2844708c617d2019c0230fea0b8c7a4809900651fd601187f50cda286c8e6923702b62b8458990e717fe336c6ad8a3e97ff056c570854f0aee2ffc007836124b92c4e1de83bf21ad286e3fa866d0d56008c88e91cd02b62b842148a1b0a122c4c2bb84f9001e02dc12890db01cd2c4e01191191ab6336a50dc15b15c244743368f6f09fa14042a785770956094404a836117fe25cc4ed89d51626286c42b4bff8cda197c63d91f2853b0a74120427d84fa0e6a3fac0231bf200cc4e989711d2a2ffc08583211d1500ce63c803302b609b4570835d246a336a019c8b300661f9441487f50fce01fc018807d00f64374328831122b93d2663c8509116604140ad826d09fe2b8491a80949bf3008c6fc809913a625c45ffc943018e07045ff89a68133026463c426d8cfa41fc2238f488133008c020840b04da1944459815b15c2026421491630a0213f404a81af04a212aa136d11d22c2056c570809922c6025466d835903ea09b42bb90d30471458e33e907f0cf6483a8b0c8b3006601f4326909ca23b0c7c7f788d302b604441df8ae121972cdc1884fef806200cc188448787fe12a47a785fb0bfa121c2664df98a1222cc082815b0a022b842144bc9962219ca513c9d522e22f2238aca2717ad008e320820f00461c547f7911f1bf244a46b24fef8e2a270c4de80230c82083c2f58bb29e3f0b3435c4e679a36345a306c15b19b6183429a48cb8382251238ac641041e008c38a911f1bf2458c8b091291e96003c95e92931fae152441347158c82083c01185eb0d564734171815b0e2a4b9c3ac82791196399c66d835911de35441e74e6782b60e1c1738447016e35a429a48cb89620bbc74080b9088e2f5c29a87c70a9e2a545ab91f31ccd09e690581f104f2025238ac2e3064a196428788cb23864bc432f8fef139d17ae1c485eb24f639a4019807d00f600c438a45eb91461ddc30485ea85c70b8c4d848cb9196274a74ad1cb13c11836223838688c7183498984629c7f2c241824e3da23e390c6b2cf4b214517962df85e49a4b447c7218ce19e963f5a643c2c5080931564fd84ab181e344261ec375161d30e63d78d650dd92c4e4f08b131289300e1bc8dfc97730e9c15883de9627432c6434a5f895221dc31a490b883e169a461c4191625224e2bd83c50d491b4616087508d8b25e48eb8f24845f18cc61e83e08047462c01188fd118a22144b6896712ca25ac4b985b50962396c2ad8ca9045e1fbc7128c38845f107c21084b10b6a221447e8b5918460acc43a80e903ee291c4af8bdb0622251c46190e91d7a1b148ff4023a316300c3368641041e3c7c01189d5139e22844708919137643ac8b88ce3045e25542e086d110ca0c242c282230d2a2c3c1ce825521be228c2238f490fcd1b4615c85c119c612c43e5875b16b2308c2778ebd0da2219c434886b19961b3c36686350c66)) (q (ReplayFast.packedGroup 6 0x31a2577c98112fe46e44a448278a9e209c4c689931312402420c8f52904f142c4378aef104e17dc95e85f91aea1f9c837911a904f21bc2a785e10eea216c0a086cf208e30ac204882716db034426f49ef86d2198c7b38fdf0eea215c0b38da682bb142c77680dd064e417c285832713de057432d4aef930225dc4bd841912ee153c865897e8ec309ac2ba86a90a9e1d844cb8985128627040e081171cae1daa3b0c761100740242fc893d1376224c4bf4761900626344c9897513121d844994803900624d484385e09007200c82e8ffc900707044bb84a924011d764018b77238217e488c85e106d2215c42c875d0ece332c2548aad19b2359c08b894891272bbc7fe4803927e255c4de899313022bbc7cf426b9942200c6b1915d04d60bd47a1831f0cae16cc09085790af63fc47eb89fb0956428c81f92ff14ca43ea401cca1221e224c63c911f10061a943518e431a4a153c2ba860f184228940e090a30b7e12a476b87ef0b25200e88f88931942443c1ce88030d4248bc3078621216231547eb800f184228948f38e41002216fc5b6876914862aea401c54f0aea15e462a8fd71842428c5128761838210642548d710a53323c2c9426b84d61a943508623237509ae8ae8d631942443c2bc857b04d61a8c3078623207e3fc46888fd71842428c5128ffd0b7e3b5c3c3426b9942443c1ce8d631c7a457413582e1932e26144a1897122462702135c69f0af60f2c8ae8d6922262cdc150829b1c7a09ac29482e10bee17d403e852b016e02e42fc90e685c3010471e8cf122ba32846518657047216cc0ea8d5f04f6057427080b921ce166c40187610d9a0b848004ca3808238f48ae8ca10ca608f40ea8d5f00ca102427080b921ba328c87385b50bc2166c8ea92d08a5314a426a80b700f909ae6b1886f0bea17dc13584df01723c844cb8985128606744e04f21a00a328e678885710ba1d6c3668ca3200138f68ae8d6319420c945ec86590b6604842bc857b22521a8c30786231fe23f5c8518a25257a2e62650cca105ea3d0c71e88930782390c62a4e3d99423d0c6e08d6322ba38f435286a31c8615ec307903f1fe23f5c9138c2121460da415c85c117421e1c76b8a249c7b4b9c7a183c91c7a1a8471fc621001e17b48064e3d879215e481f8ff1244e390446392fe99433c844498c79223e38fc8b085b31e561a943518e431a4a15d430792271c7a0ae4512841909523282795ce3f1e4231e47a286a10c423caa7a2c5791e5538fe790911f18f2224c3ac8e3f0d46390c692860f18aa3fc49139133257a3d1271fd11f11263d2471f86a09e93183c7a44e3f873a15d42bc8c551842428c7eb9227038203cc15c82011c7e0f7a790cf21227d458632a86570a160caa89fd13f0a16177c32a513f86563072790cd63227e3c828aec57525d93c8635286a31c8615ec3118ff11fae489c81f8f211a2144fe2ef865522521a84311914d0796403c95881a909aa44c2894c57b0d3e0f2c1509129227e454e75c826b0be944fe901807ca25341bc29384d50bea09ec962511da44e04ec7818c20a23326344ba894b13123c0c499510f8a163dba858c3252485201640287fc9e6f0c0458490b09e073c0c31e8f36a1cf24f44bf8991033a26ea86ec93f137a264c0ce8980a1b721544c950d784d6057256fc57915bd230e2e088c29e07106410080f31e0640e284bd09710e505ee0bd81c2942f256c50b89a6a1a71d9c5cb4c7b8cbe31ec34750cb8bf23d4a825c3ab1309409679289709fbb27542e589a89f8f19cc2fc91049f8326ec4bf8b6d12793dfe4e18973130e2db44a24d5980c635627b0c96b058225fa7a4c621078a0f0c62a92ff1fae3fc491385f91e893cae1e283c3073a390462a8fd71fe240949134d7d9d6612ac6be4eb3863e118a74acc3112853a462e08be4815b27644f08985015a256c8d887690b822baa6d2c2c11b49399e5558c689c3326ec4d089cf12fe461c4aa4df984f6357a6ccc9911326266414389969afb0c7c5ed8b37061d32163ab8c5297672ecc4de4c31927e0a1c49e4ba9930e2ea44c0407785822f22019c9851292399c33b4023804600cc2ba807722da44a401180330aea01dc8b68f4b223e479a5ffc5f913a92ec64b6897312e20a1c4b54bab9142238448c8a1c95d300d401885029547042c19090cb1c052a7e4f087f5184e35723fac99712b646bc4c244fb806a056c306857709f6003c05b82e707d749641ae40ad93b225c44ad8fc71309016e31e805a813313f427f8fdd013100ce01987f5015a2a7c1f5899916fe276c4c3895d15462512566c5b51b9212a42f283ff14b6098c21c859304321e92405c94b1322202c4ba4a9f80461424056803307d644fc19385df0cb527e61938a7487d71fd401980ad00ee153c1f588650ece3d848aa48eb87560c022f1c72d03d50fae8ba83ea890f2f3449b43eb9afa457c34a40ad80660fac24383eb0a2a008c01980770a9e1fd405682e30d56085c8f9886510c61d8c3e58ad525222ffc2f183250cae16cc32ec3ff14b6075417780b909a1178e5ff8bab0b962a7a056c6ab042e13942848329159a19742d980ad090f26644ed89e113f227521f5c03300ee153c3fa84871862010424582170bc640ec192864d11d60a640ea83eb13b626dc4a289a913aa16d40e084a914b6477c2c943eb97fe) (ReplayFast.packedGroup 6 0x2b7e31e834694c7191c41b8ad525311a660bc85750a9e1a6445488e91242269467489d7137e0a0488f8623083216fc254899515be10c41f78a630d5e27747a1918116223da483785271aea07bc02a8c4b10552c464ee8ddb12dd2bbe6668d4720592b7e25485bf08321ea43d78a5d16ae283c3f88b811c1213d43098593097a062c0e085ad148e333a531cfd5214e1444068807c8d33153c34c8a63186a269c539c8bf1311210e421899294c715ec2bc854f223e1eae61a8a248d3314e434c86810d0a226c0ba817f0a663ae47ea46998a72122c0bc85750a9e1a643d58f6913ce3ae48ab91cf0a22190c41b8835163a284c61989a11ab6075489a8f8722a921be18c830e8f571a642bd85790aea153c0bc8a630f56144443747ab82f2153c2ba85790af61a645318eb90a723f5406887aa94c714e48e78511098a04745318c3511a224244ce8963131228942de89ed06c60b0c1408835107e334c7708b570d9e389473780cd0df21ba43098421141d298e61a89a28d331a6434e853921be337430485f51df214ca525c41901e62e7477a8abb0c7a12f430985ad1472285e1d48a0093df16942184821837221da3d5c7e10f56208245ecbbb149641c2421c8bf13b11eae16183631c651dae2e489d28ebb2f944ad460d92ee213c4a643958d5e1a8a183cdbb12650aae0df83da853b42ac1c2826f06b906960e0893c82f306942ba850502f24bb41e0914284d745f45d0893c849b017418a41a5860e09ac35482ab132e27044d389d9083205e41268395063e069414e439593b2269c2df92e7142e0d8c4b8430782f209ac354860d049a0c1c18f865106362ddc0f983950eba153c2bc857b10de473c837853708121eac26f800f017202c489085f70ed625ac49789631686251a3b5cfa31ed62644729894a8ebb09ac0bc831b063e07cc328824d229a1d7413586a902f218341ca84df1d2e14d42f685e70be61a9c13f83c7057d0c1e126817904d61aa4306876b0cb6210c2a7869d034a4b9c1838eb909a614cc02e8e8a860f0e540f987ab1d160c3407480b109c241bc18385f7200a215c42d86cf117a30ac4c448bd96b21d6c42a931509ea10645b989a0908709ac0bc86a90c1a09348a6829d25ce360403284af085645143d58e8b200604342f692cf09551eae3f287e71042231c3f0429d82f2453414e91d11fdd0a760bc826b0d521834126876b0082360403284af085645143d5829d1bca01ea3d5c3c9078e286a3b5c5df034a0482126c26b0d5205e4306850b0642196c2ef81210af215ec34e869910de468c8e78211049a41ba306c2f50782447c7218a62834b15e42bd869d1fee468a0bcc26b0d5206940bc82aba23e3d2c29d8ff082f3069413586a902f215d452c8f4b223e14ec255407786f201da10ac3791ed60b04588417d8ec62c020bcc1a504d61aa410a850b223e3d2c0bc82ab06522cbc0be853b8af211249398534855709ac35481a5042a057456f83790a1604745bb853b0556273c69289570bf2337a155c2c106f21aa4791860d0bf20aac421894c8c1b44cc8be89551c8608041ce884a855712a420c85f905562e6446088f90f5505f6007802e82f3070c0bc817d09b90aae160903903ca2fa210ac1a504d61aa402082ab042e447c10a89ef0c1a25b449f89bd0ed62602306d11f15de183449a899d12c6070407982c11e6e0e747218f4b1449183657785bf0952183447a88bd125e24e449e84190bf2320c3d5c6130c2a3d542fc84a90b7e06e40df86ed0daa00ec21b87ab0f522ccc58e8a13103a46b4697902a8c1b12a40e0860d137629cc4b3460d838203cc59b85f9226625ac7b0860d1c852cde0e084a91eaa2b7e88f8f4b104239040ad8ade95df24c44bb895f1eae25fa539c5f91ea9298e7a58c5493df42c4192906f213a1934401d0d709b50b8625487ed0b290aae0d2826b0d522ddc155853b05c224fc4de896d0ed734940e080f3058218361ce8f3685c309ac5bb86a905c248bc03284af05c21834496895112aa25344a381c101e617e41608f3717320e74698460da23e3d2c2159145214630847818a248a7725dc4af897f129212a42fc8f191a7d0b8688f85790af631548518c21144a3c0c91342ab8082069413586a9223e3d2c17082ab1fad0b862bc860d00fd0aae62a90a3223a28920d2c2ab034a0484285865b065209ac354815d2022438c262811d13dd0aae0d292ed05550aee2da80888557069413586a90a76265c4ec8985128627041cf81c1022e03cc170876b0ece2c5c3c389d30252413401b895b05560aea3b0d2cd207d1d768f7906f24f914ee1358041034a0484401875d0a761a9c30782bb229a1d844c689931312209e2df8b988ec333c433183690bc2215c42e875b0d9a40047ef8a630172075426f865105310aee090832505760a7635381211c86286c7f3829c8a77200c1ce82ab19e2401442b885910ba1d6c3b386cd200243cc1bc8bcd05ba29cc7e08d23126224e445e893303be16d488086631e0d0aae090832505560aee040821521390aae88983cb166e3faa0d2c26b0d5215d42bc857b0d3a1a643b0882702ba142c4b88ff121c60ca432d886f239e14ec83781a5049a08d4597424d849a0aec15549ef99e24054331836915de0e7c87a91c1192e17e4502888111821dd480c8857014a1d8c3a889ef07ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c76588410d9a284c41b8aa1123a264c4e789811b2e0e7c164830101f203dc24984ef232e14ae578852b13f920863aa92ca8f9f192c41e88351486284c4858dfe8e4b055c4d989e9223e262c00f87250ab2243414088d50aba1bb436a89b1112a26bc321883d106a188c3d78a13259e25e48d781171bfe00ec5da899a8e4b447c0ab89b113661394140801f01a615ee31192ce8aeb107c2108a17148e13c2295cfb30a55124e2ac855d0962191c41b883510822a843b88a1316ae1b345788ecb1f6648ac37189fd0dd21c7c0a58493059235dc2bc81170aea1b722bcc36507b2095c1a145758dc61bfc3238837164e2a840288c1f1c92032c0e48b8a8a5748ac43b86df06ca0f62249c64710821b3441e8ccb106e2a844c885c91b2e1b7c74485fd17a9122e1b286de88bb1b5415c922c803f055c011857b0af2007c2ba90a30a9e33a4216c15725263f5c323883516ae05c4512441d8d3a0c52205ce411562489a1cbc6150b51040e0148cce803f007c0ab8022803f055c2ba801f0a9e447c081820e84b32adc842410385021abc7a1884301a616f43218837106a20fc6518aa115aa284c367802d210a108420f8af111b6040c6ff818595ca2612081caf1132e38945f08c570b1a05e45878ccd0c0219da069c9ab13d234944c5401f82ae15d400f89e700fa14ac7a18493078e153c88f820f0c8620fc36788db10821b3458b883516ae20f45218837164e2c7404d8281020600b406989bd113226344dd8e25030a259c84c842d12a20c6449c81c5968626720c2c2c31716116c20e40d382ae15d400f89e700fa447c1078643107a290c41a8b57107e2c5c29583c71e86124c081854f0d9e236c57188371542026c2bd8e3101d20c3c539831503ee389412c872506320714245840b1b9a226c33d815101a6061212cc4b1005a264c4c8894b083e365c15c82590451040e2ba854f02ae3ac44de85ad03ee0c540748103016a24e42998d6f072e11742f38dcd12cd14ae28a868902ae153c2ba8281223e083c3368643106a2d5c41f86cf11b634fc42086cd142620f466588370ee22c9c55087cf005a208401685150d12055c2a785750502447c107866d11b634fc04d862309622bc471880e91c4a298481d84930a56108420f8dff1ac606e41d18cd301e20f7c1b08931057249c44a4452b8a9e260492b839f0592033c05b81410a56054444d86870bea0d84122834294c338c40168cf114c2108420f8dff1a8d29864c0896d073e03e45308cfa8f9f055c2a78575223e083c321883516ae20f43d78eb119c11c9601683c70c8620fc36788db10821b3441a8b57107a332c71887cf0842356c17a82811ac6116c3924d639816333a392c0e903720e8c078859307be24bc316862b0e4a453a6adc09b00f91f3e321883516ae38c4074802d05ea2104366883d19960a044b6836305861f3c22d8ee1127e39bc3928ccf12ae12842418f1a904326f444c897b073e35dc2d288211339351e7188cf112be0d8c55c82df08b639bc6674a61805a0d8c2138de114aa29846cd4d3fa1e222344668993131a25d427784f1084203dc07c8f3513fa0b2c3ca8dca803f447c2ba8157041e0a042a789ab136227a44c58d25078e190c41e883514862d5c76a84f5003e16b2692c8d5121a22544bc917f0592192c41a8a1316ae35dc180820701ee03e479a8a0f09de184c25d8dfe99c326ec661899c999b389462b8e5c994720dc41a8ad516ae3ac48424c5d9366262c4d789651bae253a410ce250952381c2f284171041285e25e863d142e4362410c8210b2530ce0ea829897d324dc8ec8b8e951f16dc11e81f70b522a3c5dd4b739bbe1912495c92b11f9017e2fc805f0cdd2cde62e85ac965f020c224900c958f188c62c4a73878e42da34cc3c3049514ee912800d20c905e622a858c82af05e453989a50952275c2df853b132a1a644e881570a72277433185f919464c220abcac714e61a640bc852f02ae20aa563c53b165e021459b8ac6965f05e4539853b0d3247ac3118b2e8a7729cc34c8179245e447c29d8b7317333d2c8f54b11a29a385a55dc989132232dc4c64a738d3205e45cc8abb16222fa42de8643107e1b3c6668c590c1e29cc2de8643106e2b5441e8ccb15ca30ca59bc699162205e459b91e6999b1a6458892e30a0e32864a18c9f134d2fa634c8b1110852cde3578aec95772aec0bc86991732328459b8ac717d2333434c8179225e316266fc1570a69333681f8fd70cc627b441b8ad5257a19ba5f4c1790d322aec65089d90b7a27b441e8be91947183c62c4ca18a7245347b44c338952402431842858952098c2f28a771b92169c14286dd082e1ba25f4ca431946269a563ca0b0a6e10ac257914495772e645f4869902f21abc619862119422aec35281ad08522b1a55dcb9917d2210c2de8643106e2b549488b9917d230cc42185bd0c8620dc56a860f199a46dc321883d14862aec4c64ccd97322fa461988430b7a190c41e8a430c1e328e55d89c099431a6459b8b991c7e30ce5cc8be902f21abc34c86a097d31a64588c53922ce2c425ccc699245e2dcc59b8be90b7a2e6430786211e9612ac7c08a250c8620f45218abb21452fa634c922f16e62e643108ce097331a649178b7302f231625b9c5390c163b9a59bc1790d32447c3118081165f3164588d14d25a5) (q (ReplayFast.packedGroup 6 0xe740838643106e2a8442086cd09262bc43b88b270a2a143447e896b096220dc5508d9715e22104366883f0d9e20f452186210d4e0e742388fb30a5617f4597809b17c2315c1fc8f848a5712c441b8aa11b2e2104366883d2202356c295450d85863aac1b18b8b08b6494c213922b1dc20ac40608d9b13fa072c586814b0685124e57884b1123a273c249896c886b190c41b8aa115e212c441a8b57107a290c58e8bef120a264c4c889611b2e46b475580530dba1b943c8882114f60b1c7bd86b10c2a242a083c62108921a8404185e7141614d42fa867d21ee21c417840d39316279c32188410d9a20dc593839d12ca3174069810705860d8c92981d5063a0b7c1ed82ad047602e40da830b0a1a42ba216ccd305860d8c1a1410792ca3a8c49b407582ae01d44d5801f020a10b44de89ed107e2c5c41e8a430b7a428c1e486a70c1e16a40fb8315061a03a408389391ade259c85e831712a110b603a89bb00220414851897b02ae1724321883d106a284c4de87af131a0b240c389ab1222226467d899d0b92330c1ff841720ea32ea069c98b136229244b24075802201d4069860f020a279c3218837107a20d44208aa119962d5c366842d09622fbc5788435073a1a6c1e48ecf207640fc7eb92ff20623384249cd9708b63aac43b9252886b007c03a80d3225e041425589fb062910b60ab807513ce190c41e8a4301a6183c95140d3803e04140ab86a707923f5c4f6883d0f5e003c94987e72332289203ac07513ce055c00880d317de190c41e8a430c1e1a2428a842d130225fc65b8976885b19b4321883715422bc421682c9096220d45ab8a6110821b34509839f19f648ac2498a17040610d2216c4b10c8620d45ab8a61142620f4521883f106e24144c98ce1121616a42bc8a01059a3292069c1570c8620f4521860f112a243446a898b12f226c42d384210f9d01d63a280d30022279c08283cb1e8e403c3218837154201d4898422d840208b21f6c58b0c69034e00f8745020a00441e58f470a6a10ec0c3839d02ae2254486898b12f20b244d889e90c9620dc41a8a1319f60c04104820701ee034c79a855909d2291c21683ec8e8b007c35344938c8620d45ab8ce1106e2a845788a13107e15e46bb87cf041216942498eb08af30e7c1d389fd0dda01cc3db8ab0886b2a84578891d132626048de89cf15423ecc3b884b11b2e4b64164830101ee1aec21a871f029615e2216c9af07e6266a008c105003e0044136c26d1732112429a815b105509b63de91eb078a1d1469f4011820a007c1368755085a3594224853502b600423aac2f50782390c95a8c54885b09b400f842d0887188462c442d88860f141ce815704da007c0828d191fe234440078fd7052e00943c08647085a20dc41e8835108215645508ccb1486284c3668be11f66316430785bd205a359a221c26d003e427a136c105003e110c3de826d21460f143aa47bd8c42282435047559c861a9c851874580f617bc3a2444385ea0f047218e6921be3154451844702b214c2136c4430c42183c66d866d020a0cd4344851513ce190c5f78837107a20d45218b5704da0f143de8fd684db007c3368105066a1a2428a86a50eaa09b43dec90b15422bc42588d11001e338453087810b52082450089fd0f2a222a3aac26d1fad110e00f8d3f19b604144f38643106e2a8457888410d9a20d45ab8a13107e2fbc258866d066a1a2428a86a70d420e746b48a091d7e34440078d711b2e33843c0863b0eaa32943de841f088535c600f905b073a2bc45ab84b10cda0cd40828ebf1a22003c6cb8ce114c21e043958fb3058221dc72083d91d361de43438255114535a669f8fd71413112450492150cf2093c2fa4cdb820a007c0ab8d690c424a4c63c826d80f609b466d4d69803e04140ab8d3f0d4e1a849498449141214d433c9126886b1b8436e86b9086a03dc77b4a399f662b5455084b11b2e3cf41fc86c10dc21bfc6848301147203dc0654d67921639e494b4d639f6e40826adc83f0d9e315a6a3c37507b133862108ce09a7f0f143534d25841216a2437c10710dd33a601680291e62236221ac6e90d6203dc21a4ce18ab23ac25f7c02d00522fbc46c4815902a25fa46fc1c1126905961ff81648e4b237c76f8958820b055c0118105003e1c944df911f02ae021497184290a264a3c542429ba05e0bfa082c01f010a0a6c0ab807d08522a1427e81050a250a6e00f911f0e4a188c0ab812113ce26ac4c692cf12f626ec4de8643107a0e7c164883514260bfc74689510f5e38bc14d899d0952330c1ff843900b2169401b81d5151d179e2f38eae99a7258c661896a999b262c4c88cc31311328e6de8578958f26d445f898a8e4b1c9400f8ac6976b190c41b8aa115e23ec436e826904ca2f52530c55d1f891c960ab84e5223e083c4f38643107e1b3c91085150502055c2728725223e007c10789e70c464b3c344866d142e12c4321883516ae3b2c41b8aa115e221043668a13107e29842ae855900e61b0c37687bf1562124c4bf8d970d4e0e7429544938ab20e7c6ff800709252ac65508af1096213944c889750eaa365c965888b0596342479a844387f2110a530c5150d120a040ab84e50e4a083c00f8623259e12c4321883516ae3b2c41b8aa115e2284c33684ef1a7e107c2108dff2309285e2588643106a) (ReplayFast.packedGroup 6 0x1f14054847f01de0dd41bb871d0dda1b840a4843f0a4102564c289710756045404a836107b61e1c3b38b9701d228e208acb070aee4ad204ac27909223fc41288095022a28e2248c49101311fd64c289d313c240943b48a4310e909e627e85010aee15cc77e83eb095502b605689d9130a256c1008ca30a0a250c0e0827913b214144e987f51ae220b406b8a9f89be11a4677427993c20eac31d8fc905fe1d9c3c3882d07b60d8413c47f592b616ec4c28201153e1fd42a78769211a290c4fa4d718a0a0e1c13c882c94a327844c2897105823f245284ca3994627026b7cb991cee272a6b4c963126a359400886a9133e269c7968b198cc22c645b04d679b4a2d7a6b2c9a912c6131449a8023133e12cc2aa8ffa9ab7031426541938cca064c3474d398a0a0c9c3c880dd1eed068e1938c5f1c06068c0bd4d13895217345a18d130f662ccc366881d21121a343fe4493838212a41ff891511ba227469c8b35131e02e42494d3f935a272c5f58bca9a73172c25483ff166a165406287ed0fd631f454a85fd0bf60ce41da8ecd143931be63786429a4f24540088928800f1984003809f21763b8c692c47d0881340e3308d029a3f156c2a88d03930e00444be4cfb9bee21a2674c981130e18442aa86650d1d230e3d488c299c30ae42df84a9007207042ca87ef0fe20cf45998ccb180a10dc2d285e480af18442df805684f3035c13c84df09ba1c3c2348cdf80c2152a5f7c93d138a2fbc4bf427984f2312a245c3670915336e4f085551395328e651894299ab4bcc095442d885a2732651cca313092f165e2893a99a721cc05890968727156c1c98fac994727848769043194533362ad8ca387262d2238bc7170251325654a891a872721943b38b591a720e4a62ecb331a2531664a1898513c2272c5f7c1c10aaa325448d4bb59c9a00444024b6d86ba0d5c0d48ffe900b2db440289aa96ff2dfc859915e9733269c1ff89d297130eac4be4b6d900a347a597cbf912712b1e7e6812a95633c9c7fa8358952f2d7c1d590d310c929862aa897c94a327844a1898512e2265c4758ea49497155461548eb8f062a543c387671aba37644754a499496414250bc9911076264a327c3eb079d04460888c1b0a0a2a7432d831f0a0a2942088c64f02211b1e0858a388c9f141432788ab19de0344459464f80ca102450b91108223298432785050222383436380e0822328e40888a488d8f1b1c455411194c2193c0888a38950b45940334a639bde3a8a51cc505147129862828659221e0c9418f8a5181c228e4524c5051492292e04181af08524232524d05109ba150420440e189be03840588a399dd6296250cd0871a6d285e2858b6c94171a0c342860b1155248e2fd89229413055c4ea8fdd0ec626dc52d876303be079c2cc87cb125223c4458928892171aac70f454d98462d643b3854c8f531ea45ab801c914707942e685f91e1d21c6209841713fd210e1f184228433166c3198bc704be0864852437392d627142598ffa80430de4010413f80aa0dca09ec32101ba142c7c6865b046608dc186813f027a05ea2c4c1af0b07160c0088588905711b42a34829900a132a410c64313b9201625984b113711f3e5d989c28f7b07542ce47a5814205bc50c442d897210b23c8c0df064e142c836813e8eab08045288c2c8e8b270c6bc8c188e6b12cc4e645e78f9a2a843d787ed087215e63d285948a9b16fc52544bb85da3a0406f827b00cd10b62728d791801106e10687350e721ad403984bb0ab2106c277440b86f20ae466a83d884db12e45c442598c4210a20c5c18d03160c020abc9b7261e27520a8c645152e4112083c4ab13f6102a082cd310b51017e1e086a48023055c0118010803f264468b894a8023004400f8107020a10b4136815123d6017c54281ad213d05460ab8e430c4211245708a0b165e0544805854d257240f202fc40f085a041c4ee826d132a198c00f8c590c1e275c4e889e700bd041e216826d132a055c4d98011020a007c12c8e430c4211245768ae11416041c1ce9055028219e44b7840f0bea0d8c16189d1134a09148c88cc28a571dc4749426d885a041400f826c88872014616442d885a096400f84428a1b268c3fe8956885b0964008801f020a055c310844915da2b845058e430f7a41540a088a30cf20e74083840f04aa17d44f382450c8620dc41e883f0ee21ebc3678ccd085a26bc8ec899b18ba165421b84a5042e1e92249c38905d910d6414897884b3007c082801123ce09640d68f8084b3007c0088d27020a479c2f68cdf15d1083e8de90f280eb264463389968023055c0088075041d034e5508b271a06132203ac01f00ea110c00f810501a601d4008909f0792298a069c15700ea0044082851501a5061630a8d2481a709644218ac701a612c43238837106a21045508ad50ee2284c5ab86cd15e206146748ce114c20b241cf8cfb24563ecc1808209040e27f407b8b0d19463922069c8cd120a265c4ba903f1322191c0c385b7106e20d447b8ad516ae1004670926f01a60e9c3748bb51fc5034e258888d119a24144cb89751322191c41b88351082307c5508a130d9a28e45f04075803e04140088075020e1884353911302ae04844f380d3086a26344b38e45137910d60ab8bef003e041408384710cda1a2428a8435003e041423886210d4e))) (q (ReplayFast.packedGroup 6 0x165c3d28674820b2c9c00787e70ca647ac0088917005e489c2e281051c82087c32481e505ba1f6c41e88350cd22b8c50987e118aa08045f383d10451041674d800f0fce00bc913865323d63bbc41a8a13020a041c32991eb005e489c0078d11235e1f841c481e1188a02e460f8830820f00bc913865323d612ac4fd83151d160e7418c8b151841041600787e7005e489c32991eb1dde20f466580110b8a482c0f88065089617d436b8a24815b194c896402fa5fe09e48548011122e00bc7f8865323d6191c41b8ad51a6e00bc2fc8ff0805f194c8f5800f015a09e48548011122e085c3c0802f052e00944fd86f10c8620dc41e883510822c746658a1316ae1b34083817b05a6087c0c786850d0e17dc6fc823d047204142a88f4d002609d4610831d1a222f9c7d08e6501ee2f1c2ba841a84eb02b413c90a90022245c0078ea304da31543f04105801e041441882792152194c01a84ab13f6428c5748b6b083a465211ec2770579063e007817b05a600bc4fd906910f208f432985dc82f7194c8f5800f0de2190c42086cd020a20c401784ab1c82063c1b0827518420c8c06e817b026909d60568bcc831f39040838e9b0d0d041e32991eb001e09e485486f10c8620d45ab81051062004448b88ab020e39040f7838f1f1a0bc48cd8c2109aa344413688b32145041e0078105106222ac32991eb04f242a4378864310821b3441b8771164e02b40088917020e063c33c82750fc219a4813427584f242a40078011020a20c42a1815f1cbe22aa0c7c107001e041441885431441041e13c90a9001e087c32991eb020a20c42a181c311561bc432188410d9a20dc59380ad005e12ac4fd83610cfa0e2c13a82df179a02e4610831d026e0f2c28385830d49041632991eb0f5609e48548011122e12cc32991eb015a085c007802f095604144178c550fc2041c10f83631572307c3238c210172210418e86cd210604d2082c00f04f242a400889170966194c8f58647106e04143f0811f8cd24ab2082c65323d6191c42086cd106a284c41b8b2704f242a400889170966307c05c800f020a20b4056833508fa0f6c1ec816b031e047c3af832d18a639041c487608ebf09e48548011122e12cc55084c90f8a02b40078781052e0094404875f0dba1b8452686e91fb634f41f28d08901309e485480110aa6245a08fc65323d6191c42086cd015a0f6415683db031e09e48548011122e12cc60f816b036a20d45098837164e2a8405c800f0f0200bc14b8025095627ec31d82ff060234f404e811f18423f5c09a82070646390421382dd1c9207542408485047a16cc548447d866a194c8f5864710821b3441a8a13106e2a8413c90a90022245c2598c1f0172003c0568781052e00940b7880908fa18ec17f8301033202747eb8209040e154c724447d84f242a400889170966194c8f58c1f02de191c41b883514260414056800f0f020a5c012847d0aa61d7a404c361015a0dd41308e4107be1d8688581c118411d7e2598aa109921f141b584510a463f6c04f81950e3a2c3435c89fd1a12080c17f447d983e05bc32388370f020a5c3af8778820b09e48548011122e12cc32991eb001e1e0414b86610c8e20dc5508ad50f8a02bc2648c9915ca19bc339826908b21b74526840d1fb60f9469240ad84f242a400889170ca647ac0078781052e00941ce80ad1fe21984323883715422b543e28105106212cc10d8c99247619bc264836106f6315422c83590dba0e9c1d481410dd23b8c23e90ba820b194c8f581052146003c01a84ab0e1102b608290a30ca647ac0078035095602b4418870996d6479c5158c20815b194c8f5827921521d8462a839d00221c2432388410d9a20fc3678837164e003c10f8297004a342c40483d307a202b42ca480984f242a400889170966194c8f58761073a1c2432388371542132c007821f0f02009406992fe8ec30e7425589fb062a1d82384ce41001e2bcc384815f02ee1dda082c2792152003c008891709ca0e7432991eb0f020a5c40487e118aa3f5c323883d106a290c5098b570de2160c00985510aea0412404c39d095627ec18a92cc8ebf087c3ed46e7873a0c5213cc2790c223f5a13cc2790ebe219458186e68ebf12ac4fd800f0d2a0e741d58315105d09e6007854f0ab609e212dc34d1a2a096c12346f18ca647ac2e492fe8dcf194c32391ea8a571a44404886481db19a40a281b70746159c078852b0de102ee16184b9028e03b405d8ef30dce1d7a528cbf30b5d286e43f85651be5244e25c86650aca2d6a329ca250ca6428c7eb85bf122642a43088c8c92273f5c25486532146004448b8551182e0072329c6530b66003c51284a9222220c47eb8023122e12cc48987e707fe2de426485fd0fcb17ec2f34653a21a14246108a251fae194c67092268ca7003c329802f1435194e886800f144a12a42848c21222220c432986510382008c48989170fca2f642ca8e410fde1f2c7964913a21a14246108a2519c23f5a159c0f32086244c15947f58aa23002248c2c125d500861608020887f110428e427995d2428a056cb95177230f41f04095812a008c62c4095815a02541928c6a812b276404a81158d563dba04ac98512e227844a18ca30382294419a87f5040e082404a82c113c20eac49288ed115a272c5f58cdb12362b243ed8a9714ae) (q (ReplayFast.packedGroup 6 0x24ea37bc0c703822d9c2684193804a08840118193138e26f44d184a906e22db20c9c023100a2b2401282210a8a02c4574890911a222444cf897712c6267418f8657134216cc37b87ef0fda1fac3e58b59152a2f5c2648f4d07f203a40c9830f078226a237bcce31ff6315c80e84a7094221dc37b87c70f9a2a545ab8a3b19963d348d680e9161e0c3c30a82230782478237bd01d0942315c2538877145213241fc841116a246b43b186f696a31b7c7c28705101a03ec3e08f4c8def20748d685fd06ea1bdc3fc8633051e2d5c6678f4c95d32ba44dc8c2b0fde1f2c51a89ba95d330345b64ac9804a0884011854501622d6c7b88805159225b44b18c1912cd2b267b8832905822d4448488d11122268c4cf899d15d226a46718657134216cc56487650fda399480e8bd10b1d2b265508ab915922f5a5e8c4a7094221dc3c288071036227c0c283d3161e17f41c04b5196da0ffc5a890cc96db26ec60c89ce96b7009411080230a8a2be60588af916b625a44b1818f06e52d6e0638ffb0966267c0e084a9166a0ffc1b94af9927624d461587ef0f9628d449e4ae98582246c3328dbe959317dc65880d2913f1d943ea889f21b12ae658e8aa123ed2a764b48ffb127529e61e283c3001d29062bf800e804b008c11091d9133626c45208979004a29b64cd89ad135620147cd8c8f170100960118221135a389c3f58a95123626dc5768d190d4a1a8c31180249483008c4d6831f0b1a1fbc3f58b59152a00744d588d3073a0f0408389b68443008c2a78221135a15542a889b713561a945768d188443153c11086a10d4a0aa41e28621001d28fe4978c9f12c508860118545016235e411089cd12e63dc44a28f2d15421fb4515c9a9144b327c4a242218046151405885551af225a44cf82211c8e24ec8d587e6844315842af8a6105822e244cf88dd122a22742548a25065224ec06381c11c72327459a83770fee0fec1104a25933e19642848bef14f224ea0b8c96302e2259a06ac0d500f527ee1608c2e920728fc03d48d391a601ea414cb590f9620144149182919326dc4d688b3a3b23efa1d9c61d07661a42418cedb1a6d20be4a2893b143624e2416c5c9138920262aa89a88fcf27542aa89c48fc33434450407d8362339a03dc07b00f901fe4f3864280fb01fc03e800e8f57199c33489c30f4b00444dc478193ba31ec4ef477d938a17344a94761a07a1a9a3afc98d059225ea38ac3191c051c267ae8a6d10fd1bc623481830a9507ee0ef800503f60b740b78cf28daf0c5c92188ab0eed00962bf857d004917ae014802b17a623222d7c68f052a1a4a29dc4a92611124e4c3888f12f510764bf85b51301104e1e4800e85673b244a94297a2261a8c24a86a481630e2420e82970162035c176870f0ca20194087c40909bd02d604283ce81631b5c1ce841d0bd60a5c3548413071214ec05c80e301620fac15980b5079e020c6a88429021d02d61c48413083a1aa414b85eb016a1b5c1ce853b017202c415984e50636299497382eb04662a740ea8493139a27545b78fdd02ae12cc65944938b5e155449d89ad138a124c4cf45af820e219443487cb0d9e16342c791d90382134449e854787fe24d2159c6f105660c6c53292e705d608cc2878a9c816b16bc2f5841d0d52104c05a853b017224fc4ed89b1138e07042598555215914ee2f583890e1e019403085470a7502d636b82970bd61074354838901ae312c2828111160e46fc90583cf06ba021405a89028b5f16bc4de46f1938626e43328d79165e2be43f546e786360bb22d7c41d0d5217ac6bc829708260e2436b839d0b5e27344a284b903821b9c4db8c010b1e261c3f7831b0f962902373c0d705da0c6c60089868bd7107435485ea8daf0a5c1c48af301662d3c38745af9af2026c2d780d718960bb4387831b00ca09ec137829d16da05541e780850ceb112c2fa45af900a0cd44e386651eba2194431886916b21f1436784ef1c4a407462b851f0a3611d40a483e90e3a1e8c7cd8424856716bc6bc88050566261c600894485670acc4d689791a6a199417dc61114350ace159897d0e2a3d72159c2b3127a24ec5b486651e72184417d8a1a8b5f24fc4ed89bd13620acc4c044bb84f607c2255c93f17a2268a23ec24f115510761c48685144201843be441387120f4619382ed019e0a5e03f807d00f6194a13ac38904e909e6254837084ef32044de4275a1023b0211ac6090975087e3f687eb0f8a2a547e9418f985605ee5a58a34806b27e40d18faf046a010a017c5550939003e7eb800f095627ec012882f0dce194c8f5802f244e171401a90a90c9620d454a817b2146479c2a7810682f700bc913865323d6171401a90a90c9620d454a855b020f184434a410582f21322012c65323d600bc91385c5006a42a4325883514262a5441e8a43001e1e0414b802504020eac0fc83051f1e18ec1668b5f020a1a442d681990c3a27f435a84131449041638c861b090216ba056c63d0b8a30b43468e8c806b12ac00889170ca647ac01792270b8a003c3248837015a12e485184b3106200d438440ad801e1f9c0828ff1163a2c04007865323d61f9c0088917020a3fc433087db043e390458e802f244e3a3c56a8aa10b8a1e0414b802503aa07640838831015a0bd46048c44815b315405641078cc202bc90384c907f2) (ReplayFast.packedGroup 6 0x1ec2704e178d521a8a563cac709950a162db82848433485c7c2405180a20862475c2f511d5298e3448a62841f083c4c94da785823cda2b6cb770ad9320e2728da68ba7156c7da442f8b7e320a216c5d3085d01fe320807e87270e4c21643b38cce0eca0c2c5b52359035e2da818480f7035c03d414f829e01ea0aac15500f50346068807a819f033c03d415b82b601ea059c0b300f5026e04d807a8adb255c49f856d134509c613885f49bff24b46f089329bf346c430783949bef155c7d243fb89660fec65d4df5906a2d5c80f457b810a02042c1857a9be7159c07c8e309bdb26d433089ac94db26c44d689ab0aa229b26f5c9cb0aa227025a0cb4112891fd625c87f49bcb327c4984dd98d1e127488b4b41926a2d046154dd7a09627826e6c1c1128536ee5c0899e9b4f495c8c284f1170203cc49a4da5873e422a684cd09136136864bd89c1137a3d044c64d9d936a26b44c5908b126d15962b2907c9b2b15544e34b418aaa24ea489c9e1138227644e58913134d29c64f091b114e21a42473cb4111ce265a6c7c79f084903960858321008637ac0d180e48277010c69c813a9b03037489a45bb858216ec70d4d7194160e2c44b88ab0d01359e3328d66990b0b040f2872b190935a635486549acb04444854d3f81ba3d9260ac3ab1829347e68f897a94fb257453e89a89a6b153c5a14a53857208042e0863b03ca294c114860f0e761a8c509839d146534663328b3c9a2b251c4b98e5b075614aa688c2c10756423a451ca051146215a5c3cb870992151e2a3893c96f73a544a24aa7818e2a9c5bd4c6398c6086a29dc6610a7534264a7893719c2266a67dc88319e71884311800e99cf24fc4d88c811346339c676cb4b193d339e49f8b8712d9333e20a843099630b0c3a94caf8d0634145744ca3873e057a646c555135932064e384b3136131ce4cf84b3133531764e284b3135d31664a984b3129d315649b84b31275312e4bd84b912f930f64e184b9139930be4a689511702255a217c76914862b8c3b28b1d040240e40f28ed1085e3a12610c9bb131a259c6d08950983326844b189891b42253260bc9af1316253c6d0896494c72dfc4c6893912ce25ec5318b5e981325a4259896497e70e944c740b7816e01ea39ac6a303621a82086c999058625ca018c10d006109d639a89b682e70e240f0835d016605cc13a4b3198e62cc43894bef8fb607442d645478a8e24da1d1c3a107460d9485046cb8d96327a40fcf9b103e1ff2415c68510561a0a5e8ccfb09392ef65768f4319da003a5b6c9671b1e156c008897296cf154460c4b5b9c42147a5a8c933129633844c44b3ba35e271a57cc1b10b052ba63408df50d05036606c831905d91ff62ec87fc959312542c14a7598ba1fba504c9e1139a34dc6318f9a91a716d4309921b0c6102d604180b489f71ad41fb86de82bf0b247978d7680fb01f4042825107d60d5c1de82a91dfa057c17882ed09f607c425d850500ca35d4011844a89f7021428081f1097613ec032844b1ae9057e1f5825106ae0ef477e83c30166038c28291d314b101f603e82eb05da482c1ab835d0352057c007407d8636282490582f100f645e4059835911a6003c214807c91a7020c46983ce94130d5c1ae827703523bf400788d38afa2bb432884fe82bf02cc0b980e302be14142b992e720a522ce23484de911f0ef47f2474580461d123efcded003915161fc84010036308c259866510ea184441d8751242e1a3c0e888630f8a3b8c28d80ab08f6365210cc5b5235a17f410c44738f9628d2110c7ef0fda1f2c56a80af177a086a083c6890046041c2aa89690162267c69f87e6820f008c08380b104420dce4d389a1050e268a110c67f0d12087c59e87c6843f34fc4e2410792d2199415a87eb152a396c34740258046151405880250d5219f4083896512d225cc2598555043e0ad2083c0230a8a02c40128473020e1aa43ef822106e51f7e4e689451e5a2a843f68c9f1ad108862aa893b0442271a37bcc9f133d08862aa88dd122a22742b0855f0c22267c06381c10952327c2df8b350fde1fc41fd87cb0eb6332c5c3928714bd041e23982210046151401286a9042e0ca453a85b3020e1f9c3ef8555113a245446e899f138e184425483ff1e9e17f42fd84cd0bce1d8c37b47df939a26a44ed8157096628d42548cb316f2079c3f241078046041c4d48a09195d041e2d98107113a245446e899f138e271430884a907fe3d3c18485fd0bf61d8c3e586f79846491452d81c910e9041e27286650dee1f1c08391f1073a234a3e3c9a3031e273a37bc4b30cca218c3e2851b10d21b3c4328c231856234444889a1134620ec53d875108f60fa41638d9c88e7008c4d68545004a1aa44db85550cca22cc3f58a95116a1a3a110c0230a8a00943548d79016208844b4896712e60d0472d888e84ef0d741ab81a9079d088601188050a8a00943548d790cfa11cc6bc83350dee08844dc89c3133a19946158b3b04ed08863ef8c19135208843ddc611111d1bde6bc8335138e26f44d189db1f3608843f687c51fa511ce53689b084431994671886510c621a43e58b590f8a1b3c5f08a2914463b8c28d8b710327315c2c6814908e61eea012c0230a8a064c7b8802504422be21b9c3730dee35921b9c37312791bde37b818f12d11bde1ff86f7031e)))) (q (q (ReplayFast.packedGroup 6 0xefc1de800e9013008c5f547ff933a27044d587ff13751e6e1908c368f2301ec17646178a0a33bc89584de8be33a9c017408781e2021a2bfc3270a161e4469f425380223ae4204914d0afe019447988ef04a5151e8d889d8880f240c0ad888f0a6633fc007910319b9087e203899f0cda141410f44078a0a142440488c90a8e14142848809119219b45f584e5080e17c43f78c9e8be3257428289b70f960cf479680af12e602e418d85f105dd101e25485551f7e1fbc3f687eb0f962ccc56a87c5152a19cc337907b04d217fc3cd84bf18b212cc34785d9080e184430b87970f3e388a3cdc3610036147c28d816907ca292c486879a949712a479680af01721b9c47e894700a600e42ec87bf086e11ec22048098cda2fac404899b126a2fe43f787ed0f962b5479680af0ce6258c05c8e569193292c49b91d9129e23242ec8a74949712cc26487cd15421ebc3f68b4114963a744ae4e5d993e26a272bc3610dcd309674b8ab08f771eec61288749ca7199430b856918d9370e2a88dc31e9935862fe8a108937154c24d858c9a8b25243fe89769a3b1a8435183c314810bf64af8947125e258c01c81c10bb228fc3f787f70e220cf43668129180a0bf48444d158cca280e4b689470d1217045014aefa0a2043a501c96d1a2a257a391c6150e45091e577815f0fb61d443958209040e1e143b988570eae2e341a28a0305be05ac12385ff2051047e4cf811f12ed159e25c856701e213c2666c3af1a8932ae2d682930b4d323e18c8f3a98bf3dcc3394a418afa2902613c5770ae6003a5fecc27168d2b1e0638ac691ff15bc47f4b9f90ae21445818a950c8e1a4c2aa89c896a316342c78457173d2be63098627236a39fa051c0a31d412aee38c861b200d297630d8a808ad715ac1d786928fbb172c254887714be18dc30c86e91245039628480e48be307542f84769836a317a2bfd159147111ce30885c10ed109e6647801c803f264c4c88d6108e600444c7801f0afe26243ee86a904f2265c4998f8320f51f764c485b9063e00444c7910f0cb224cc282898d0972154400e8cab0faa1f743078ad50d9a41ec3518997029b0e740a68a0a8aff007c2398011131e264413c89330afe1aa44cb907b10b61b3c4bacc9f131115fe00f8473002235844c88975022214142bf8659064a25824bac473003e26244ba8279132600444c7898d227212e420c84f30fb2290c55d860f0d421a8c14b8af8942f15444a5cbfd0039007e4a584730022263c6b089931312177c50b86a9003e265c80a813b16a1285e32a8e1f0a1626344618932827f282c09f8d6a90170fbc07047f9863e31aa239c9991ac2264c4c891c70b6a18444cb8473131e14e44058ccd131a04442828e0d25ce0fbc809859d22b61fe42078a5d142d33364c989911cda2622405cd61132625d44058d1d022224cc4c6888da0863332239c9911326471c4cb89990aaa1994308868f10ca308c4338ccb10d21b3c4c989990c2216d46e4888d120a23342c7858d038206fc0dc84a1126621dc2398633129617f48748b0e9c9b155425985b50f7621943e5854509913586011898f132226246b089331316391e1ff84b319da1322722c7ed193d35864c4898b1322264c8a0898d0a12262c4c8898907fe09e42ef89f901ca413c4b04c378a16196a13ccd1d131e0ca461b84730d523dc47438989131a262c13c8990986f265c5898c3710ae478a61bcd1d131e265c4c987630f962d644c890090afe2584634898907de007451a898d2182262a239c993133234744c78c3710ca308c30889911ac204444c484731315358655d89929a3b0ca400880230a1631ac660c50b0a72429c75c91ce95d70574011476985820eac5198aeb0ed130de6bf8aa38aaa37622bfc993132e40245898a0510ae1d8c63483ef10b61b3c42c8ccb16b2471c2da89891ac2262c5898997131e2f0400e860f193e263449981271c1a131c46b854b01720194236846100ee1d844ba857d0afe2a8a567c1df159e29ea589c99711ce004446741bb8b960ffc2fe82b718fa206c5df416d8966330200fc011132216d410b82b902da2c4c4b081bb132e4024467801f1a3a20741b0876316062c0477781d5178626520ddc9610572085c34482f50b6a223448288cd0cda1aa44ca8eef14ee20f441f884103ee07fc6658b170d9a4b5c31a8dc90bfa12846b181bb073a0f4c3bc830d062a05bc18c80e9024a24ca589c217132216d478b9009132e1aa44ca8eef107a332c589416d8022263c34482f51322223448288cd0c26185472289951dde20fc42086cf0d9a06ec0b683771f12248c31386e90aae48c20b6c6130c2a39144c88961119a241417a8689132a3bbc42086cd037620fc367883715aa183c15c8011131e223483d8c37208217ec2fe86270ef205b47db8fbb0b2130de466890505ea1a2477788410d9a06ec1b0883f0d9e0754175831912662c540e08c3683770ae46c983e1031a06ea722c217002226443548997119e228c973896080e312cc330851f0a36001c0a480710881390e0628c1e9c8302e405b47ad8c8e20dc56a87ad08b222ea5d6d219175a287271fc5fd03ce284271ec61924212b5e4f88ad7140938e612481d29c0315847004acf8c7218f45674e2f8e720832713c59b0b32077c27d4e218b9a0ae45ca8fb71ac61ba44918cd89c37) (q (ReplayFast.packedGroup 6 0x28e43d980e90e2d16ee045808d121a12cc563454d80d201ac023806d008a012470e8275124a18442e08ecf10322a5440e8c23067a085c43a8c2d03ee240449580b11e0a24141ce86670d2109d613a891100d201ac023806d008a012470e808d1212015c50b8d2684eb09d4599806900d6011c0368045009238742e0808b01221534494865f0c223b3c40c8823152a1b3c484868f1f7e10dc2a78915081e4234011454d8d12349c91087ed15aa41ec48c427580d201ac023806d008a012470e85c1011e023404887870fde207431a860f0c2224a42c8854f0fae1a9a129cee510164932116c3791a450676034806b008e01b402280491c3a023c045822c82af1b3c91041218cc2349a08ac9d5022a276c0ab819d0b76085c2da82751352094c09090a71d7214cc0ad91ce84a7270c20c84a911e224a44e68c3d1af2094c00e8ca9037207043ec86150c2630e213ac115138627842fc8275141226a213ac9e10bf2276c2da81151386055c0ce812109b60fbc2cc88010f6233144d4411582ae06742dd8d65022a048440141158b76055c4d489d5022227842fc819d17d6322c3f68c9f0229055e2dd8217136e008c4e6827513b627542da89a902ae12a451a8b7903761f9208ac115128906764ff850b128a06744b988cb0a0a13145b789a913b607041298121080e26644ea854d0f93153c588454d86c616fc0e08419116224a438987ef0fee1d8c3ad8b3316b2308c76b86cd030a2e4477984a51c12184c22d8218833b27fc28589450382276c4d484c516de14140ce8253939a35e44a5419d93fe153409f864d13b626a42df80b10a1601042628b6f0242067403d86e709c219ec129419d8162275409089990b760c944a289870532067408b81d501721d942708b1d1a5515364ff850b128a07044ed89a9098a2dbc2dd88b11252278450b89cd02421aac3e48987112615344cc87ef21622d1484847c98f9201ec86b84e093ff27fc3f787cb02ae2bbc4db49ff935228ac28489c3004627fa465c9db128a261c4588929098a2dbc4d488cb0fd628924ffcf9b1399232e20c80f314262d5c5e98b9d1dea492c61d92ae89a7468428144af91d222a44ff44838e960a321f3c3e70fb508567d78d731c0505763218837154228a465d91db1ea1048600889d50242261c011853913c217e4241815d0a1625cc4ed84af0ec631a41f784df01720852257c01113aa008c241815d12e614e44f085f91f55120e00880230a7241bc29b81210a2a349c4ea89db0b6a25144f084c5130e16ec2418b6f138631ac204832501c1120e0e085f904aa16ec10b88f101e6224c4cc90b112e63dac10a8f551b4e215c42c80c30942129c1d487630ece332c8154121802227542dd8483004614e44f085f90a6e12bc83784c513b626a420484d309be185c5b7842b0832209c7a9860f0a9e04846ab824f02b635f486a80b689a700442dd831f004614e426a8c6a85df07bc03d82ee8907008c00885bb063e14e47f042d785ae31d21b6c4a10aa616320b6c36d051904363218a870c6d04264d489d513be04342ea8643107e1b3c41e8ccb106e2b544f085f914fa05b40ab8109090617e47b5448383aa25cc7c68a2a82db17e42ea8a3d0c85043635689df021a26a424189b702ae05b481d89cc89071ab409f810c859f108c23d84810a350986167872a821b26a4356826112e6277c08688cb136e26643238837164e27545058d0506c60b7c05c88410d9a116c41f86cf107a1ebc6658b1d125223c408784831faa397461a89450a0e35e2241c4a90b920fbc26984310d0217dc6348f1d17820ac4241861e919726641b189df0c8e20dc59382df018227544cc89df0c8e20dc5938d8917162c7449488b111e2172471f81df08222a849448c7c84c3277c4ea85c90d5a24a44788c791ae226dc13a8cbb0c8620dc55084cb04c218ec174897301a64b741b08c43208109863568c791ae209d44db89df13aa172432188371542132c465883504c2028439548cb9ae226dc0b180c914420e244b9426198f235c413a89d50b9226dc65d89cd1c460cd449488b111e2191441b8841163a2a843e286cd1b2e307c05c8a1106c21a0c415817704c238fc5678dbe84c30d8419a866d125222c44b9877903c22bcc13084bb073a0f7c88588ca942309d44db8c1f017217243228837163a24a445888f11c6a25cc1c481e10d0607542fb8a109c6b2a8458e8e3f01a618f41628f510991388e94186809b7f1b04370871f0d720f947ed445d88ba1b826a9c17f016d34fe06884de9a73056c29990350125159634785650d21321e874861d075a3c025b8c7e70aaa336c4aec287138d15962b28b889207354c4d5474590d21b3c4328b590f962f845788b71144628a46438dbe8e8722ac1c5824f06ba02cc26f417da0f605f442b45bb8b76240a2ecc19f0e8516ee3a289870bb204ec4b9895d0a1616ec4d447459a5217664db85d913521d144ed4d298bbe1e6a53ac06f003d17664818a75136e1b1c4c38043120629d44db8d3912e614244d4895d0b77176415c89db13aa08040f285bb1c6933760968a38968342d45b04a75898a055c53a8aef8992008c13a4a75920626a44ea85090f9a2a843d787ed198630ac525c40f1a51016e02d8e4e920725744a289a919c2276a479c505211a14040d78aee91df034426e48c986ae) (ReplayFast.packedGroup 6 0xc5c109415992d23b044c7408b9bbe31da010c159123214bc29c91ef1e4e004401083bf035a02dc26a80d109fe04241438ba88043056448c852f0a7247bc0088f27049e022c1c28361077e06b41ce8115160e02dc05c84d501a2025432f867310a22a543498d1f1692008248cc1b1035e479474c815906b23c9c2238d5300cd12be188830f03ee12ba48ac61522d524460ad8532921b09e43954909937e43942a880111391241694784fe920306fc0dc88fda0c213d247ccd2d0f52169a279c83516ae20f452192a709e523d63e28ad50cde19cc28f851b0c0217fc0b483e908f6014c03648f1822a35e48f88865100a1d42476cdbb138d23a643b8d4691cb1aec38f48e186ee0aaa46ec967097225a2257c39d095d067610b8b770c220672460c3ff14b6166413388c091b71b0427a46979a2a25a2010c9c10042259a2d1c5a3205e1672079c9bd138e24fc0798a1a895f1a5c2d4419d840241243474027804e0672022c045095d0576013804502b91176022845c8e8b009c3a248d9808a009c57c48d5804e01145a84247808a091a391c027008a1c8a3eec027008a1f72468c045004e389a466c045004e3882465c045004e2eb2028c04500a1122e022848a8747009c1d148c9808a248a462c027008a2ae227dc045004e13ea0fdc04503f5227e022889e90e3009c02288708c3f0114013861e9187009c0228f508837009c022841a850b01140138284918301148524575808a15d2069c045004e034a458c0271ac5040e02281029127009c0228a5e911b009c6e84219808a0862202c0270809133602280270999204e022881290ef009c02288769047009c7144819808a009c96e480b808a009c9404803804e01146524191808a06423f2c027008a3de23ecc045004e487a1a4c045004e0d223ebc027008a36b23bcc0450ef111fe013847e8823009c022841084570114013822a8f3b009c3ce47b3808a009c78847b1808a3bea3d4c0451e691db60138e508e2f01140138daa8ddb009c0228d9a8dd301140138dc68dcb009c0228e488dc7009c58746e1804e01146d746bf804e1afa005c02700151aee01386ba8d6b009c35a46df804e01146fd46b9804e1ae2358c0270d611b76013804513f91b0e01380450dd91b0602280270dd117ae01380450d85175601380450dc501ce013804500e516ee02286c08a9b01143724053808a014a280c0450dc113de02286de89eb011436e4485808a383a239c045148d0ee60228a00850f0a1c3e743b1911a24ba143c88d16f509e68bd8994824304845894139819e4a3c09c425b808a009c3b882c9140e33ac1d88dd31f260ee42428daf00e602943a7825a83fb07f4104895684a7270459089b4845b0d141a681691b7900b632f8d02805712cc60f40298baa2f02013c8e504f200ac0139217101e1cfc4708473045a11cc90b88e1101e1db440687b1050e00b401488d0805b0c7c2f54029805223641438253004e00b427a4473a42e238440687b1005223641438253004e00b44628473064a234427acad11caa2352239d217101e230439f802b004e3012143c8e911a2170c143425384a623a42de825311d20a1e322883d0f5e2f8a129c02911b200ac013802d11c2094c4788473050e16d443a88ed101a203c3d8873f1da2230408888d519862342239c8c504a623c4470802b050e184443a88ed148602c44338cbf1199094e470802b005a004435488dd11da16d459b907a805300a4016825311ba12e42a884f716b21fbc61588d084f323842dc88d084a7004447882530fb2290c015802d0c2216c2129c01111e2156c014802d09e908b676888c0833b0b2c78f415787ca361a096ca9d135904864678669139502464dd893d173a25fa047c3c502aa0d62045c0810106232413b406b80d61ffa036c7bf088101a6034898480d713bc3ea8b5915aa1fbc615899f20f62682034cfd112fd012664f899c802b011400a80271439011e28580d11a8501160458911011e0674693806900d6011c03680450092387446d87f102ae16fc484408f81162444034806b008e01b402280491c3a242413c8252811704b4490808b11f2023c192832911fa23d404889250222008c2dd89148123022c47c812d1242023c19288fd06f208b43c28ad50ce63e2c090408f825a248404588f9011e01b4035806900920114023809115a6044428285b3124a31ac4848bab0d1217e46938bbf1a3634da048c12d124224340118915121224641ff806900d6011c0368045009238742dc808b0122179c51a4275829e019a129c55111b504b60968646833b15442ad8d2682af332c76786111239022e045892100d201ac023806d008a012470e85c50c8a04b60ab883e811701a4035804700da01140248e1d042e1704484808b121a008c48a8b6719c2488448888f50fde039419e819d1201022e0458d270a9a2462045c90900d201ac023806d008a012470e82170116023467088f4811b010c2bf408b91fa094c484806900d6011c0368045009238742e0808b12221ea4926408b8a162424034806b008e01b402280491c3a09d449285c1011602440468ee5086e0fbc20784c70a02312409689010cb211cc3548928811b023404887b30f5e1cfc3f8819d0b2624042a78e1484a72424034806b008e01b402280491c3a1704045808d11ea230c488850504a6))) (q (q (ReplayFast.packedGroup 6 0x133682b85e088bb153c217c6a50d420f14310897281eb2eec41f86cf107a22f48808179080603d43cb42e18c223652159c0b909c509ce4e089bb0f9e41ec3d242438e0e1b0a120c5d103ca2aca11fc23f04e609020fcc5550a9e35ec4d6893b1c2a25f20c0c37b14ce214a0bbc0c50c862722096c7231e35031606289530572016c12189cb0d522714096813f1ae2282c4b4801f06c2079415982c3211e24ec1cf8dc112f904b606289530572016c12189cb0d5204b4342882b030205dc4b480b10dce0bb400f897d064e0e7c49d8ec30f0e1d9c59d41778486272c02d86a9025a1a14415817702c61a0c2fb89ad018a254c15c81f9138a22740f282e106c60dd400f886d12fa10bc3b1833d0eb6377458589fb08b910be12189cb00b61aa40968685105605dc4e281f9018a254c15c86830bee07941708363003e21b44be837502c622743c3881d172a2f9466c86e30c2a271a096c0c512a60ae402d824313961aa40fc89c506c204b42fb8609001a25a40f282e19e1e1e1c40e8380825b0d8406289530572090c4e589c7025a25a4058801f109a4b9c4be412d938a016c12189cb0d522ba44e3836103f203144a982d303ca3414170897d00be10bc5de854f100a04b2217c5df1b510b8615c82c10eaa423c1ce8a08848719b406289530572090c09082e1127610bc6018ba11d8625a41b0839d06b20d5c90582f100f6038a217c0c512a60ae40fc89c50bf21e24665842e85c307e40628953138a17e4170881d057210ba170c2e1138a17e40fc80c512a61d8c78c859b12d2075419389ea85c303144a982b9138a07e44d6899f0bf22efc1ff8f1484872714170824313590b860628953138a228c4b4808d018a254c4e288a312d20ae42fc81f912760b84217cbbf133d0b8615c85f91036209456a86cd257619c4761801f06c20e741ab807b049e1c3a0fcc0c50ef9016e08a80c512a6271402d89ad03f22fac6bf80b10efa25a40f289c7239225f469484cc83f304544e281f912ba272a0fcc0c50efa254c4e281f912fa0b84058896903ca10bc266c93b133e0ae42ec8d6c885f016c4d680c51a510b8608a8bf3003e03144a982b90efa271444e89c70c22321c65f886710d6332c3668e910c6a17f445841f9818a045417a852a80b7045417080c50efa016c4be89c512a6227421786390c7635fc058896903ca2aa47af82b903ca34441bb83751966100422e873d0e762a845098a2903f2230a217c05b018a14ac08a42e19396131440489c504872f2c4cf421f843e2cb202dc243022a016c01a893b018a254c4e2899f07fe344a02dc24312d2267c26280c512a6271402d80e51275090e17089c4829b33bc8bc8a38824f1b5436140c7943e33ba062c0c5135a049c887893b133e271c12189c5193e07043f78711029a26e473680c702290536887850501c244ac50840c7993e1fdc36687ef1846271465b80c70c1e272c0a68e16824f03144d689c5024e272c08886a905c326e408a899f1cda271a093c9c7138a17e41218969018a26b47b5885710b62b543b18c230d9e061463483ef133e271444e8c9f05c224ec0938d3e85c316d41708d2f196e06e40df84f70e450f362828e0d11ae152a121c0c5135a2714192899f0486044456989cb138e0f3464f893b0afe430406e8c4f046e11a42a5818305e50f363f787ed0ec62b545808fe303aa0d8417542439372271c06289ad133e12a41e68325138a227420c8e6d022a1aa44e585f91ea610bc2ae87230486196c266893b0afe037411b8f86899b17e42e581c10d960b8415b8b1d15aa34bc7f1837d09ed090e4e283cd018a26b44cf8e6d022a1aa44e585f90b960c94285864d127601040e086cb05c20ab458e8fe904850f3606289ad133e0c9456889b9138e031c09f89ca818f27147368115083217e47a98fed104d031606289cb138a17e44e38549133d0316062893b042e267c06386a9022a271c4e281bb0952172c1ff889d228218444dc8f4f0a1217ec2f384cd09922ccc31c8cc314962cf2063c0c51276267c4e28f71138e45044dc40c5818e25a452f89cb0162007c4e3899f018a04543088e6b193d03160638969133e19742a78a5f139602c410b86a917ea183c25489c507fe271c2da889d0382327c59a8f4f0fde03142fd876318460f3446085a9040e25f232ec9c70cba1fbc715465d938a16d40638969064a1d8c3e5865d133d297e4cf89c507fe172c2fc8c7d1c89031e06389c51eea267a52dc60f1f7117060cf899e8a57271c30889530b8225f45c4852a949341243484a2d984628b2523c05f07990ace1b189531f9e0aca1e6cf430d420f3435245298a522e02515c0850102160a512c6c30e6e082a0dece9f1d5a06f2298c54f0a6235e250fca4914710f361e68621082528768ac8e8a942333bc05c9223147124ae49584409413183c3088e17022909c6138903c879b2a341e64a078afa13fa500c0dd115619f44fe49ff80ca337a4fec323218509361e0824d10d9270e03d84dc81b719e406d889a8497452412543b192be0ec44b349738b06003c89b86a49297007c1d28ea51bfd25162a7855517be272245cc5cd117124ae3db86dc925324fc4e387f51301104e1e38412924b11bc0334923a49e25ca490cbf9127924760dc887681eb1b0407a86b08e4b19044aa8725143d24661878315070b) (ReplayFast.packedGroup 6 0x12cc262866d1d6a1ffa003c4f90ce20b3c10e8011018a131400389bd134624a46158227064e1fbc1b082ed017220a2003c6e516ee131433882cf0022031433084b300d6089c6158b6706f61fbc3f68899184620a447a8bef000d01ae4ce8671066a0b3c00880c50cc212cc03589a10bf208ca372c4c50cda13e4338821d059e0044062866109660c9411087c718560db46fb87ff00d601a444889a1083e41ec2fc901b004e216488086c289f319c400880c5043a1b94373866109663d8462884f88dcf1984373885720f51b9e25987cb0ea20b0420646e5843a19c400880c512be25b4442896b0da31984259907b0bf216d40be885710b2405c04481cd1846332c88082cd07f2100400586b511a61efc36e8557088220c2365c96d0d0b2d9c4b145d1926a2f2c49e406b898a19b403542338ce200440628661096619bc418885710a2216c1f487cb0f1e1b3c26584c90a3e389404f84510325089e6318c2a843b08743388233059e0044062866106c20a6c8d4910510da0504771878f10a241ea10ec6710022031411982cf043a1984259821b10a21e3c28d885b0d9e215c3e584c906da05e41f286850f6a1be210ec6710022031411982cf09660b4c10e801f0782089c18780e90cc212cc10d8c6510ae214442d87630f962d64611878f0d9e1bcc2648a2923b63d3428d851f06da05e41f289bd13762dd40c481850431089e190831f044d13e63308fc71a6d08ce33884f90d7e004406284b3098a1b2c11985d116322e1a119c31f0cb619c400880c509660a6c10d88570f96132c05c913b0466456453246cb89f21afc2ef8b3f044d13e635f84f925ce089e3388011018a13142e886710022031425984c5170e089c3e885f90d9a441413544f98ce21b2c32886bf0082193400880c50cc212cc262866d09f20f041e391e3213a215c42d830b0f961b3c5c384cb147e02e454180b689f31b2c3288671061e0c3408984f90422426c00746cb977a19c2113c6710022031433084b3098a2e1c3e582268d7f14244f98ee91c251a16259885710a2216c3e5878f0d9e132c28f8bf91c4a027c06546718cda19c433684c510120454011892713421f9c59e89ce8ce30454262885b0d9e008c1b98b711855197604f8167029110364bb8a3512fd0fc60a58b0d0db9001e2598aa115aa1f1445b84c90ce60fc40b7850109ea1ae420680068bcf179c4d1889103820e7c164866905ea12cc28a811f0ea6328c3b287850fda2abc104820706020f6c6fb836d01d60d941b386e48bcf0b2433484b3193e1b3c3a945e1991a355448d45d1925e258c4b28e4712d505ee334833519e205ec4b1896518120dbc4b5417b8cd20cd4678817b079b24d449b893d18aa0dba0bdc363066a33c40bd899b22fe10ca0bdc4b3154d02562008be080b70f3404a89d3134e05ec02d45378ad616bc36e4529946a26d20bdc0950045016e02d89b502f614a209dc449001d02665fe8dd2812b025404c83cd1226177c4854095813204ec1e689130a0a1fe404a4099879a27841b989d9079a3bc428280990a6e177c63045378a0a1fe204cc3cd13b23bc4282813b0952274c4f080c70a6e23cc207883b101a1b3c2c6854f013104ee09d83cd0d56443a216ce1313e6153c20792750d1d04ee09d85d11b8104ee09d895b130a276410083cd13c2274c4b88f25085a269a2ecc09f0a3d17461e686aa8a53336c61544cd971a2c2403c4127901a203c3e0873f0d9a21245ca8126879b27644d384cd095200440628dcd079a270425c8528879b0044266814d136a32845a58d6e829b14140a683cd08d2038403d84de879b004420483cc8a5337ac29489c0899b269c00880c5115a276426689b5096617444e98d6f16f206ee0dd8aa10bf61fb446c45d193b2269c00880c5099a26d425984a9134e16fc4e98d6f17322de40dd87cd0bf6332c3fe85e6899b13342e5c0d10c2d13364d389d90022031455289c088ef162c1f043dd8c4e1652167c4cd1af2097c22e82b9018a19842a78dcf0bf21734337885910ba332c3668d1719b2183c353839d1d6d097e2668dcf0a56085c26680c50cc2097c5b685f90b6a28141bc885710b2214469087631846332c6348b0101fe11dc0ef85570d861b7423f82cf0da214ac51285ac859f19841f186b5058e1caa12fc52b099a031412f81d502f90a6e1b08369003e0f0443691a115cd097e26680c50aa20b4c2958217099a03143308d790cda153c2ab855304e617e42da817d10ae216442887631846332c3b7878f122a1b0c39887a304be347c5e1913b06c205fc14d81e9001207345e381cb07ba183c29d85ab09ce0b3a1eed0930d4e007c1ce8344853719b412a886125560e6212fc4cd018a154c2ab8d790bf214ac2da866d04e6216466589150d861cc442e86cd10ae308c3b3876302fa085c2a785cb0c1e1a9c1ce829b06f6097c31b858b07b90a6e422829a8b9716a4430902e8a9321dc1f0452b89c626f222ec4e312a110be35f8e2e848f138c33687cf09c626f444c842f003e0da4331852b08ba19b42a780110d4a291c062839d1b42347c3af8bd916da42e428b8246885f10bc266c011099910be2a7842e8a5717e44dd84e38ab6154408a8011018910be2178d7888bb1174266c1150ab619b43e7445d88ba007c00880c50aa216cc2a7899d09522f7426685f91b9d)) (q (ReplayFast.packedGroup 6 0x34b40f58d0b0b320f9c2014285818a272404f8361139a16f44f6883d1996245442086cd107e1b3c58b8a43106e2c74351867d0d4e271404d854f0b32166c46983ef050a26b471984e105820b64068893b03822f34092819705650a16712880a80771f344cf80c51392027c4c789cd113a170c323883d106a20fc66587af14261b3c01d83750952165414283d307ae0f042f2897d11b22f9c22c89ee850b12a42c685950a9e0f5c69885e4807703144e4864710821b3441f86cf107a1ebc66585c30fce0a142518459145e32742c68439086206e420c84810ae21fa436d85eb00760abc1ec82951e351f9e06289c90c8e20fc3678607837e3e62142c0c51392191c42086cd107a332c41b8b270b86027c44e84a9050a025c15b826704c6063462986150c260aca142c4a90c8e2104366883f0d9e20f45218ccb0a9a13dc40884ed0c0e0a1473e8c348fa30b1c35c47cd818a335c4e447b586b20d5c0aa8251122d134e2f9848f091a134c1ae47ad9e1a424c1288a408efb03144e48afd13711d563568d70893f127c3098630836f06dc07781248e33065c0cd8e30846b0e2418b82348627267c06289c91c1222744e388ed1a1e170c20c8719097a03a42d681f7090a0c4c18b89528e9b254c74689c68e7703144e4867f16c9176e15484f38362125400740eb9ba63f6407583b884eb09441278155001e111413a43f789e619221f8c0c51392176c4cf434381ee1ea2153c0c518ce2722147cbc705960bfa0c4d1a106bd05ae153888f0297468418a409f8caa20fc367814b013e1cea06dce2501b5052e062882d1391027e04f83d50caa0cd45f989cd073a20fc367883d1996267c25486350c1e4164353409f8caa20dc5938b8b05860d8c16f88410d9a1dc458e842707b60f6415889c502d60d8c16180c5139222740ef85c9051e39cc1a18189013e052c38e871f149a1ae42dd88c907ee1662147c0c51392172444e874f0e8e1534464859907fa267a0cac36305861e1c3c2875b0ee20b7c1a28e93051e065404f816707e11cfe31a863304ce115c27b473b8b2a12a44cf466b85620aca32ac0c51b89124e06289c9156e19b42498beb1d8d124e06289c90c8e20dc55086890caa18e43378603092519563448d97092517364ed8011138d124e4e2801113a910fe21f866a881b191c41a865f0d661eb446d43bb90ae21443b38a950d263dfa1b8c5391a710ace03983ba84ef16b46558a24808f011c4bf42338c86425441b40db8dc6164a023c02d130627c441a8b57107e00444be8977130200744bd819f0a0e24c2016c981008e252401682331261011e02389850e7625fa023c047005a24c40888d1f01b618e46258011130e39648f840db805a24c4023811112f6347c0e0858f0fde2d64641404792f2008c4be802d126225dc676840c805b036c023802d12fe25dc4c0873b130a1aa408889871cda25ea016c5df008e142c016865a81b7011c2858655221e177a023c979008e25fc06d86590a1225dc68f897b181a260206dc979000e26143548977130e2604011897d14c23462023c979000e261402386a9065225dc2ef8370808f008c194898714c21df44bb402d86522524193895f008e261401688a312fd011e023850b1ad2261c3aa850b0caa0c9c4af8329129235a44bf80db12fa17340f2827706c219f439f849310ca1d6c6a782b305c91cfe28586550cfa0ca44a485cd064e257c0f28d69130e38341f78d4f10ca1cfa13bc50b1ad2261c53083270652252434388ab03e61ed43a6801f049e092c13b47b592fa0ca44a4897b103e25da06dc50b01b51e9628588ee8efb261c61587f1199635143aac61113010dc625486550a1614244bc897b004625f41b8897e8e9b14244fc8d6912be379c4c3473f92fa1a24674473b92ee001c4bc866d13022ea4008897d20f6215c42d8b590d9e007464f897b0b9624c2379cb0d0cb91bc63a6847e8dcf08241d382fe8da32104366883514260ea40c583da8b8b27b442086cd107a290c41b8b270b7a1fec16e82c513c6082c2d444ed8c521c8c0c6c3d9031a0f82056c835152a0eac5828b5f107a290c2e292130da23a3405686c3059a1c1c95384ed01f91b462e2820125361912338c9650e2a26aa2e8c4a917a116be00889c7136216bc29587c68b5f26c400389d90d523dc428485df1ad1161e3118a4089f320fc3678835152a3802113c5b7012e0cb45ea42218cbe14dc37d8f8b10b61b3c42b875b06f2088400282c505be2fe406642219f1621443c7865f0d260ebc2d783790a6e1b0c586847f0a3e19745e482c702910876011893712f232347ce413b801e161c27f90511dfa137426f86f107d504e609d85f480d30274180403392ce26ec4518950800f08743388011018a001c4d0822712ed001e25480070ce20044062821d09f200cc19280690a1208842ca81b50271089e3308bcb044d01a633084b30cda17440348221193e2684113c9a311221b42019c0070ce213e410e8011018a1984259866d0bbe27e42e880690382369400f807d06c219cc019885d0d9a09aa019c6610ce6216466584b310ae1f2c37382270bf22174366866d07c2463431586d100651b9e00d8017099d089e2fc88b919b2089a372c4411fb508ce6708976844f2524368895680d71ae46d940078ce2004406284f9059e001c00f82d30cc2) (ReplayFast.packedGroup 6 0x7e212dcc1f18ea07e625b86e082ef03144e481b712fa00a45c4889d139605dc4d68647173e124c41a8673152a0dec0fc8b5e82ef03144e48029036e2e243be897d023a07ac4c790c7218211a41c3817312a60fc40bb873b0ac202b605689c683f338f43ec41b785ea04741698029018a27244e2825b0c8e20dc41e883515aa290c54a8b57199a06dc26281f90d260e7438a8313137106de0db89ca84b7271418c81eb131e0e241768c8f017226b412d8837154238b212dc0c504b627220dbc1b70ce5096e5dd89c684af003406c8a8483d700a406289c90c8e20d454a849d05c232fa04bcb050592096c00286e080b34a3c5b540298052271201dc0c51392175c32588410d9a20fc367883d1996070406289c9113a2c546fe839d0746164c52d8f1a805303144e480291276191c2e0883e805303144e4802912d207ac02c80970c8631bc41b883d1082272c66586cd0076263c1c482570646254c44e82b917ca33646c983e1031a0a541ce81bf02b21b8c12281e30e41095e06289c9174e0baa052c319078221b48d0830e807703144e4803b135a07ac02c80970c8620dc58e8771106a284c42086cd014a25f4014896917aa075489a80b9154231d44e689c7005225a418c803b135a03144e480970c8620f452188371b961f6c4dc826502163a2a052c2c9073e01e41ed83d9068e0d1414781bf014a095c1414097818a17244e44059818a27242e485fb139a00ec4d681eb018a27243218837107e1b3c42086cd050a201414484b5096212dc31e883514261dc408e802912d2227402c83db012e06e44808501068e1c1c4c780fd060225f41e0871480b320d4509811d018a272444e839d0e2a25f436885fd0a021c1c35c80fd0606072402c899e851306fc3a04285807603144e489ad0c862104366883f0d9e20d45ab883d148620dc55081eb005225a44e6889d0fb60a144be888b05960a9c1d385fd051206fc7128cbb0b2a0fe435a879c854f0f6c04b81bf0513230c65d4285818a27246cb889d0632271c14289b91f5e1c540fb839d082629dc1ed83d9012e11c40dc81bf0512236a142c9c7018a27246cb889d14de0a14153839d061e0c3407481f71c62296c53b42a787b2025c7d984f50d82238c1448a76850b06e438c83da84cb20147d7810b03ee084485f823593ea140a0f5c03b135a03144e48647106e2c7411a81eb133e17ec5c24235906e2a844d6816f1c5907ae01d89ad018a272432388370052047444e8cf715422c7426484d1096e032c37f85bb04ca09a42cf41b7823a03144e489ad113a191c1bd837d106e2a8456a866f0c06140437e8cf70992497c268403b80760a9c4e5417381ba442a01dc0c5139227340148969105a27c441b883f10822c7458b86cf0d9a00ec4be8123131e05cc18b81eb1276070411a82eb22760d840db887b07b508d606289c9105a07540f7859d11560fbc70d41eb9b0203740ea81ef0b3a22ac5d74173818a272444e895302e624ec06e831910e505ce0e08b151bfa0e8c2ca412387123c344368123241607840478d06824708d436b403b818a27244e6802912d227c441f8b1700760b2c16482cd131e05cc1ce82f9036e07845a781d51156048c82041b7817203745e2417392d20e2417a80c5139227c442086cd107e2c5c41b8b1d105a22740b990410b32075419681e1188a02e406e8217127607a40e0812b0e5a1ccc35886d907e600fa0b9c389018a27244f888410d9a20f45218ccb113a17dc2fe8777138e22ac04780d7049e1a640b9891703de11c44668952807703144e4802912d227c441a8a13105a227401d85f7036e263c3bb89c71156093c7348173073a07bc5198952836f27c441b87db10821b3441f86cf106a284c3b88b1d073e33f403c80a9036e16741f381eb17e20f7a0f5c5fb0bfa06fc48088c9069a073c35841b793e220d4509807901d20e7c41b877103aa01ec1788e05016d00ee06289c9005225a44f888370fb62104366883f0d9e20d4509883d19962c7441684c5113a3e84820859903aa0f9c01d898f073e01e4196828f01521ac4005872d0f2e1c9c0f484e9219204960bc8402807703144e489f1107e2c5c41e8a43199613140f080b901ba24ec0e081b7253e049405484c30dba234c4e34029938e03144e4809f131e273444e803b0b7a27b441b883d106a20fc4208b271996284c36786cd122a00a41ce83c3078a0f04470891712fa11c41608b97084e07ac4e287db163a16641f3828483d727b441a80a90e5500a64e680c513921f344e585bd007627b441e8ccb122a20fc3678a43106e2c7444e802903d60dd41bb89c50b32166c46982d50fb60f9c04d82858b36077c2cc88d110161ac400586dd0e4e13d42ae817883d707ac06289c9013e263c2de89ed107a332c48a88410d9a20d45ab889d050a18f416282c7058225f484987ad0a9e26e427784f10f5206e40cb83da850b03144e489ed106e2c9c58e85bd1dc20b6414289ad0182202c4e24285818a272404f898f050a38cc65689c485b3027c4c781631a16226c4d682af8d0e0a1623e835683d7027c4c786210f6900a64e680c51392027c4c787cd139616f401d89ed107a332c48a88410d9a290c41b8b27163a22741b0907f089a0a143078cf317ca00a43188633030e128415b88770dba1b0c470872f0f321cdc15985c50582))))) (q (q (q (ReplayFast.packedGroup 6 0x8f60b5805b000e26ac011800510b61b3c0c4cf9b133505ae11e816b016204cc011800503120e741e08295022a35e40c7870901d20aac74541898162008c70b81151af20a9c0c482ab061906260998023042609440c4830f05570c843088ce6854f00140c7866514361a3c0748865061e0c545ac832103ee4a943dd8ce682d708f4099860f02d6084c14a83150bde062214ac13316ee008c4028005073a0f0408a8d790d2a063c432886716b2332c95291831c9a14320b5c3bd02d5063e4dd89ab031e2672149c4b30aaa2cf44b18ffb126909062f4814f06b908f611e80b1026603940118289143a19448ac868315d20e3452780e7016e0d441a983151a9217d211ec023047a090433c8055105617a479442419c461944144423d943a04ce18f8eb3048202c40128e23052a19340998c1b00820a1483c868700c208f448f4285871621e448f4133848200940ac80231af2388c14a864d050a04540588eb3063e143c1498133213a0c2c73482bd123d0a56120802502b20a140118115051235e414980e9000a1f1c3328b3d0c22286c4ce4293800a199418f8bdb061e07dc1ce90ff10ca2d649528b690f8d0a268ac90cf22b50a164d88241004a0c7c0118005022a199464686111c461a3c432886710d6308c66586cd050a196c4d785b313361bac2578bc1196e07dc2fb89ab061a1a1c085839d06c2121a142cc8d1362184400286650d1e21a4367864d050a306c5f44285991a26c430880050cca1a3c4328b5904cb20148c142218cc20de45b08c7b18ca214430d81bf152a0882120c05b000e26bc2fc8023000a1984337885716b2308c171805b000e26bc4d885b5063e0f0418780e913623ef40fb8eb3004600142d4860f212629047a689aa83d70b0c0a2875125b5066645085b501fd063600b801905c905de2d98657063e2dda0acc6a91c45031643b83e117720dd446d409f803e265201dc11513bd00164e28005133d0026470868b1c490016002812d0012272c01d89690caa20dc55080c5013e263c51b8755135904b64e280c5139217243448009007625a432a88410d9a20fc367883d1486027c002889d0f261e544e3812d11920ddc47081bf13c60f84276862d0b4e1ec42c8412d938e03144e48005007625a40048655138a1a2404f8795107e1b3c41e8ccb220200a436e8187037233cc2c7803b12d2195441a8a13013e263c2a781990336424c5cb897c824707947c4824105ba05bc4644117857216f44f183e1031a06fc371812c807703144e4803b135a001431c8647106e2a84264803b135a33dc4e240ad8c723cca01dc07b0012272c00280c500761ab4174403b8012272c05688ab000a18ec06289c90076263c0f08b4f024607bc1ce874d12f900ee00489cb015a150400688ab02ee26e432a88351426056449d803b022e254c963897c82b303144e480ad0012272c32a883f0d9e315c41e8ae3199620b434488ab04aa150400689c5113a27f44a98159133e0ff461587fd2192156446c8597036f38ec30f41598012272c0568541001a03144e4882d02b227120bbc0c5139200244e580ad105a150400689c50caa20fc36786f7127643041f781599516075417840ad8012272c06289c902b226e4863893b0382191c41b8841163a1b3403d84e107de2714056899f00821a1c2e783610b321ef41f089c70bba0ab431482b9151e254a0acc07b018a272427083ef133e19544168a7f138d02b64e280c5139217dc32a882d147900264e38005119e19b45f58639018a272444e80ad0c1e33cc35783c50b7a27b43528837107a20d441f88410a9e161c6a88ad51996290c5ab86cf0d9a26e41b0867710c2278c00440ad938e00143368beb119e18ec06289c9113a1abc4f68d1d0d461a8441a883f108226e41ce83c10a9e284c36786cd18ae163c2c6902d12fa06fc37386e281531abc68e40298b7a184c81940098b1a13bc23a88d4800b00a432a883d1486271c4e28875018a27244e38029164a03144e489c7138a16dc01480ad12d2195441a8a95199a484c7c886dd106e156c0548005001229ec56784c2815300a42ad86891af203144e489c7138a16dc05689690caa20d454a8ccd24263e4436187370dba1b0442086cd142620f45218837164e2c7444e815902ee238434884f50b4a1c5c1058d4105822e5c95380a90dc105de0fb80ad0caa20d454a80c50052271c9098f91199a0e745c483ab144a0c541868217165105662db9073044e079c163868d15161ad41f185a6815b03144e48abf015a24ec0e080c5139200a444e8a9502ee0eb40ac89cb0c8e20dc41f884115aa1b3c3668181034f06dc2c74159952a05dc1ce80ad03d6263c579826500ba0e740f5898f15e60b4c0ac838900522e2405681a7062a0c5c141c29f042509960bb839d03d6263c57982d302b20e240148b89015a069c18b826524160782132c38901c6341c0418d5102263f0a0d3c2ed061e038c0d38d0682ef00a4056893b02ee1a420dbc7d9145e22ea0bbc1c1018a2724323883f10821b3c3668cd0815b07ac4c782d3005203144e4811d036e25f45c48177071209940b989c512a63bbc41a8a95199a02b2132c0c5139200a44d68647106a210454a8a130d9a33345a48691160a07e460f80a184ca1be403480cb02de0aaa034c0a100d1099638186c11b220a4c18241f98c7a) (q (ReplayFast.packedGroup 6 0x310205ac055049e02d40f98cee816b01546a6838b049e0194123854a804301541258359020204644e184db0812356402a805d02021e9405a8119018e10ac26e917901aa136c2048465049617cc01082511c2e16040e384970366194a08cc05502021e941258359016a017493b85f300420014128802d0a0a010408c80b11c2e35c443c81f5022a14c43288665047247c434b886510d20b043a886cf02d5046602a824b023209ec05b41198a0a016c1678055016a0084002805d02021e940748119035e1a9c08a805b0cc20174016822116bd040602a824b06b20d8405a8021000a094412781831156019c02d8661049a194c13f80b7043e03a40808589059e1a9c08a81c50ce50a1625c92eb09e109fe05a8055049e22ac125827a849b015405a824f1156092c1ac818300ce0174041824d04f701ec558424d849a02da125c0b500ba015493b85f300420014128824f005a053c059835302aa019c387800f043e07d413d88ab08d2119c02d82cf09be198428580410856092a13dc05500ba02cc05a824f029e019c10f83530e1e07d41288155001e49dc2f985e90042001401687a509ba1a1c270805b08ca0b3c020842b0cc2092e24b85810d46194415e823900660bf425c849119050086128824f004248bc837800f091e244205ac055016a091e0ad835e816b015405a81f381660d7a05ac247016a056623684610be902d602a824706b601540338e690a96091a02ac05d00aa0d540d4815b0166053c0ac824703e6092c44d8541016a19d20f9c05506aa02cc02e81a902b2091c0a7815b03e6152c222846b0be9091e8a984e083e7017402a835502b602cc0a781a902b2016c1a8802d026604540f985f50bee11ac033827b05e22ec45b88c1483e7112c443846109c104ee08a8bb10f9e0b0479c4133878a0f0c3294055826601541ce805d03e617cc1ae8247050a04ec6ac83c50896123c13f428586c2001402e802d1ae2092c83f867d022a117c3d2866521fe138443280b907621d6c487424783e617cc1ae82471ae241fc33e845f1c19091e28281f30be60d740998055027635641e18a41206e13f20f9c13300aa0e7402e81f3078a092c123869d04ff001402d8661005a09fc05c917901a201dc52c896716da2374600892e84ff001402d8661005a02dc07486170232142c69f83ef107225b415d896a848f01540f9824b078a09fc099805d1a3a091c05b824d0232142c141c4091a7d091e02d8247000a198401680b900ee25b44b387df12c507ce13f805d016a04ec72f88ab03e6003c0d6913101aa226c83c834f0be907ce15083eb112e17d209dc05d016a04cc02a839d00b607cc1418505160e04ea141c005022a199416783bb16c20ec20f9c05d01a21e9405b89ff035a07cc327427f80ba05641e28a8c849b087c08c850b11661e9210fc505153d04ce02e807b016e06b40998159043e093c1a7870e843f0d742fa846b070d05666798ffe826717cc1ae838708c2117c2704055804200441ce805d016a0f3c7ff80550a5e1e94010805d018e160a02ac011022a0dc402d865f20de0fac1b080550ce635d44288527152a1a4c167850522dd0176099805d0022008408a84070a7241bc0ad805b049e1aac793888f0cbe0d746e0839d001e0d845bd8ae11be21f3a02ec005049a016c02e83c102b20c7c18780e922b246848fe82cf10da0d84330867310ae087c42d424d80ba092c099415980ba04cc0ac824b8d5235c20acc15900ba0f044ff824b03e63c1457391a117ed092e1e08f0d10da4684141831483e7060c1cd4159826601740ac83c10f4a4b9c6128cef09c215ec20482131ab2093202ec29500b6001408a8665026607cc282850b1af235c402e867d1156093c734835d073a050487f886310d21f14367851f02d712e4597405d82660a5402d805d20f21a1c06a833e80bb04cc0f98505052a016c2158d710c9a194428580410b0235e408a907f04963a2c074805d006245e40b5888f001e1384307844508ca125a125c0b11d660a120f9c13303e60a5402d8005022a199413f84dd01a2092a13fc54108121d0a125c133063e196c2d98eb30222137426d80d522f241e47308bdb06c20e741a781f721fe454c432860f184616a44de8df1127d07ce14a805b026602c400281150cca07cc2ef879b04960a2445584dd01723a5c06a9179111e41e47308361073a43fc432886910d61d6c36786cd147e09ac60389511be224b2125c38b0c16093c13f824b057d0a6e4a887fd13390a563368005022a19940998b710d56370461881c1052a2ecc2c787ef0fda1fac5ac8ad5152a21fc5b090ff01d22d345d84295826619b435585051c3e1fe42ef423d86a202da110c86510d2087e5ac86cf1e9a2cba0e2c85710b62d64367887f165d05ae0028665105e286c4dd81c512a104ce011833502d6016c003823d022a087c099822112c904ce14a81330636334c745422180b6001c4d88903112a08840024295864208f40b5805b0046087c00389ab0266001474580e900b6001c4d881150cc20bea10fc16b00b604cc0038023000a198410f82a712c9087e0b5823d0266008c10f805a847b05ac02d800700460014330813307820a5442e86cd047a139415389650ce20a6c8c742a7800e253c45189ae847b008c0b5805b047a0a5600380050cc22d84339829b12c9) (ReplayFast.packedGroup 6 0x2bac0028555006a00b46ae886510c6219c5ac8c230f8a332c09e818b023227e42d98a0d097e13042598c7318ba320444a861101ae34b46538dc90dbe002c03685208317443c5008c4e82330464002413d822a2bac0028555064e016c63580070a12142c132403595d6001401a813d0233201408a85550042007c3338dd9031e21945ac9183254a39343e3408da5ce00845bf8119003e0454333808d21fe008c43288691af21d9c3678c2b22a9062602d80070042007c8bf8d9c830704442828c6a82d739ec24e414f804229d205ac0b51bc5031e063852b12ae268c49f8b43139d031e0638951133a338449c40c7802204b425c8021003e19a45528c18816302c436380c70d520532058c0e5026602c209dc021195d04ce3548bbc818f177c70f40398086268c25480c7026604ec4b681a30072205c49f413b92ae008400f83631bfa46343b4893e826700843c3875b21b600e619e8711018e268c4ab804303460c6c49f856d038200e466a40c79346255c5bb8021003e19048de80c70076177c4e781330f0e1e143c4875b15aa332c42a92bb0a1a27e402d860f127e34d45fa41338572008400f8de11d8625b44fc893e818f255c0168021003e46f415c80c71bc63b0c4b6893f0233177c4fc40c78042007c33382c90f0623ac54a80231236001205ac611234d017617a80c7133a16fc05a89511132008400f8011025a19a44dd805d221e1aa402d82730bf2022442c877502320ff466581450286184c43b8bbe80bb26ec010801f073e2674008893900ba016c3548a0b01c30d84219405d859e17e402e40c78a0a172c063861709b201ec07041278a0a2b447b88325024e44ac07041278a0a137466e80c6823314ec02d40b5842e0bd4010801f016a325c6d08361020f1aa450540b58bbe2b4c2e5861700f60caa058c05b000e342203ec2c111190176002909500ab1fb4012c58d0b1e12a446f4021804a016c0038021136201741b080550042009402d80070162008c00289af02fa075417590ef064e01f202ec02500b6001c010805d135e26c40168023000a198433988591996215c61185f911a61d8c634817d0b6a035c44a80b505960b3408383a905ee1b0c2d683e3004d041e339885d0d9a317c19681b9037e03f627d86dc816b00840118005004a016c33080070ce6216c36788591996215c61187670162139444a805d005a1b9c05a89af0bf216d43a888d3097e130436183b90e0e1e8c2d683030846327c07e40558042009402d800700aa02c4272889500460014330805d005a25941608b6106f201dc42b885110b621743b38c230f1e1b3c36689b10dce02d4073839d020e153c2a986a70d86183c3d181190ea212fc37883b91a5a16c42df84e682330b0433084c10ea1041e08384c10bb1041e08c8107171e070425384a10189041e08380cc823306fc0b3859107c2147c250862b0c5e12fc1dc85a8820f1be41b686c081cf259421a88e100d22f3406680c19b6203f205ac18b0752317a058c02500b6001c0108023000a198402e802d100a02c45a08964816300840118005004a016c33080b106c219cc42d86cf000e02ce0c489aa81630084012805b000e008c40282cf00ba00b44d58c0101610156012805b000e008401180050cc201740168115191a2d7c4318ad50ce62d841b0896500aa26ac1c980b187a224da02ac02500b6001c0108023000a198402e802d022a32345af886315aa21a4367805b000e19845b089650d5630fc49b8c9f133500960108023000a015405a81150cca017401680b3016203040738687004a47c44328767000a199450182c10ea212cc3628c8081cf03040108023000a015405a81150cca01740588361071a041c07391f0820f4a3c08340e790c61f144328023000a199402e80e702823b8c10e8964820f142486840e78ece039c05b80e900460014332805d005a0eac54b8107086902d63548d1d016a161c35240c18c82153c06081190075030601080230aaa001202ac1270042008c058800500ba01540128e230d52045433291f100462014002805d005a21a43678d670569015609380b100420174016805501e60304093802100462014002805d005a359c08a40c180aa02c44b64055824e008401180b30162001402e805512ca1a144b34055805a0b0402a86a90d062ba41b0844d0181049e01080230a9e35e408ccbf50d5202d435240c1805a0b0440280550d5203044d78133129d030601682c1100a00145bb8055005a0b0408c88a1137625548be82011c96212c060839d07520e9c6268a5108421ea40938ebc823300b408c82c1026625446388e4b01a61d943c287d510361b9c73285630d8221dc46483808267294c64241198036006492d40f3936226f44b685af146224fa05ac621026502ce44b82411135015600281150cca23c2010c0b50042183c02a8119029e056c0aa85ef19e60d5c0598361022a35e4079854118f6016a079d07f0a9502ce010811902aa33cc08a80b500ba00b43d280b301620a1a059c7a5023202cc26e8041016a056c010815519e635e427083ef000a045433280550bde0d5c02e860f005a41a409d8d710ca219342b280f3053221940ce8ff316662544662894c827704541d5813a8233008402a8c40820326ec7cd89a0816b008402a80b5029e310205ac02100aa02d4033821f0166))) (q (ReplayFast.packedGroup 6 0xc7c08c40b581120c7c019800b0042007c08a81830cce25940118611000a17c449b8509085a26ba044c00b0042007c044806e810f00cc0058021003e266c282808700b6198c8d480b5063e31ac4b188911342004409682c31cea2814690817d0bf204bc403881b10a2077c0f388d308fe1dbc36f8482816b002c043802100b643e4044c0b10065021e0198111023e04cc019c0330046021c4d58d8d133626c401187df0009021e01980890042007c043852b0b5e045442f8bd0810f00cc01180050042007c3348805010e0b0c05a899d06de26ea05ac00700b600cc011800501120c84010801f0cd2201404382c3001619042718b6719c602d401d86a90cae04ec2d988910bee268446287290fda28ec8808c57203a061437140b596ce19a424e8e4d0e8902260198023100a021c010801f016a02244d540b58042007c04383630066008c0028669100a0b0c27180b5112a26c449b89af038203b431f87290ea216d43668a3b14861fbc4f1818501b502d601980870042007c01180050cd220141618ffb079902261618d9f1271021e005803312ca021c008812d0d96259a043c00b16da00cc4b28021003e045424e886516b205c44b640338016021c019896716da258c2df84a900aa045472d8a2d06110156005896716da00443ef812c8067008400f82c3010e00cc02a910f1ec616cc04481150d5633040028d7b093a2194433876316b2308c6658199016a00748d28f38816b18444ce89bb0a4a29746e4814502861f72044c03300aa3d8c2d9910f010e0c7c17a800b0042007c008812d0d5219a402d82cf1cea324c3f6881b10ae04043b190fb01fe17e4044899d177e127c1fe84a9006a164202ac021003e0b0c0438033063e010405a8011025a015432b85b3018e02ec49c8899165e26744dd836303821fbc3f687f70eb6308c56a86cd1de60b741398ea308b60f840ea81df073a0e841568239141221c40fb85aa817719a416184b9020e24d444889a101e203b40de836323ea17ec2fe88c901761f6c60884f70d62201c21082050db9041e25c8669003a1f0465840f1897219a41618935112226840e080ed037a0d8c6588ed30ea2304436781790f0e10842a440c78a9e291a05ac0870066002c010801f022a03c433380b5000a14e406387c9021d031e010801f0cce24d44ce91a51c6d02d6010801f022a199c2aa810f0be224d202ac021003e1aa402d82cf1cea0152043c00b12da008400f82c30066002c32080c7114a14ac4de89a3127e12ac0838363095207043f787f10fee00ec2e680870eb62ccc66586cd016a12e40de90f3139e05dc1ce8c4d05ba2f046e48597199e224a083c021003e199c4de893f233e38da063c021003e443c29589a3095202d45e88114816b008400f86a91bb6016a019c00b0042007c05a8dc1023e004409686a900b600cc4b68957118e273a019c05b059e002c010801f0cd200cc010801f15ca215c33484b90fbe031c1618750818f002c4b140b5801600840639023016a002c063892f0382251c271878d0572008400f8ba106c20da4083805a818f02d4271800b018e008400f8115093a37bc4a540b58016008400f8641137a259c4a880b5018e00ea0a7c00b00dd03c608a800b0042016c8d4801f0cc61fe428282cf029e22144b6892f12c6259c49183a503822d7420c886310d2285c31e84bd0ba62b543b886cf01e23b1412e83471c0e23f20a7c02102d6007a08fc00b029d03f60c1802481df0044096406d8966008400f802d059219a43a887e30fde146c28f858d0b1e0db42278145034a1ca46da8a4307f2035c495400b801601b40118021003e0014334811f005a0b241e680ef005a00842f3801e81df01b40058023023e0624010801f005a0b2400286690c8226c444a8937133647648bf81c10b7e178401d86a90866327c1b0836506ce1fbc3f887eb135e1a0c3b1876719961cac2fb80791aee1b9c260849f178e166407780fc827b155408a411f8636008400f806d00460014334800b004a0464354805b000e478c49b91d91eb5046632c8bbd0a1d00960118005022a1554010801f0cd20092036c06d00f6185a036c06d001604fc3548021003e04543338119004b376401288688233153c6bd914d00f63f52087c6111bb221944348a2d0d9e2cba036c08d0a0a01b2046c07b09be44ac26e406d8016016c1678021003e198c8f1885b004b1b3c012400b80420c9c005806d0afe30dc28580dd1d0e1aa4021823705e6441c087406d8042007c0058011025a19a403686a9187e2014536808d0a9e138c6e78a47133a0ffc3af8db4811b002c03686a9064e195c2d98c3f002220143ac8021003e04b433485af031e1f7c44889a1023232a4210841f027a023470b8cf310de00b408f82c9100e0a1423986ea827b22443548021003e00440968669148e1a84016811f19e60b244038187050a035c07b88f8811b28ac0d8869f011a003a08cc00b0d521d6461f83270042183c5048bdd0e6a28ac4b9808d8796123c12b80650c1240f2036c021003e0044096866900b6001c4d8889513360da4572885710b2214442d876316b2332c3b786cf003a26ac4fc85b323b226bc5808d211dba17e40448d2f0c1e184c5df83f3006a16442a785570d4e1b7443b839d0e92050c7398348806b06fc48e400b8042007c08a8667011a) (q (ReplayFast.packedGroup 6 0x4845f58031078200ca018c023000a19842fb898500622fac019c007072900c60038023000a19844ee876b13a604845f5867f0c760e741e183c5001e11c43229041004a20f441a81c91996284c7d083010066270407c803100e6187c39c8cf5041900ce003812101522faa018c00713ba22b44d385b70c76192441b8835163a284c83883f31005009631d8a1480470044473815b0022239c011803106b20d741278093006e00cc0124037836206b429a9239016d00ce0038011006500c60038011006200ce32f81088063001c00889dd0046239c31c8031070e111c8238911136a14d40128c1f035e3902018c0230022239c019888f006202dc0bf8ab104fa0d3c1df8138806300444738023111e00c4007802519fd00ce4b880111bae2614016800713ba02dc0748c88805b001c4b889dd06c218ec05c876b1dc1008e2f68535000e0044473802d0c1e18e42a78495122241bc2ed835f06b209441b08c270f02162405b80b90046197c60f89b6805b3c9c15484f30a69009600888e702b6001c31c89dd004a112457085351382153c6058943005a02dc0748ac0805b03440114025800e026c00888e70c762774456800f0502094444783eb02b226141b0838712e2191c56189d90a8e27944e981df0da22a4443889a68047001c4da80ad13b90086860846902e63e34862838720c5007e003810880170b247978078800f008c019802d0c8200dc01d800b003e0474037805b000e26ac02e89bc803f002c0118021003e00cc02a8363005a0e7c49c8bcd0f161b3c024400b804200cc0128641006e00ec008812d0972002c678806d0ea1009632080370076008402a801f06c60044096800b004600cc42b907700b61aa414b89730e6a183c016839f0f0e3a8c03784b907b20ac403687731d26051c22d8cf1004a24f443e820f0b6a1f6c40388f8804b190401b803b0042015400f8363002204b400580230066215c83b805b0d520a5c4b987350c1e00b41cf87871d4601bc25c84e3004a33c40368329221e195c01c85b319521f6c14284210096227a037c0231272002c011802100660044096802519e201b4354910f027626744d58b75137617dc7844037806600b4010801f073e008c036803710ca43fa01bc055006600b4010801f06c60e7c011806d00ee00dc2aa855f00de24e45e68a57016901be0118025006e097c02d86891af215842af855500ee00cc0168021003e0e7c3b38055001633c41b1875b05be01a46e9811d19821b846c889ab0a4a1c1468591f8806f008c03b8033005a0154005802119e21d9c7c781f7003e374c074806f06c61d6c65c81df03ce07541cf82df00d202e40c68b33004a01b46758a6310d6295c19486cd08b623845c683d911c6364437181b5055a1c1409a823b133a13ec01b85b3087101de019802d00aa008400f839f06c62d1c43586cd0eb606340378cb903ce1d9c732800b19e23e3c47188e10dc6138c5e8406f806600b402a8021003e0d8c1cf8025042e008c0058cf100da26ec87588a1168e0264614886510c621ac07c80f716b21dc4366834511c6073c4d0841b0c2228b2036c021003e190433486670111015600580230c8201b401d896300aa25b2036c00b00462db40108341249d009608f80250016008400f803312da46f44ab927f1bc1009600580230042007c0198011025a009402d90111b4246a41678e750fbe1e143064025806600b4010801f002204b4334800b004600942628cf10d520a5c505897306c2061c39a8b230c1e0e7c64b895108ba255444084b90fa602c43ed8ca301ee201c10381fd0f5232d2012c11f004a00e60118033005a002c29580f2804b008400f811f002204b433480230d122ed4005803318422ddc60b84e3010e01b2011c0330016009403b86a9004630742ef832b0a1235a2011c077004a01bc00580210066007c01c802302f6001203bc021003e00e401180050cd200cc01684e50016016c00391a922d245fc4b2885710ba01dc3b386cd08b6039a037c6a91ee10096010801f007202ec01180050cd200cc016800b19e20454012806f0aaa3574308886510c6306c3b1876718461dc470885b30b521d442d38c7318ba302420b80ff032102ee01c800b004626c467380050b5e04f43e340b5832a32fa01cc4e5006600b401c805d016a04443558126816b008400f8033005a00e4272805d029d00e6005896d007200cc0168021003e044402d866300ee02e430b40b186c60e7c3348b97099a1d940df8b270fb63844260888c810f0044096808700b6002c354813b0bee00cc0168021003e19a467885af0162251c604910881630d8c64b8881129e255462c8ed30ea21f6c65183f90ee620743b2880711a60642043c033005a008400f839f0cd2002c00389650816253a019c087098a008c0028021003e19a4019800b0c8202d401c80e5052602c401d40b580661afc043800700b600cc18f84c501fa1aa408c4089800a004401d4087810e26c404480870016008400f896d06c602d449f81c10176463459590da816b1afc0194089810e00cc0108115233e02243cd83210306177a044c00b12da008400f90f30f0a39d402d81110071021e05a8089001602ec0438964817700cc35f81110299021e04384a9006602d435f8021003e24dc05d86a900b639d43f68c9c817700cc04480b50d7e) (ReplayFast.packedGroup 6 0x1b3441e8ccb106e1f145508b1d03ea19b44b685b7110a03bc0e681fb208244042cc863707de126422a815707be0f845cd839d066e0d844b087791cd20d5c1ac816302de019c13a889b18ea11bc2a0896482af11540dc858b0dba055c28d41fb839a071c4b580ad13e22104366883d1486332c41b87c503ea19b44b685b7110a03bc2fd85fd03f606fc27b854d0ef606e40df863d0c761b7439189e30c6a0e0c2c5833a83f725ac2fe85fb0bee071c05689f110821b3441b8aa103ea19b444283df07c20e7419b836112c21de4734816f0d0e31d44558964839b071c4b580ad13e220f45218837163a25b42db888501de0adc15882b9039a17ec314862d006a29dc2d381d103f61b0c5128731059a0ee41f185a283f725ac05689f1107e1b3c07785570b25073615c82b1056e02b44f8883f0d9e41040e681e90e5a37dc36041c792d602b44f8883f0d9e20d45ab8a13107a1ebc665896d0b6e2214077896303e60074254860f0c26259c0fd80e922b208344af854f0f66071c906820e83f725ac05689f1106a2d5c077896d12c600744b38837154228d44b288850b6e20f43d78ccb107e1b3c0f986150c2612a40fd840f094a10dc10f854f09fe141c51f421f89521c4c0e3920d03722efc2fe8014824b1c8c3cc812518b641c20eec9f1106a2d5c009841f0c2a20fc367802b203a37dc7128e6f0c4e1b8c39186b503ba4102106c0ef015a25ac4f88835041a19a44b08a130d4e424c1ce830112bd02fe4f8883f0d9e20f452185b7005632ec1fc8df7084608743d3879f017e17ac4649100842b25ac05689f1107e1b3c1b680ee841b25ac05689f1107e1b3c41a8a13107a1ebc665883712da16dc07787db096612e44b28967041a085420781fb043e258a10ec21d0845087e25c8967015a22140f98f990b4a0704181892f0216257a10ec7a10f4e1ad410285ea842b25ac05689f1107e1b3c41e8a430f5e332c4b685b7110a169c655861312c63e6425281b9037e21dc360820f91922efa106c0ef015a25ac4f888370fb612e44b384b312ca13044b68e11107e1b3c41e8a430b6e221407481fb081e169c2d68cab0c2622bc0dc81c10772040a0fdc50316d6153c6f4405593e220dc3ed84c10966384442086cd107e1b3c41a8a13163a16dc17f82070d621e5c02a859b0b3a17ec46486070805015617f8207065a01520fac96b12e2062c05641f389523c6c31a82b103e6105c0e385570d861b542ca8035038239e492041f38952098c78d8437086239e42bc41c78952164c7038034838b18cc22b863482cb173c0b2404f9f5e0a9438a404d809e01320dec31705dd060e011818280070b140014075804601d20d9c5150895058628a8160800b14cc00241b18a5a00120d7c52f0009056e0ad8004835b14fc002415382a600120d2c5390009068e29e8004833b15dc0024199889200120cac573000906462238004831f19b40118d4a831b19b40118672831719b40118c66831319b40118b6080a316d42a2404d809a01420c1ca7101cd000e00181fa81a7034c77f417d8cca14da00cc0190e7d05ee68688d082f3171c22140f981f20d0a03ac075013d01de03b80fc82ef16dc5ea4173863208520b8c6650ad505ae00d88c280cb019414e4159803610120aaca6b01f9053e4f480b0829b20cc07e414585d2008a09ec535000904ee2e18b1f083220d45ab8a0f1ce2186c30e8242827302642f280d4826716f42d44007800e2422097c007128904b6003890c824f001c1984121800e09e2022c0070089047e0038df88233001c84f4115800e4772088c0071ed1043e00391248213001c88a4107800e0cca07fc00712b103f600388a881e7001c35640f1800e0cba076c0071305039e00389dc81cb001c35740d5800e2692063c0070a2102ee00389be816b001c28940b1800e26ca056c00712dd02a600389408133001c4eb4093800e1772044c00713a1021e00389e680ef006c45088a5112a22642db88f680df1104291406d86fa06fc632405d9b0a12e40538e630ea61f0c28f405b834a165202ac7db1c2228cc26086b11ef9012e520869d1a75008601090c680931d1c3588e730d6d00b620c83f68023001c008812d137e12e4484851b0047008c5f5802d024233cc1e28155188100e600388208063035c47c402d800e00c4016854f0046001433089d313ba04845f586391ff229044e089d90b6e2eec41a8b5709e200e40748985016e0f04436830f05ce2ac201cc007000a19844e089dd0c7213c45f680e9128602dc05c80d104a500c6003802d0a9e008c002866113a600c44ee812117d618e40a089d90b6e00e452082510bea10ec321877f0a3900e60038023000a1984016854f13a6277431c89d91bea2eea016c0070046001433089d3006227740908beb2126261435389d9073a0f0c1e285b7001e191441a8a1316ae00b41aa85f5091a00e402489c0805b001c01180050cc22fac0909093130a1a9c1ce89dd0c76274c4ec85b70c8a20d4509830101d220dc55083c3078a003c01880b70172012c016835d049e17cc02a89c1228e03445eb8dec80ab02e4330850309fe122405789b501aa135426b89248097001c05c8023000a19844ee807b005637b2024c0050cc222b431d82ff0602081c10480f90686004a01cc63b0a0603a45624037800e1dac4ee40318046)))) (q (q (ReplayFast.packedGroup 6 0x400180870c8a20dc59380050c764624077883f0d9e20f43d78ccb163a019c2a88557020226747ca84a90b2a06fc4de81f30e4613dc01dc5fb176d0016002803b008f30d44d0403b8002000c0438645106e001441f86cf107a290c3d78ccb163a019c0778add007626744de8e070e2638fc12181f30c2a044a01dc645107e1b3c41a8b57106e03bc26284b900263d3401a8a7b0fb60b1c61a89a30ac6107c0fa80f4806b06fc5a9401d986a2672002c0010006021c322883f0d9e20f43d78ccb106e2c74420833500ce03bc2a785510aae154c44c899d137638fc4de81f30c1e1c8c30a90930e921b0c68f8249058238443ed84c108fe0ee40ef86f48007007c01d8035000a007404480d5098a00042728047013e0bd42aa83a5015a0b0c33284c515fe17c401780a910ca21a4435850713e61d6c61186cf0d9a103c04c84271c0e116c2dc8ca7000609da023c555013e0e9405683630cca357407680470be22194431886b152e1d9c05e86cd013a08ec22d80c0803b00ec002801d13122ad4017401d806a00ec002801d0aaa191c41a8a95005e01240e38932803b15543328ab51ab9001601d80350002069400e854f000a019405480ad013e07043c68ea480cb00d401d80050002191c42086cd00ca2d8c4c44065800200d401d8647106a2a540d2801d0a9e001424e8049126500160d28d831c163ae4002404983822cc200ec01d035e06c42838e971d721382023c1a901da32543ab4035803e00ec02381a5006a199455a8aa2808f00ec079800114161a04682889b02fe2e4a01dc0f31ae100d606a809f000e174200ecebb0361000600e803b001a0e3c1c8854100020374863824b010e192c41b8b1d006a360418c81d5008e03a402489bb1a561382024c0870c9620d45ab8f4d01dd011e1878311079207c40e18231026900d600e803b001a1504000824b218e0e24023803512f60e7c4c6403581de154401a839f186a25da023c01d00760d841c4800d0a8200041258087218e192c42086cd106a284c41b8771163a03bc22683d907b6011c44c899d137625ec4c6875f037e35dc69e82b70cd20d1c1a284f5028e0122023c03b06c2007400685410002092c043864b10821b341ed83d9106a2d5c077844d037e06e40098d9305620adc0238bab082a2682023c0ef218e192c41a8b570aa212e441b8b1d01ba04441f787bd1f0e30ba01ac0ef0aa2368a000c03b0002092c077803507220e2403d9159010602da000c03b0712092c00e8361001a15040008307010e192c41f86cf1386011c1cf8974806b00ec0068541018e270a000c087089a192c41f8b1700022104366883d14860f641ed81c1006a24d4121893e8093073c02440558cd20e7c02a40439512168201dc01d01be021c455854100760904325883f0d9e20d450980dd048e323c0d2804322aa3e6c556404381be22ac01d8c7f04de0754125801d010e182c2a082410c9620fc3678835142620f45218ccb106e1f1406e82470086323c08e82550a8606940478e690d3201940e18cf3001e0e740a0811b0bea11c409b809b0876011c70c8bd51516006c04682ff03fa23542a885570dc20a6a046c63b0c7a148a01dc24b01be22ac305803b00c2031c046403b80f6037c01d88aa810706ac0b08503010610a2031c3b91a0100ee17881ef024d007600e813f01c20d841c4867d0cf6035401d80ef00c2093201dc09f00760e94333806301761c6c43586cd179e02a46c080dd013e199c38d88650ec6035404484e101320fbc2dc87bc80c700ec863807b09c202a475c8bcf025e48ca030c06300c1038600e80d5191e02a406f88ab258e03fc6708098803b04fc07980e1003a150407780d50482093605d8aa50131090620490c0803b03746c180bb01aa03bc27083ef0132007457b8cc681c304fc07980e1115619f433c80ed01de02a43fa80bb0482027c1cf80d5193e1fdc366908901fe07bc03d82f08483023c34c824f19e6003c26985f481c3090404f80ed073e02a406a80e101bf41e434380df067d09061c48777048241e2125c0f3027d091e1c789fc8487184c540419b833623ea11dc069019908e62ab86dc846f2d5c50985510ae908860588bd5135d08261db861d0412292210fc15b06b9085669685a90b4e0824438420f81ce03540038a18841b184467c41fb89662df20a9c153035d06460c881b083eb1ac446441cda2b229cc5208502838f31247748e1483671f645fc419d8c7a18ec2aa8b5b0d1d038e1c48ec115e6038c17682f1062e482a022c0fd0dba011427b81df15f506560ce8195001d06ae0d58160800b06c48a88004835302b448780ec822706fc0dc88da817b1f143b88e9f02862b7a05ac319106e20d45508b5717ae13c405c80e9226a0c4409a8231042502162fb8067016a018c0894081817a05aa031c3c72132020404280ef0c46456450e8315053e3b042fa81b300c611840b0868705ce02da05ac0b500cd044e0728bbc816b17dc030ca4101de2ef405a807b22b202dc48c85030352104c1e0869b091a05840308760816b2ef405a8cf30d36220c0898385061d02d652086a70826424c8ac850309fe123405a82710ec205cc06789fc82df155c00a40fb88ea12e421287a10f4e1edc38580fb1cc6375428e40cb884a032c38087a680cf08540e3863d0c7625ac05689f11082) (q (ReplayFast.packedGroup 6 0xdd42e240298c8a20dc5508b2701862104366883d1996157c2b080c50c7218ec345842700520ac448a81c5102500a60148e79099103162b0855f106e2a8459380c310821b3441a8a95107a332c3489213007a00a2061d28723b500f62538fa880532eac43b826306ea11da004c66d0002007c01780f3010e044400a8645106e2c7456e883f0d9e20d454a883d19962c0c6e480f109ca00a4322883d1996372441b8b1d15ba2104366883f0d9e20d454a855f0ac200242b0855f0c8a20f46658dc9106a2a5465f8837163a2b7442086cd107e1b3c521896d14ee20ec02680c30bd6026c3d384a91086139c65d40158c8a20dc58e8add10821b3441f8b17106a2a5441e8a4319962c0c4d789b112ca03840628dc91c7e29dc41d8979081e005463682230d2a18ec1d780f9003900562a7855f0ac2140c074810b126e07045d2812910ee00f400a41118002007c01780870c8a20dc58e8add106a2a5407988b51cb618444e780dd0cca199c4c981099c4606b40d1907f144100be04380f3003e0004006802f116a326a017c1450c8620d441f8a950d9e089401740298d2a0c2471283af075a128401440f181e6007c2e4864319362c0c00681090b92190c41e8ccb1b9220dc55080f1107e1b3c08886951c4a0ebc1d6802882231724321883d1996372441b8aa101e22104366883f0d9e15845b6800981ba002434588771eb104262af80f989420c22017c643106e1f140a2800d199a00bc2aa81fb1dc61bcc0be40f582aa2212078caf1113100366b581ad0346003451040e1912a26ac321855b0b0a20dc41e883f10822c0c3478695163a332c36786cd061205141d68dc90942259436e8e3f001213da062c8950756054432286910672158441e8841028a332c36689651b922384062887707d9037e7128ea909e903762e48b1d1c7e2a8471e8ccd1f4e2b3c36e86ed0eda476a06dc4b323b50336332856908f6146a063c6dd0d8213dc464840118d1030e1d682b113c63edc0e28778818311645f0403b83a2082a00ec9f1106e2c9c58e86c1024628945e3801d14a900a6360800b90ee232431940058966365a001c2c50fa100060148087001600040018067000a027c04480ef008200ec3f681c70152327c06a403b8006000403380290112001404f808701320d8c1618b2705ba077c0008067163a06143b882c301de19a407e8e110fb6023401d80d4808302641b182c30cd203f405d800709721f6c3a987290f0a201c3e18a3b08b6028c74f81850dc601042fd88c909ee1b0439184210b4d01063a987c30fb6206c4038ed311a618dc43b84510a35002e01480990002000c0338005013e0d8c04480ef098a03b41cf8087001602ec02087650f0a01e45e680e901522dac2838a070851010604f839f06c60b0c33480fd163a2c9c3b887db030a0b7408481df0081002e04c80ed013e0b0c023839f06c619a407e84b91e7e04b40af87db001607ac3c18757040e201c07c80f711c20b7c2d380cd0df61c8a051c3a11db101f60bd86dc8083050c0a3839f06c612fc28b87d700fa129c7518e83171d00a600280010006019c07784c5008226444e786690586021c3228837107a20fc4208b270ee238446658a430d9e1b345c580a308b60d8c1618669114241ac4f184c1018211fc05e86c304ce00a2060c4b9137619a40e481cb0b5a0d2c20785171892248205ec6b50d62045c2f140a39322228440a809386c60b0c3348b270ee238443ed8b8b05be3a4c1a284c10a2e050c0e58c0b0d761bfc930408d858611fc3eb874b02da1402020c001000603bc0438645106e2c7456e808d0cd20102046c001000603bc0338005010e191441b8b1d15ba20fc367883d14861ebc66589931c7e262402cc1f30c2a0162020c06706c60b0c07784c5164e1f6c7ca8b8b05be130425f81df08fe1aec37f80410c8e0d8c41f88410d9e1b3422d83db07421b0c2a980da80b312a401d8243013501060df80a2800b000c00280410a0e0164214857d1209011e06b8a450dcd010600180050126011c06a80870002019c02080a9011a03c405e819f100102f60768089013202f42fb8c9f0fde0cf406080ff0402241a060c29920d2357c11f926b055d02f604c8c130b3630cc07f4047808e021c322883f0d9e001405e88a6808f001402380bd8a0e23bc2a08282808f000c0008005008e02361e09159061e0c540838211039a290412c9092808f000c04380010c8a20dc58e8add10821b3441f86cf107a290c00284e500ce03bc0468977126a268c71f81c11a82035c03285570aa60314023837701861464377408d810e191441b8b1d15ba20fc3678de50952191441b8b1d1c7e20fc367883d1486023412180d70076026e0898594811b191441f86cf193e24fa041cbf9015101962c7858d06da129c08940638c8e20d45ab84ef083e2104366883f0d9e20dc58e8125033606e459c404990821b3441f86cf119217ec46c88e1037e0ddc3868fa8808f1724323883d148620dc1608e1113ee130410e8062803b0ddc4644005800603bc002824d01a9001602480470092000400180870c8a20dc59380050c764624033801d0c8a20dc41f86cf106a2d5c509883d14862c7407784c500263d340748c351346107c032897707820c542bd830f03ee084c375831d024a159c49a40659cca03dc09280308093) (ReplayFast.packedGroup 6 0x20fc3678837163a06fc01a88e106ee16541f0836d075218ac31686c3152241c43d188428093191c41a8a1305821b9c41b8b27008a20fc3678b1d06da01942ab80550d821b8c0248595021a05ec1ea83d700d20b7a025c647106e2c7453d87db0582107471f815c808b079c1ba8c5280632c6c4c54027809600240778001004e02c425980fd05a60224022808500a2021c04c809f177a018444d867b02c6036401880a901fe016c3f787ed0ec61f2c63e88470b36132c0ec804c80b70ae40e08df70b2a016c5f2822f104a0e8c87e405b894e185439186e30916211c8708dfc80630c5c17680312335011600480ef0002009c05880890966011404f81210cd20dbc06a40458012009c044809901da03bc00080b101fa011407f80d5096628d45bc81bb02f101160048027011203bc00080b1008a02a472380d480ab154c11c404b8002009c058800901de02ec04c8b6701a901161c480cf221500c605c81d509962aac2cd402785a600240778001004e014401888a1135e2644259807f106e20f441f88411542332c36786cd099637dc05c8045177a02140308087139e245433d889b05da058c06c831700b609ac1b286e2808b00040048027006226bc03f883f0d9e03bc259857b137615445a98045124100c6013800901de00c4259807f106e2a8426580b900962ef4030867b05da0bc418b84ba809700c400480ef004e01fc41b883f0d9e20d441e8a431996014417a857b010e0154259866904c20db455084c907f2132c534800516ae1f1465e8df70096208c3ed82d10d6a1b743918cab001600d410e4055896620dc55084cb107e1b3c41a8b57131a15445a98dc3036a02d4499404b937a15440098f4d203a370c07d4045836a02d2018c02700a2002416980ef0d1200040a7898b0c8620dc41e8835107e21043e28ccb162e1b3c366836d00622ef40428061136205dc48a867b113607540b180d923360bc449b918f017207046058d4106ca05bc095403186da2d5c3348895176a26ac130855100262bd42c6851b028e129c1f4806a804f002407780010096009c4d7897f1322191c25986690592362a013c04b00120b4c0008081001203bc2598cbd12ee002407784b30c8e20dc55084c907f220fc3678df7099629a400288410d9a20d4509883d14861f143b88cbd0d1219b401884e5010e0db402280d7017e009c36e85d50b4e026c3348b0d0f6e183c1ce865d0d4e153c21f404587f2284c25989930cd233f403c839f00520984022809d06ca05aa013c4b3154213241fc84cb14d200143e287db0592009c38e87b90cba01ba018c647107e1b3c6fb8837154229a441a8b57107a290c04785b706da035c361802700aa26342a88f4d01ee0774018408f89662a8426483f9099632f41b6808f131a1eac3af87da811f09b40098f4d006a03dc065408185a603bc44a897913160b2402a89b08097002416980ef00020e240478cf3010222844d7897f0c8e12cc41b883d106a20fc420802b1542290c50986cf0d9a13246fb836d0202139468e804b0d4e021c4e7839d00d2026c1f1821d193e028410a409b80d22a442d680a1077207046ad83f510ee0f7a040c081001203bc2598cbd0712023c679809b09ca347402582a30d4e021c007839d0c8632ec2388837107a20d441f8841003610041fc8aa11486284c36786cd099602e40f081d51bee028c4c080bf02ee089c05540a388e23474025806913460ee42d687f30609026e040800901de12cc3238837107a20d441f8b1d1542290c5ab86cf000a29a426484cb1bee0fe405c81e103aa021c04d8d1f12f626041b68e251cde358410c409b810e12cc26483f914d200145ab8cbd0136028c052836d0bfa02fc055c8d9152102965ab8013203a08dc3138a76814712cc65e89bd06da17f42a880131b1e037a04dc0870b350206004800112f202040008009029e190c41f86cf01de0db442086cd106a284c41e8a43199620dc58e88950712023c67982d31a3a012c353839d1362035c1138065119a155c360872d014617ec464809b0c5a3eda051c221051e07a2040c14f0c8620fc36780b301dd0146004800107120f0405280e2809b356c04040458592028c4278347028e10ba00acaa114522a8425984c907f229ec4728014807b089c36086f90c8e20dc550814d0b6e1ba427a8abd1a82497a017cbcf1a82122a014c1bf06ce0f6a013c63d1f2e009a00ac4b31542005200cc00d009e065200ac7c509961974771400d9f5e042c0fb82348013002404c8015000202c407e801f0112021c00680190cca12cc347820d10ca218c433819d01561d8c3e58c2300a21f1466588751076133c28d8dc9009a0744066816707d21af200cc00d0012022404c8015000202c400f8019013e0e9465f8b6910ca219c43487631666332c3678acd01a900660798108801b021c00480890132005400080b101e6007c2a785550abe158400680ad0032027c014802f035a054a017d07f01e62882014c1a30321006633383a5197e0b0c1b1886510c6219c3a887630eb6308c3b88ccb096a12dc0c28875068a37241458044802b002400f86110131002604380f3003e0004336802f0c8a20dc41e883516062c745508b2719962a5456e8111002a00244e7896b018600a463686950612088c31d83af007a128436e80730dc62e8c43b80190e72))) (q (q (ReplayFast.packedGroup 6 0xde0008036819300045d440c780020b8a062c0031a41030e00191f0817f000487640bd8002043a05cc001034102d6001828c8167000c87f40b18002452a055c0031fb502a60018fa6814b000c80b40a38006326204ec0030d91026e00186b28127000c56c408f800627da046c0030449021600184ea8103000c395407d80061c6a03cc00316bd01be0018b4880d7000c54c4069800222b2033c0030d1d0196001869080c7000c28d40618002261202dc00101cd015600080e480a300044a1404d800226d2025c00113b1012600089e0808f00044d3404580022702020c003068900fe0008398807700044e9402b800619ba011c00112b5007600089968017000400180230002002c0c589d880170004005806701de16dc3228837107a20fc58e8ccb0f5e290c3678add003a061402c89a6803b002c07785b70c8a20dc56a907a801700045d8800b00562762005c0030002021c3228837163a2b7442086cd106a2a5441e8a4319962ec400f80251576005466686c10d861cdc01f91b118da372434881330016153c8768dd7075600741bb8e15007637f45bd403f80062b541bf818f119500e60ca8199027900c600185ff18ed00ae0018ad6804b000400180250112039c0588bcb01a9009e0f38f0e804b000c00080250002000c011802b004e191c41b8ad5031100ae0018001006e00e441a8a95106e22b4013802b01de037400f402b80062b3c58e84b3005632ec0ae88191ac1009e000800318ce25c2012c965135e2b5c4da402393a6335c4b54015800618741484009800615bc5b281971a1d00160018647106a2d5c54a88ff0819000e011800180020024077802700ce0054044808700620bd405884b30d12000c39e87850faa1fb4403881b1bee0db401f8005037e23841bb802507c20b0c335400581de0db46fb8099000a03f40208877008a13dc3918138800b17ec2008e67000901160c281e706ea3392020c0ef06da0bd407e86890586027c02090930a9e29042c68281094e0acc47480648083183c2d481f719f500fe077836d1bee03f405d800700822fec6718f4d203a027c05480e9094e0f04187831510ee0c740fb80ff03ca08a2001c009000203bc0138067002a02240438031013202c425980fd163a2a84593818501b6001451484c90a0210441fc816b00060b741b08363013e0f044368f0d048a074c0fb814a8063026405884b301fa03b41608047004a00c43f68df706da1b0401f84f5018e2aac002403f830a2a6c0224031816212cc1608025008e03f458e8aa101a623140c28a2909920d8c464816b08221d1c1038e38804b03241bb8efe802b00240138031004a019c00a80ef0c8e20dc5508f2d127a12cc264843d107e1b3c6fb802b139e29a442086cd106a2d5c41e8a4315c6332c59382f5010e00fc31d866913220f0402489bb0216419c18a895522fa07dc5d185ad04520f8c0eb82db017901261b684b3099215447a68b8114460414081820502b100fe41e80ef106e273c41f86cf1bee10f4043836d10821b34521803f01de2a84796893d09660bd434487db20d60b5c4c889e307820acc8338724807f20dc55084b30992036c41f86cf106a2d5c3e289bb0aa22bd4511906b020a064c28d40158062009c004806701de191c41b8aa1000a036c53484b3107e1b3c41e8a43164e021c0158df7146a10f4264841107f22e2c00a8f9506da08644d14015954212cc26483f9000a036c53487c50c76000c00a871d0f72154c37240318002009c32388410d9a20fc3678b17107a290c3d78ccb106e1dc45938b1d004a0bd4004806701de1a2444a89af136216dc01886390c7a3e5402c8049007e06fc47083770b1e0db44f182dd0a2e015415981df0e920a32024cdf701dd00fe000800901de225401380670d122ed4593863d1f2a12fc31c85b70ee200fc4c58b8b01260e840ef86f1011a126c361403f8002002444a8027009a13dc01f4031800226bc4d885b7004e191c42086cd107e1b3c41e8a43004a0bd4004806701de1a2401881bf11c20ddc2c7836d13c6155c159866920d500c60008009004e019c0128647106e20f46658a43106a2d5c41f86cf135e03bc58e87af112a26c42db8e3f00b201244d58b17009618ec018804d09ee00fc0c38cf321261eb45208361158618948ac8a72809b11346e4907f0c1e1eb201fc3c10da61c8c2d481f71f7a0c54074810b126e041c0e08129042e00fa025c837107e1b3c4d780ef163a22544d885b71c7e1f6c83582c71bee20dc53d883f0d9e20f46658b1d009617ec24d891500f9012e41e8a43106e1f1427a84f7149a1ac439181490b4e0fa42914049963a26bc71f89b10b6e225407785511e9a004c01a806301d2107c2d48dc903ee14040018c0f0061009601380090002019c077864701ea20dc41e8835107e210455087c51996290c50986cf0d9a021c02484b301b600947b0897f139e00ac6fb836d0dce10f426485d50dba1c7c3ed86690cba012c5d586ed00ca0dac1fd82070aa208742d6404b86ea2b0c0ed8e890d6a0f9428e40258092191c41b8aa1000a036c2598087107e1b3c41e8a43164e012c31d8f951bee10f4264815d07f20db410c8e1d13020e9c10180248093021c323883f0d9e20f452187af199620dc5938b1d12f226bc4d8804500b20124323883514260b0437388410d9a) (ReplayFast.packedGroup 6 0x20d454a8ad51542038400580c7000601d40088463001e11c400684b3043600ac73b8e4304d22ffc22c817109ea038c360400d82b601d4008888f0072003a005c0f9001217fc30085f9127a22844e7800b1376190c41e88351082290c54a8b570d9a003407784b90ace158c00b897f0122107c04782cb059a08643d482b11e25005e00180751f7a0f040fb80330c1e04ca006c5f9144e273a005c5f9139e000c0058015019200345ff40158152000a005c07522b2039c187807b04790026005803700160024030803b0c8a20dc41e883510822a846658ae3152a2d5c3668017004600840658cd90c1e11e400c8045004a1a240778015004e00a402680951be600740f181b68053002c00b80230012191442086cd00c200ec41a88370f8a20f466580210196336423c8a950572183c00c8045004a03bc25c8015004e364c1b083df15c602b40ea80431c76042a013c689074e0ea430f4015801600243228837163a20d454a88410d9a005c0118021107a332c66c80cb0c1e11e400c80451426290c01d806100d208042cd8027010a16b40ec83a9059a0052012c06100de012200cc00b0572000c012801900aa3472013c84718d2115400e402580c203bc02480db1d6e01e2010c00b002e008c004864510821b3441e8a43007601842fd85fd003a0e7402580df1859007600582b900d2000c19a8d931f6e025a00bc00b003a012c00b800b008a12e40048061004a011a00ec00b002e008402684b3004d0066030891b0091005e00580090c8a20d454a806101de012403c80bf0016191441b883501de2104366883d14862a8401d802100310026004801d001601340058003002e012401d803f01b100760058009009a0074069802781aa32ea00ec0ef00e6002c701804b073a0372004c00300e6034400b807f0016012417a811d0042002200bc3c1017233cc019400d875601aa005c017001a002c043864300ee20dc41a883f15aa1f145ab86cf004d003600e800b01de007c3238835001a2a541d580b2803b002c02a8003003a0f0402f8c9101722b2200ec01f0016311c06740178016005c3238835003a20fc3678b57106e1f1456a8b1d010e00a4013c003066a03ec69b810d004e06342a884b902d21c7c134806308a616ea00eca9501de007c05980c31a66494402b80ce802f0164066400d906a2a5441b8ad51112041404e80e301460292005c0550006003400580b5010e007c063855503f6190c084806d020a08cc00b83ad0c0200b2005c00d010e1394077801f018e190c0828837106a20fc4208aa1152a284c36786cd011a007400580c8803b04741d580650142096a005c08701de00340638643107a290c027802f032a002c01e400d80aa000c0688021016e360c2638469003a2dcc04980b1016a20d4905801f152a246c10f400b801a002a073c7910015013e027800a815b31fc00540a1815a028203dc07b00150336647800a817321bc00540b1a156002a04bc0ad0ef1024e1c3800a80ff21cc005407d815a07b203ac317001501ce18c800a803302b4026804714262a54024811d0202039c00c80db00c201f419c8065014207e40b2401980160bd4024811d003101661b080928033002400c804a807f12cc65e403d80fe20dc58e80871706273a017c0d913510086010800a800b12c4002402995261f8200ec18b12fd005620f87a9090a0e5a001c015009616f4034800301de00ec4f68837107a20fc58e8ccb0f5e290c36780470952332402c4015810e2d5403a4003800600bc025801d009200ec2db8645106a2a5405f849c800702b4001802f00960074024803b009a16dc321883510822a5436683b3076a03a405880290079000e2728015005e01a4025801d009200ec03080b90b6e0b240018645106e20d43b88a9514262b2c0328339076a3f2c6e980730baa025c075874f0e3e03dc07a8e73151500be45f8106802b0334034804b003a012401d85b70c8a20f441a884114862a5436680f1002a0ed436e803f016e00bc02840cd807e377c5b98837107a290c41a8a95107e1b3c05b8b55163a2b7456a8993133226444998015243218140d940b782e6002a01fc00b062e01ec3c89159037a02dc0ba803e815b0b4c00540a980aa02d2040d2bb01022142038cd2500e1029605486dd24d213da016ce530062236a013c10d1e9a36e45a94009817e01140258047001204ea012c5c3005900461df81308017021c0058089021e03bc02d907b10ae17e40568025098a009c08a8f0f03be015404c80ef00b641ec42d86cf10a21e3c3b788591996215c61187630bf203f40628c6911a6029404f80b5000e0044615845107ca36dc78540b595da347453c85870199029616180a508fe1b7c3a580b4821f002c05e400380060822086c00315e90006000820e8217000c0ab410980062d92083c0011b3101b6001806c80bb000c02e402d800600b2008c001002100ce0008032812f000c04b4105800613e2080c0010a5103fe00181808117000c04540fb800209ca07cc00318ed03de00183e681eb000c11640f380064822078c003157503a60018f9081cf000c66640e58002151a071c0031c7903860008b7a81bf000408f40dd8002060a06dc0011bad0366000837281af000c56d40d580022e62069c0012279033e00087ce819b000408c4075800201d2065c0010eb9)) (q (ReplayFast.packedGroup 4 0x214406287631846332c3b7859b11a601040e586de800f001400180bd01de026404485f9010e0bd483d885710b2216c5ac8c2319961b3c48a800d0176001c00588d31e9a315c02e811d020500360018055177a02f2005c003000e020a004c00301f9001602d800393ca001401d800d01de012c004805113e220fc367883516ae20f45218ae3106e2c7403480031a8202a40058045004612e400980351e9a159c2b1841f011e029c115400b81de002402880030152011400b800a801b012c4f88835152a20f4521804901ca01ac43a8067073a036c0fb80bf22b20c52005c26d00c10016002808b000a00243218837163a2b7442086cd106a2d5c41e8a4315c6002c07780150bf224f44aa89cf137645f404e80310ace158c7898bab0a0208140ff873100fa3db2005c643106e20d441f8841163a2b5454a86cf0d9a2b7400480e1003e070407f80e3034d001600280ef001612cc00183350c86035c65d883706fa0dec00d8aa115aa1f14057802b08b2014c2dd87bf0e3e02ac1f280708017002c0c589ae800b002c00680cf018e190c41b8ad5154203cc2588b1d15ba20d454a802b01ae2ffc060826901361f940028619095900360068645106e20fc3678835152a2b5401580c9001203845ff83ab095a07041ee400d8012191441b8b1d15ba) (ReplayFast.packedGroup 1 0x1c0028003017a03bc04485f90001001e00180bd0152000c0028009017a03bc04485f9010e001c0768099013e048495d8369073e1dd4040885710b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464409 : (runProg 6 (evenMask 217) (s2464409,get4 s2464409 0) p2464409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h56 h58 h59 h64 h100 h113 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have good : Claims4 f s2464409 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,Z907,Z1710,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z311 71),Z3905,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u7 Z1976 7),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z501,Z3985,Z501,Z501⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),Z3420⟩,⟨⟨(R u70 Z677 70),(R Z4071 u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R Z2429 u112 112),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z958,Z1763,(R u117 Z2846 117)⟩,⟨⟨(R u1 Z376 1),(R Z3925 u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),(R u56 (R u48 Z2019 48) 56),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,Z1411,(R Z2300 u46 46),Z3456⟩,⟨⟨(R u71 Z717 71),(R (R Z4106 u100 100) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1536 32),(R Z2567 u58 58),Z3644⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3864,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1002,(R (R Z1875 u5 5) u53 53),Z3052⟩,⟨⟨Z431,Z3945,Z431,Z431⟩,(R u57 Z1220 57),(R u57 Z2083 57),Z3327⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1445,Z2372,Z3512⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4130,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1573,(R u56 Z2654 56),Z3672⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R u70 Z1940 70),(R u57 Z3111 57)⟩,⟨⟨Z468,(R Z3965 u114 114),Z468,Z468⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),Z3375⟩,⟨⟨(R Z630 u69 69),Z4049,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,(R u48 Z2392 48),Z3570⟩,⟨⟨Z856,Z4167,Z856,Z856⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u117 (R u113 Z2727 113) 117),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,Z916,(R (R (R Z1742 u97 97) u100 100) u114 114),(R u117 Z2787 117)⟩,⟨⟨Z315,Z3909,Z315,Z315⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z3211⟩,⟨⟨Z507,(R Z3991 u100 100),Z507,Z507⟩,Z1354,Z2259,Z3427⟩,⟨⟨(R u7 Z688 7),(R Z4078 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,(R Z2433 u112 112),Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z973 u28 28),(R (R (R Z1795 u97 97) u100 100) u115 115),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z383 1),Z3933,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),(R u56 (R u48 Z2028 48) 56),Z3291⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4013,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1421,Z2306,Z3479⟩,⟨⟨(R u71 Z726 71),(R Z4112 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1540 32),(R (R Z2616 u49 49) u59 59),Z3652⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1028 u5 5) u53 53),(R u117 Z1892 117),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z440,Z3949,Z440,Z440⟩,(R u57 Z1229 57),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3335⟩,⟨⟨(R Z601 u5 5),Z4033,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1452,(R Z2378 u112 112),Z3519⟩,⟨⟨(R u1 Z795 1),Z4137,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,(R u56 Z2658 56),Z3708⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3885,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),(R u70 Z1949 70),(R u57 Z3124 57)⟩,⟨⟨Z474,Z3973,Z474,Z474⟩,Z1312,Z2183,Z3382⟩,⟨⟨(R u6 Z641 6),Z4054,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1485 32),Z2396,Z3577⟩,⟨Z866,(R u1 Z1653 1),(R u117 (R u113 Z2733 113) 117),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3816,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z929,Z1748,(R u56 Z2811 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3915 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z516,Z3995,Z516,Z516⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2274 u100 100) u112 112),Z3434⟩,⟨⟨(R u7 Z697 7),(R Z4083 u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3623⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z980,(R Z1820 u44 44),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3937,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 (R u32 Z1172 32) 56),(R u57 Z2067 57),Z3317⟩,⟨⟨Z560,Z4017,Z560,Z560⟩,(R Z1426 u96 96),(R Z2326 u125 125),Z3491⟩,⟨⟨(R u71 Z732 71),(R Z4117 u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1547,(R (R Z2620 u49 49) u59 59),Z3658⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3873,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u117 Z1045 117),(R u6 Z1912 6),Z3097⟩,⟨⟨Z451,(R Z3955 u100 100),Z451,Z451⟩,(R u57 Z1235 57),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3351⟩,⟨⟨Z613,Z4038,Z613,Z613⟩,Z1457,(R u48 Z2383 48),Z3528⟩,⟨⟨(R u1 Z806 1),(R Z4150 u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),Z2662,Z3715⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3897,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1958,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z481,Z3977,Z481,Z481⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),Z3388⟩,⟨⟨(R Z656 u46 46),Z4061,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1490,Z2408,Z3591⟩,⟨(R (R Z894 u81 81) u114 114),Z1695,(R u117 Z2742 117),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3826,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,Z1754,(R u56 Z2815 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3919,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),Z2011,Z3245⟩,⟨⟨Z525,(R Z4001 u114 114),Z525,Z525⟩,Z1404,Z2292,Z3441⟩,⟨⟨(R u7 Z704 7),Z4089,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),(R (R Z2562 u49 49) u58 58),Z3633⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,Z998,(R Z1825 u44 44),(R u57 Z2924 57)⟩,⟨⟨Z421,Z3941,Z421,Z421⟩,(R u56 (R u32 Z1181 32) 56),(R u57 Z2076 57),Z3321⟩,⟨⟨Z576,Z4022,Z576,Z576⟩,Z1431,Z2361,Z3505⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4123,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1553,Z2650,Z3665⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3877,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),(R u6 Z1924 6),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,Z1277,Z2161,Z3357⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2387 48),Z3564⟩,⟨⟨Z849,(R Z4156 u115 115),Z849,Z849⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 Z2666 56),Z3721⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3901,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),(R u7 Z1968 7),Z3198⟩,⟨⟨Z493,Z3981,Z493,Z493⟩,Z1334,Z2203,Z3412⟩,⟨⟨(R u70 Z670 70),Z4066,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1494 32),Z2422,Z3602⟩,⟨Z900,Z1701,(R u56 Z2764 56),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,Z1715,Z2770⟩,⟨⟨(R u71 Z312 71),Z3906,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u7 Z1977 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2222 u105 105) u123 123),Z3422⟩,⟨⟨(R u70 Z679 70),Z4074,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1506,(R Z2430 u112 112),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3831,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z963,Z1768,(R u117 Z2847 117)⟩,⟨⟨(R u1 Z377 1),(R Z3926 u114 114),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),(R u48 Z2022 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z532,Z4010,Z532,Z532⟩,Z1415,(R Z2301 u46 46),Z3458⟩,⟨⟨(R u71 Z720 71),(R (R Z4107 u100 100) u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1537 32),Z2604,Z3645⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3865,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1003,(R (R Z1876 u5 5) u53 53),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z433,Z3946,Z433,Z433⟩,(R u57 Z1223 57),Z2086,Z3328⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,Z1449,Z2374,Z3514⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4131,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1575,Z2655,Z3699⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R u70 Z1941 70),(R u57 Z3112 57)⟩,⟨⟨Z469,(R Z3966 u114 114),Z469,Z469⟩,(R Z1294 u58 58),(R Z2169 u122 122),Z3376⟩,⟨⟨Z633,(R Z4051 u100 100),Z633,Z633⟩,(R u32 Z1482 32),Z2393,Z3572⟩,⟨Z858,(R u1 Z1644 1),(R u117 Z2729 117),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,(R (R (R Z1743 u97 97) u100 100) u114 114),(R u117 Z2788 117)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3910,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),(R u71 Z1993 71),Z3227⟩,⟨⟨Z510,(R Z3992 u100 100),Z510,Z510⟩,Z1365,Z2265,Z3430⟩,⟨⟨(R u7 Z691 7),Z4079,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,(R u48 Z2444 48),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z975 u28 28),(R (R (R Z1796 u97 97) u100 100) u115 115),(R u56 Z2869 56)⟩,⟨⟨(R u1 Z385 1),Z3934,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,(R (R Z2061 u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4014,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1422 u96 96),Z2317,Z3486⟩,⟨⟨(R u71 Z727 71),Z4113,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1541 32),(R Z2617 u49 49),Z3653⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3870,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1032,(R (R Z1900 u69 69) u97 97),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z442,Z3950,Z442,Z442⟩,(R u57 Z1231 57),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3337⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1453,(R Z2379 u112 112),Z3521⟩,⟨⟨(R u1 Z798 1),Z4138,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u96 96),(R u56 Z2659 56),Z3710⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3886,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1079,(R u70 Z1950 70),(R Z3129 u53 53)⟩,⟨⟨Z477,Z3974,Z477,Z477⟩,(R (R Z1317 u89 89) u122 122),Z2185,Z3384⟩,⟨⟨(R u6 Z644 6),(R Z4056 u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2398,Z3578⟩,⟨Z868,(R u1 Z1655 1),(R u117 Z2736 117),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,(R (R Z947 u81 81) u115 115),Z1749,(R u56 Z2812 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3916 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u71 Z2003 71),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z519,Z3996,Z519,Z519⟩,(R Z1373 u123 123),(R (R Z2275 u100 100) u112 112),Z3436⟩,⟨⟨(R u7 Z700 7),(R Z4084 u115 115),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3625⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z981,(R Z1821 u44 44),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),(R u57 Z2070 57),Z3318⟩,⟨⟨Z562,Z4018,Z562,Z562⟩,(R Z1427 u96 96),(R (R Z2327 u105 105) u125 125),Z3495⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,Z1549,Z2647,Z3660⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3874,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1051 u69 69) u81 81),(R u6 Z1915 6),Z3098⟩,⟨⟨Z453,(R Z3956 u100 100),Z453,Z453⟩,Z1269,Z2154,Z3352⟩,⟨⟨Z616,Z4039,Z616,Z616⟩,Z1462,(R u48 Z2384 48),Z3530⟩,⟨⟨(R Z814 u49 49),(R Z4151 u114 114),(R Z814 u49 49),(R Z814 u49 49)⟩,(R u32 Z1590 32),Z2663,Z3716⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3898,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),(R u7 Z1962 7),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z484,Z3978,Z484,Z484⟩,(R Z1321 u122 122),(R (R Z2194 u44 44) u59 59),Z3390⟩,⟨⟨(R u70 Z664 70),Z4062,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2419,Z3593⟩,⟨(R (R Z895 u81 81) u114 114),Z1696,(R u117 (R u113 Z2745 113) 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3827,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z954,Z1757,Z2823⟩,⟨⟨Z368,Z3920,Z368,Z368⟩,(R u71 Z1144 71),(R u48 Z2013 48),Z3246⟩,⟨⟨Z526,(R Z4002 u114 114),Z526,Z526⟩,Z1405,(R Z2297 u46 46),Z3443⟩,⟨⟨(R u7 Z706 7),(R Z4102 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),(R (R Z2563 u49 49) u58 58),Z3635⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,Z999,Z1852,(R u57 Z2925 57)⟩,⟨⟨Z424,Z3942,Z424,Z424⟩,Z1190,(R u57 Z2078 57),Z3323⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,Z1434,Z2362,Z3508⟩,⟨⟨(R u32 Z751 32),(R Z4125 u114 114),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1560,Z2651,Z3666⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3878,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1065 6),(R Z1926 u46 46),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,Z1286,(R (R Z2164 u105 105) u122 122),Z3359⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,(R Z1478 u125 125),(R u48 Z2388 48),Z3566⟩,⟨⟨Z850,(R Z4157 u115 115),Z850,Z850⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2667,Z3722⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3902,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),(R u7 Z1971 7),Z3199⟩,⟨⟨Z495,Z3982,Z495,Z495⟩,Z1336,Z2214,Z3413⟩,⟨⟨(R u70 Z673 70),Z4067,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),Z2424,Z3603⟩,⟨Z902,Z1704,(R u56 Z2765 56),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,Z911,Z1716,Z2771⟩,⟨⟨(R u71 Z313 71),Z3907,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u7 Z1978 7),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z504,Z3987,Z504,Z504⟩,(R (R Z1347 u28 28) u59 59),Z2252,Z3424⟩,⟨⟨Z682,Z4075,Z682,Z682⟩,Z1512,(R Z2431 u112 112),Z3615⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,Z964,Z1769,(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u1 Z379 1),(R Z3927 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u56 Z2023 56),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4011,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1416,Z2302,Z3462⟩,⟨⟨(R u71 Z721 71),(R Z4110 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1538 32),Z2613,Z3647⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,(R u117 Z1881 117),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z434,Z3947,Z434,Z434⟩,(R u57 Z1225 57),Z2117,Z3331⟩,⟨⟨Z596,Z4031,Z596,Z596⟩,Z1450,(R Z2376 u112 112),Z3515⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4133 u114 114),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1576,Z2656,Z3706⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R u70 Z1944 70),(R u57 Z3117 57)⟩,⟨⟨Z472,(R Z3967 u115 115),Z472,Z472⟩,(R (R Z1295 u28 28) u58 58),Z2170,Z3378⟩,⟨⟨(R u6 Z635 6),Z4052,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1483 32),Z2394,Z3574⟩,⟨Z860,(R u1 Z1647 1),(R u117 Z2730 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R (R Z1744 u97 97) u114 114),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3911,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u71 Z1997 71),Z3231⟩,⟨⟨Z512,Z3993,Z512,Z512⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2270 u100 100) u112 112),Z3432⟩,⟨⟨(R u7 Z694 7),Z4080,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z976 u28 28),Z1800,(R u56 Z2875 56)⟩,⟨⟨(R u1 Z386 1),Z3935,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z556,Z4015,Z556,Z556⟩,(R Z1423 u96 96),(R (R Z2323 u105 105) u125 125),Z3488⟩,⟨⟨(R u71 Z729 71),Z4114,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1543 32),(R (R Z2618 u49 49) u59 59),Z3654⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3871,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u117 Z1034 117),Z1905,Z3095⟩,⟨⟨Z443,Z3951,Z443,Z443⟩,(R u57 Z1232 57),(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨⟨(R Z604 u5 5),(R Z4036 u100 100),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1454,(R Z2381 u112 112),Z3522⟩,⟨⟨(R u1 Z800 1),Z4139,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1584 u96 96),(R u56 Z2660 56),Z3712⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3895,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),(R u70 Z1951 70),Z3158⟩,⟨⟨Z478,Z3975,Z478,Z478⟩,(R (R Z1318 u89 89) u122 122),Z2188,Z3385⟩,⟨⟨(R u6 Z647 6),(R Z4057 u115 115),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2399,Z3579⟩,⟨Z870,(R Z1661 u49 49),(R u117 (R u113 Z2738 113) 117),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3823,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z950 u81 81) u115 115),Z1751,(R u56 Z2813 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3917,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z521,Z3997,Z521,Z521⟩,(R (R Z1374 u89 89) u123 123),Z2276,Z3437⟩,⟨⟨(R u7 Z701 7),Z4087,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1529 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3629⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z987,(R Z1823 u44 44),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3939,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 Z1176 56),(R u57 Z2072 57),Z3319⟩,⟨⟨Z574,(R Z4020 u100 100),Z574,Z574⟩,Z1428,(R (R Z2328 u105 105) u125 125),Z3500⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,Z1550,(R u56 Z2648 56),Z3661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R u6 Z1918 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z454,Z3957,Z454,Z454⟩,Z1274,Z2156,Z3353⟩,⟨⟨Z618,(R Z4041 u114 114),Z618,Z618⟩,Z1468,(R u48 Z2385 48),Z3531⟩,⟨⟨Z845,(R Z4152 u114 114),Z845,Z845⟩,(R u32 Z1595 32),(R u56 Z2664 56),Z3718⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3899,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),(R u7 Z1965 7),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z487,Z3979,Z487,Z487⟩,Z1322,(R (R Z2195 u44 44) u59 59),Z3408⟩,⟨⟨(R u70 Z667 70),Z4063,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1492 32),Z2420,Z3596⟩,⟨(R (R Z896 u81 81) u114 114),Z1698,(R (R u117 Z2750 117) u125 125),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z955,Z1758,Z2824⟩,⟨⟨(R u1 Z370 1),Z3921,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u48 Z2016 48),Z3247⟩,⟨⟨Z527,(R Z4003 u115 115),Z527,Z527⟩,Z1409,(R Z2298 u46 46),Z3445⟩,⟨⟨Z709,(R Z4103 u100 100),Z709,Z709⟩,Z1534,(R (R Z2565 u49 49) u58 58),Z3641⟩⟩,⟨⟨⟨Z163,Z3862,Z163,Z163⟩,Z1000,Z1853,(R u57 Z2928 57)⟩,⟨⟨Z425,Z3943,Z425,Z425⟩,(R (R Z1213 u96 96) u120 120),(R u57 Z2080 57),Z3324⟩,⟨⟨Z578,(R Z4025 u114 114),Z578,Z578⟩,Z1438,Z2363,Z3509⟩,⟨⟨(R u48 Z752 48),(R Z4126 u115 115),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1571,(R u56 Z2652 56),Z3668⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3879,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1067 6),(R u70 Z1935 70),(R Z3104 u122 122)⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2166 u105 105) u122 122),Z3372⟩,⟨⟨(R Z627 u69 69),Z4047,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2389 48),Z3568⟩,⟨⟨Z852,Z4165,Z852,Z852⟩,(R (R u32 Z1611 32) u64 64),(R (R (R (R Z2694 u100 100) u114 114) u115 115) u120 120),Z3724⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3903,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),(R u7 Z1973 7),Z3200⟩,⟨⟨Z496,Z3983,Z496,Z496⟩,Z1339,(R (R Z2217 u105 105) u123 123),Z3415⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1497 32),Z2425,Z3610⟩,⟨Z903,Z1705,(R u56 Z2766 56),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,Z913,Z1718,(R Z2778 u53 53)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),(R u71 Z1988 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z506,Z3988,Z506,Z506⟩,(R Z1348 u59 59),Z2253,Z3425⟩,⟨⟨Z686,Z4076,Z686,Z686⟩,Z1513,(R Z2432 u112 112),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z972 u28 28),Z1772,(R u56 Z2862 56)⟩,⟨⟨(R u1 Z382 1),(R Z3928 u115 115),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),(R u56 (R u48 Z2025 48) 56),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4012,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1417,Z2304,Z3467⟩,⟨⟨(R u71 Z723 71),(R Z4111 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1539 32),(R (R Z2615 u49 49) u59 59),Z3651⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3867,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1027 u5 5) u53 53),(R u117 Z1886 117),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z437,Z3948,Z437,Z437⟩,(R u57 Z1226 57),Z2126,Z3333⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,Z1451,(R Z2377 u112 112),Z3517⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4134 u115 115),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1578,Z2657,Z3707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3884,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),(R u70 Z1946 70),(R u57 Z3118 57)⟩,⟨⟨Z473,(R Z3968 u115 115),Z473,Z473⟩,Z1307,Z2181,Z3380⟩,⟨⟨(R u6 Z638 6),Z4053,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1484 32),Z2395,Z3575⟩,⟨Z863,(R u1 Z1649 1),(R u117 (R u113 Z2732 113) 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1746,Z2806⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3912,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u71 Z1999 71),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z513,Z3994,Z513,Z513⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2271 u100 100) u112 112),Z3433⟩,⟨⟨(R u7 Z695 7),Z4081,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z977 u28 28),Z1803,(R u56 Z2878 56)⟩,⟨⟨Z391,Z3936,Z391,Z391⟩,(R u32 Z1168 32),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z557,Z4016,Z557,Z557⟩,(R Z1424 u96 96),(R (R Z2325 u105 105) u125 125),Z3489⟩,⟨⟨(R u71 Z730 71),(R Z4116 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1544 32),(R Z2619 u59 59),Z3656⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3872,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u117 Z1039 117),(R u6 Z1909 6),Z3096⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u57 Z1234 57),(R (R Z2142 u46 46) u58 58),Z3341⟩,⟨⟨Z612,Z4037,Z612,Z612⟩,Z1456,Z2382,Z3524⟩,⟨⟨(R u1 Z804 1),(R (R Z4147 u114 114) u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1585 u96 96),Z2661,Z3713⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3896,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1952,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z480,Z3976,Z480,Z480⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2191 u44 44) u59 59),Z3386⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2401,Z3589⟩,⟨Z882,Z1693,(R u117 (R u113 Z2739 113) 117),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3825,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,Z1752,(R u56 Z2814 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3918,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),Z2005,(R Z3237 u59 59)⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1403,Z2289,Z3439⟩,⟨⟨(R u7 Z703 7),Z4088,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1530 u96 96),Z2560,Z3632⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,Z993,(R Z1824 u44 44),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3940,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u56 (R u32 Z1178 32) 56),(R u57 Z2074 57),Z3320⟩,⟨⟨Z575,Z4021,Z575,Z575⟩,Z1429,Z2360,Z3501⟩,⟨⟨(R u32 Z745 32),Z4122,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1552,Z2649,Z3663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),(R u6 Z1921 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,Z1275,Z2158,Z3355⟩,⟨⟨Z619,(R Z4042 u115 115),Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2386 48),Z3563⟩,⟨⟨Z847,(R Z4155 u115 115),Z847,Z847⟩,(R u32 Z1601 32),(R u56 Z2665 56),Z3719⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3900,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),(R u7 Z1967 7),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z490,Z3980,Z490,Z490⟩,Z1333,(R Z2196 u59 59),Z3410⟩,⟨⟨(R u70 Z668 70),(R Z4065 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1493 32),Z2421,Z3598⟩,⟨Z898,Z1699,Z2753,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3829,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z957,Z1760,(R Z2832 u53 53)⟩,⟨⟨(R u1 Z373 1),Z3922,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u56 Z2017 56),Z3257⟩,⟨⟨Z528,(R Z4004 u115 115),Z528,Z528⟩,Z1410,(R Z2299 u46 46),Z3446⟩,⟨⟨(R u71 Z714 71),(R Z4104 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1535 32),(R (R Z2566 u49 49) u58 58),Z3642⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,Z1001,Z1854,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z428,Z3944,Z428,Z428⟩,(R (R Z1214 u96 96) u120 120),(R u57 Z2081 57),Z3325⟩,⟨⟨Z579,(R Z4026 u115 115),Z579,Z579⟩,Z1440,Z2365,Z3510⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4129,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1572,(R u56 Z2653 56),Z3670⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3880,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),(R u70 Z1938 70),(R u57 Z3106 57)⟩,⟨⟨Z466,Z3962,Z466,Z466⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2167 u105 105) u122 122),Z3373⟩,⟨⟨(R Z628 u69 69),Z4048,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2390 48),Z3569⟩,⟨⟨Z854,Z4166,Z854,Z854⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R (R (R Z2696 u100 100) u114 114) u115 115) u120 120),Z3733⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3904,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1105,(R u7 Z1974 7),Z3204⟩,⟨⟨Z500,Z3984,Z500,Z500⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),Z3417⟩,⟨⟨(R u70 Z676 70),(R Z4070 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2427,Z3611⟩,⟨Z905,Z1707,(R u56 Z2767 56),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464409 ok2464409)
