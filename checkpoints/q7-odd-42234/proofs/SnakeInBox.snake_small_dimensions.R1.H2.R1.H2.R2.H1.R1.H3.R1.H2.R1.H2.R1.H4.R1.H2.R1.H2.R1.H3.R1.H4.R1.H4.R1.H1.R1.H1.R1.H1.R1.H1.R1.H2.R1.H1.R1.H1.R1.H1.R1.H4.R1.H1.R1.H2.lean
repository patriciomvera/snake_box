import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 589841) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 52232909938719)) (node (node (lf 1433735) (lf 3506485) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 131407277777063)) (node (node (lf 18143619768329) (lf 3424613) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833321) (lf 7315497035) (lf 139104127639781)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 14295802005) (lf 132507057856689))) (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 516143) (lf 14966988961)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 1736776) (lf 12684992683) (lf 12684992683)) (lf 1026932878448541828) (lf 136904835899561)) (node (node (lf 7969822190145161576596) (lf 3309935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782372) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 12819095703) (lf 16107217008) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 136903762043093) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 136349643374616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238511067168) (lf 6778806307)) (node (node (lf 10182728842672787832836) (lf 3457353) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468971) (lf 16913170556) (lf 7449468971) (lf 7449468971)) (lf 1035941177349128326) (lf 13355938164705535279146)) (node (node (lf 120409073885339) (lf 3375481) (lf 120409073885339) (lf 120409073885339)) (lf 4228276263) (lf 16040730831) (lf 132507192090855)) (node (node (lf 12953329817) (lf 12885426183) (lf 12953329817) (lf 12953329817)) (lf 33539064504365) (lf 1558296054712582170) (lf 1711436585126035516))) (node (node (node (lf 1417349) (lf 3424553) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728417) (lf 128108474179749)) (node (node (lf 47830433718291) (lf 3539287) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 12175328519692063703115) (lf 59930565189677)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 8120705081) (lf 16174948557) (lf 1657386792662171728)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 16980353243) (lf 17249050865)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 14362001425) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 6376054815)) (node (node (lf 1695919) (lf 3424567) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 1630403) (lf 1071984270166769830)) (node (node (lf 10330428900450345598984) (lf 3408231) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8855234388183685070992) (lf 6241755205) (lf 139104127639725)) (node (node (lf 4228112411) (lf 1736837) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 990910679573102740) (lf 132506789224625))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 92369177608216) (lf 127005338427555) (lf 127005338427555)) (lf 105565935583406) (lf 14832836769)) (node (node (lf 3422740499) (lf 3473729) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 15435874376) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 1117020816129425576)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 5436465223) (lf 7584211051)) (node (node (lf 1318945) (lf 16912523388) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 136903762043033) (lf 141303956185273))) (node (node (node (lf 684626317392527492) (lf 3211553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318121824393) (lf 105564391079976) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421857) (lf 7181459523)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 131407546245291)) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973103820838) (lf 14966972615) (lf 132507192058031)) (node (node (lf 2885984291) (lf 1736711) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 121510733373595) (lf 1153060608667254972))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 127558718357668)) (node (node (lf 5838725143) (lf 3178845) (lf 5838725143) (lf 5838725143)) (node (lf 62125695672361) (lf 131956831289446) (lf 62125695672361) (lf 62125695672361)) (lf 129206375243971) (lf 62129722662989)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 1745091) (lf 1657386792661942320)) (node (node (lf 55528894308389) (lf 16912449543) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 139103053766813) (lf 141303956250817)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 14967070879)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 117660629778496) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 132506789404901)) (node (node (lf 88520954912905) (lf 3539303) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 13758980293) (lf 139104396091597)) (node (node (lf 6375858207) (lf 14630821978) (lf 6375858207) (lf 6375858207)) (lf 864792845361676440) (lf 188022797295638) (lf 9445818464107209818288))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 10201137176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1581121) (lf 999920078052524192)) (node (node (lf 1220755) (lf 3178821) (lf 1220755) (lf 1220755)) (node (lf 8707709976289488486564) (lf 16912449608) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 61030211084363)) (node (node (lf 50031738707987) (lf 3539313) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524836) (lf 7449731147) (lf 7584211023)) (node (node (lf 10625612834976808796176) (lf 10200743943) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 855787295844155546) (lf 16711884953) (lf 140754200232120))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 59930162520101)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 1477224663142154248) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 1396149972701069334) (lf 1712209) (lf 1080995317913796782)) (node (node (lf 3422871587) (lf 14630469639) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 999920078253801626) (lf 901214))) (node (node (node (lf 385031) (lf 3309867) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3162463) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 136355146301546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 1761427) (lf 132507192107217)) (node (node (lf 88255274414894044026257412) (lf 11274616849) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138605) (lf 16980353229) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 15704342545) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 17248805085)) (node (node (lf 1319057) (lf 3178813) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 128655746220096) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 132506789404841)) (node (node (lf 119309428007061) (lf 3195245) (lf 119309428007061) (lf 119309428007061)) (lf 417811) (lf 14832771277) (lf 9298240007368016167116)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 14564384967) (lf 24831082546))) (node (node (node (lf 581639) (lf 3490073) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 125354526933016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738221944865) (lf 1153042465383121056)) (node (node (lf 15944596496403) (lf 3342663) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 15436775526) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 61030076801099)) (node (node (lf 102815008792731) (lf 3473779) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 100949364644900102929465414) (lf 7449960495)) (node (node (lf 12953329823) (lf 12080021511) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 52233044189211) (lf 68726792364093))) (node (node (node (lf 9887797121271134814212) (lf 3227943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 1603336999258325028)) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 62129722712165)) (node (node (lf 2214830101) (lf 3441021) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 12396716465226540220432) (lf 1974385)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 1567303803656044572) (lf 7382745150))) (node (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 12482838586) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 1612349146651181094)) (node (node (lf 963857191810515078) (lf 3514795) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751783081) (lf 138555109113976) (lf 106114751783081) (lf 106114751783081)) (lf 1053962173398212802) (lf 132507057873125)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 14564368581) (lf 132507192074417)) (node (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 9298154428528259072156) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 1187912) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 6376087631)) (node (node (lf 1695879) (lf 3522869) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 128108608413863)) (node (node (lf 18143619751945) (lf 3457381) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607917) (lf 5436448837) (lf 130307900350669)) (node (node (lf 4228128799) (lf 589829) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 121510599237829) (lf 141303419347153))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 16644186232) (lf 96218610196643) (lf 96218610196643)) (lf 516127) (lf 17248805025)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 14362001480) (lf 15906218155) (lf 15906218155)) (lf 1026937276495052932) (lf 136905372803241)) (node (node (lf 7969822186296669536392) (lf 3342703) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782356) (lf 8707854109071898132676) (lf 9298240007367613317292)) (node (node (lf 14966579351) (lf 16643981317) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 119311441764505) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 138548666662936) (lf 97318121824421) (lf 97318121824421)) (lf 11806208974138999439392) (lf 7181492323)) (node (node (lf 10182836931262867980292) (lf 3490121) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 1035945575395639430) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 4228276247) (lf 13893198023) (lf 132507192090831)) (node (node (lf 7084274890716363292816) (lf 12886007872) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 1558297154224209946) (lf 140754468831452))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 12080185396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 130307497435301)) (node (node (lf 2080579607) (lf 3359067) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 136354743648356) (lf 62125695688745) (lf 62125695688745)) (lf 120410416455883) (lf 68726792478797)) (node (node (lf 6241624093) (lf 1105925) (lf 6241624093) (lf 6241624093)) (lf 3825541145) (lf 1080978823360118928) (lf 1657386792662171696)) (node (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 14832853149) (lf 141304224686273)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 14362484822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 12913148743045081579550)) (node (node (lf 927837191354318982) (lf 3473719) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 1663171) (lf 127558852591782)) (node (node (lf 10330428900450345582600) (lf 3424615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8855301943827497320592) (lf 7315497029) (lf 139104396091621)) (node (node (lf 6375596059) (lf 14362001413) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 1761367) (lf 9445818464107210014928))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 98966247473176) (lf 783718705347707014) (lf 783718705347707014)) (lf 105565935583390) (lf 14832771233)) (node (node (lf 10109040946669330530323) (lf 3522881) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 12684992677) (lf 15704342600) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 1117024664621465768)) (node (node (lf 50029725442067) (lf 3457393) (lf 50029725442067) (lf 50029725442067)) (lf 103916265447589) (lf 6376005711) (lf 62129856929839)) (node (node (lf 35736342749209) (lf 1187847) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 16711885013) (lf 136904835801273))) (node (node (node (lf 756683911430455428) (lf 3277089) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289447) (lf 11274879016) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 7181459491)) (node (node (lf 99516339626131) (lf 3293515) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154308) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 3506553) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103820822) (lf 16040714439) (lf 131407411994831)) (node (node (lf 3422855203) (lf 1736839) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 14967070923) (lf 139104060407996))) (node (node (node (lf 253969) (lf 3195179) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 125356405981236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 129757741613220)) (node (node (lf 84023517438318590189256710) (lf 3195229) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 136354877866086) (lf 62126769446957) (lf 62126769446957)) (lf 129207314784459) (lf 62129722662957)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 1745043) (lf 1657386792527724592)) (node (node (lf 55528894341157) (lf 16912539772) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 14832804045) (lf 17249018049)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 15302008932) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 14967038159)) (node (node (lf 401425) (lf 3391803) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 119859653066816) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 136904835916005)) (node (node (lf 101715631349909) (lf 3359083) (lf 101715631349909) (lf 101715631349909)) (lf 3557187603) (lf 14832738507) (lf 139104396091565)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764072) (lf 188022327394326) (lf 9445818464106941382832))) (node (node (node (lf 73735) (lf 3408153) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 14228324376) (lf 1384489) (lf 1384489)) (lf 35738356260913) (lf 1153043565163249824)) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 14363033686) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 61030211084331)) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524820) (lf 6375989319) (lf 7584210991)) (node (node (lf 10805829789) (lf 10201653272) (lf 10805829789) (lf 10805829789)) (lf 103366643761306) (lf 1117012018962530456) (lf 136904768684216))) (node (node (node (lf 368669) (lf 3309861) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 59930162274341)) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 1477224663142137864) (lf 129758144315562)) (node (node (lf 1946378261) (lf 3375485) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 62127843434569) (lf 1080995317913600174)) (node (node (lf 6644097059) (lf 14630838362) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 1810525) (lf 901182))) (node (node (node (lf 647175) (lf 3178801) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 56631493189671)) (node (node (lf 118208171532435) (lf 3277151) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 138554169589866) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 14832378013) (lf 11274616837) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 1794243) (lf 132507192107185)) (node (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 16980353181) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 15704662122) (lf 6912548903) (lf 6912548903)) (lf 516155) (lf 14967087265)) (node (node (lf 1450129) (lf 3195197) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 136904835915945)) (node (node (lf 119309428072601) (lf 3309933) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 14967038151) (lf 2039929))) (node (node (node (lf 1122439) (lf 3522841) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 126454038577176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 96716463925156082222497824) (lf 6913040483)) (node (node (lf 29138736029715) (lf 3375433) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 15705210986) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 3506547) (lf 120407194837147) (lf 120407194837147)) (lf 4228325415) (lf 14027448523) (lf 7449927759)) (node (node (lf 106113677893785) (lf 12080701492) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 1558297154291458122) (lf 208915598770268))) (node (node (node (lf 1286289) (lf 3309863) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 136350717116456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 1603340847750348836)) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 68727060930667)) (node (node (lf 4093911069) (lf 3473789) (lf 4093911069) (lf 4093911069)) (lf 8120639541) (lf 14027448525) (lf 62129856946257)) (node (node (lf 93469629776035) (lf 15436144742) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 1567320846287601692) (lf 141304224751857))) (node (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 14228602938) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3228003) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 1679437) (lf 139104396091627)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 14564368533) (lf 132507191877809)) (node (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 1826911) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1736721) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 6376087583)) (node (node (lf 1433759) (lf 3359031) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 128655343566906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1614019) (lf 130857454854342)) (node (node (lf 10330428900450345598996) (lf 3539301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 132504104607913) (lf 6241787981) (lf 130307900350637)) (node (node (lf 6375612447) (lf 1089608) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 119311307415701) (lf 132507057660081))) (node (node (node (lf 303109) (lf 3391763) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 14832836817)) (node (node (lf 3422724115) (lf 3408193) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 14630469704) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 1117024664621465828)) (node (node (lf 7969822190145161576584) (lf 3375473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363446580124630417428) (lf 1695823) (lf 1957999)) (node (node (lf 14966841503) (lf 16644087928) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 16711885015) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 98967321215016) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 6913024067)) (node (node (lf 10182836931263069331460) (lf 3539273) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 13355938164155175485482)) (node (node (lf 120407194820755) (lf 3424633) (lf 120407194820755) (lf 120407194820755)) (lf 3422871575) (lf 14966972619) (lf 132507192090799)) (node (node (lf 1335331) (lf 589831) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 14832853195) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3506473) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 14228553780) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 129757943210180)) (node (node (lf 5838675991) (lf 3391835) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446959) (lf 138553766936676) (lf 62126769446959) (lf 62126769446959)) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 85837127663781805736280084) (lf 1089543) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639529) (lf 1761493) (lf 13577312605488510795824)) (node (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 139103053766869) (lf 17249050817)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592315) (lf 14967070935)) (node (node (lf 1187857) (lf 3506487) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 12885491776) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 84122774184073) (lf 3457383) (lf 84122774184073) (lf 84122774184073)) (lf 434227) (lf 7315628109) (lf 132507057823949)) (node (node (lf 4228112407) (lf 14362386518) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 52232641372183) (lf 9445818464107210014896))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 102264782405656) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 105565935485086) (lf 14564335777)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 16107044936) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 1117024664621449384)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 7449747535) (lf 7584211047)) (node (node (lf 35736342732825) (lf 1105937) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637226) (lf 14564368537) (lf 140754200363224))) (node (node (node (lf 237585) (lf 3178789) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 14228455464) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 106993846205060452603936802)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 12101424440460528091144) (lf 130857723322570)) (node (node (lf 981871590655615122) (lf 3539321) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396146674166186006) (lf 16040845519) (lf 131407411994799)) (node (node (lf 6644080675) (lf 14362001415) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 14967070875) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3244331) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 126455917625396) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 1062977070777794724)) (node (node (lf 87421443301523) (lf 3277149) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 138553901154406) (lf 62126769446953) (lf 62126769446953)) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 1794263) (lf 132507192107241)) (node (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 16980353237) (lf 17248952513)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 532543) (lf 14967038111)) (node (node (lf 663569) (lf 3440955) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 125357211287616) (lf 7315267629) (lf 7315267629)) (lf 11953832472922519257092) (lf 128108608659625)) (node (node (lf 119307817394325) (lf 3391851) (lf 119307817394325) (lf 119307817394325)) (lf 483379) (lf 15906480331) (lf 139104127590605)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 1540282755446259734) (lf 9445818463007429755056))) (node (node (node (lf 188423) (lf 3424537) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260897) (lf 1153043565163184288)) (node (node (lf 1269907) (lf 3227973) (lf 1269907) (lf 1269907)) (node (lf 3288719403) (lf 14631469146) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 59930565173323)) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 7449731143) (lf 7449960551)) (node (node (lf 106113677910169) (lf 11274616839) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 1794139) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3162407) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 126455112319016) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 1603340847750594628)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 130857655943338)) (node (node (lf 4093878299) (lf 3391869) (lf 4093878299) (lf 4093878299)) (lf 4362543157) (lf 62127843418185) (lf 1080995317645164718)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 68725718605901) (lf 770110))) (node (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 138550545711156) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 61029808136231)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91882494649641645356941328) (lf 136355548954736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1053955576194228418) (lf 110016382146554406048989228)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 1794195) (lf 141303419363561)) (node (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 139103053717709) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912532515) (lf 16107044881) (lf 6912532515) (lf 6912532515)) (lf 4228341807) (lf 14967054545)) (node (node (lf 1712273) (lf 3277117) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 136352327729216) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 136905372803301)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 12819095707) (lf 15704563818) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 999917878962077846) (lf 3080313))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (node (lf 10920724715757726105608) (lf 128653061865496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238779568176) (lf 7181475939)) (node (node (lf 29139004465171) (lf 3408201) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 16107864176) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 3539315) (lf 102814874558611) (lf 102814874558611)) (lf 4228325399) (lf 14027448519) (lf 7449927727)) (node (node (lf 10805813401) (lf 12482723847) (lf 10805813401) (lf 10805813401)) (lf 35738222026781) (lf 1558297154291458074) (lf 208915598770236))) (node (node (node (lf 1679505) (lf 3375401) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 130307766132933)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 68726792478821)) (node (node (lf 6241394717) (lf 3506557) (lf 6241394717) (lf 6241394717)) (lf 4362543145) (lf 132505178595533) (lf 62129856946225)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 14832853205) (lf 17249050873))) (node (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 117660227125306) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 1612349146650951718)) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 5167996997) (lf 132507057873101)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 14832804037) (lf 141303419347177)) (node (node (lf 125906229436579) (lf 12885426193) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 52232909938767) (lf 3416479))))) (node (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 1736849) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 6376054863)) (node (node (lf 1695903) (lf 3408183) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 130857454854310)) (node (node (lf 10330428896601853558792) (lf 3359079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7084346957107568115856) (lf 7315529805) (lf 139104127639757)) (node (node (lf 2080595991) (lf 1736709) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 121510330671253) (lf 141303419314385))) (node (node (node (lf 565253) (lf 3522835) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 17248788697)) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 15301640264) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 1080992019110461608)) (node (node (lf 7969822190145161560200) (lf 3408241) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464594523139899412) (lf 5436465227) (lf 62129856929895)) (node (node (lf 8191210140627843104918) (lf 16912449541) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 14564384921) (lf 141303956185305))) (node (node (node (lf 79791760533807327459983364) (lf 3178785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421873) (lf 6913024035)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (lf 4228177943) (lf 16040714443) (lf 132507192058063)) (node (node (lf 2617548835) (lf 1105992) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14832853147) (lf 140754468700348))) (node (node (node (lf 1679533) (lf 3522857) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 117659824472116) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 129757943210148)) (node (node (lf 5838659603) (lf 3440987) (lf 5838659603) (lf 5838659603)) (node (lf 35737416605737) (lf 128658296356966) (lf 35737416605737) (lf 35737416605737)) (lf 120410282221763) (lf 68727060930661)) (node (node (lf 10805813403) (lf 1106053) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 1794261) (lf 13577312605488510795824)) (node (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 139103053766861) (lf 17249018097)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592315) (lf 14967070927)) (node (node (lf 139273) (lf 3522871) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 14228652096) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 130857387475110)) (node (node (lf 101715631349911) (lf 3506535) (lf 101715631349911) (lf 101715631349911)) (lf 3959857203) (lf 14027432139) (lf 132507057823917)) (node (node (lf 6375596055) (lf 14630469637) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 188022797295686) (lf 8892402629997261095088))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 1035923583082487942) (lf 105563317338136) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 105015844126878) (lf 1153043565163249872)) (node (node (lf 10403094675) (lf 3359043) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 16643981384) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 1925227)) (node (node (lf 50031738740763) (lf 3506545) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 6375989323) (lf 62129856897071)) (node (node (lf 10625473221738958618640) (lf 1187975) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 104466222637210) (lf 136903762026649) (lf 140754200363192))) (node (node (node (lf 368657) (lf 3195173) (lf 368657) (lf 368657)) (node (lf 97318121808009) (lf 117659019165736) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 1876069)) (node (node (lf 99516339658901) (lf 3359055) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 1477220814650114056) (lf 130857723322538)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 1396149973103722518) (lf 8781650092566125297862) (lf 1080995317913796814)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 14698504347) (lf 7449862207))) (node (node (node (lf 647185) (lf 3260715) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 1892455)) (node (node (lf 118207768879251) (lf 3342685) (lf 118207768879251) (lf 118207768879251)) (node (lf 91880723694654925561987088) (lf 131957099724906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 1761475) (lf 141303419363565)) (node (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 14832803997) (lf 1157563659344281792)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 15436226662) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 1004422578034032798)) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 11953940561512599404548) (lf 136905372803303)) (node (node (lf 119307280490633) (lf 3441003) (lf 119307280490633) (lf 119307280490633)) (lf 417827) (lf 14027432133) (lf 139104127590573)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 1116998273120665752) (lf 1540282755446259734) (lf 811059))) (node (node (node (lf 319495) (lf 3473689) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 119856968712216) (lf 26940786663433) (lf 26940786663433)) (lf 35738356162593) (lf 1153043564894748832)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 15302557796) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 59930565173291)) (node (node (lf 10404369013426501156891) (lf 3424627) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103366241058964) (lf 7449862223) (lf 7449960527)) (node (node (lf 10805829785) (lf 11275395112) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 52233044189259) (lf 2072701))) (node (node (node (lf 630829) (lf 3211559) (lf 630829) (lf 630829)) (node (lf 128104984289417) (lf 128654135607336) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744801) (lf 1603340847750594596)) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 50032947060803) (lf 1941613)) (node (node (lf 6241361947) (lf 3416479) (lf 6241361947) (lf 6241361947)) (lf 3825639465) (lf 12396576851988690042896) (lf 1076488969238724782)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 68725718605853) (lf 7382745150))) (node (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 1612349146651181126)) (node (node (lf 963853893275631750) (lf 3342687) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751783085) (lf 138554572243056) (lf 106114751783085) (lf 106114751783085)) (lf 1053962173263995074) (lf 110016824881924623630434348)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 981902380739608722) (lf 132507192074449)) (node (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 139103053717661) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 16107315312) (lf 6912598055) (lf 6912598055)) (lf 4228341791) (lf 17248805081)) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 954875284410613892) (lf 132506789388457)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286629) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 14966579355) (lf 16107044869) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 14564384981) (lf 25233924152))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 131951596797976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779568160) (lf 6778806339)) (node (node (lf 29139004497941) (lf 3424585) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 16644735096) (lf 4228243499) (lf 4228243499)) (lf 963883583311200390) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 3825524759) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 12953329821) (lf 12483354682) (lf 12953329821) (lf 12953329821)) (lf 68723839311931) (lf 12765570287955624935450) (lf 208915598639164))) (node (node (node (lf 1286277) (lf 3408169) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728433) (lf 130307766132901)) (node (node (lf 1677910035) (lf 3490135) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 59930565189709)) (node (node (lf 4093878293) (lf 3539325) (lf 4093878293) (lf 4093878293)) (lf 4362543129) (lf 16174948559) (lf 62129856716849)) (node (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 14832853197) (lf 141304224751809))) (node (node (node (lf 1302663) (lf 3473717) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (lf 11880144576919061954627) (lf 131407277777095)) (node (node (lf 13745439023113) (lf 3391845) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 6241755211) (lf 132507057873069)) (node (node (lf 2214846491) (lf 12885426181) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 14832803989) (lf 132507057856721)) (node (node (lf 99517413531813) (lf 12886089792) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 6376087639) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x322a64ec1c102412c0662a896f0706258c00f8b01130d30760b985211839326e1b687a099332d343ce4c978ffa32564a1879c992730543ce4c91925a2302647c35b12ed32363a38684991731a44bb4c8984221a3a643c7fd1326265c47f8c46990b266c36e899296f3009c0108b7899070aac034468d84221a32640c72518eb10543e94c5f84221a1a62cc7c70f8a0ccc0bb8b1c97fb0e1c3d84bd9870e1eba401c9a310062f6462a896f0b62317a5ecc9a318b2268c401835317fa0d744b986a317b2267a5fecc5518ea25ba401c9a317fa200a606c807120e19ea401cc5512de200c4bb8861004a008c1c6838f12fe25cc186832510f61ff442f8c0d0f5a16bc4c34c0d804a00846064bfd9346200c4bb87eb0fba1f9c4bf89a7133e10545fe4c7f92ae217a63ec96111f931ee012802118f931de4a388da9007200c4bf8c7718f6309a63ec21b047931ee62a85b112dd31e64b088d698ef3164401c80318aa25bc5d8c38710c316c43d8480390c231dc0128021082a1f9c5d8899f12e60bb4401824098ef31544b7838718eb16c43d94c0d981a08f2430c98b18aa25bc1c385a90f62218462c4c1185da0902430c98b18aa25bc1c385a90f6221843d94bd98d421a6c6088993132e0d1c31d872d17b2311a639cb6b11f9314e639899698231a6c5d7899690c3105462a896f0b5203744b48963004a008400f8bb112e630444cf82ed048221843ff88a70882012c0d48124982300940108c110d2e1a7411e899718a6264a5d8c69b176131ce623899298e3080c34f866698df156c291489b92a2226a636c64318d712c433b4c69804a008c1868bbc98cf080c34f86f90ccd30a62958c2898cb0df46024bcf86fa2f3a478c94f11e1318e13f8b0498c30f7c19848f786fa0c14233482391ee1fee03b87fb104531560728c5491870f141d048039306009c01088651006230c3ea858d099d317e1a987b098bb17ec62dc4150fa931663f5897e98af0c341924c55930e15944c54c53986e311a628c70d00d1313e1fa87c690cf20144334c4d8e761f42625c94710c1312662087be988f009c0128b9c988b1c343ca4c438e223072620cb0b10f930fe3968c3d8c7619da61dc63b0cf52ec65d88996987318ec3968678986f307c42f4c358e7a1f4a619c72d0fa120ce612883298630b5c0454c2f8d2e1eb2616c6030e6e1f62615cc25114930a629687d0984f0e043d84c2592ae21ea611c5a50f61308645e8c1f92ae23fa60ec71300d1306e58f885c9833042c60bc94b107323e441c48a3910a25844514c158ffe251241ec94f1079304e4a28947114d304634b86a3132e086c4b94c0f8faa14dc3e9483f92a220fa606c0250042086c120899705da1a5c4cf4c0b8bfe302620587d4980f1cc43e84c05860a11ba601c5ff0fa92ff60128023079e0ca443d8bfd10f9300639987d297ff218c21e880111512ff63fe87ff114a25643e9843d0eba1ef25fdc949168619e25fcc3bf0f7d2fde400886297eb1e6443c896112652fce38b806897e31a6c5f7c38b0f5d2fb62fd87d097d717d43e14be992862f9e4ab895497cb16945f1c7eb0f592f862d087b097bf2214403885d04792f761c087ae97b72c7c43c4bd991fe19e45ebc7fd12112f565ba823c97332e644314bd38aca261a5e8c5fb0fa92e561a48b9511092f3e1828470979b1c943434bcb96960c82441c80511052f261c58bc7860a09825e2c5a516e12f0e2fd87d89783250c3d04bbf87ee01a25dec7a31286255c43d832497771f7c3d84bb98fba1ec25dbc3850f652ed6481887e97631f9c5d84bb38c861cd433b4bb1933e2ebe39687d2975b1b9c4c94bab8cee2ea65b58940974f2d343d14ba58ed22e8e4a28ba1928e24a25cfc4af0ced2e7631d8658973723045ccc92d12912e5e2d587ac972b201c5b94b93927e21625c8c39f1123201c4484b8f8b1e14d43e84b8d804a008c1924b7596ea218a5c5cb8710c92e2634987ac970f200c4614b858e021f125c1c7250fb12e0639287d296ff0e043f487ae96fb185431b4b7b8c861e625bcc4b1099d17f62fe84b50b1d2dde4608b75900225243d14b7392821e8a5a5c7a3169621ea5b8c7e70f5921be421891f10dd2dbe18783c506412db6322879896d725844834b698c76195a5b3c6ed0dde01625a7c513169d2d9615a826896c719a4333851f0e1e01a25b0c6690cce147c24f4b5f84fe1b525aec63d0db21afa5adc2250d361a2a5acc74701152d5e3a086d496ab18f436e86bc922725844894b538a2a0a8c0344b5192c221725a7c5150f852d3647f8b4b92ae250a5a4c0e901ce2d025a3c3490cf22d164458b43925a24325a0c21d043e2c4e5898008967f077433549039002240a59ec0e506952cee10d8348967319ac33286a1040d2cde2ba857300392cd62f3806896670fbc58e4b318d9e1b54157851500d12cbe40d8b2d80b21fde3fb880e9657089c16e4b298e4e19e23f8c7f100112c9e27886d2964b002402c87f1129e2032591c94f0fe12c864a08b1f92c2221258ec7090e0e01a258dc3df075d2c6620d87d2962f1b9c58ac3cf0f792c4e03b87f512a2206a588c7f7161f206c03b4b0d8f762c2e3ff8958961324cc4b08940960f120c3664b058ade15c400e4b03844a1a2a580c5690ad6034c00e8aff83ea0cd257ec3610f412bee1ad836114c1) (q (ReplayFast.packedGroup 6 0x34626dfc9350f312d1e3218b469b7b07dc3334c31807e30c25dac1e9176a351a6ddc5d1091613d2697c63b0c7a2b9a678ccf11a5e348a6dcc94f10312ed65da83209b6f120c27a4c738cee31cc32a4db58f3234bc2c74db3861e0c826d8cd890b1d36be36e87ba9b5b0bb43b54dab843619f26d4c0e50b2536163b08d85124d369e2c684d09203251c4804da58e4a2c6241ac9471069368e1868cc706aa36726afc6e7187e357c3dd4da1928e22fa02dc5dd00b5367e32187351a7136764ac88890695223e456888e9b37016c6ccc5dd140d365e20d834a9b2b1c943674d938712119a6c2c9571b09364666b84669b1f02cc1d74d8d891613ca6c5c58f0cee36265a188dc9b0f15945054cc98dce33226c1c5ff0b2d236e1128686873b1ca463a405b9aa6016c02e85f90aca0e72313c6930d0d0e7650785a3013a189c04c8d530c6e174c1ce83b7141617fc51387bf12b2251c46d89450faa360c51187eb1a15360e2c8833d0f410e7650585a3013a189c04c8d530c6e289c50785d31b0627fc3f58a230f3a250c1ce89570dae36164aa87ba9b07282c5078d3d8bfe316a1cec5ff128625044ab896111ca0e7235ccd270f490e7635c85bd0faa04a4205839d1a79360604e80990c6d35fe3b48d7d925a24aa6bdc5ff1a1935e63ee87ac8c4f189c6704d7784061a543344d7588162eba6b9cd4b0cd535c636c8d6a9adf03941af8d23082a33ae698834a8c4f189c6754d6d802e006c2bb4627941e17fc3134d6b8c7a195a6b4c6950cc9359e1a3867c9a83207403b4bab8962164a3fecbab0f39189e5078627135602344b485d31a821e844a1894112ae25844aa88e511ae16f43e887d50b1e16441638535031a01dc40d8951101e281c2f68a270ffa1eec3df8a1f02aa2d9a6b2c6910cc935063138353013602643ea840b08de35026b1c7250f21358620584669abb1cd43e84d3b88361f5263fc6db0f752f8663f895496a31b5c3334b23878a1efa499c0091646211a30cc799047a2d4449945a38b46281c03e80790bba185a2d1ca070c3234ec2d18be11445168e30c8d53144e281c2fd85d30b46357269dc6191aa6289c50385fb0ba60d4c69d8d5d14451ff604e809b0f3e250c3fe89550fa21eec39286d70f212c363cf86e71619357604d80990faa316c20589ff08da0edc6694d3b8b421eb46ae8d3b1425357662d8d5d13fe0e044fb4d5f96d6254a69dc69d0d2634ec50f4d5d861a0d4c04d80990faa316c20589ff08da0e2c1db89f30f7e07a46adc95f11060c826acc9611249168e04c809706a60d6c1b389f713de168c6abc0d3024d3556586879e9aa717b45034d518e4e190c33b4d4f861a0c826a6c6d70f89352e10186aa9a930e4c06983969a8f07a45b44c7d98fa22126a2c5a917f9350e60483ae9a830d844ff4d3f99461b3269ec3af13f534ee6198a169a73086c33c4bd784361e6433c8bd7126922264a388889217251c4854d37981211b269ac41b0fb11ae647189330b761e643e884d50d721c943668a1a9a67103c3ea4d3191be23e44464d2f91b2255c49a4d2d876e1efa695c1e9065134a6176823e9a4f31e44a04d2585da1d8a691c0e50b2134861db83209a3f174c31a4d1d97b60d2a68dc575029534661c287ae9933326432b4d1780b21374252880c9a2b1e945a6865696131e6458487a29a2717843e34d118e52343e20787d29a1b1ca43e84d0b98b627fa455c3670f41201640288aa99d733ac5114d09861a341e20a83489a0b1ca466b4b0b96162402681c0d3066d3406249865499ff039467ec40d069533ee3f087c299c333845034cf98fc21f3267bc21b0cf533d634b87db0f5d20c6084888512c220c2679c6dd0f7933c618a879897432e8441a4cef8c7a1b6432a4ced835a02fc08247f592a21fd2597cb2f00ed33ae2d58a0699d30c341a546c58d8a1afc28084dc99cf1cd463a4ce5817e0c8a403c907100e25043ce4ce38e6a19e2670c59f1415337e1b6830f07720c8266ec80d00b1336e2fd863499b31ca450f4cd788161f4a66ac3cf06da334e66587be961b2c344a24b119622203a668c3730f411fce20583ac8fe31fcc3f84ccf88160edc2364ccd8962163a665c9590fff1ffc4a287a099931eec64bcc9712a9331e1e787be998b2c34480492180ee1cfc41088f51241231e5da8656894b253c46344038906144425244018806018c2004beb8fc6330c5df871117d5330e3e387c50bee310a622c56118892efe1fc8bbe998315b42b285f8997f1d241148686997732ec65ec5f10e2a1f0a65dcbf3196d32e60df85f30c6532de3e187c50be62efa646c4bd191932d629080690be61c82659c51d093d32c600d84bb0d0a1a2c3a4822a995f1d243c94cab994e1c5438b8caa995b329c389871119572cd40348ca987f21f1a653c7c30f8a0fdc59a4ca58086042a64fc195034211b259ac5e91669322e4a98bd3900e24cc3cc4b0187120704092480190062c044b9836510012de61fa83329003200c6458c5512de2c044c380dd003e258c4b4804b100225fc1bf80d30b5a048a4c1c2fd085d218e63f887a90032c04401897313062f4c4c58377004a00843d289491002218c01388c1099e129c5bc8997047a0844640868e991f17ec6514b598e922d62580cc9f10062c046474ca38e4a1f42650c0d30b5a048264fc8031602) (ReplayFast.packedGroup 6 0x8cc4e58a0713120f7c6fb846908d62adc16f82f905fe06fc0dc81c1011601a45198e050f3a250c4a4894112ae24b44b089551256221446b881d0ec637cc36b8e08903b2ae42ad8525140a272439287330e522aec40e84e51566184c25e854e9b7336e403b4e2989ca1b32713c2a30505382e6fc8b669c0f0c344e58a07131211a423783b703820c84519804903ba039470582589bfb1444335445f88be1fb455e449789a2134c23a849696230f5c3df47f7858e0b141a4445f920e2afc5508431046628144c389c908be0d4c1c4837d146629941868cd1128625244a08957125a25844aa887b1256221446b8dfd156603941a5842108461f945608df91c021f443fb860716222d9a700c421046628144e4872d0e6220726fec907157e2a8422f838914660df45328cd1129224b4495894312ae21ec4aa830d08b60d4c2188233140a261c4e487e515821194406c7d30842108c3fb86ef1bf22d9c406880f129e254440c887500ee0bbc2a987689bf302fc1eb832288cb272c4c487291c022aea22fc907157e10c41198a05130e27242328ab30f3a250c4a48957125a255443d892b08be1f945608dd50fa61f44210860700ee206c40c8951129e203c4398e290dce2d9c55b8df714ca0c341ad8ddd87ae380c3df445f920e2afc550846515661e744a0896111ae2524496892b1286255c43d895511fe117c50289871392281c4c487250e661cc43948abb0fca2b046ea80771036254440788eb1bba0b7c17f8dfd0dae1b9c5b386cd156e053c6fb806914ca1444186835b07ae37e43364dfd940a261c3de876b0f76058c2aa85d900b217fc14b83d50b1e29942628df70cb62ada6eeca050e6227243998907157e1e746ea807710362544407872d1282258446b88851286255c43d8955130e37f40e084671bba0edc1ef87bd0f7e29945b3830d1c0705841914dfd846628144e4881d146511967018907157e08cc4e5898908ca1b6c3738abb156e37dc532830d06b61e7c4a1895712aa21ec70086e7139628144c38989076e20540e28b0488cb117c4838925157e119416f8dfc98a3075c1d6446588ca381a492c9cb140e2624392872d15721a1434384bd0976089c112808b003a18540dc814301e6069a22fc45f1c05205637787bf06420c8c0f7816110a620545b347f78f7a1d8449283d707aa15543fb4b6d80b2205647a881488bf241c55f8aa1086208cc50289871392117c559879d128625244a08957125a25844aa89351256235c6ea8e270fa61f44210860700ee20644a788731c521b9c55b8df70d2a299455c830d06b612c45b68c511692164a714c7bd0ec60a4c1774e278f3a37544a0896111ae22144a4892d1256250c4ab8955046628144e487250e661cb43988ab900ee1a5440d8ab712a21b9c47587bd0f760edc0b1881d1466070423382df04961dac3478555094e1764580c5ff0b1d20760728367103a1642232c3b708c21ef46ee8cca88bf241c7138abf1c520b7c232845f04ae2c0434a8ab70dce37f63b18d8f992624a2580c907157e1d641198a05130e27244c48ab90d4a193c6fb8a6506b637f43cf8a331292169c4968b01024e24ac6c787690fa2036c2a885fb02ee18c2714c9071c4e2afc1198a05130e381c1db83df08c229946ee830d0f3e250c4a48957125a255443d890d0f7a1efc19083230dce1bbc0b08ab716ce1a544088ab9127e087442881ee9c0f119c0df81b91c0e0eba713c9cb13121c943948abb1c02318e4e58a0713120f8c6318b309c471b6c3de4df58c5a1e5261fc78d0a361e4a611cdf714c924963b187bd07aa0bba483c38b0fd61ebc4c48a0707161fac7118ac118462acc55086a10d361a8c55b8ab9157a12c461f8909120e255c4b08955124a37d2712c30d01ca0d641a68d310b2922fe4a388bf09a1308e3f5838b1845388e1f287c50f8e11a423582a90a4205cc0344e218b521ec26f1cde30ec1387e0df846c8feb1fd40044e1d85de1fde02c87f710e922d649f88b49c370ae415b83489bf709f41d6485988d237ec131481d8c121f3c03b834f0696207418b893f10b2088270cc9511165385e1f28dcd0f91385625386889c2707641d64e1181ca28ca707c95712aa1ef2706c29f0759382e108834c9c131f145604dfd86b61e7c4a4892d121a1cb410e892b1286255c43d830d0fa6108c2108dfc843b087432386789c0f15b42b8814c9c0b28cc1b3872d0f3e250c4a48957125a25544958df315820f9423482df1a9a1d8a701c7e5158138065828dff84fe0eb26fec72d0ec61da43778c2900ee206c4a8880f109e2d9c0f780bf064937ee1db8df983ba0c826fbc20318c137d63968df38dce1d8c3de82df076e11a26f8c1b9028e069a6f7c6a30f5d37b635087ae9bd70edc3de4de98dce1ef26f3c6e71bc935666ac89069bcb1d8c6f1c7bd1bc32f9c4934ddf876a0eb40b58b309bbb0d4c1ad8a6507be119a6edc6d70ed5314648388850cf219f43cb858d06991c6e3878c508e331c64033871a892b195c32d863f0929376618a841b074110ae03280630e3910a621580850851375e258879d1a4e16526eac4231ba718243ea4dd1897e14f42a5878e9b9f17dc2fa80689b9b17c42f980689b97019403383fe9b930cd4198817501ad371e54283bf15312d865b0802f0cd137161ae8dc3862a10341a44dc18d46))) (q (ReplayFast.packedGroup 6 0xdf46fb4b37805e32ca25fc041097d130e02084c28983010426044a3805e128a025c03b0095158e04e856281b300ac06c40d78056035a06dc02b01b50c2604d8308860f026c18341c38132070a024c03b00910a261448b6481eb00f407a40f7807a03da117c03f045d08ae01f822a81f300f407c449f805e127a185c09b0615083e016820e845b00fc1164231807e08c2250c02f09410836016820c841300b4104420b805a082a103c02d040d2cae2888db6880700bc20149558d421eca49ac797062e07b432b48ff80ce102246bcabb110b1ca43e9445f88be272c5038425084e022c46b88ff110a0c145ac86990abe1e4a442c8ff11ae117c4e58a07084a109c045840b110a0e2c1c4844f06fa299418687d3157e0d4c3928b2b049a1a3c29e84bd0a9216cc31b4885957a23fc46b845f1396281c21284270116102c4c48935157e25545bd8a65061a0d6c3e9840b13962624392872915762cdc55a879f1282258444287d5069217fc1088ab3160b12f4347495588be102c3e9845f15822afc47f88d71396281c21284270116102c392895514ca0c341ad8b2b0d2a2adc5828b0c92ab23fc22f872515822afc46b89cb140e1094213808b081637dc55b86e70f3a250c4ab89550f762c163ea85d30bf62c1429e84bd18b318d431781c10b652dee1f28df718b21f143e38c61085614840ff8068966f13bc5af8b36926b23fc46b8bf09257255c49a8b7a91ff24ac55c88d708be272c5038425084e022c292840b0abe353455f8df31aea0e241be8a3314ca1f4c1868305157228144c389c90e4a1e4c3c8879f15421a7c36b894312822adc4ab89610c7623fc44286550faa0d241a5848f031e037c5a04d759396281c22f8425084e022c2af8305081635d46ee87d29be70d6c1b38a6514660f7c0e08bce9bbb281c4c487250e6a1e443e48aba9aeb0f8c0df84709a9b0e2c6f74c638df61f12611c3e510b211c260ec1bb08e125162a6853f0f2524b63c685410f29235e3f6845f08a21fac55f892d0816251434a8df711ae299418687d316571c9434382111729251655e845f08161f4c3f58abf156e1f9456086e70e4a1ca455d879d128a251c496845f0fca2b044e58a07084a109c045840b12b21eec3ea85d30bf62c142a184bd0daa2acc1d585ff16552c164e589890d1e08945828ab30bfe2cdc55a4b05939626245824b6789de1d2c3664b2b8ba22ad2496c7ed12572ae422f8d75157924961ac8b3c901b20343d049158bf618c2486c4210fa5241e364866691af0d4c1ad8c2291830c8443ec94710f921ee2ff8ab4903b255c48a480f8e061b342888664901b383c4a14465833e0eba22fc45f140e26242328abd060a21ec40e8465157a241c55f880f071228cc1be8a6519a2250c4ab895508be281c4c487d10bf620341db83e308b20f843df80690ba620662b08634901b241c55f880f071228cc1be8a6508ca2af41828cd11286255c49a830d08be272c503898908da06fc0dc88c110322ae45038989101a2dec55d48c1861a272c50388c115762d645bd8ab891831d143a1808a903b119455e830508be281c4c4881d10f72b041f2846d10b31f1460e87c6903b1c942328abd060a241c55f880f071228cc1be8a6519a2250c4ab895508be281c4c4881d076e0f8c1f087bd00d21b5c2b08790903b1c942328abd060a117c4e58a07131211b40df81b910322ae439a880d1575206634c8793187e1e342af806901160a8c595480d8f921e441d6856104ee01a23e4c6fd0dfe01a2232c907157e2a84407838914660df45328cd1128225844428949125a24ac4a1895710f60d4c22f8431046628144c389c9140e2624232880d15820f9440c8abb103606fc2f9846d0f920b7c36b8762903328144e48d0d0fa606446a6830d0ec61d8470d855300ee20644a7887305de0a4c148832090372c743e2481584ee0eb2406ccd1129224b4495894312ae21ec4aa830d101911963948abb0e4a241c55f880f071228cc1be8a6519a225044b088d7110a0c341a988151566318c232481581ca38041a5480f88be241c55f89cb140e26244078abd060a11a423783b707be0f941f183e103822994560806900920c341ad879f0ac2250c4a48957125a255443d890d0f7a0c8442c86d703ba1a7c34c879104b22adc55c87250422194433c480f920e2afc22f8aa1140a261c4e48a0713123814532835b0f3e250c4a48957125a255443d892b103a205416f82ff0ed21d8c2a986d7101e385c560480f86b60c343e98421084601dc40d8951101e37745b348b382c21efa40ac81d120e2afc7028a6506b61e7c4a4892d121a24ac4a1895710f62554186845f0466272c5028987140e2624234846f076e0f940e08ac1009237cc42c87bd156e205434a821d157120767028a6508be281c4c487291576381c17f881d15820f946e6846b0f9206fc58e481d9c0a299470382ff05f21cb455c87310e66241c55f835b0f3e25044b088d7110a252449688c11286255c43d8955061a117c5508233140a261c4e4881d0eb61b9c3768ab70d2a24945598dd500ee206c40c8951129e203c45988091c16011424b481d8e5a272c50389890f7a0edc23581bf03720704034808b103a28ca703c72915761c944838abf06b61e7c4a08961110a250c4ab887b08be11a47038c63156538164838abf08be) (q (ReplayFast.packedGroup 6 0x2e44776815702c20e84191887d112920ce18783c516461ef428688631dda05740b08df91066042a776c5d90ff223b2431c1e507820a5443182409dd714342ec88ef1db60162774c01311f13b9e009893c9a3b200c68e8b8c97230c3c5c84ee596161ef2771c73515d53b86011802118aa041a440c8811072041a76fc1df16493b7618783c106461fe4051884302693b6e5a58e8497230f041478b9110f13b6635d826a9daf2d0c40f4b8f8c0e2e3a76ac5350b1d3b4e3038c4c9da309ac1d14ecf94e21cb45364ecd94de1ca45384ecb94e222145374ec98c8218fc3fa4ec79ca212ec5b04ec595ee2ebc5764ec383b20a02760ceab163a329a75fcbd311fa195a75ec08f0126090275dc2bb058a08e223cc479115d3ae660a88949c730d2c3fb8e3901d53ade1db87c69d6b1cb454b486f826a21bc1354eb3932a1c04385899d0e522682758cae10e522b7a757ca990e522a6a756c63d15913aae2f48ca89c430e347104ea98c922082753c2750d9d3a960cc846c9d470054008803e9d43010c11f4e6d8cd219940ea8e6c9d3f20fc435826b07463a7605181349d371be474b4e998086134a74bc6910ccd3a060f4863b1a8e1cf47404e9583d23a4e5a58db29d2307a432d4e8f95ee1cb45764e8d9a662a3a745c64716253a263a086849d0f1ce43e94e8586e20f0618783c09d072a543498a969d031964587850b165939fe37b8059123912de23a84b69cfb34cc5244e7b883e1f522d0c5a10f5939e650a89d9165d39de3948b189ceb1cd458c4e738c9222ba738c219042a2c4a737c6690cca39b615682069cd7296c72b8af49cd30bb421e43c18782399e0f283209ccb1cb458c4e6389be129466e4e61883638ba72fc22b1cbb006c0ea8b609cb71a743334e5988362cea72bc2ed06d210f272ac38d0f69394e2a584be9ca31a4c3424e4f9c621e82726c41f083a2cba725c3710f4139264d28a23196e2bc2723c6970f5d39160988b249c7b16bc71e4e43814e170a65bce3b0bee17d458e8cb69c83283c00a8011002623aa4b6c2ed12d938fe18788ae9c7b0e343d84e359c6a04ca71dc7c30f8e0fe458e4e39905e350271bc8af0c762b1a71ac83f161d38ce719837706da2912719ca4906e22982718c36506b629124d9c3b9136538be18a83489c5b09c43684e2b881a0efc21e4e1b84fe377a70bcbe919e5382e06a83f30665382607285949c0f0d9c1b28a289c0b067c0a64e0186f6010c1204df78e3601a46f9c49d0cd5377616a82d903b53746114868e9b7f09fc3e486ce9b6f1f243664ce38c86338a65dcd3b197535d639386bc9a9b34bc36e86549977316c53b4c238c7a19524efc9df15de1b7457049eb805a00ac19a49e78eea1df4366404b812e012a4f1c35d06be28a24efc6db0dce2b7a4edc0e5146d275e18482a913a70a7436749bb802e26ea4e7c3c50dce26fc62087bc9397010401f868e938f1b344d68722938719ac4d4c1d7135126fe0f48b6e937703344dbc33506660aac10449b3861e0da40f48320935f10341ae843c935b1b3415186d493530a7c103496d862a10341ae821b0692259e451843c92c7079c5b44935861a24d24b0c7e31845255e3f28cba803b268400e4951931a25424a7c989129d251e4c08946927f26a449f493d934a24f249dc99d127524e64c28938926f25e449b491f92e2247a48cc999123123ee4ca88fa91f325d447c48f592fa23d2475c99111d5022e4b6808a91cb25b447248e392d6238a01dc029007500c64b280309143007c450404b8052012a024c0290091011e0478046808b023c02240478066011a022c0330089022e4b3808a802b005404540138026022a008c011011500764f1801c92a3273c00e494f939600724a3c9c3003924fe4f5801c927b279c00e493b93be007249cc9c7003924de4dd801c923f26cc00e491993b6007247dc9d7003923e64db801c91eb26fc00e48eb93a60072472c9af0039238e4d6801c8103020400e407f80fe0072020c041003900fe01f801c807700ec00e403180620072450c9630039020e041801c807b00f400e40599142016203bc8f500ed232e47a88ca9027247c40947f9923e1fe2326c93f0c99002649f800890a324fc428482f927e20ba415c93f1055237e4a88918919f254447548c992a22322435c95110d5213e4a8884e905325444144869929e21a242ac94f10a920864a38820915f255c6df40ab92ae02aa456c95711c9224e4ab88928a73258429c447f92c211fa44bc96111c5205e4568816908b22b444b483b915a20ea0b2c8f902c9209e47c88de8f3324f43cc482592761e62410c9370f31207e49c87988c9b23ec3264539919e14e223fc8af08fd05964228164815720940554817904e02aa03bc82100ed204e40f807680b3205c02c4811902201623fcc81300b100263fc800898e718ec6394cb1802a32c25a4c03516912d0601b8b4090b3026442c4ced80823742656c7e3195932e61b58cec99671c9c6364bef8d422fba634c7e519712dee1ad8c6881d700d407542f381260bca178c09305e10bd604982f4836302440d841af812206ba060c0230181030e01180c285df024c17741f1804a07c20f6c02503d907be01281ee844300dc11044b7807212da2abc0950aad011e0108046808b008402240c5804603122acc0950ab12d961c08c6096b3) (ReplayFast.packedGroup 6 0x3a7c1ab8d7f184a22947b58f59881e3d6a6bfce9f1afe3d647be89b31f2715945624f7d8aca2a426bfc7dd0bf62e246bf8a8f1ecb2ae47b0c40f175d35fe3ee8b890bda18bc2a8856515222b1c20782ed1eb61cb46bf88a89ebf2ebc5694e9f861e182430385ff15262744506840f07720da47ad88a7114a21f44498db306460f041d08f850fa6077c0a98b0f0e523a7a507cc690fba17ec1cc89a115ae17fc7be49a18bc218cc3e187c702e2264615783fe90ff21fc7b28f5e90ff26844c885ab0b4a2acc7b089910b5616c43f585fb0bfe283c43f8f6f86de28ca43fcf6f1f2621fc4818d71156d3e4e39487d3156e07a46b88db311fa0e6c4898b5c9edf2aec4c48e3a9ec326442d287eb1ec23dbc73b8ac89edf17ec2ff8a0f1f3526461ab87eb0f363e7c4c88b190e521fac2d18f6f1efe38ea411c8230c1526462d1830f0836347420d85ff0c0e18241878f8516321ca47d081e913220edc6d9887f10f22fdc58f8ebd1f260d2c58780e71f473b245e949919322344c56a49919c761f1c2f089909f43265471d8ade9f3f3d843f585a31f3617fc73b8ac916322f94396869315cd3e6e73b899c93432684634c5ab157926863f589a1143e38ec577835718d22b840f4863d1f353e7639a87d29f371fac1878bf51b660edc7bb8abc9f1b121c2a184be9ef317cc3e34f718c6618e429f85629edf2b242b28aba9ae307a46b84f618fd63d767b787011b361f0a75cc5ab0f613ade1cf8eb90f3d39ae7358d3b1d6e3d5e527856514993ce673b8a569d6f17fc5288567149938ee71d85f31ef139ae75b8f5d061e39aa784cf391eb53ade784830f08623dc475b8af91eae2ac469d8371128625244a0894b0bf630946be8c91163e20e47b08a431eca070456785a70c6618dc28c841b0696158c06e853d0b393ade69d8eb71f1a2b347ccc565157d3e5e5878eff18013e56481881e9f1b17fc7c5cad91f07159c55f4f6d9afa1d8275bcf831cee3e2c75b8aa116323adc7c285371eda18147c64f93806600dc4ea8f9183d208f27c6c3710f3e25245fb8f8712863094742830f171a307c55b89c91d2a2c3c1e18b2d0dd2124c7484f6d9d6e2acc2b68ab49d6f0dc42f68f6d1d6e3a527c5c5fb1f1a39dc7c54f8f812a024c3b44f8d813202746cd86349f1717ec7c58f6f15753e2e2f68f8b0132027431a4f8b9ede3e262b28ac89f0b10746004bf38e2a2fca7c1cf851cee3e0a7c2c5ff1322159c4c44f838bf617fc5078f831f0a2aea7c3cebd03d228427c2c5fb0bfe283c7608ab49f07159c65b8ad4941f026404e8a0f0bc218d24cecf6f15aa26746554f819202195a7b7cf6f0e0200b4017866a9b033b2445745a38b4636027bfc02b005e26242f685888b47026404e85a30c713dc669d8f711efb2b2c7bdc565157931a650f89a10bf631a44ab4f799c76206c1fb8dcc9eef17b43e34f75807200d42c940479012011a7b9c241047a0adc1794f718bfe3d9a7b7cb8507f2255a7b6cadf132a284c65b4f67957a159c56b4f09861e3c247ae8e6b9a763d9c7b689e514422a742078e6a9edb1e7c4a6880508363d6c7b585ff1526159c5474f6b95223da62b28a8e9ecf3d741878af513c2267c50e8a9b081e0ee43cf8943184a224c1e08cdf06460e841cf8c0f0fa6077c0c580a3058201dc58787f510e239cc1354f09861e10c43f289e9144a2be457b8f5715620dc44a189491282252c61288931afa324458f8839078234ec7b08f6508360d2c7178b190426303c0c782c50e5201dc71c8871014e3c227b2c5ff15b63d8e2b38ac09ec30dc44d38a2513d233947afcacf1e5b15945604da7985214cc2684ce599ca010c1e086090c0e3d7c3e9873310262c3c4258f2d036215546d381089ebf1f3c72685550ec2142c74c4f5d86e20da454e4e6b9cd60ee479cc8a7114a21f444983c11b660e8479c839e9eb70ee47344f59951e26cc55b4e6b953a0ee47354f579c962be27aac6970f653d4e11b84d29ea30f1c7a7c6ef0f793d3642780431c02037c26781f1091e1fd27a5c2990f793d2637287bc9e8f1a4c3334f45843638ba7a1c647042a19e27a0c4830a22128270cce19165a079c24a4f3f8952163a79ec2b9047d3c7678e81ae9e7721f41914edd96da21c41e2830f1db93ce660787d303be062c1608f0d961e1ca47864f31893e19aa620cc4116453b765b78edd1e613cde17486ef0ec53cd60118025064d3cce13287250e6609ac4388b6d0d9e2862798c3a303be09aa797c5a90f653b1e3498ec69e5b0dbc67283c11659395e20783b91cad3cae37c86649e5312c45574f278cd63c964d486d29e4721a41354f218d221c2c3334f1f95e218f45714f1d9026212a77ec0431df93c6e26a86cc9e33224c45244b789a212dc2694f1784361e7c5908e2e9e2b39645694f11861e3c42789c7010f953c461e18e029e1f14345964f0d90d609aa785c4a709a13c2613583a49e0f077c1924f058e0219aa672c30f07863392781c2650d9d3b6e1b88eda851f0f1c3de828f073d3c060c38dd89dff107c20e8b0e9dfb30a429a84d09df71bcc4b14d97862a365a5cac21b17293be64fb8011002a004c49b4ef79286224c1d085b90fa93bd655c8ef38e5a2af20c3c187014e04d2778c04302113bbe0c6818302113b760c48edc972320fc09a4863861e0f1459187bd0a1a)))) (q (q (ReplayFast.packedGroup 6 0x1d043e987d1123210847d48c3ca02309f4367500f8bf632ea6cacd950fa540360e08470a01707a468a5009834a067c1d8500783420472802c5fb1a75400e2d290018fd6309a7ffc6851ffb1a2c3a4822a9ff718fc32087f09ff3097c13182cb06153fde2d287ac9feb0e3c3d84ff3843608e27f8c72d1bc93b7676e81069fdf18d43d38630910322041924fed824606dc07c4feb85da26ba7f4c4b1104a3f9e4138da89fcb16ac4c44fe38bfe23aa4c0cc5b13013f862f689889fbf12fc3474d6b83d635aa7eec7050e0601a27edc21b0c8a0d3407380089fb3034c1994fd780ca018c3904fd58b26362433d4fd38436039425880431b5223744708bf71076223c11f8109086e0d3a25ac4b3096a2c4a7e8c3fb07fa01a2641c7c50f86199c0bc8c829f9f0fb41f78dcf00d2147c3e14fc785563f1a7e6c9590f793f2e45788869f931c943c64fc782d610227e2c16d07653f0e1d782a107693f063b08ba30f3d0af615e81cf04d13efe1d783b305a6389a7dec2030ccd3eee17687689f730f3c1b481e91f61367620a830d1b3a2c527dbcd25183e249a7dac63d1f2b3e546b84e198aae38644694fb387a606b42214fb1920221f47d7c6571e6b1e5c1904d7f8bda1f0c3e382af1afe01a428d862f0c7211640ccc199038535fe0b881751afd398e10187050e060cc419a817500d11ad645688af0b7a170423e86b50c0614047314d5f87aa356637987bc98e7190418888ae98731b9c31d872d0fa6356461c867718e6357c484890b004e142460f8be712522da43de8f8f0ec6058c14b8b6d086621dc44f82ef1a8e106c1ec4c398e5a1f4c31d8f351252242c61c834110413ea601c8fae9e6b1cb43e885331e6a00e43e98d59032218ec3738f8f0ec236e44688fa90caa240c4ad87bb0a0a155a7d4c5330a06155a79ac72d0fa212c47d685fb09621cb43738fb10ec21d8c7d48551188e262c481894912b61f4c3ce87bb0f7a10cc4d185d312fe169479a4fb180721cb431d86e71252249c4808be716d2195462387bb0f7a1f4c14b849302c635647d7cb2d1f413eb65048fab8aca28127d4c0390e5a18ec37387610ec6155426286551206256c3e987bb0f7a35647d0816305262cb26acc72d0dce0b0c15c8c391ab21d8a7d3c37f18c13e960cd80f49f4314cc7cfc191161d3e6e1a582c3069912a625485929f2f02ec1898322964b0f3c1b5887d12020ca419080bf01761e5c18886570cb21bc4379848f16492ca63218b289f17197c33085229edf004c00a803c9ed707040934f5b8c0631327acc3711d293d5e3a086869e7300ac01785889db712746b24ea9812a023c2698a009a3b180c3e84c958bfe2b125a8c5610c712246181879090ff1f843e348038bda177456d45b990fe0f0452c841b0b7226d44b989f1149a16b42d58a2914b633444a18d1d0fa916e64da89f1078a0c3c52685b914b61f547c287d3181e1ca4401895912a621f4448839f0742062c4098077105a21c44198b6f064e0d4c051815301821ec41b587eb149120ce0e4828b04d5200e4da897313e23b6c2b38a508b7326d44b989f10faa347464a41cd839a07ba1e0c87f061e16e43cd8d3b1d52106c1e085b10b561694419896f06de200a419cf6f140a27244198d1d16a10f061ab83c09a3b0f141878be711262c8c3de8f511db60e84376886382ae3bb21e0cd1d10c60f0268ec79b061e34725a8c8a51eb1218e4e783c514222ebc50a8b890d261fac4fe8f59114e229443e8be716de1ef40ee8b5087830f141878c0f10c625644a9887d111222445b783c1073e0e847c287d303be062c394826b10e201dc01a834a90c7218c2ff8edb19cb27242b289cc9067281451989c915662a842ff8043106625644ad883510fa36846be8ce49e6b1fac3174f338fd638f2754cd3b08363aa2775c8951dd53aa61ab8a1d133e27841e2830f1e6625644a9887d11222dbc19183c1073e0e843e98c0f03be028c0c582c11a8201dc00488711d5209aa799cabd143a267c43185ff1e1b15945654803804600844018b8d110225ba784c1091dbb20ec4704ed18dce1daa2dcc87f0b7234ea725c5ad157d16e61ab841b1c9616e451089e513460f141878ed10c06181476d895912a621f44488b6f07820e7c7c287d303be3c3276dc6050c062c8c7a885d50bae2cb47cb4ed19c9616e47c54e9f8dce1d822dcc3c5061e0dc43cf894312922f9c61288931afa2c8c3de8f511e6a0c847c28f110dae1bb436d81df0b720e7c79987d28b733c4418783c51e6a1f3c7c78cdd1dba21a42dc8ed09c970f141878af513c2267c50e83711d2a392c76d894317ce30944498b230f7a3c442868b6d12361bd474f8eeb873e1acc3e94e9f92862f9c59183c50f7a143461283711e2239343018eea9cd717542eb8e4c9717254c44b85ba941f21144af49a18f3e2e6411f49759716133243fce6b10fe297452c8a0f12ea16ac52649758bf61f741cc8975134229442ff8f5692eb1f744ba89f31c763ce273ec1c10c65283e52c8a0f1cf935fe3ee85ed0b1218e4319853f0a2e158a507c7dd12ea27cc71d8d0d14ad21fe735830f1a7621fc50789e9144a2bdc54f840f07720da47844a0f8bf60e643ee8a0f1afe16ac2d28f5b1d3e2aca7adc5e10f861f1c6e582af07fe05ac0b885d10c6a14ec2b14d7f941e1f742fd83991342) (q (ReplayFast.packedGroup 6 0x5bc236507582da0532839c35b061a2f2a7cfc52b1f3d41c6392872d13962462837c333066e0e141044e3b801638ea836c1cf044141ae0e186349c771f9471d506981ca0412833c6a30f6941963518b70988331045b750638e9a4042294c0430a523a62830c6f320bf0f443de505d8336053282dc7710c6941661e581eb0651415e2ff8ccca0ab1cb43b450538bae1efa828c6050fa9413e247863f0cb140ee2af878aa05b30a42ac4809901201127f2c5ff0b2106160c181850fa93dfe17683cf1bc93dae21e8f398f7a3b7e5f388a49d6706e431842b785860ada733c1d1038e0c8215bc2b70879349e2698529899e14a42ac49eba05a0cda4d2c3eb066d26663f38c2e932b0f2c733498d87960c844c4c291087926164bc8d40930321440f7497d8a6619da4bccb93044125ae16d842c92cb21f4444880506420d2411a8933879e10f2256c1e51dbd11f63d08c13087d017e30384ad0b1d00b634d87b2803f332c663400f8faa303c411400b80162622006c415175d002e007800d0016022c016801f130100b6007800d001617fc2b2895080531a8c1c8401f801e00340058029134a3f94006800b001e00b44be8029134a2d9449b894f061a10c44b2800f001a007c005903b0b563dac3f58f390ace247c2b285d311d61ec44c685ff0716039447c89850086348c46c88e1184a22b4457883b111e37e42de85bb020e0424823834d08fa028c0d88213126500ae10d84b11c4900a64be802b005a00a44bc83df066d00be115868e805325f4007800d001627ac47c8029132a017c017893e80c31cdc6dc402f86b60c344b58965005e003c006801f001600b43cf8943129225045f38d7d163e412c03089990cd21a443358985003a1b5c82487bb0f7a0f5c69387310fee2c3c59685d512e323ac40bc567129d01861ad879f12822c7c4a48b4312862f9c186896b005e003c006801f001600b410d834919c6108449d866b0dae1be43dd87bd003a0f5c1ea872d1f821f4433e85051f51017e007800d001623e4014899507ca018402f802f001a002c016866b0e023acc3e9840b075a0ebc14187e51a2602140a640298732003c006800b005224fc1f2881711a22264005800d001e24fc0f4835b061a10c43cf89431292307c6128d7d17ee0c94190815f07b6015c149829b04823a446b5893b001e003400587e518c600743b58c290992155a40bc00b001a003c49f88171efe25c2826c7d10a62170a40bc35b061a07a43cf8943184a0c94190815f12822c7c825894d107a205a014c1e906b60c341cc896b003e1e7c4a18941129a307c5f38c25163e357c192832107ae3f8c66e883d209600a440bc0bb0266205a825c4230696063c3ea4fe38de23a4435ac5090f7500a61ad81e9061a1e7c4a18c2506420f5c1928399107a00a435a8f9b814604ca35ac35b0f3e250c5f38d5f061a309419083d70f7625ac007800d003e002c4a786b50117159c475402992e20d6c0f4830d0f3e250c612832107ae0edc1928be71abe250458f8c1f12d625940158029001e003400f800b0f72402c748863d0c8218fc4a7850912761fc459680a106963e6c2058b0f075a0ebc292827d038216b4045819b023d205e1868965003e22bc639863f0fe2037c05d881693d727ac1ad800f001a002c82587a1128231e44c4859f0b5a263448f85671fc6348a825c5d31e722622824c3d51e9d411e21180e30695349e4b58965003e1f443e98761032210842a98555165d30f6693859293d727ac82383050fda30f2823c35b005e003c006800b005a007458689950f3e250c5f387bb0dae19aa61ec02f005a30f44ca869f0cd130f61ad830d001e0034005879f128625245f38b430f7e1eec6af83d70dae1bc436e893b187a1e3434c8919208b18ec45749eb92fa002c006800f127e0f94005800d001e24fc3f289eaa0830f6c7f0c7f9113927ae7f087c692fb25f44f59041208a25c4007800d001624fc7bfc00b001e00344a785ad1efd4116007800d001624f449f841b062a0d9c4a78f7f0b3e26342b380e511d60d2c821c5ff111a209c69150418016003400789eb1fcb3f9449f50298c7636d27b5c38d1ed53f96007800d0016253c2d58f7e93d725f47f2897913d640a44d249eb9fca25e44f5841b062a25ac4b287a11286250460a8be711262c7c3e98d3b181e0d2c1a487f7031e01dc438831508360a3c015800f001a002c0168335066e0df41db88f90f7a0e7c1098eeb04d53f96007800d001640ec7f2893d078a106c18a896b003e20343d0894317ce30944498b23051e3bdc788903d8a1a3bb27f2cfe50fd60c6c007800d00161ec41c588f90782003c006800b071623e481d8315207a2f8a81fc887184a26fa81ec00f001a002c34e8697132a24644df8bf58c762fd27b5c02b00523daa81dc02b00520d4c1ac835b12e226942d88f6aa07311dc26e5037911e0d3281ac0e90b2140ce3fc889d07b140c633b867d0c8a2d22814c02b005a40a2817cbd3128140b61db880c97f7086c1b28bfb0f3d40ae1fa833693d70d4c1ad89eb12f140a61c08334a04f0f7c1d647278e4e190c5eb5025859e0c22811c7310c0e1f5a810c44102b610f280fc7e50f89407617287f70ec5406e3038c06a033089c17c82dca02f1f943e35015992e1ef2809c4210fee1f4a61ec96b001e003400f800b0e4a) (ReplayFast.packedGroup 6 0xedc83950e583ba41ca870c04306ea090285ec69d16fd41a61df8fea9fc317ec6044f5581a637ae1c183349b370f143de4d8784060df41984d59882a422a685c297052608e25e6c2111799338681b891099b31a4c3d94ccf8fd2395262ecd7d1b592f7e0eb8208944f0fac3e543dd9fc20f72511c27f0d9d287e073834c9437307c6128fae85e310fc22182b905e1282e186834c940f19040e38656940736e44ffc73d0fa60b0c04c49fb878e35624fbcbdf06992496186892493df388407a49ab8b5e3d524b4c2950536110a04ec29305e1026e20c87d4813318ec33c409786ee1e7a046c6eb19b901e624384c080bb1bec3e1405b9406026c5118079012e3384513805d13f60efc503808d12d2103c04c805b14150266503805d13f601e46cd809d0132167c31885fb1a6523960ae843e813701744fd8079081e02646cd809d140e16ac870405b80b616b423e880d0f4227bc0d68943129a2f9c4028bf9180610f428682951dd9025e5038099012e0d4c1bc836d13de27dc03ec5ad1aad01ee186832280bb01e463a809b00ba286c03d8a230fce336203dc0791b36027404c90bd00f2281c2d689ef06f2167c50587a1128231e458f805d14361ce439b89ab011a10546ea807a80bb281c392807d00ba159c2b5856909e62d7c4724079940e01e46c348ab8bae1754596407b961e26ac4b480e506ce12a41a5831706321fd203cca0700f201ec03e88ab0bfe159c72048ab940e026c4ff87eb1446016c2d689ef0f3a250463c8d228b47005c0a5409b9b36281c6708a27013a026c04c85a30c6a16ac2fd8a231156287c62e89ff0f3a250c5f387d10faa1c94205879108da1b5c6f54c5d813a02646cd8c5d0c6922ae04e80991b3618d42fd8d0b19c2289c04e80991b3618d48728a070b46167c50585ab144617ec2d689ef11561f54205894b1072250c5f385b5013602344b48ccf08de11b41a983b70f7a1bb43778eed02c2057483450e5940e168c2cf809d0132366c31a807900fa185a871c18d0b21333e04d809912862f9c3df8ccf0fa943865e886309f9f0d841a742e585ca3f3a86fc6930f5d43762058b80a1b710b40ec83b4a1b31ccc48650d787a21bbc40650d58dde1ef414987629dab14dc76a4b8f98f22e3a869c1fd066d433e20b8c349823010c1ba8c10a19b0efc3de50cb81ae0cda6a9c52b0a6e1d82670c09d0132354c86790cb0bf618c467090cf219601ec03c807d0bfe433472050d1882a2cf2867c5a319c2027404c8d530c6a01f403c858b0c2e43362b38a06a1971f9468550c9852a10f2863c6d70eba1f2c1db843c9f471b7432b4f0797521e826ccc5d50f7522ce6128be707ae22cc19446b18b761ac43e84c079dbe10fa50bc5fb1a19284e45789f3910e2cf248ace1304551f5e1888f0680b7366450b90c714261a4450f869513e6016c06e8a031356026404b808d12d2039407480e706ca27bc3d28125023e250c4a080b7184a2c7c63c8fa3122a3cfc60387d7162524566cd89149f470d947d147d788421ccc3eb4fa380f601e403e83170426341c4ff837f1e0e3be2509ca130f3a25046cd89151406016c63c87d50fa20b1c0c689ab011a017c58789ab12d2039c1a18fa2a18f366450b8d9b122a1f443928a070ad2162c03e90c5897e1a12861c48d0cc9016e503805b122a1644860c82712961e7248ac09d01322452056c125024e02b407c4d999b321e744a08a0318f233326ccc07900f601f42ff8e41013217ec04e8d990c6142fe32c8797064942f662e8630a1770c143c650978d2a425a85cc6d90d793c666cf8a84935f103418a89af1e320e7a85bc27f0da542be19a833102ea42ba85ac33121670f9c1f48068a1630cd419886670cd205d428f90af855e01a2600c2b9180142b634d8bb6a1571eec3df86ed07923372854c52102f201a2853c167029942963a386130a9d38d685185f31b9a310c1f687c48313170c2dd818902ae38d2851c7c70f860fbc62150a1963a0ff43e3509f8d32427611386869a031bc4680509b8fc60c143ca50998fa6303c0c282bb161d425e34c8722a12b009c012865aa127016448e86f4a123194479a4b4d8f3e2d346774c8988362c641a487251911423e06680d5029942364f78013002a004448f5029861a40a2845c30d06aa0d22058c0b101b142267a283490696086c0728a3a9e8b2b1c7a28a7c9f9f0bac597400b80163f3a7e8c00b1fa13dbe0058f6e97e7002c5f94fdd80163f7240dc00b103532de0058cb69cc7002c7314c838016320a6bfc00b1afd3b060058ec0994f002c6534ea380163a8a6fbc00b1bed36fe0058dbe9c37002c70d4081801602026dbc00b1b6d01fe005807e807b002c01e40838016020a01fc00b007d010600580409397002c4e54859801621624b0c00b12c1373e0058dce8e37002c38d4dcd801637326efc00b1bbd1f2600587c89b93002c6e44cc38016330a65ac00b1969310e0058c4297d7002c5f54cab801632aa4abc00b12ad2efe0058bbe995b002c6564b3580162cd25a9c00b16a52d8e0058b629673002c59c4069801601a2598c00b16612c760058b1c9667002c599508782f205b41d84807900e32ca7b6cf6d1291421628f84a0a05f40bc3ce50838a2213ca840c16b029541fe2f68cfaa0fb0a7c1405071801641c283dc5ff0fa141e638987c4a0ef))) (q (ReplayFast.packedGroup 6 0x180c3028729141227344c58df3029e0fbc3e587c70dae1f943b186c11522300417584d9165d37ce0348bf31be544ae2058565075a0ed41db816b1c462b3c4ab8a03882a2a422bdc5650ace2b0c5658289158a45944a48bf712862f9c8b1856b0ad2254450489cd131609fc2bd840b0fa6303c3ea87250e5a1ccc3028b5f0d9e2b1c6dc86d71fba1c04381814f159e44d43de87bb0d1e1754108822519ba342c527457b92a209fc1d683b5076e05ac0a68fdd010e42dc841866b03ba07f48398a66851345944a48d7d128620745f383990aca15ac2b48951038a159c5618a09139a193c895857b1596280c1db82891592459c39287d3082a2a441f28de9159d0a2631e86d91a1a1ca435f86050c061d8c15a8b0f10d60a228b3cb5f0d9e2ccc15785150e45280e2b28acb0ace15ac2b4895107660eb40ce840b029a1f4c03280630e4a1ca43968ac9158e2d7c36791350e46374471d842c8af715942b38ac3225645944a48b43128620745f38a09139a262c2b58e35159e280c1db907507660eb40ce840b029a429c3e98c0f0faa01940a787250bf618142bd8ac90c7a1b746d787390baa16dc6dc86c3051a33722bdc5650ad615a44a8856716be1b3c89a84f30f06157c31a877d0d0a15ec5634a03941227344c58cf30f7a1efc56486d70de61bc42eb86cf19ba1c943a087d30fa22b1c0c88603140535261988d49066d44ae2b2856b0ad2254413f8ac922ca250c40e8be7183e45a43948acb22ce1c942b2856b0ad225440ec827f15921cd4563868f0e522b2c34384bf010e2a8c34c8a4f0e6e159c0eb8a09139a262c7d18cf3225607a41db87d514ce102c1d7908f066d45a62b2856b0ad2254413f8ac90c7a09945ae86bf15961b748b3cacf1c6b1f8471a4e538d0e394c34551658f3e458e2b2835b14ce0d4c1b08367152228d41ef8fd88af715942b5856912a209fc2bd91630c761e744a18949115e2d0c04c83410fa5458e31d87250e5a1b3c56586d70df62b3c3ce8c99128607745f388af0f7a0edc18e833714cd45863e98c0f1241432614d90c893130a5c4c4515f86ba0c5c1098d06a153224c6ec405b80b642a285ac05b216938d602d8e34a147016c85150b180b642c271dc05b1c75002e02d800a9fa3016c7e84bf380b62fca4cec05b13393f7602d8fdc9037016c40d4cb780b632da731c05b1cc5320e02d8c829aff016c6bf4ca780b6329a6fbc05b1bed36fe02d8dbe9c37016c70d4db780b636da009c05b0025004602d8010802b016c00a496180b625826e7c05b1b9d1c6e02d871a9b9b016c6e64ddf80b6377a3e4c05b0f91330e02d8cc2996b016c65a4c4380b6310a5f5c05b17d532ae02d8caa92af016c4ab4bbf80b62efa656c05b19592cd602d8b3496a7016c5a94b6380b62d8a024c05b009101a602d80689663016c5984b1d80b62c72599c05b1665457614d9032a0eb0ecc1d6819d20e9456e6018adaa2b3016c7518011002a004c02086889f4718f47d15157855608328aac05b009209628a9c16b0299454602d8fd10f8a453e15683369dcf016c00a8ee6a15f016c1018fbd0cd2147c857514d882a2a6a8a5cb6b163e33dc3cb834c9e470d8479151498c6618dc28c85629e473c8c3cf50b380b642ca8a3c2af055a0ce28a2cedf2199261658c872d1f0a34ec29b841b062a38bc8258984a28720a4424514180b62c74367505b8ede416a774c05b002a3ba2232c1a508c944fe20a841b153e2d94545513d85b208aa89dc05b0bd617bc03442818da61b3416a8280a143016c85087c29d83016c3ef8ec0a2730e2c89bc7eb0f61419e1c587e920cd36262588cb31b12165289ac543090e13ca276c01b09da0a0a899c69b0d0d44c62b186348f0718cc3c18630a14b12f42af90a4a25f1b6c537512d8d221a1a895c63d19e61b746d787390cae34040b182970ff22cb44768b0f0c0a1762894c1410765449e13b86cea24b1fb485d512390aa2132890c3d105d610f288fc5550926132a7cdc1c10c6d3c8e4a6880512822c7c4a1889317ce0efc18a8bf9219a3d4471783a1073e14340ab86db19ba0adc0e78f228b7717042dd818b1f35447631e8b08a2370c0c238511980b61e343c583030ac237345df87cc81e703cc03f4ceb88360c54675511788360c541a840ed81da01fa88ac5630c5d444e61c8a70a2231e3414e8306a21f016c31081bf0f921e42886c22504bd442e39a8a6ea2130aac1d651078c121f540c685968a63225c3ea87d10b760b1c2988920a20b03947ea5103862a297a67ec35519f9440664587baa1ff2a040f48a46a1fb2a1c3738a809edf016c0088f6ea1f718ec32a4d519dae354287cc05b00260054008893e9e9b0b64751c05b1d45315662a8f4c99130c5464443c184660f02868c35f21a135363578d4c9ad71b846b5475180b605a4034474f8e9e02243a84f4d806a3d3270cc0951c313f4e1ae8fd2896b00e425a45b9863616e2738c0371ce136761aa8d9ca1ef0dc48054e79932e39e285cc63d217126561b489949db71c3476d509f8e92427a7cfc0951f3d3e8601c8fa09d870b4476140798a8601e283ec1d720f93e960598fa4a1eb016c0098011002a2462879c05b0026004400a8946a1e3016c00880150026272a618c05b18613a8e0098ea2a1df0f943e350ed802e07f46e450eb879e43a61aa8d4ea1cf) (q (ReplayFast.packedGroup 6 0x30ae21e8c2b064120561f68814a26f0d9c1b08a2e833318e40cc862e9cd7330c7358c278f8a1f0c2fa8fd090ff106c43f4bf59aba2b224c2c7df196d21fe2b2856703f22b342b5856912a221fc5488bf5159e0efc61387d50bf644dc8b28acb062a26128b2c56503f22b343f38c2f0f5a2b1c3bf8f9d0c5e2b242f787c8930b1b5c56187d50c0a1f4c3928c0f141227344c58f850e521cb45878ac9158e458c56287bd130a25641d0882102623b228b1c7030d263944343913503b21b5289bc5650ace2b0c5fa8acf10fe2a441df8c2703f22b3418a87d30e4a303c89b8acb0fce30bc3d68ac70d3a3e745628ac90c761b3c410826522c944de3928a09139a262c3948985159240fe781839e97eb15940fc8acd0b562fd42b281f917722b32791c1f506612fd62b281f9159a2fd45338c270fba17b41c38d7f1d6f1f1c3e18e6b8e223f42613c56503f216ac5664bf58aca07e456687dd0b560c3c2b2887f152207e456687ad184e1a743518697158a293c5638bf51365309e2b281f9159a16e41c78d7e90ff15940fc8acd1cd616ac3f58f3310fe1eb4613838b14ce3adc5678beb1afd3ade52783990b721a7434b8ac5207e3d12735c56503f22b3457fc35310ff16ac89b428983fa19aa0fcc87f0aca0a2453e841b0aca0a2453e8aff128207e41088b1f1c5d38de1df840f17f2433421f843d0baa175c8648b2d213107e657f8941163e250c2b281f915960a2453e8a09139a2c6439283150836412c1a487f7115e19c456391610d0e18f43488ac49a9f250c5f383c5061e3bdc59141f98aca07e4567828914fa159c5618a09139a262c4558aff90fe1e7a455c94317ce3e144558aff19bf1cc468e4aff883e3d447358db9215522ae7c2894317ce3d443ea8c0f0c0a36e458788ab21552616422895f1f0a1f547a887bf0c0a1754463c5d7165d21fe1a985650ad615a44a8835b06ce0d945338a35149e034c57f457f881a3c8a2bec27b002507e62b281f90afa2a4443f83f5066e15fc80b487f8aca299c1ad8565051229f443f856b0ad225445338acb038a28244e6879f0782250458f89848afb07e42b2828914fa15ac2b489510afa299c187836d0772353a2bec565051229f420781f90afa2b1443f8acb0ace2b0c2b5856912a2071450489cd1316231c3cf89431282253458f88051a663e1460786051b722c3c4238315130a0d2c45782ed1d92110481080df035d231e2b2916283f315941448a7d03ba07e453388c715220db45a58cde918f17b42b281f9051229f4463901714ce077475b48c78aca07e41ad8a6683f315942b5856912a207e46e788c7152238163f28c4e918f15942b5856912a207d452781f91b9e07742be8ac510fe2b2c1448a7d0ace2b0c50489cd13160ddc176840f0f3e34cc4a18949129a18143018c1f1afa20147c287d3087a40846dc90c7077633743b585030cb521fe2b2907f0e22310c2fb88c714ce3f4443f48c78aca15f4562907f0df61b5c5f58a91051215ac2b4895114fa0ee41b68ac90c7a38dc70281dd118e337a702ca7d07720c3c0ed8265081e38148b2c895073d38de1878f590f3e293c4a182251c6d458e1a98379066a034c51a4e05982a326a2bec565051229f42b5856912a215f40fe8a6703ee293c1b881dd03f6373c70287cb1d6f0edc7494e0583fa299c0fb870b0b7137ce3218b088afb15941448a7d05d6299c1878df30afa1c045648e05158e190c8174e058aca37cc2be870b0e2e0bac533828914fa15ac2b489511c0a076c11283c1149d38160ec8e05050915f63e5857d0cd538160448ddd1fbd37ce2b2828914fa0bac5338df307f22a441b683b7061e15ac2b489511a9f353c0ed8265081e3ada6f9c56505d6299c1448a7d0ad615a44a88df305420fdc0ed8a911a9f0db4108840f0f3e250458f908a85d70bac1fd83fd1be50bae19b916b0afe2fcc3e542898aca159c5618a09139a262c8b2894317ce30941448ac505d645b41db8d4f08160e9c3e98c0f0faa38d43928605159e1ef43df86d70a1a175c3678ac90dca1ce45974d4fa2ca250c612856505122b14175916d076e25245a18be70ad615a44a88a091316353c0a783ef02d62b3c1da87bd0f7e09fc0eb86d70a1a2b243338e970dca1a7c5638b2d149e1cd46718bb31f3a1f4410c8fa09a9f45944a18c250aca0a2456282eb22da0edc2b38be722c615ac2b4895122e60ed471a814d1c0a2b3c0c987bf0ba645bc0ee81fd1a9e299a8b7c71b16c619ac8b785790f0f1e1c319516d8aca15ac2b489510ace45c48b683ad22e7075c1398df6a2db102c3e9872522da0ecc0ce814ca2e315942b5856912a2018c8b8840b0fa61f5439285fb1c6a44ec567916d076606740b3917303ba07f45339175002610948758a90a2eb02242af86350fda10b28b9c1db05ae45cc009516d84fe07645648f9d22d945c62b2856b0ad225441d683af1c2609e413f81d702da04e40b38ac9002645cc2a69170a2e7157c8b751718bf615243e8868f0e6a2b1a8b7c6310c6a15e4335877d0cd145b68968ac6a2d7035419b516987c60f84034512b861a24aa2bdc3ef07da01a2175c56515960a245629165129235f44a1881d17ce15ac2b489510ace2b0c2bd8ac91a1a1ca43e9912b04ca075c139916905d62b3a8b4cc7f0db616dc36042eba27615942b38ac31a1a) (ReplayFast.packedGroup 6 0x224c18a83a28297159c0a552938bf64a4a95bc35b16954ad67888eec829748c424f92370d9a1b4c94b8065002e052c0438754a5672c645444eb38c223aca958ccb314f94abe5638d2314754ab61d183a1057e09aa955c3cf14ed4aa65c68976a54f2d0c67b52a5896233da951ca7d152210347a252a19bba482a83bc17520ed4a7e9189237252e004a94ed18303d948069008a52a53743c46e889ca9adf0c546b75299881a2a3a4dbc397136d052e0a5857d0a9a1742941cab725062b0294bc6cd05aa1b4a94acb1915014a4e3e892930e5a34ec54352939a762a0a948cafb0f3d4a3e11181daa51b07cc0ed528b8dce366a944c1ff06614a1e3f786350326070a942cc3915354a0e55e8c391571116e19a8337240a116c22c8638a503105453b527f878a0e8a93ec41b172949ee2be86cea4f309d43695277a3d60cda881c30d220549d62b384a29fdb1d2417e91f09377106c5454127824e26ec7f6527388362a12934d269150149c6545840f153d49be5448a9d081e474a936ca85081e2a62935c1e914e93c5e5458af914ba2a7c1b2840d1e2d49a62068a94a4cf1f4c932d2650e5a1ca4573526595d21cd4577526387020cca930c60f0a9d497e1ad8a6aa4bb09dc3694ead9d5a2b128ddcae72376295a92dcacf14ea24945215259a3ee09dc36786d309de1d5292bc1a11edd49560d2842ea4a72fe4547525186ca2e52927c7df195549362f18068a37315cc8dc524b95763e7455c524782ee05e419b51e9810e47a28dcd1b90bba491a924ca7d01ca28b28f2d1e514e1491e59b91b8889f113c2288636a48b0f141df8a609e2f2a2c5768af91e2e2972921c2b70665462616d9188a47f1fa444852118fbe3882906c303241946e62b391b8874f3c4c1f683ef074e01a428886d2a3733f8490891b9246248fa920d0b3066d48fe2e883ab0da546e62b39211237215cc91b523d8aea01fa91bd231246e127a903cae3240e2be291dc367147148e669d8a80a46f019c140522592763e7448c5211a37248449059225081615d42b9920f127601043e98f9d0e4a467c87a42359cce08d291aca650b7229ea78cca831e32291a919c75321e148c62888483093d3d167a28a4ea45f0adc19b522d951229cc18783a0a4572a2c2dc8a749d1b3a3453d496f9dc225ba914ca850db62a1a6c4cabb15662a8455c8a331b122af2913ca91151a2a5c6598a9aa44b021c59591eea4470c3c1dc83a0a4432a647ce8a96a423159c908521f9656120c04150ffa1fe297a610cc211d31442e8858a6ca43b1cd43ec521b8c7a2a1290cc481097d485e579873515d900be34d802ea42b004400e521395f60d5454e52118ae6128a907c5730aea020a906c7e30f2147ae05791ea9187230c422c8450f3146561869194a41715cc2ba8080a413277c3de520795d630e457a520580ca019c20251b98ace46e2015cae914b22ab451f802b159536260728d88a4072bac5448e7515e148061768a94a3f7277c8fd8ae4a3ff0b5c8fec27903b547ee57986d915ed47e689b879ea3db2aec547839d157946e68dc91eca3ef0b6c16986cea3eb393c8f9ca5b15120f0453951f18fda1e428f6c01b0946127c330851123da47be0d2819d0ba147b60098c3105a6076a8f5c169029546e604391b923d3022421751e7861e230a8f2ca6d14ce29bc6598a62a3c71b6c6f251e18c8619e28efcabb0c862ae28eecbbf0f95476e5d78af6a3b3052c032849ea3af2b7c5628add154e47562588bb29fb30dfc7ec51b98ace46e28e9caf11f3a2baa8e8d1cf0fa53b8e7718af0a39f2b7c39a8adca3733f848dc51c39c661e928dcd1c3081615b45c091b8a39b2bc46ae8aeaa3972ba42588aaca3932b7c6ae8adc9a5f34bc56f864315b9471e56f8add1b3e294a8e2d0b70e9e153a8e1c01b094547066b88a4ca37f29b45338a7314e229bc4038a62a37b0c341a451bb861a2e528dcc6610036127c28885170ba2153c1d584c30d06076a8dbc3ef00d146d628b849ea3670a4c77651b18a0a3bb26dbc06909d636da8d7c6cf0dfa1f24894d0b3225146b60d0819b076946ae16b842c8167066c05980f8a3532c6454551a780ca019c20351a5824e255402551a383d20da411e4f9b8fda3e6a783cf0701313de6101837d0671255e3f28f7912ad2d463f68b509aa3190c6a8507987f641e25a5cb4b0645448e03482b72245468634f90aea31f08948c7519f8d0a1a3c34a822aa33b07dc5b0519b81e23dba8ccc6950d0d39160968e449cd30ddc734519785ae08aa7dbcd710db23eda8cac3c51b36283c1d0519390ee0bc28c8c3cf087d463e34a868aa31b12ec347518b8ac618e28c4c2cd0f21461e2a681a505b6004a4c4c98905ce09028c2c7930f160aa4183518390a220428c0c1ab165d45fe25d84bd002201028bec0150022004c4a8517b82ee035a8bbc06502de45da8bcc17102f245de2b18630982f0dec02187a5182e041a5eac37b00862f528bac2a5061145ce29e84bea2e307f419a4f8b866a0ccc4db8f8b056d32761c48c9ca2df0b2c18440618e72018284dc6992135448e0678332856f0fcc1f88068846b0f3c15b843d0642263411a8221224607ba787c4150ce21f4a499c3cf114e2564499843f162a331c14a909902ba3c3a8b6c3ed0f8a0a8c83a80b5076526b636a89ad1d8545962b985751231))))) (q (q (q (ReplayFast.packedGroup 6 0x478e1ef8fd89a7f10545d4ca950dba2a6208dca39154e294c08d8ac493cf2aac5648a3d0236295a201cc5b1531046e0728c16822b2cdc8dc81450806289c2ba89e7236a128c24f866100ca432c2b68ba90d261a4434a85b3050a4b841db8d3f0fde045447c801d127e251c49d82ed0e52478a08ac1150c6a183c96a4115822a046c8b84d3f8da60ea42e885fb1a7d2ea64f384a30cc215d45d48dc98f5616c46e44ba9a3720514201856d0aea279c251849f00ca19848658067236a4b5c34f92db259e24f449c891912a22ea449d52cf8ada16cc97082850c3e4b3a970c33702320cc296fcaf915da2b3c5798ab117531e743218ba88c3f183c30f92d2a59f15b42e883a903b608445f6879d129225045a18b1f259e2a645558ae714ae2b241bb8d0709621e5c67b52db8aea42dc4a752d78ada16cc261857521961aac1c18deb022e4b5c96d893d1272246496ec01d12a2201c49d52db850a1d3c93092d98026088c8fe52d7a16e4a5c01f830b04b1279e4f384a2a5ab004c13c85cd07694b4e00991fd1bba0b2c3c85225958e2a446738ac89d072ae45478ce715750a160a3828493cf05148dc84030aea193c33089e70d3a1a4c798806500ce145c7598575144e4b2c2b684c30e9e49841db8b65244a18442e683b51d0608448fe92d1a4160a0a912cb65076e15d42e883a91d0608440ed913f928e10549124e83a4ca4b443e9914d227e10547118e8312b2242c59452d198ea2a624f3c661028a46e42018575144e279c24f80650a2e432c7c5521f8ada198490c921e9f17198474b87ef0aea3e2c31792bd0bf6183c90c8d3f243d47f68fe8012a43f4a6c950923293cf05148dc8403243e198424f80650a2e019c34f89e70aea432c55d8bed259f1e744a48ab9149a4b365a18d9e97db2a7420a91d288fb2bc454c841508f9279e6db89e70e4a2fb431750cb87be3e9c865521f828a289c8dc84030d56127c5ac8517243d4b2e85b80830ea1487e3f7862f0bf6183c95f87518d9a4a5c3aa44038a22100c8598661075a0ebc92081490ea209dc139921ea5931ca454252c7910a2bca955caed15ee003454f446198722a020a2c5670946159c2308145166e4a7e3ee87c2a4eb2a0c937ca87001a29da8ecd265163142a669c8a4488c3159c0a2866123723cc40338065166e1a8434e866123b248d491886a100961a74330838121520cd42b6857501ae11843d3811508de0c2416482cb03b6482a230c38117fa1184056819b024949162d89000a3b30194350869d240a48d4854c5751d65403e56e8a55152e26cc536402b805629c2759c33706620e1c06b4145828a177459b4dc5898216726d2ca8b15da2bdc7b08a9e935f086c6e2414ba48a4aac52f4145a4ea26bc34a8691029605143e187cb076e1f946d2849d1fa2403c94f4da58d2a1a441db9231253e36945428a870f3a1ca48ec4da5951e34cc2fd85d102521e748548942935f052c0a287c3135e1f9493749af829605143e187e10ada3aca0a5d275028a052c34886951b4a296c57a8e3b15121f2c1db8a9d05da26ba6d2c14b24ea1a5434881450f960edc3e187e5258e12747e8900e935f26bc1328da50d9d403e71992b90f3e253440292c9201e291a964c5b914c229142078e68a58f48c436687250f3a47664a688051632291c543900f94ee1054734414ba4ea0514807869f029536561328d94a01f1f0c3f086aa828b159c0a24b6781ca365a0a2c56d0289116e542927d14ad051622d849f0a2e05145b39231201e17442ba91d8a58b1e242374ba98e6a2ea463552c382ba110a5b3c7ed18b217ec3078b6705fa328c8f84b67802600444a7445b828a2d9c22d927497371e745cd8e9888b715b422d52c195ee2bb44dd8baea50f2c6454352378db61d8a8facb1923d74a043e94f8b8fde18342e8862f0b4e4a1a22dc56723ea116c2fd892f9a7648dc542445b8cc2127c28b9231125e17448f591d9002e48d422d8f8b06fe16ca93cc0b7066d24be330892f23eb1a5493c492f8ace127c28b929f0fde403c96091f5245644bc95c8943125e1b6c5f38a77162a297a960c62f0c6a16cc08a811b06694afe93287d0a5732a1c2dc8a70a3671b6c7118c7f0e521d8c3b081630a0a46ca897ca850b7229ba497ce33248a16e4406912f14e109365c3892e828b49d4126869f0d222d9c330856702890a1630885d0828b021c5958085093e019c142822f03b601fc0a285d10bf6480c3ce8949168634ec78c52b19506103c54b424d96ce49d48dc8567049949e69018eb3a4ca1e744a48b4316322a1453c8a8325622a1a0cdc1a3033509360438b2b010a19847598695093e019c28b8285257e18440dc85d10252051403f81db049a092c23383b724061e744a190a914f5066e0cd85d09d67021c5958661093e145c95f86111d661744094856d0b6649e494fca8915e239dc57a52798f3a250c449923506fe0cc41db8dd914f548de6868a8696cf159c5b39231093e48dc36686d313ce145c3a192bd0af92d9e93a92b902961a545b391b90ace48c424f9237253e1b3493c8517204a4afc2b68eb3037216cc233837f24694afe3f792bd8c2217440c98634a5772a245758e6515e949f618a836524f93ad675a8a9aa573052c5b385672571101e1538406a5730edc918929f0da6184413285d102522afc3ce894314f6) (q (ReplayFast.packedGroup 6 0xb643aa4d4b9f060454335801f1a953e0e00f926519ae448c08a8f830cd64cd60fb92d18aea15cc49e4f83a2464cd47c181dd03ee4b441da83ad02920edc2b99337a0e624da99ad123022a08043355123803e1aaa7c1c1150cd505161f08e1302893b9e1bf9122803f007c7c14dab80223b9a00fc01f022a36ac33581fd266a15cc91e5335a0224c6400a88178022205a6d5c01f20224c6434f81150ada1e743358949168626a459386cf0e4a1f4c20591c521ea004c008917d11f224e42588daaa0231d148085333a3ee37ea926c5df24994c7e2d38f9aa2134424103531989de1d0c3665301884a4c0200fc01f25af17ec2b392d6a62b2aac6668ac8a5af4b5c55c4f4987aa3d2296bc7d121971cd455d42f39b7221cc179401f8ace007a794c73d0ced362e39a8d8a928f0ebc1d982d30505007e00f85750d3e251c2b6847d0ac2157c6dd814100d23ca410290caa54f224403449478aea1a7c2b691c3022a251c335857303fa24f24a3c69f022a251c55c8f9d15562b2452b8a9909620ddc3d18b9512921e5c95349478cd615cc0fe8415128d470e55f91c31c66305498a8949168649ac96d87cf26564c6496b8aab15323c3c63551d3a3a638cc3cf8c15262b48843e9910b262a3e7450a89d9132e24cc5765315943227744cd893315e54b961558408803f177c2f180690d3e007c79482050aea432a794c7ed262a102c212842723a638c43e98725221622448dd855f1f3a43d200fcac1022a1a7c2ef85e300d215b400f82050cd5007e2e9801f1e52256498d87bf263e4b9499a92d725b53ca660a933323863ca45755333921630548e19332a66b4b943e9533395d62ecc5785331953a0f3c539532f810e06548a4532d950a2a0c6738a76a657293c5638ac904364782994c41b14f54c9e2e38fc2a64b42cc759532392b2242c913926518e94c86009894ea60b18ac2364115a60a045428e8573093d4c7e4848b4317ce25248e18a73198e2a7298ec21b14994c6e5378cc71531007e5668e33159a299c00f8a90a633478433e84b115554c5e2af9260a62b1fb4181916908da11a40e08394a113295496d9088a62718ec6355311953e2bb46738af2a61f0a84369530da2d20ec2985ca4d15762adc5478fb714c94c2623687a908cd4c1e16a82d10d1d4c162ee81158ae60452913d22715314c0e1ef8381075a0b24234530185fa11b297fca191dd949de5278d9f158d42068409276a5fb294c5538e9914711e1e3c38630a5f714343de52f988362a0a97bc41514c14bd653292f383d22932978c7d10faa1cd496d52ef8bf64bb63ea84031a1a4532975c41515394ba662d8a94a5cf316c54752e5a2161cd457683cf152d4b8e0f48a5aa5c30d841b28a48a5a714fc2a68790a4d71f543e892db0e6a100a919c3070f21487e13c860f002547f620a8a98a38b051c1da51b9803a41c43e8510595e22b7c5378a5703d241ca818c357008603944fb4d518a9215343474341a3fa08a4009414584e6076a08ac5670946159c1a08f8b0aea051434e923125960d0494f83410ace1984798851700ce01942b68f8b098648c434e8145022a46e46a8874f0ada159c1429261002647f413c82111c260ed41db84090b9a1fac31a81c12062298c5368a6f14ce28ac2588643220940c655d830d23be20844ac8abd1c462b026a8c5750ada24dc49c916512a2007449d84b1061a35427c5c69309450d062b383410945345e9358a5c8d070c347da46818102020c03f9232868315d42b3894f06821a0c34881450ace48c4142849f09f646d433085752372123485b921f0c1e1a041d68265157e159c55d879d0a4a159c2da8f8b1a2e2b027c5c56d0e4a49842538f8b0e522b2a7c5c94118f23dd42c9858f031e25246488ea90e52018455688d1205a132a68bc79d129232447548d7d128620745f389871a2e2af230fc72915ed0d062b392310ada15d408a848d068224f449b89391142238c8b2895106b612c43d18943129225041868c91168631e449584cb199a2eac49d852b0d9a1c948184341828a04543308f8b0ace46d4918856d25a6130c142849f00ce01948dc90b7238a1a7c30f834108fb1fb462c43418ada4b7c14284091c2647f493087250eea18d40d48bed0f3a38cc4a1894916861f4c96d847d23c20d04495447d94de2a641e7847ca5af31b496b52db882a2a5a96bcaa919ce2a328e2c567246247140a252d38ada130c14285751c6a4b5a7c5c5750ace253c96986830ace127c28b84fb00ca48c434a86910cc215d40a291b9091a16d485b82851f16487c292860f0c621a040e083ad04ca2afc703879d128625244a58be7103a35f4648883915823aa44b78abb157a1ca468bce2318fe1b6c0b187630d7e1b0414986491a2d1a0e2b38575129e05143e58567093e145c91886910cc215d485b8285243e183c340c5d10752076c341868124c14b4e33085750ace4b6c4a781450ace48c4142849f0a2e019c032856d098604548dc92e125c610243f68c590c1e4b4a971c285075e384c2e691fd0c5e1dd493052e18ace48c40a28285093e145c8e2c56d09861aac96c860f23894b7640e86bea5b7159c24f85170ada130c91886610aea051471a828525af1aac965874f24c24b6449e92d592724b748b252cf84fe0ed2706d0b31c1a49028e8ca95082a474208ac5670229) (ReplayFast.packedGroup 6 0x9c600f82710ace2ada138c56704e209549a2879d201a25042ba85fb0ae60c0413a87ed12323a9c98c87770e8a18d40dc8012923324dc47a8919061e18ec5e942758802253c0f98275056140369a8900d0f394d460ff830100c6019c1be87ed056e34b419c934d8aea035a806c949168615cc2ba894f04ea3a9c946872504221f4c04c92b084e309542e982711582325c2e98a7b16462992696c389201909c664b934504aa2b040ff83011a5a4d34158827126324d4400a534d83fe0c0469682b104ea09c42ba934ca6a34d3c3f681b9179d4d3e9298a7aa69b23d403f8083007600fc5fc825906fa43ca12ac5fb04aa1f242b381410f3a250c5f38ac10dae1eec3de85d3076e487a894c141249a474c90f4255803e095408a9128a69713ac85b51298ae64cdc89480690aea05049a588faa25309dc89442558ace0952894c6cf0da61c942e787d308160ed2593d12900d1095655c8115266e4d149a68255164e01a42b985750282253c9a5c27f259e43743674b2784ee2c9c22f8575129e07cc75381db0e4a084457d8f068b8b171492e4255822a4cdc9a490b300d209540df8bcea66f158499b4255a696094412a90b4a6930f9c1809348a69b1dd42b985750d9e09fc4a7534ba68642cc9a48069028215cc1d9827f05a648f4216534984ee07fc15853479df62c2c8305345803e1aa29a1d0b3267146de048809308813ba60088ee8902b4ce440a91b6a6833f443e5510f8e8a0bf4212910f08d94ce61d783ad02824ce299fcebb0fa60ae41618238a67b086439e8098a677143432a533984ee01a299bc6fd09d64cd62ef852291cb2534402894317ce0f4c47287be8d6b2f9c60f86f10d6a43ea996c039006e19ea978c5e10fc201725efc29f17bd4bbe25380dd0b394b5e3fc889d19ba1f443ea873700c2393420c83d8a5ab17843f08eb6a58314bc81c4d4d9286252460f8be716863e8c6a68daf19e62ecc4ff8f9d052e14240b18fa8a577064c8ddc16703853a0639d8e80995707a47d1465f8ac201a222dc37706f228a200fc65f003e4aec73a845b19561c0433581dd0ae64b0410181f704022cd478983b723754b4653d8d0f151d4b0632f86aa9957197c932801f08b64a443f28caaa5232c6499648d5810e18446dd401f88b6007c5f983ef0282197c380926708160eba32fc45b0e16178467d445b91aa2bac22d8af50e5a197c9594e638406398c33552278c8a19da8d9cd530a6624a44858bb291ab235432f845b1cea16d43558203236619ac36b92272582080c335879d0dae250c5f390cd1cc60df493eceb51631489e4de89f914f22a0c543872d0f3a25244a08d7d168631e43b087d30fa243642a984231ace208a8d9c5b523b21e745428a8b150e27e44bd894312922f9c6be91b29c9f30945f38d9b16de1b5c59f48d588b6235432f8e4f22061e7420d87d31d9e3a3c6cac94317ce30541e28d9b0dae3652727c65f08b629e45418a8714be1cb41ad879f129225045a18c790fa6359c2b68a7c9acf12c46b38baa91ab197c22d85b523b223525cac35b14c524f61ad8a6491ab49944de89f9151629e45418a87150a297c40386db06b63f043e887d30aa6108c210882288b7116c37c865f1cea2354335820503fa0a04278893d1cea235422d86f90cd6081432f81fd0d3e0a042788b9522ca49f42ba88f8972b15d447a48d58cbe116c37c869f1cea2e5472744cf8ff623542674e4f9c9e2a226cac8951b2a0e7a5cac65f08b61be434f8e751729480e1e2830f073d3f6e3238fda9e7b086479e4b959c9e2e545414e4fa44e2c625cad1031c62393c4a18c252552250458f8949168626f44fc8a4714be086c5ca834d0842480c913c72513861b3a901c7d10cf23d0c33e8fa10c8a1fd40508b3f0649133e26784d10a0615626a1c1ad165d116e32f869f24061e744a48b431e32350c22d91c38ace2ae222dcd9f08b539d632e81149a87295473a8a5698b30edc80a465f803e197c7ee87050e0631640a091c322d2493490f85fb1a85487e2e886cb0765470e92687ef0282470c36584ef0ac62fb42fd81410766474e0b88634a38717446a5c5fb17db1f543e8914d0e5a4b6a32fcd4b18b2007c32f86ab16b2470c38f85150a42146c5f6874f25de15d42e881470ae615b4261854f25b24b528e1c3e70546470a35ec81d0d79352e2b38c590d56117c00f8c590dae352a8e1c3ad237f102c9334d4b9a964aac3de933115f61e7c2b68949237e2d0c58a92269a97256460a92650fa64a449754c59803e197c37c869f0e1e1c3438d877d0efe352c96b8567249a15b462c4d4b8282470c6a590b3128e119490f83b29a9717ec8e98d4b25d5470e3bf877d23864904923816f0c69470e2b3856d23850b7617e82dca1cf22248454d7387da2cd200fc1150cd6007c99a90e6803f007c08a866b1ae6077487381f704022cd43e583b70ae646ee2ba9336a1cf439c3554d4b9c664bc48fe8d4aa247086c6cf830d168a341a873ce35003d35ce51382051669352e8dd8a6e803f007c6a590e71ae64b42873d0b704fe3e0c27584ef0d9e07ec0348755028247dc967493d8aea24f26b9c01f022a35cc6a5801f022a19ac2b98575259613bc2e790e704fe4b3c36791f70ea9439e2b985752596173c0ee89371232007439687d30816439c1d74f83a16e09fc0ed84ef0d9e))) (q (ReplayFast.packedGroup 6 0x1be4332866724623c9267ed36519fa2aca94cd39306be28aa67ec7e70f5a16c45478a7b130e28144e48a65253228cc0728cfca7431be43328667246208140fe8280a73f1be43328667246208040fb82809263219c498539d83fa2d829cdd231252f4a5c83e86d2a72b0e3c3d7486390c62b0272ac3870f6533f618a835519f933fe3f585b11ca92f1e18a835f19fd218e9418863178d455e444893290c72ae455b886307020e2c1c69103154240c42b68ab290c729ec3f3936510c61eb25e3cbc714f537d6072821b1fa92f1e5e39394841b0c14130826303aa455c1068471055a37d25e3cab9178e2ada5fac4b117e92f1e9b287e70f6a16c42d28bc6a7330c14130826303aa08c416c82d70f2618b42374bc7809228cc5599329062a03949cb835104222f1c98e53978c763f2a9cad3650fce1ed4431c5b10b4a16d4431539386aa0d6451748639572261c5028ab7151e28cc94c8aa1156618ec1df831506be2cf44438c1f17ce224c6808bf9051e218c1d05391956e299455e89cf14994e3e18a8fcb135d40368068ab6a71b20844994cfd9266222467e4f3b9e7624ca9c5c2ab00d14e26057816901ad4e1e29085190f294e165408a4714be29dc7db8a84a7072b145338a91149e3edc5645381855a1f129bfc16b02e236ec2e8853b0c69448e1ae9122a57b05ac0b885d10c6a13bc2b14eab9a2617847558bbf169e146c95e876ca5e31f742f08d130f863f4428a851b257a4bc29bec7db20f22cd475b53658ace4d929bdc2ed18554d969b28ab892cf259c84553798fd616c40e0838d2292021c05653778d4216e2126c24d09a13b5e76b8c6a90df078c437537585ae08c29b9c72d15c14dc62908722a6cb159c9b24bf584362fd290ac01324294d969b28abd1cca29ea9b7c38121d946961c385b1019e06f48d2536d854a0a9c19b5239802248e2230c461150d4d962b38ab90ace4d92093c0d3070e16bc0935365803e1a749b28ab697eb36a4072836317ea2382412c82710494dae4848cf6a6cb007c2b686a326c940c6526931d14ca4bd48188a32a58b1f9c351804b071a07042d881250c6e02b40d092c4a6cb2a849b28ab2a6d307042d88125015a068423553658c7612c45268cf716864d929b3c1d5007d4d9653d8315103d4d8e39a8ac8a6c31cd4555535f854a0aac236535d8ac20ada9adc35714e54d6610082b090df10f421f82b502fe21ba99dc50926754d5e535863b14d9201e5418a8714f229f44038a84a6ab21240d753539fba1b1c2f1813b0ba1398e1be8e629aeb190c6ba535189de271a9a4ca81077e2a529a2c1970342049299cc37d03ea0ce2921c37d24854cde17f8466a6332a1c8668a9aa5e30194290876ca5bf12c496bc9af168a33da96aca7b263a38ba781c3bf17ce224c866839f0dae3c0a948c371137d49ee50a8e4d140148e6009801511f50d1633d834517a5474e18a83a0a39b2a548668a8081df06fc31a403d81de00f28e4c2d103b208c28e1cb1d0f951a961ad8ce884ab09fc0ed401f84aa007c352519382de05c4199500d957a30e45604fa1959630e45674ea58fc61f3423881bb18853a3637e934a9c5b1dfc8e98c429baf069475242d385a60eba68dc30f17a5311e1f09169249a20622a7c4e30a9e148a3b6cd1b0ba1153e3b6854e97eb223c1a74b238f921d1471642bda2d210942364259802e035a0ffc37d03fe096212ac25516460af45788aeb1f3a32b497542bd9646007c15e879d12922d0c2b691d6857b470c5918bf5003e09546978c471bae1cd415e8beb25210af62da879d0e6a0af46ae4dd79646159c55d4c4796462fd400f82551a5e29e496a8a63061e40ba5fac2550bc22fd215eca0505792fd63f090a296474bc412ac2551646473400f8255164615b496f91c91a5e2fd450a89d9132e2aa457386dd0f3a32644a18941183e2f9c6808e8d1b5e33cc0b192d7063a2f4a5facfa1189a2fd42588dd70f3a250c4a48941183e32445a18c79188e393461d8f3f16910bc60ae82f09f4335745554e8d8de6326414b87bc9c9b02540478a0909621342704c4b11c112c8e2b38b229b2b45a499c4b23957e095400f93451b2a2ae4746923915722b043578c4d139228144c38a7b14ca1e7418783c512862f9c61288930d6a2c8c4fd87d51dfe3934435816102ae0c9c0f192ac9d1b2adc560863b04661d642da879d128625244a68c1f17ce1ad45a1880513fe31343ea8c47265a281422f8a65151e357c1e7836d198e1064776807702ba464a6cacd9504aa4d146a687d508163a34753c30506fa1fb415b84689b2b09543ea840b2686353637e8115266d24de6b58b0b1abd09562b38255157d1b1637f9348857b250c4a48c1f103a2d0c6718bb31f3a0b0c2998fa1095621ac46486c508360af4370828b0cad09562b382548eeb0f9c944427194de0f14542425584aa007c2da87751422275456e91cf154e2b7c3ce89491686338c5d98c6d04e11dd612a8ac10f3a2ae455d8a05130e3532138cf9d058614cc0c8882284ab09543e486ff0efe1df42b385fb249a18bc31a81bd0ada16ca12ac56715821e7412a82710ee924666af8cdc8eeb29ec532830f08363652138c271268a15d42fd924d0ae6045499b80690ada253c48c87750eee18bc31a81bd0b65246698c81f524f606cc3c385b3019e37aa13ac7ed179d) (q (ReplayFast.packedGroup 6 0x15cc8b2893b1272254447c891f0c8612c46fa45c99ae617249414e759f422b1a5faca3b147e30e451c45c98336172473a84ef26961fac5f7804b26f236542058427084a45f49bf90f51dd22fd48464e758ae615d496593cb0ba117269a585e3249a3f7413b925924ba17249864b39840a4c920cdcd7303364a0a2e2d2db229a10542e24b279d6a1f4a3a7d285152d171661c8a948337066c20585c524cd066e0cd8409a64e49320cdc5c5237e15cc26185750b8a1d3c0cd8d73227e2c9c0a085cf08120eb4139827900d2004c2ad9260881315cc1db8b3908124b949e880671e612ce60fe92df1cea19ac36b931126461ef2593c5d11f860ed4918827903ae004c33584e30e3d171659385e3249a3f742e24b278aea15cc59381410b9e3f749654b27a69615cc24f819b1ae6174427785631672102c8d5896b085a09f48fb920b05a6076c7ee81f702e218c42d88b269bfb061421f4b39a59e4d0c7e183b50d962ce20cdcd7303364a0a273c14727ea0a120cdc19b1bfa3d848df81470aea03dc0d38629050a235491884e70a2a01fc1da81d70cd53d866b9819b010e02143aa81470ae64d1411793f1081648f4593ca8f04fe2c9c36783b303b61b5c1db81dd1ec21ef44ac887d0fa643a47674f61959e2bb45588f6114854fc62b981470aea4b3c03f53458ae61a845b081f7247937f60cd934524ca335c0a3857501ee069c0d98573076a3f0c03f924d00d2075c14285151bf942260a3828511aa48c48445345810e02143aa934b27e206cc7ee912700d1066e04385b1036e4fc49f9804b03364d140d08387023e45dc2ba80da833716c40db8147034e3f0c926819b27eb18c428788d4a7e70e3c4aa53f1810e02143aa934b0ac618c42f1924d1fba449a6b9c7dd0bc2344c6b990ef07de15ec28d8b4f0c6a18bc14285b103854fbe03280630e454fb68658ab8a7d7266c4ee8a19165d4fa64c989d514222cba9f3c5210e3d37be1c587e91bdd21be6d9898d244621bc1cf53e59a662a0a9f1c6a327b14f86759814105a70b4c1d953df8f2a1e2c1678306a6c32aa49b08c74a7bb1b745374f2f870e3cba9edc34b1b2e4a029ecc38f1e5d4f5e350838520093ede5798a75153e2bdc7db8a5ca6174c2c55e4ce986aa33a29ead12315dd4f4e155820ea7a30abc20453cf95722a3c9e6c00d15794f265308ecf18e94d2e9a593c8a79705047ee53c98e0613ac9078750a6971c0c9a551af8632002246bc8d715793a3613f93c7235e1d0c009814707663a3485953c78e8a09f48d753c380ca4f0a9e2c6670cd2147c99293c380c61c7a9e0c1fd04a94efe031820516c54ea635093a89f0742cc85a8333040a033c0344b2783fa09fc7c187050e062c9a9dec66b022a199a913cfc3050512ce2599226a7771a747954f0f861a0d54787938c9a1329341b4931d1a114ee601c8035006e3f526b9c7c31ae61f12889ca6d14d6444c53a53b78faa1f4420587251c354e36186841506aa4e329dac4f104fe01fa7d0cfa115894ece07480e716254ec63e491f0a75f16c4056486390c629ea9d6c6a11f794a169428a94a00b080c7e4825f84c6097c165823090c7401443153ab8c823fec0048cdd10820eec78053a18fda0bf437c87450f193c3e7878d06a73f0394518539399fe07041c685b10d46012c056420d871608348334eab85f63aaa990c011002a4c825edc9b317b626ba9bfc011002a004c49c50c7a18e19526f6c38f1bd942ae3ed90798d464e52755c6a30f19329e7558ca69c5b3d4485543a78e020e9a6bfc7dd1afd1df63be8e2c997b1f8483c8dcd1d6d255e3f28957197a2efa70cd0951c3108363f6820ca133024c84c4495a12a12524b3c35512cd44a603191289aff16ac6bf4935a12a24d2962d2c519fd311e3f68c469c5b016c71642f381260bca8b3c27f22cd45de0bb9176a2a3019c8a8514b8436452a1e0c31b07814d4e3089352a60710949814e0d80ce383288cc7ed22312c8e0318b2283ff0bfc0ff520d8e26483293fc30f24fd4b062c581f88faf0dc43eb499d8fca267294cc431253113f627e92c0a4270c6c90944ed811213b281cc4fd20713d763f28f5ca14f064c85350838906420a02dc2af00b54af60488093088538463808666995b028c956486390c632b47088ec10fba17849788d130f86372c95e8b1ca6fb1c04332939b0ccd4d9669788aea5bf15cc5b0527d95662a3c5e38a329c23218c3ee886307ff17849788d130f860abc7558dcb26fe0ffa656c8630fb632b42f0805c995b218c656937d0fb6178468987c31b96310c0b8816b0c6a157c6dd4cfd9c222aca431c56d10c5339e5428ce71505218e9b28cfd10c649d63f58bdca11314543325069963229f27e4c1fd21613c0e28e866490c733f443193a726ca3c0c559936519fe440c55c8a6526522aec51989251256221a67eccfd15813d867e98a5c9e074e7c7924cfd90c633f47e4927510c633f47e4927d26ca218c67e8fc927264ea420d8f6115d2295418a9069114a2e047814f619ec22af27e4d3650fce4e845ec8a7b151e4ea44f18fc911124a8c96f831521114ea6101838521614b7e4f192df1f9222245e34fc9881e0efc4538959087a43343e982df0dae3f2296fca3d146228a432192de99fb33f49d3ca7b274b2ae49d1ce6515794e4e9328d0ea37718d48dd85d09e4b) (ReplayFast.packedGroup 6 0x3e84340801b0ada08343f58bf11ec21a4c25f8e8d00260d0498193d31b913a3600d8017010a109c3a98e8c841b15b4340801b1f4202c425f820d1b920d0404281470ea60ecc0ec868e9b9307540eb91e50d1d08362b68681003602c48e284bf1f4235cc34991fb0d36005c1db8ed7068202143a98e8d0d1e102c10891590f7a25644448fe7216637242ef820c9fcf1f4c7f38ecc9daf0edc2b68681003602c48e284bf1ae63e84349871923f6005c0ea82ab0d1e493439290771dae15448ac87bd12b635f43b0914d11ad479683b83aca38b02c42b6868100363e847b04fe79fce1ca48458a9a8d033e8434080b0a37f1c948ddc7d3235710545475167955a1ca455551658f9e4bb28acca9f082a0a127d0c0b1227e005c00d856d097e3e84009874d25353e86058913f22b21a4c7d0827f028e0ecc86e9166a2b302c489f8fa121ba45626f4cbe71bd145662b6801b21893e869f88fa0a27f15cc2ba807f224f482c99048ff80ca23fa888c4ef0e962d7a874c27307654226044808708591a062b985750d0141e62b9857520d541de16d87529ec312fc7b0506b807e0104345503195ca2bdc52e868314e940a666b8e1322d2148c2a0853d0d093f9e5378a9915de47f452b82ed12cd3f0e1868a6a9ec31a2c34282d90ea53b5e058868109463a343a98ed71ec24a840a085cf075a148c9c54fa19c361d340094f25957a1ca455d4eab8d0e08a40ec91c522b13a36347929b03b24712706c68b1e9a1a124a8c69b097e2d6c4a84df58d264f140fe868096a712fc5a98b609a9b151c2a1868499af1a1c2a5868a96a74d9c3454951897e00fc3454863896240a23bfc7e720f102c62b680b08a9f4e241d944e797ea290a261c6430d7d0a169638af6841b18440cb84e681b34f0c9e840b190c6036414280b116ca0f7c1c08333217a0834024938907662f7c351877e841b33fc4a886a3009502c614280d90162109c2128cd70fce1a74990855f0c1e083446a892d0e1e1c6c92681bf20b508362af860f0f260c0c229924d0c6902c606c8285098602149c980b1041a153a058c2fd0fce1a740588c4505aa3652261c0d9050a130c5a98cd7841a012c6a6854f94ca0c342a74b538fce1a7467f80490efe3c943ab855f0c1e2354622892d22d2247e70f871a91ab1f9c181924d0c6a118c3d744c381b238d414280b1041a012c46a8cd71a9a186c2ba80f71be24c842618fd716a6247c6cad1690759153e5598ab9154240c455b44c38abe1f9c91f8115249a15cc31a84c3037e153c0344d4da58a18446a54cd79a9a365246ac0b11c6a1f9c67f861b0aea235407b8df12642157c3c9878b06061c8448fc57309c63a3246ac61b27e24c842af8e0d0f1508363f386a3041a4e5402440b18fce1a7467f80490efe02c42b0916911aa396c4d483ac91ab15848b4870f0e361e1492681bf028241dc0bd40b18f261e2c181870d0e3649348b481bf028202c40bd477f8fce0e2c9cc9066850b036448f8285278e3a0a17bc3af075a05040a48bdf1d650a16142872519ae37d2142cdf501b2186c17b842d028e065c1428fef20d64934153829d07650a1606c861b05ee37d421685610efe0a1492691271d050a160a38575050a23549da86ce9beb03646fa87251f423f0c3a18e829beb03647558df51fce42242af9320a113186c835c7e70f2238347414b539c4e2d4c00d80131d1b130c98b4e0da2521f226fad3f11d0536ee9b08a8c8c37183c308932085ef3aac17b80d91c6a1f9c30d8dbb085a021c0a38df50eae15cc746923c9beb46142b090b307664444151924d243e1c826ddc0d90fce186c5ec8eab05ee38d42ba8fe71b763e84990855f125a1d0c6fa8fd7249a035c7064dbb987e1e3485993430e423f5c1568eb28c373aac06c87e71b76186c06c4fe7860e0a7415383ac9f8731d48794fa1810e4fc43ab4ed79ec20ed2755c0d90fce370448f4b398ac2189446a491f81b20bdc71a8ac11572261c50289c9151e2adc53283018c764e3217dc01b1cdd0bde17b85fb25cd0bde06c869d0fce0bdc17d80890abe10b42ba8301123e37d42ef85e3249a2ce46dd43018abe1a743f393951bea178c926871b060224b26fac6352576070c0b883ae85f7036417b82fb123e37d49908eab0bbe178c926857516713aae3f385751d564f840fe8ed69ec315d413c8ed78ae60202755d0b307d215848354df5923e1a743f38dbb87221eba48fc69d0c371f9c2d887ac85f7186c34e87e7272a012499082fb188a247c2f181411b75247e17d869d0e3601a475582011e9a097230dc7e7277648c42b98b37093e158431785b123750bde34e87e7010e02143d682f721121d5c2f186250e361e2a17bd3bb0ae64fc49188b3723dd036606c886283372a045418a8718722a2a06cc19b0c1e184448f87eb01b2186c2ef924d26420bdc15e40d9923e1fac8779283033617ec06c92be9a970e340e093ae81b3247c3f5934b22d203645b2838116b24c0c1029175066601a40b7847081b3247c3f5934b22d2066c5f7804b12a2172c9a591690c1e15d43a880d90b9a3f740df817a92a31fac1c69368927316c47fa86a70f59247e6a5819b9ae6066c94145c98092098a0cdc19b0fd62fbc02585c90aea4de448f936f1572499449c830d1566477c76b8aa0927347945318a2b14ce243c2588fe6923f)))) (q (q (ReplayFast.packedGroup 6 0x15a42b589ca88530ef48f2432d9dae3534862432b8ae615d483582251ca50b3e3ed8eb68253029c71c40d7997a1a5c3f38d1901ae006c7ff848702521d04343822b07521b52094c76f0fce1a5c68c87ad0b56035c00d812900322dfc8dd87250d0e08ac1678c3f0f1a1c847eb82af1d6504a606b86970fce346400d87af0f5a16ac3b78b7f065e08249b682ad237e1e3206bc6970ede1f9c68c8b7f178a04a406b86850e4a1ebc1958bdf02de1f4a17bc3b3075a06744b5416f88160eb48e94129897e45cc044918481af1a5c3f38d1901ae3ffa07bc72523e9035e34b8e890fce1ebc1a987ad0b5634645e28bd90ede2dfc00b80f70d0a1a2c3a38f4d04220bdc19685770c22083421480d7066e0edc90284f5250a04a40b791d388364a020b7c16f110e2f9c44991d315022a2c6798a84a50b18442e88629034d05be7179249069d035e9c480d702de069a2bbc6970fce1eb42d58017178a15da7fecad115b61b7456a440593b62b0a196c32d066e0fec7e8856127bd0cb619680d702ee1f3217bc7250d2e1f9c3d685ab178a2f643b78b7f0ee20bdc71a8c430be606cc31a85fb151e2acc5198d6f14f50bde00b8fd71d660abc20282f70fa61f4465f85ff156532fe20a8a928edf1a5c7fe801b03fa3a5c65f92850ede1eb42d58b60997f1f9c34b8ffd03fa4ea465f801b16fe2d842d09173097e46163a391849ffb1f9c9f086971a3212247fe53f198ea2a4a9f0c69727524f1c3f38ffd22e612fc657822b19ad32be1678cae9ffb3ff494253cba50a1d1c8e653c78d2e2f129e2c6a3176d002e2f6800aa5134a24034408d8dd202329dac7c70e1237329d7c5ab1af14e660f486e71f614e5625584af162503fe18688fd120a2c7c4338883141608f407f832487db1f143e183ed1b994e4e32588ae9e770f3c79d4c2780b6309a9c8d32911ad13d66a684f49a8710f421f82e11a854e2e61c8ad696532bd45758b2915e14de60ff8068a6df089c17c82608487090c345536986e60c4c05d8324863b307c7d18be70c7a33cc18e88aea6cf1f0c28d86388a8315042a68636a6c30e04705534b8fba1f143e193458be23f42993c333216a0354156806892cb0f3c20a8cc7126625944af532586d610548ab90d0a647060c0c0834aa62f0d7c52049d38dfe274c3c6531185520abc236530d840a199a90ac01524294c2e34a8fbca60705fc0a88f1ca5bf1b8c372881092770054008801312754b2e524837b145d4b1e0d7844098bf317c1a452c5a72229ea95dd2471d654a9624384bea5431c3c3c74cc995822af46648ab6a50b1a44342525d83b208aa92cc21b047d48fe31e902ea47b0d6c5384283853e0a0a913c20307060cc290fcb63040201a2907c84f03d947961dd8b2ca39b1a4c7064d518d3635428e2d0cd14f545961dc8f5888571f1c21587c2a29f2acc55e8aa119662ae289fc3030f19449e4fa8f8713e111162228a6aa223016c8a74afba4262bec53950db86b60d9c5154445a4d2111284eca6f14e2388c53a4edf9ea23b7c8904e7d8b5a39f2814c04b023907ee0fd866693232b9c5648aab254a295a203c46b080e11ba215c42b1321002e00587c6a01f2b9453a90f714b93f9e57b8a5d1a4a2a7a7dbd1fb17ce20747db92091b8e2d548e64fb795ee2bcc85c8ae49f431b647b6cf6d0f39364e0da8d929f172bc457186dd15f13d8611391989daf121c3424eab953e29745728a8b14ea0bb40f483b9061e30aa746c3691451383e2d793f29beb0efc70788869ba316bc7fa48a38696228c8c84dc9a01e2a0a6b9c4b11b513386258821b06c603946708cf69aa31d3484e449f96c239bc1038067093d0ffe3ee83fe91ab1d3436a4409810a10222e6ccbf0025171e1068611041a17342b685730162183c46a912685ef08342fd80b105ee1a5c4a885c7197e004c0d28ca31d5531be20a8a9e92a315242a6868485ef0bdc10680b10ae615b42e685c711aa02140d283b5259e07643a98fde91ab004c13c83b505b61a0625f8dd08b8f0bdc89f4409a44e0ed2167c2cf05961a1a1d4c2d105aa1a1a17bc20d016235440448087241e173486d420d8162083417b86970fce1d1c2af8d4d0f261e2c154924d0c6a18bc2e885b111aa4aea17bc0b1041a1a046b9895100360bdc1d486931f161c64204840b11ad128e5358445958a249451c4409881231bc8b48e8c87531fac00d80b119ae1ebc0ea81d925be128c38c83a9088a113415883b3249a37d21d4ccd703aa35340a2924d20510bde4a8801b016208343408089010e35cc2e3869b0d263e2c38c8dc9075231bc859842d05ed31be2718c6e96733edc57243a981620834043808912a237246b986810b8e1a4c38c801b1f161a6c2168b391d1a4f4c0ed83a90ba2150c2a3868e9d1b0eb41d782731beb05042e78c6f00d12ce61088b391c253726926842d264d171e4a8801b002e02c410686810112021c6b98cd71a9a084411281d503b210b41da8e130b8e37246fa80d90ccd372638c84a3167231bc8594b39876e47ec8ac87bd12b222247f3916526152546907820c8d034444907420d8162083434b87e70d02372400b801b197e004c0a3856d0f5e1eb42d88b3912a212fc34581d907660ed42228197072218d42ef90b29b9302c4106869720f11a0634b8e890ae615b425f434184ee1bfc367420d8162) (q (ReplayFast.packedGroup 6 0x1b326d8cdf51cc136ae37e85610f1536368b4842708d9362e2d889988e931d243a3801099eb16cc3194c838fca2efc23543439baa17fc6018fe5129e0d0c5874c8197ce2c3c3fd8b2d12461bc435a873f0f7630be2828dac980b0c5453e46b1928622b43584bc98c2a00425a4c1d504552d164138fe491d7367c5a288ea92e300d401b8a0a929f1f4416387d4928f1a5c34d85b887df0e2460243ed87da2fcc2f983ef0f8d24fe2ff8d8a890f17fc6bd848692771f0c33288f58a3a320a471c75d088522862d28d788e5f1f1c2f9881a8bcb300c533454f8fba1bec02e85f10be617843e28dcd05422cc43a18d8d0da50fee1998bdf0a9d00c63ee803082ef300c56b40af956a2c2c55e403187d61f1c01883fb0bca171a018c3eb0f8a1f1c2908031002e05dc40d80691f7e02bc8a8417780c605dc83743fb87d61f143e38521006241d41518dcf00d24aec0bb81d720dd00c61f587c50f8e2e145f9871702da491c0fe8946803b394c244868a802b0fec3e24011811636ac00a8013002200740fc894e803b004c0088015003a41ec4b8401d803a00c487a44ab864a0c840af829b208100c639290f0803b022c6d5801d1dd21cbc87983770f4a250458f89491686004c00a801111c62284018821b082a457c1a78d070f2e0c6462d85330fa619ec0c7873d161e12ac3fa48eb86ca086c730472f80260054008894f011636ac00e8ee90f3a250458f894916860054009801111c622840188365043614cc3978797061a0c5418c83171a723be447a873d23c6423447580091a82108c071834e91d71cbc0458dab003a3ba410d879d12922d0c3cb867b095712ac9bf472f811636ac00e8ee90f3a25041b28b1f12860054009801111c6228401888af24a2108439788ea8a67313439d85330cf923ae2b2917c8e5f412c7ed8ed31a8106363808f26808f250458f821b06ca25245a186790f2e0d341a4818d0c8a19f47a18c7917ee359c07280e7096a1fc40238f3c8b1f24fc1f6403b8b8214043dd401d807643cc20a801c808317fc0c4858f08f6137a00ec013002a00443e9804120e20072020c03b085a0102259c36d126501060458dab007643cc5e490f90fa62d2487a873d0e5e250460787d5129a201458f894311262f9c00a80130022238c450803106c2010447a8315077e38dc825843f0742208c25993028083022c6d5803b21e61cbc60a80150026004447188a100622f2487c836112663be43e98725185e24ec3628041180623ac9a180651b6d12ce63c8b1f167a039418c8317096a164a020c7d50bf6004c00a801100823dbc8be84b30b3930be61788851f3a48545a490f4985f00ec20a90f297931cbc4a08b1f12922d0c0458dab007643cc20a8bc921ea30bc90a8cbd1df2422c35287d30ce219d41a24c2f801a43ca5e4c03b21e232048794b498026005400880411d461a645c0868891f70a7412e481799a6174c5a8403b80764a02259c59f129d00ee0098015002200ec25988eb002a004c40b472f81161e746d544b38bfe022c6d58013002a004402088e3114200c4751879d1286250463c8b8f18061f447f2818d0e4a0b1c3448b0f0d2a0d0c47d403ba6fe022c6d590f500763904130d0c120ad00ee9bf90f5011636ac00a8013002200ec751801f0f3a25244a08b4318f212cc90a830504c20e246b9908c89673b4c25888e3114200c43968c33175612cc304872e927f2ccc9da48f99b6219f2045c93f22fa004c008801511f20074838932120f6022a49fc5a5002a004400980411ede16742fd91b911f34dfc00a801300222d24846893f0efe23e249fd3210022004c00a856522fa010449f9239279643d4258869d179243cc6178cf7121e209c82b808a985f086c1ae84b1002a004c00888e3114200c43cb86470c861914683893b1116223437c8bf71686209c333867d0b26017c0ee8ebb27652d2600980150022010449f9239279643d4990856522fa2f248798b491fa63ba249fcbc921e600440098015264215948be8c2f211a2d247748fd321ea1a5c07280411d1224ec8f2893f0fb633d47358390a3cb2f2487980d70dba367477c4b49a6422f248798015002600448f2893f0ace39042ff8d6f169147963519321179243cc00a80130022238c45080310fce16ac3da83851df246161869324985f1f9c99085af185e43d431d93210b5e15948be8c2f21ea12c45e490f3082a37445fe8ee91df2086c67b8b452115450638587c297933a8c00a8013002200ec5e48ee922823be406b91850d3a4dfc47d91e5250345f42b29320a3cb43d410d8015002600442588c3b121e209c82b88eb237f159c05851859d460054009801100762f248a08b7f1df12f263518bc8a283004c00a80112282253a8a2c21b06ae03946b98d3114154506774830d0fd2005400980110aca38f48be908d26fe16ac3d68c2f0d3a43d447d863b19c144f62f6805ca18b10541aa830d1e7541ae0f485769b0303440de811e8687039c1a18d809d17018c13b914098c71f8c6314b499c6a23d2397c0e7169219f433d872f1d153ffe0bc85f89f9b145c28e86349f6345147154ed79ca23ace89e868a9a9b18bc31b8173038534661868bd28907016c0bc866b0a3a120c98780688eeb0df43ba4b0b8bfe30ca4e5c7bb16163a422bbcfb11f99121e3ea87d11976100c20587251c36) (ReplayFast.packedGroup 6 0x2adc5268a3314f64c7431d83632652451a263c2a70d2e1a8c63e84c719862a845268ab91466299497a931d0c760dbc021830d0c31131e6c482a70d2e33845368ab90aca32542634ce1a20631f415386a30c7633845508a4d1466299497a931d06de3ada670c2a70aca31f431d91030d4633845258a4f1fd228a2670c56518fa18ec881821b19c22a8c5318a3101ca0d5c7e5834c99c3159463e863b2206428c5158ce114cd428e2b28c7d0c76440c6c481e9098e0d5c8518a370bfe28d2851c21b1d6f010c30c4c7d854e1a5c351893b14d6294c5538add156e28e42b29145158926be2f88bbe881b10348a3488b95a229445698a9314d20c3410d835d1a42341a167c5ed059d153e5488ac51546293c5638a7d135e34847358a66898f0a845f582a70d2e0c3415086a3127638d471d8d2f26ca242478c8991243a2ae2150c2a70d2e1a8c49d87db098e29ac5298a9515ba448c20a8adf00ba1bec3e287d902f21c946e682a11661131e1538697098e2a5c71a93e4898f0a9c35184c70a9e316c524821b06ae398453b8cc3151d153e15386a3148a29844d78e3514bd131e31d82a70d2e1a8c4458b43098e42a42a7910a898f1f6c49d82a70d461a5c63e8eb711162d0c5fb8887183e18ec524821b19ee07a41ab84c704793ade15386a31a4210543ec87350a9e295a690c88b16862fdc4438c1f0c76086c67b81e92346131e2638b9c98fb2a9c5318a4b151a2aa418681e906ae086c20a8d0718fa221c36b8c251a421f125edcaa714c629e45258a8d17b62aa26c4c2a70d2e46fa661c7db1b12330a65aca8514ae120c51e42a78fb61eb42d887db0f5e32d43e38eb721460a9c62183f907214c86549840f14fd47562f28a68a157295c52591d5149d428e1538c430fb632d43e383f921461bec3d690ab1d6e24ec2d285ab220629ec9878799111e49f2987cab70c7a2aea65ac2a70e2624ec37d8cb4a60705b41d7521d8836487264acac70bfe2b4a312cc9515a10a9e3ed87c30f8a05e43d685f100d20a9c312879492771c2c34e87db127523d647a87c29adf17fc6b742cb85b20b2c3c648cb8a5e09a443888cb00ee181427e4f819f0224a288ac565156d05ce8a4806502e6445295dc1c10fda11c288dca570dba294a323cdcd07ee446a0e8c647115e074433d528d94b2291c6888a5699f317b467c4eb39d661a12944c3f50fca1f32942c725166133ae850872f00b64d2a241c0e506c633ac691418d831a120a7fcc38504064c2c13182a91ff14a062d287b29ff3080c7fc521980364e723c7c3070f1d3b5e99488848197032c03f44b98e2e4c3224fce6f1dae127c25c9218a48f0e1c2d88cd8a473120476b4bff86ea0bb41df840f17fe3042802c6f91cb52e16350804920092d3e2358471059a0c22241c701170a1f0c0bc80690556120c79847078d364f620c6c7070f862d3c28e818c9ca7006c7295215a106151c36751e582d64b3a061c1090216028406142fb99ae1a2c729921905f51d163a1874500212e2e5c587baa37318ec3208220a2fb300c565517b94c234f4533515193b636745494d4786ae31f2248c7f509222cb263ec30d1a8e31f459d5147862a3f2c71750f98d9e151c3694b058e962c12846d08d011209f41d682db21eb15bc2b690f38d9e1b5428a84f2a11b4234878c42d04fe41d2846cb6507be0e045ef8333076615949c450758ae215bc03f5071834a00426c4c57b0fb617d485141238b5e0e1c06981228f4f1a6c35187a71b1241be85093450e5d36262d580b10b62162c43d8d88885b0ecc1d6819d085941762899134a083019447f905d075d231e4a1894917ce1ad45a187bd0f7e27fc37988c69edf09fc1d9441d8e7a10743e940ef8fda03ba47dc645115d201e4038a8883e707cc47d928c9e8708a46ee86869d4b06543184e378cce1994102849d00d11c763948a3c8673254470642518d2a42ba121c515226a38da01fc03f0d3633fa01fc03f06860ce436b8242848f42544c94243876e2afc80a8ac0807f0df475280c7007e3c8c03f403f89120df401f874b048e0cc201fcea5018e0d0c19c82430d0a1a3c34d8227044a00fc38e80110ae6109c5608a051392261c55e8abf156a29ec455879c84871c943a6801106fa0cc40da837d1b2209441214f3d884e0eb2123c685048e1a3a752c37d0665364e213801096f32b6c2ff8ace8e13019403183f3019e3de4391433996f2364c19c87070e123b9a6c9c3f506fa0c143f18c43179e05cc75243398fca0ce238ec2270496364c008433986720df45bc83f506620944696433996f20ce415682031e861c7219cc3f506fa0ce40678c4f0a4201a417f8263022211c25bcc3f506fa1f9479e8b790662032c15680691e8714846274f3d8fca0df479e91471b9a313a79ec7e5068645ec6274f278aea3be62b9807e9d470d9c51f434386fa15ac1a183f51d460cc2364c72915e90d0e041851f0ad635dc1be86d71df20edc1ef8081044a07d40ed8e890e321b2489985670aca0d0a744c699060a096a1a1ce890f3a250c4a08be718f21ef44d38a2513d22bdc5728adb159e26ec81183429df30df4774c33306620334751c1f5010315a403fc07f0101382e42381b081070df470582b725110206041808100213a2656c8a89159a39062ff8d3a9c6f1b1c3424df58e821bf43c78db78a1e))) (q (q (ReplayFast.packedGroup 6 0x6349ea410f81ea09e42b28abd005216a45e287e70d3a1ec40878973136a29144f88a5d14920c04529410f8aca2a3c10d856d0cde0d4c2b79075021e4d5c20a8c75228e1c948858a5f1b7e386c5af8065211213ca087c353061a113c08787450eee06dc5be410f86a619bc186844f0ade043c26087db0a7b03c430a859c821f0d4c337830d089e41d43099089021e386c5ed444f843619bc69788af110e341a087c66f0aca15b42b7810f0b3a130429e80890a9618dc31781bd0bf2019c2909232821f086c1a980dd021e282c3c38d210ba62b944c989d514220ce213cc0290b5209e422787dd1fe9113e13c85650eb203d433780290b521f7449c818d07da440c0068a490e4e2a620c6c7ad031a1a9a13cc0f50eb219bc9e490750ade159413c87590cde0c3439685b918ea292453b87270fa62a6420592cf1bfe05ac47f92e527a23cc41854279898e1d64337800d061503d6014856501ea1c1c55c40f58aca03d42278127157a15945268565151e118c01485a90fba1ec41a988a10ada1f74093854f07da1a4c13c454f861a10542dc854f076e1cbc3e38dcd22da4b249c2454f85da30ac0f490ff0b1e221456f44638aca2992227c0f50aca113c5324459882a257c4028c5b181e1f4c22090210c0a1ccc78e444f8aca2934014844f1ef6159455c8565151e0d5c2b2856f20ea0bb420a84592456118c13683b7050a37fc13f908905ee43d2231c1dd03d22b943498b6088b310541768357079e076c13687d303ba1c947638ab6889f15946c58ab886730c341b4896484db0c3420a8c2a84a7422487a41db86d22c5c1e7939912b103d601480d98fd6388203cd07516b6166401640298aca15b42b8856f20ea16940148be50fd61ec41a9838b00f2049c34b869d158203d426082530bf6185400880d92206076c0ee820f00ce13cc5918d2f26ca1e64443890911063c645b78a6d1cb229120edd103002241d46ee87db26ca34bc48488211e32225420d91470fb2084488581db04ca480a129c1270fd62f942d285650ada15c42ce89ef032a1e1c31b85610f123ffc64f40f58aca15b42b880870c26157c07a859d0c6e18bc2a58463037e17e4290879080f300a42d287eb0f620e2c5f2857100f2255c353833904a6184c30c425384a641d4008822903b64c1c136859b1b9a452422c90168673083c9e9938080f3169401487eb04a61ec41c5835317ca15942b6857120ea01e4349844f0c260ce2227c5650ae215b483a86190673004406c92c51581094e04381b90c2a452203cc6a70ada15942b8856f01ea094c2ce8079098214f422786370c5e11640df90a7166e17e41d78521220619ac94b854e84a715b42b890750bf6184c00880d904a6328c3ed425384a629b413cc5b91505094e6ae912e83b3469c22c8fff2315036613c8425076a454c1d640298b4a03642cd861500522f1445083390f660e442b2856f20ea4674670402981b2184c30a80110b4a41d4014869b0d421a8c1118ce10fba1ec412981db25b215f41368dcd085500a62d281d90fce00a20ecc0d90c2618540ec80d90c261854008859b0ae215bc8e6929b0e9a2ce20ecc5fb0aca48d4935856d0ae241d43ed9187259e454c6ff40d98b4a15942b685710ade41d40ec875311160e443d887e70fba1a9c91a8d090b3a01e4260853d010e02242a59089045e2d7c06c81db127610b206cc9a901b20ebc853814d260618c206cc8ff01b1342607a8fa5034246b41d792cf208226a406cc0d91e61222e3a981d90b4a15c42b786a10d4633843ee888b0b3a4cbc07a4ce18aca4a0a3a9c1d90b4a15942b79075178a22843d98391233a4a0a185c74f153d07ce83a92670fa609fc39290f52112377a0ecc5a50ae241d430c81d9178a22843d98391044a44cc39281f320ee1d4c1d48f4319c20eb48fa41f3a0ea16940ec87b3072208948998725009207cc4508bc50ae218646a8830b04ba075c670842d23e9338647f917925c907662b885a50c32159483a86970d261a6c1c88cc30f621f740ec867f167243d413f91d3258a342259cc5a507221ec43ee8565198647ec526911522b2351459c8ce125ed35167578ecd079e41aa0ecc69b0d2e15c430c90750b3a03d47d280850342351434781d9076a43d48e992b9110a44ba6a2c7250ea64b3c8fa4d099d562bda30cc0870c312ce68fd8a4d1d962ce4670ca8f079e48247bf89591f722b820e1c1c3032e4522661ccc3145e3a345154cc399860dbc1b58a48998729841ba8a4492773f1c1da41c3a29205cc0e1488b898214f40438d4c80531eb401487b08fb741d42be90f48c3312f407a859c8a9f2af45268abb0e4e2ae2263c6a123390b3e35093d900924f5a153c6a111410a8609385ab1afe1ec2093c2a70d46012c34b893b059e18642638cc30aca049c5ed8619098e0a9c351893b00960b3c2b2812705421a5c6618d890fb6153c2ff888a98fb17fc52844c78c32131c16782a70d4624ec3ed8ab715422934547863b18fa2acc6a28a651a42342263ec4b125ae38d453d4619898e0b3c15386970d4624ec9088beb156e2a845268ab30c7612c467b89091c6a38ec65e910326c9131e153869715722fac153869715721594153869715720b3c6c486a3009624ec0938c9505410b3e16782a70d2e1f6c2638e6b15710b3e26382cf098e00c415386a31276) (ReplayFast.packedGroup 6 0x228e6cd8a0f24051e1e0dc86348ea70d0c7de47099aea16dc3dd46cb806a4eaa2bcc3751a8515ae1aa875281ff0d8c07f44c7861a228a215c7971fb510262c5870884db0d5413643b58036131a0f9c143081105263088df0819b3b041ff407f819a01fa09ec13d00fd050e0a1807e8193032403f40c7818e01fa06dc14900fd02d605a807e813f027c03f40198032036a0a6c0190299005e00b814c81f3005c07c41c59fba43e20b9c1fd20e9052e00986f90a7e052c057416f98ea24ec54940af957202bc559414b82e61a849ec8233076a3f7438086f90dae193c5f2928106a641d40e292ab029609fc0b781f282974f2488191d302962c9c3de842b12b2257c43e8889100a26344b8843f087a07bc42790988a7f05cc350856b0ad201fc0fb86690af225541c58e0f0aca0ed400987010df21b5c3f7853f15962a4420a86ca8a7f2fb42ff915114d105c653485b914fd059e0b881671edd07660bb8a3e82e705cc3c38fdd0e061be44f18ab913c63bcc3e9417382e627bc2058787076a3f743f581bf26521c1438186f922d237fc2368e6f0612409416492310da905ce4f7840b0f0e0ed400987051fba1c0c38086f902e645a40df930906120b243f58b4f210e1eac4b2417388161fac0ec81bf169e4c243d5830901124a4c0b941d98fd63ffc0b88b2308de1eac0ec86390a7e18ca591c309011202142b186391fde169430b49ef8f0e3f7438186f913c71fac2f785ab12cb06fc7b847878e021be400983b5279e1e1c8a692db197e1cb420a8565127741ec54847879d8a2c9c365899f13c22874574817714e22964661821b0ea51b2e3ea87d30aca1b2a0b7c40b23ca05ba384d2af0b2233349cf465d93c628bc1b18a488afb07f49e08e1b23fe08ba040c56b01010ed62be865d0e0642cc00986f90e1241d41da8cbf17da17fc50143b5876a2ebc54b8c9518b51c2613f81fd1bfe47fc216457d8cba4ea438190b31fba1be41c08b65232615f232ecfdd12764d8449d80131fba1c0437c91d301aa1b5c2f785ab0f0e16242b28da50cba198c3d9916b06a60edc3de87d512b23254444870918064a8a49dc6f9274d1e1e1c2878717091fbe57b8acf15da2c2c56d470995ae399453f46cb8e5a32522bec7eb0aeb11c449d846a876b45f456b41b38e5a47d20bcc40b08d5004e2b383b50e021be40bc8fdd0dae06cc0098af715ea2a1c2ba8a71192e366a2bac36514b20d841b38a9b0e1228fa009c3b5002605e42ba80130e0205e47ee8ab913921cb464b91a914f61b5c3dd872d1ea215f42828f6c8afb1cb40a786d7130e15f4363cd8f1f1d15f6596879d129235f43b08f850fa23e7c3e945759512399457541b38df206cc55e413f827e01fa0d9c01315721c041da81790b6a3f740a786d7157e29ec5608987140a1e7c39689431f822f9c3dd8f51236104667e480cb0665004e793857509de1b1c08c856d002608a436541198aea1b1c27785671e4e006c1da8705249a05e47ee87030e021be436b813b036618442b68fdf042208948b785630c6a18c43f785b31dce48ac8f991030f3a38c44a0880d163e0edc0bd8349023235822bac5671e4e005c37c8705249a05e42b685750afa1b5483e8ec30d96021c30785d12102466491a46cb80363f7a2becf270e964d4c009457584f62352106c20d00250ed62ba8ef90afa05e47ee813b0ace02c434985cf076a1d2c4d68cd68afb1c1492685670ada02c4349857d0ba21b1c196457d8c22183c2e583b5811608362be88d482f305e4308860f1fba050400883b50bf608321dad20b259e461c5af420d8d9630241da41799fba05047938f6f02f2174427787010df2159c106870322d21fbc2b19128927f463c8cf493b859a45d2074c365129225040238b43163e31e48a58cf701d21e5c7ed8ed50fee3502460c5ff17d9222e258864312564daa40dc4b10c8624fa091c04b02460e1c2d78d57032a15ac2b280f88a67086c42f8887121208e4825933d0a660bca3ccc21b06ae3e423a9d15721151c9e1ae830d0ea517de3e385f7103505de0bb87eb0e4d1e1e2d889548e4f2af454d8f7b1596159c69e8ad682ef3dec3938861071e0e1c8a68acb25720c040bb475383d2186a393ce3d15791c1e18681e91d7d1a9e5c48ded0d2616bc5ec849f893e397417d468198920c8230dc933079e23022e2c5c50fa91866772865a8b371d24344432b8ace0caa2ccc5af071e00b22a5c38f0a950cae195838f0162152e2d8802c8657152c6f780b10656152c34d8bc48ae32e04899432b8656171c1ff9103151e261c50289c915822acc519932514c9152e2a585c70a9f2a3c53d8f251a1d152e3f58bf1016110ae58a83cf2532356a195c0b1215a1a6c2d2832a87ff17842ba85670162171c1ff924f0fbe2fc43e38c4f27a615cc03f85730ada329c30d860f1bba1a021ffc567016210ac34985c70a9625441ff454b8ada159c058842b0a96006c3498b528a971a4c83c444f80364672215c1270ace171c22787dd0855113e77c85670162171c2b6801b25e217ec3078611097e4a6c8e98b828603159c2e342798fba0fb20c6c00d15a5043e16b822e81eb00a406c80f5005216a42b2856f20ea09e408793e31fea131c5388a9b133e278450e8ae10fba18ec9c68af6821f09e407a866f005216a42b2810f024e29c454d8a590fba)) (q (ReplayFast.packedGroup 6 0x2b7a710cca518992f263098bc89be31d2461886888faf03043eb47578f1a24b43ab4dd395ba1b745734d7f93be374c34b8d7e9ba7330c6e98c4d15ba34bc4ef85ab20ce446c10d8df11c07400c64b80e5194e12c47ea4df19ba6277c2d590672236313456e8c5d0aca325c8a28ca69ba71e6c4ef877f22361edc7c58add1ba6086c1c6838718ba2a54508899313aa34fc2b54dd38f6e3e2c4d5ccc313be26ac3f38e3d23a13696181913a9b1f1edc36b89df1ab635fc7c58ca70ac215443f68adf0dc628444c990bb0f1a313c88d804b060601a43d1814f12924b7c64888b51986125c2f78043189a16b46c081a31cf936261bf82b7019e401c2354d5b8fda1d2481d8d5a9aff19746614d798b3e330a6b0c7ed0c2618546adc74900220bf43c64d51862e4e4a581cb0320e935166a18adf0de64faa6a1c6e50dba4fa264fc7ed0abe4984307889109c6327a684c7ed266a224464fc069249a03ba627cc9f2236313c1b28f8a999f1b743798a19165e2b9a662c6092069325e56486dd1589313e6628c97189e47ec3f48bb0998b327c88d835718b9330e55d86dd156d329e55586dd154d327e52e8c9f06ae29d264fca5d189e0d947c581231581325e64b8a5d06ba2a7a64bd11b192e0d7454a4c97a2361b741ae8a9898bb4f745354c4f989e29741b18a42989f446c1b18c4d947a1b7451c4c2b8fda0adc2358469037e30861818068811b337404681eb0cb525f6626873b12f92f8e7ad88c697b71f8489e4bb9830a06c25cfc695003d2dfe52f81b31512440c95b4b2586b60c3482549bd8e762e7a4ccc30d06b60f5c7018cd292e3105425948378b5a162204dc605013517de0e087ed07dd135e3ee906e890f16c46bc41b3836629ea19cc5ab133106ce0d985f70d264ebc2438a5f1516135c53b8339145a25ec4fc89bd106d17de26b8a77067228b42438a5f12f627e44de85f7151620de8c28b7e8bef06cc2fb869b275d17de5408339090e135c87f83910bee16ac5dc45f789ae29dc19c8a2d090e297c54585f712b225ec4fc89bd164a29e2340c7dd054117de26b8a77090e297c41b8cc71515135e19c8a2d090e297c41b81b3086217dc3db81270fbe033465b8a8717e229fc5428a79148e010c1b78681150243fc6b888fd120a225c4338883047a09041748a5f06de25ec4fc89bd2206084c1908325017e02ec1ed8899113e20f43f88b6d09ae16ea340c681036517de0d985f70d031a4c32ec5ab17c517de2438a5f15160ce4516883703662a042fb8a870d2e1fa46f787af0b4229e452390ff06a6440c021924913ee08447ab8a850dba331465545f7836617dc016c38b0b5600b22fbca81090e291c87f9103067228b42438a5f06de2a2c373883712f627e44de87bb0d0225641ea83d7120221f432d8657064a02ec7fd897119b90ce67998a770366166452385af090e297c6c58a8705da0ce454587dd171243fc8e9888504da2a141db85f6867320dc4bd89f9137a0ce2243c1b3090e166409144878cba0e040d980d7150e159c53f8565090e29f2197c5ab065e08143318b85a27616225c0cb390ccd26360218d2904222e043134989882606ac220465d836629e406b8a87145a20dc4bd89f9137a16ac80090ad19b21ec48e98a770cba291c3ee82ed00862a2c87e87d3131a1cc4399895912b6257c6258d7d100a26246d68441204215548c0483794f6159453e88370fd606cc53d85ab13322a1c2438bda906f06cc53d85ab13322a1c2e987ad17121ec453c869b06a6291c5c28123200228b453b80430aca49246108589016e0354150810703322a2c41b855121fa3172610c5690942019428b8198970b29ec2b28a7b0b5606cc5c48a8114be1eb434d90ff2206291c3d8835313322a1c5c28a8b1f6a2a1471d85f714ee474c1db937a970b29f40d98a7b0b561eb434d8a470f620d4c5c48a8114f22664543897b13f226f487e81db0aee29dc1ea81631e6628b4924804313ee085c5c285090a0a30847484b85965a3bb47f2901b11c22c3c447904691f32cec3cb8d38836706cc53d44618d3a2dc20d9c461150e06cc6158a83170a291c2308a87043629e4801856714fa1cb453f84b10bfe23e2615ca83170a291c2308a8714be003453b8f33145a29e48a28b7f8aca29f2230cc2b14be1f9c230869d15062e1452385a114fa29e40918a2d1fa62dfc53b4c2b824e2a2c230869d15062e14523821b18561fa42d08a7d189228b48a28a78989316bc6674c2b92f627e44de8a7723a615aa5c2cc4914fa30ac5c28a86985730ac1c581b383662a0a624cc2b070a297c1c7838b150649bc5168a7712f627e44de8127230a2a2a615cc2b0fce30ac5418a870fd606ca615c4610d421ed62d587b4984f17dc61390a088c32e0c53e8461024e2a2c53d897b13f226f42d587e718561a8c833877f0f6a29dc5168385230a297a615ca4715062a0453d8b8314fa18ec53c84b119ee243c413905717b7159c53f4b858d462f125c1c56514f51186541846115162a0c543872d14f647ac3ee8f3305412df62d787b28ce71e5c339834c96b714dc15d8db896a713a404f42eb85d62ce60fe8080965f1ad44ff8b2e966f1bac1e581eb1f5d2c8e20c8dd2941f1ccc4f7c4170fa5278e1b6879f17d22c5a4c6d0fd0f7525c62498a7889233b2432b865503c6124249dcfdd1c6d) (ReplayFast.packedGroup 6 0xc143db8149189a1fb43cd855d00e234bc72c86d705660d4c1b9846918ba0edc15b83df0ac23a348f887950e4a007c7fe8ca70f3a250c4a48be716861efc4de841d0fa6175c20f8d44856708dc0df81b913be05243f6855d00e234bc6428e5908ea15842af80691d4e329c0248011050e31743d282b3128625244a08be716862c7c996897d10aa286456f82cb07ae2c9466742cb92922d0c0388d2f0f6e15744be932d0f3632144ef82cb003e3ff4463889120a10b2e18286d70596439412e48918aba321421188c690ab1b746ae87351f3a2ecc5088c6b03223ea441186078bae2c422aec0711ba511d64ef83050f6e1fb43cd80711cb21b5c8f887950f3e1c9400f89430fa23ff45f3860320f618143e98c971af218bc2e987bf076e11a41be8c5d08420f5c6a2423793be0c143f6823708da11bc63283b706a631741f786350ba6334a1f7c3b7061a321472c89df0ac245a474687a50836353c669907316963054775829902c24bfa11bc2370f42102c4ef87b70fda1e6c0388d2f190a1b5c4a087d50fa61c948e790bb0dba007c4ee8a1915ce3ff43028be31a320edc5e78c5c846f05241b38c4c8293277c3f681c1198608dc08a8e7d00ce0c0c2e983ef1a5a0edc15b814919a50fbe038879b13be1b5c3db8c4f0d52334c3c68757076e0b6c23642378dae277c03887ed038217ec66185ad0f3608dc3e8872507de18e4448913a87df16b43f685610abe1aa4025878d06060bf403480110346360211bc9df0fda07042fd8c0907dd05261ad8c5c822b44ec73e40739c063172038c7b700e23e2c4ef8339198501c60398ba906c234fc03888e500e62bf45d4407180e634fc72c8c0f00e201ac0368d4480e301cc69f8ba906c22bf4038894d100a4322038ce5913be1d640398ba9190a2cb4469902d10923374478883d18b634fc60787d306c22bf44a18949128225344568c91163e201408a807500e2404c16282bb062a0c6418b8fcf087a11043f881330f7206bc08080e50c161704653847709a504560398ba915fa25344028941163e25246488c5b1a7e303c1b0866f190a39644ef87591a8a06140c7904b08823f3c18c8317194e00dc66e8b2d10aa1fc44698221205a08dc268847509a501ce0398115029206e44ef87ed0e4a1b5c58c87d11d1a17ec27186350f2a0c0c89d8cc289c706e43f6877b0ac236320a4c11502fa01cc3db866f13be1d6436b87ed21761e2c3c6911b189e363c2b083030dba01a44ee8a190f4625244a08bf7163e3adc8b0840b08363a348b4814582720eba08ac07313be1b5c6ad407393be1b5c72e8073022a05142fd84e3029228640a287b713be1a6488d8c4f0f4625245fb8941163e01cc75b8d090f3619bc72c875902fa39ac20d8e8d0aba317488283d71a8a181c27bcc970aca330a0a4c1450bf61edc4ef86992236313c3d1894917ee250458f80731d6e34244a18c25182a1e6c72c86dd09ee05f44908d450c0e1cdc64b92950fda06e40a48c470aba11ac07883949243266462e855d1d1a106c18a83c91dd515760a38b1a89ef05142fd89df1cba01cc36b811509c71d2464f8010828b1edc4ef86992236313c72e87a312922fdc4a08b1f00e63adc36b81151a12250c6128e590fa21f5469d84231d1a13dc37286dd0e6e4fa40a7899918ba0f7c58d83ad028e2f7c008857301b60514034855d09c64cd227bc7b713be1a6488d8c4f1cba1e8c4a087d508461f444a48bf7163e3adc337875913ba286427b80110a4a248227bc07313be1a6469d8e8d1a121e6c0a38b1b220a0edc1d740739c42397427b801102fa1edc7fe89df0d32446c6278ca70f4625044a48c91128622b43cd866f1cb21d644a787d11a763a347558d4500de01cc77e8737189a330c8f191050f7214c2710ce5d09ee00440be87b71ffa34244ef86992236313c65387a3129620e44a08b1f12922fdc4a18c251cb2180c3f681b91d6e35144cc85d718ba334c1db815b02be11ac1bf8e209d6f404c21083150fa63adc74644f793be14943db8ffd0d32313c3d18943115a39643f684f7129e1f542118d451d57175c66981550b7913de4ef855f0f6e3ff42fd85ff192e15bc85284f70a2635e43174d0993be397436b840b1d56109c3a480110faa17ec76086dd1a1218943f6855f0ade42943c884f708a6144c31a4d0993be3974755842700221d2420587d50bf61b5c08a8c9f8abe327c2a18d089d83277c34c911b0f6e313c72e87a312823aac21387490022102c3ea8ec10fa62c7c4a48bf70cde1d6450c8eb71cd53b063db89df0dae37543028c971ffa12f464f4eb7994e404c10b82bb061a08fc62e8043189a478c6614eab8816277c34c911b0f6e313c72e87a312822c7c33787591d1a3aac4ee8a191d6e38bc10b91609d6f05f42174eab9d1a396418a840b0f3e10bc4a08c1502fa2c7c7758c0f20260f246a14e5d8f6e277c34c8c4f0cde39643ac82b31cba102c212879f1282305458f8c0f1d1a0c548258d45009a0f247758e6a9d1b2a1436e8a809cd727748b04e5d9cba07e46614e5d8f6e277c34c8c4f05fa0acc653911b1cb21b5c6ea8fed0ac239746a2860713be1fb43cf894919220bf469d87d11dfa1cdc6268a8503820af272ec9df0fda1e7c4a58839128630940a7899900d231741f88c2b08da0dfc0d48c4d01ca3bc272cc6f10dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e467f8eaf0e52044c5798a19133627749328725248e189c766821123fa15aa080cf250e521c740898af31432266c4ee80b90cba16ac75787b306a608dc0808ecd2636257c4028415218a368c07e9190820302e493287290cba3abc2d587b3070a295c17691fd046e0d4c38e811315e61c943438211048a47ec3dd895912be312c44488051a520d3c0808440848b1ca405c92650b561ecc1c28a570cba47f411b83531d5e1c740898af31702459c36b898d17c21eea11bc0b90e5216ac3d983530cba3abc38e811315e61cc43998245070a47f452b82ed11e222945f3892112ba08dc4bac3d11e9d25760a783d30f7a482436b8e36846f28644cd82371dd9248637685d50f7a2b541808dc691e3448421e8fb313124fac6e385d506022b52122c0b90e5216ac3d983530cba3abc38e811315e61cc43998ecd048a257c40285670c3e17543ef85d727d6105489047df883206ac8c842458e52044c57983cf24ca02e43928b1524121b5c3ad8e51118e129c313866722ce123412281dd14ae3044021897482273c949d780b981723c940898eaf0fbe38f4478871d03b123c69328f250172044c75783ff0c3e1a6c478872912422b242ff8ac90fbe38f40058cb49243159479248f1a4ca3c9405c83ff0c3e1a6c47841139e4a02e41ff861f24ca1a6c089872903b223c652c856500162b2c0d988618bfe120a39ccf091fc9044e79280b907fe187c2b28ac90bfe002c69981b2801716ac3ee87b10bda002c7bb82a10b12044c2bd461f95ae1ca456a41e1871a21820b2cd31167902e605c85671e4902e6932869323f61a6c05c816515e6295c0f08a3d1e663c920f0caef15be2b540f08a6f03d20dbc39987310aee0f5c1ea861f0f76256455d8c770aca1164564461f8baa4fac55d8565159213162118c0283c340042d58f2482cb187c05c92650d261a6c758872903b229640b288fd163e31e455e856503c22b2c3e78d2283c307642d5856520022b2c4928a7082cb32ac5388c69200104ae2d5900081734994349869b098a187c75792650d263ac434d84c50c7a47ec47889e1133e28740ec8aad14b22b5c39c8737124225644ae89011f46308c680809b0c4607840f3848f1a82337400483d30bae06b409580b902c9248650e899f13c21eec83085d70baa188c66e48f1a4ca1a4c34d8729098b3ac48fd8aef15e6295c56a8a990e621ccc26287bb20c22aec2eb85d50aca4fac5918ac8898b2bbc555895912b6254c4808c771afa225c6d68555098a195432d81e711e2175c11b48f18c7e28644cd89dd01364fac3fd8b0f119a3b2426f812b0b81131655584c515762c047c448d7952e276450a899725b61c9a2c7c7dd0b1d231e349866491231d0436747db8e5242e23aac3d51e963cd233fc4171d0d188e04d8db900c234722bec0c1000632b229ec211160913de63c84598bfe348a1deca670ada29a2142c28508c6299a142ca6525ee300c2b38a6884a7080412e4129a166423206cc56501ea16945fe87dd070e03640949247234a0a14129814b0ade41d40fe8331240a3cc2142d2470b4a4fcc129907503fa09fc2be8ddd038a1d52129d265237504a607a85a517fa1f7406c8129050a094c1de915884a73cbc2d282530e9a1d2c33f853d00210ef614280f51e5e1a6c09485c701b205dc07d8ab70dce2a3c5268ab5140a2724176841506ba235c22c82530f7a1d341db90f084a741d413f82531c3504a609482858b4a03d45fe87dd250504a607a8f2f0b4a2ff41c380d9151e1a6c025812906ba2932094c69b03661f740bb85a5025248045728e2b1f62229c4d588890c4504a609482ed14ba13dc4ac88890c464a32094d1d301f6162c09483bf077a27a451282850c4622244538441181e3e140c28f1c8c470c546838d970422037458281250c4606dc2ce867f0fb504a621e88a7114a22245f3889309ee27a451283151b2e37648258b19181e04a242ac1b30b724f223dacfd31479157616d925689ef1b9c86644e183720042089c11326cd11fe8a78aba88eb0d5c1b18a2a883f397c17d440d837211ac23783f106110fbe10d840c83a316e453041498fce1ed2054cca70f6e05247c5807317521e7405484190faa18147fe8567198502a62ae80731752433c0388d2f12922d0c4de932d12862f9c054858b1cb2351402683d30f7e175c411926a81531edc03881491f1601cc5d4855d1a5e321472c8c970f3a12c49dc8943129225048178ed319222d0c63c8e4d03a23ca48eb8bb316462eac5808b0f015223243fa84e1091e11fa165c4191bf90ace60387be846f026c9f5414989ee1edc0a48ffd00e246fa0a4c0731a7e300a039ccc30f6e277c0a48f8b0fd210c42ae80711a5e1d646bf85ab0dba1bcc71e906713ba313488d8c4f043601cc0ffc30d03d222bc299414993be329c0a4830503fe17ec65387d508161f44392814913be1fb436b91f10ac21884753846d08de31741a983ee83ff07fc653814980e21edc627879f129215745fb911b029231343cd80430d5208dc16f9258846f1e7c4a48b4300e234bc2ae89df0fda1b5c3c687251a7107fe11b81b9037e0acc20589df060a1edc0a487ed0f3615740388d2f190a1b5c024879d12922d0c99687d30faa3e7439291cf143242ec8f8801f0ac2157c7fe8069002230c4302842503fe09c45f142b393be) (q (ReplayFast.packedGroup 6 0x302451b42b58fd200945b7401f83a20c3c520801f14b61a7c34c8ae3208a2baa00fc1d10fd2007c56c85c9184a2f9c1e2830f03d20dbc5718df91f2e1a442568aaf15d6327c2ea80430f82141c28082b5095e180c39d85391176133215ac1d10fd2007c612830f078a07a45718be715b217241b78df91f2e12b42ea87c10dc6079401289e503be1a4457588fb001221b444992ad025e1fc446887f5155e010c64f857d1dfe39c44aa9203056a08fc4328b87192d007e00f8c0925c62b8a256c9e5004a07a42568ae30d2223ec57549818fd22f9c6cd8299078a1efc28680250b92309418783731bf21e7c776841b1ded24660e092bb0abe24b43c9894500b6416a3f4c5c90afa2f9c1e287bf1b361434612830f064e008c3f4864f02c224648498893130126fe5f38d9b11260c3c4c0c8af08361adc901491997ce0c3c4498cac8fd3309418783c5064e2f9c3df81611b3614340118db303a2172445787e906e602ec4f28ae31ff624623f4c30f17ce366c05486af184a0f141938db303a20c6c3f4925f15c51fa65f383c50f7e05846cd850d00461724449830f1abe32d22bec1d10b92224c6128be7078a0c3c6cd87bf1c46412428689810bae1fa46d9832700462cb43fc8b6d105a21c42be837313ca3e64566901b1dfe300a3f4c98117ce0f143ac90490f7e366c28685c90bae00945b68853061e1fa24c0cbe7078a1efc6cd850d2092172461289bf1a3200944c08371256926064df8d1917ce366c37383c50f7e41247118893130126fe1cc831b17ce07443ac8d9b0dae1b9c1e287bf0a1a412471185c91126309418789a315b22b8c8f98b9f0cce07746d9832702c21fe45b6882d10e231224c0cb1302ae49fc4df81c9130221b2589c02517ce366c1e28b130f7d34665f383c50f7e366c28690491c4617244498c25061e36cc19383730046058465ac7f916da20b4438857c96df2f9c1e287bf0bae366c589c50d0b920c3c41849bf878a0c3c1d0927f057e20ca418c831115d192e55e86e7156d0e8e5f383c51b361efc28685c9078a0c3c457864b0dca0e8a4aac9e513462c4a495c1d1184a2b64528929115a1213634f90ba8747224c73986b71c8a0e8a418c299230607320e8c1d10fd624ac41885ab0f620e2c2dc41d1906224ac2d581d9184a2f9c54d8d9b0dce1b5c54a81d106a625542dc41d186362dbc0ee86670d420742418c92b03b221344188d3f152920c6495833903b221344188a96909b24ac19c87e70b5617244498c25078a0c3c8338e3d196a2dbc0ee8567109a26fc69f8ad11a4e27546ec841b1a32480a69fc5ab08c1349e47d8e7315ba40145734d19984a16ac83387e71c7a32d419180a302a6077c0ee8b8d17ce12b400485d510da1f0436b86e310660b043ec8e5b0ace1594312484d984a0f141878cb506462dbc5c685c911262f9c51489b514aa29446ec841b017623ec901828b039239143f885d5109a1f0437881ee996b0c6c23a8359145132b620d828e98930d642be4be1918e4e6c9de492b83b22a3c4958c2517c20d4c1c58b6f03ba312455b86930cd22d8400d923898934bcc5b74be197ce24ac3f590df156e4a2c7238abc92572f840ec8c25061e0c6c1cc8a8f156e2ae4624869d19fe28cc1ac892b16de2aec0ee90049893189c91a4be1957220c6187904483b3224c5f3830f162a103c36b920304ca0764418864f015222445f0904515712f865f38b150dae224c207920304ca0764418864f015222442188be10c9e3094187831b073241146e44be183b22e5e35187e7172d20c65f38b1503b21d641878893081e0a3c663850d0b92479c0ab8c2506aa2e345b6891b0dea480c35b8e3e83b32f9c58a8cc70a1a224c20791e702ae0c3c14785c9078a309490181d9004620444158b6d10a6028c060836b16de1fa61e081cd115d0766191832706d20dac01281c903b22db458b8be08b9317244fe8a05081e15945048c03196917265028cad1442023c0488c251a4e1fa468c8b6f03ba17244f881e914221a742d08c49141227b4072883116cd172683386a307160c142d785c89a4f28745028cad144230945f38d9b0dae1b9c5088d2716de07749bb86669a4f0d5c1ac89f11c1e27b268cc7e91c7a0d644f64cad86b632b2684c6e717c532b65f38c2500a20134036806f009e01ac65693e9061e2dbc45786511b35333e34c90ba9987281465ac567141932b61ad8e4f194f12343cf894919223aa20e6c6510399327e28585090f81325e0218e991a4e141c28287c0990b175c6694c698fca32da62ec2fd0fda070495d846f00b64622627c06700c617e2626c56900fd311e1df8cd29823418c008401f8d22007a604c699003d301e869907497c71e745d1cba30ed52f8642981ee82b7056c0af810a92bb006c4ae4bc7855605d40344ba998722b6a588c625192a17fc9c58ada93bf28fc54d8bc7159521ee43d8ab29357384438089a90cca4854369498d837236324c4c19d002d257636786d30a8e13ca16bc3ad05ee10b416b8686924316e40d948f18112021430b46278fd62fba122c38512a908de70a8592822715243444101871a2df205ccf250172040432e8eae820304047868101086245342b38c030c3d040693280b90e52044c57981011e4a2df42cc85af071a295c1228eaf03b608dc75842458172395476642378202) (ReplayFast.packedGroup 6 0x35c50e89fd11c6082e20a91b683ab0c1c512809300de01b40358051009a0254027820b143a07549f486e70ed627d40ea892918960d5c7c342ad97461e7a0eac20b143a27d426982ad03aa28841b8879f078225241088d7d12361a1a0eac20b143a07541838a2513ea134c04980950752199c39286d70ece249c5f38b150b9327f425cc65d14090f06049808f06e226821d4c1d509a6199c00982430da90ab626983a9055a1a1a1d4c1d509a6241a156c4d3075208cc92e420b8416134c1198f5707524972105c74113ea0c1c51284d300de01b40358051009a013c28893e904160f04156843b84223d5a1e0c3b70126024442f8bf70b9222a44fc8ddf1662102c1f189fd06d210ea105c04f00a201ac036806f009a134c28893e90e8227d41838a2504160844156885f0b9227e41d98b570d9e1f240a08242855b07a4049808f0475082e2698f5683ab27d4119806f00da01ac028804d009e07744d484b927d2082c10793d303aa0ab41e0889114390f061838a2509a6024c04a86e7078228843438cd70e4a1d343b2808b1252249c7dc81d113fa3cf44fc44b983ba0c1c51289f50126024425c89fd079e0da422188a710fa43aa288c6f9112112e611989a909a612e42888f2b143914464fa8233135212e40ee8307144a134c0498095078228844638e6d0dae1a1c66b87250e9a022c3b3892717ce07443de89f9076e3cf225cc66309721b4c2b3923089731b3c369874b21050f061b883a78f3e2e6475e4307860e28442698701074e12e41e08dcd144d0f0670884b90e02199494b85112462373c9a043a78466134c1838a110e02199470889f5135626a436786d30e8214441e089f90bc20e9c40a43079c7627f41ae87c1144238ec4fe8307143a024c0488981006227e4471840f0881238e2698093011e229c4548c4b1afa238a4c0c4d31c7627f41838a1d0c9e08cc049809513ea449c42f8bf718963094454892913664af43b58f8f13f20edc36b87251d161f2c34286cd166a41723e0c307143a193c1198093012a26041b2879f129225346be8bf7100a1dac7c791270dae1f043e2498193021f944fe4981860e28742698093011e0ddc3cf89491afa2fdc471cf8f179a08fa183c4d30466049c51083070fc621964fe86b786ee024c048879f129a201420a8440860f1d0437d86cf0d9a1e343c589d30592143c1838bbf18c5134e26986b709a60d4c43687b110ca1fac4fa836913f921b62d58a0490cb40041ae89fc89a721b45108697143a013c028806b00da01bc02684d327d208cc43289f5224e217c6258c25125228144c08a25130a27f44d9858f13f121964368a210d2e2874027805100d601b4037804d09a64fa4049808f012a2194108823f189624a450288e31da22892471c7dd184d21964368a2114021a5c50e808f012a238c4328c4b170e24a426884a70d1e246e3928f8e91c721b45108697143a013c028806b00da01bc02684d327d208cc049808f047e3af448d81dd11c60cda4dfc7dd0e5d260604980951da1246e1db81dd0d2e2874049808f0122238c19a8381070e1ea44fe89ed1236231441d880502120d1c21d491b9402024c047809509a2129c502868f184e1c946f38a2491c72804049808f0122025405b88e31d52134432984a7140a1a3c091872513da1d945d0810a91c702dc0478091118a20ec08587e913d921b626982330126023c3cd879f12922fdc648823f04221ab404780950e821a3c7858a0090631e7c60992bc8fd3034c50247c181220edc1fa88e313f9134e3498a010d221f0450e8a210126023c04a87a3129235f45fb8c911d7a134c0ee848d1bb619aa3e0c6930d6f0d94510465196ee1342315cc0105dd14e600f8371178112b60dc862b0e8a47c2203c37f25750e8e1be8c60856b0ad42eb85d516d90ad63df87bb07a61bc45b6428b85fe01a20f7c7dd0f5d05fe33381f70101007e0f7817f17ce0f1400f87bf184a0c6c71984ad10d907be5f383c503a2007c3df8c25046614e49098f1082ff2f9c0e8801f1b360f143df850d0fd20a64012857d0b92224c54e840f2406479c0ab8b6d123638fc14c86510d6e1bd200fc1d10afa26044f2801f0fd200942e48be7078a366c3df82990a1a05fc29c81e921261fa40128be71b360f143df850d053217241d18eec82ff07442be8af5112630941e287b7061e0c6c1cc814f02ae3c441d083530fda07042058406803f1fa4012857d03a217246128be7078a0c3c00f8af5147e0f046cd87bf056a0dcc6fc82992079007e21881d11302290400f81d1078a1fa4612830f06de2abc0218f971bf2077c01288931bb22afc4f28565159a2d9c072888d1072209c08484a902fe1fc4705401f83a226045208359130207445208c25078a0c3c7cb8df913ca1fa401285c91126106c90181c90516007c4088851001207bc31f88ae803f2f9c1e2830f0b9207443f4801f130230945208df9157e20c43e085d50ace2b62418c1dd0dae20c4378866715c520c60128830930330945f383c50f7e12b41ad886d9e2214e618785c90fd200945f383c50f7e366c2868830895b1fa45f38d9b05320f143df850d004a15f42e48c2525220dc478889bf2125007e3f480250afa17246128be7078a0c3c00f8d9b0f7e143414c84ad2522106c1b88f110f3e424c60a8eea895b07444c08a29056a))) (q (ReplayFast.packedGroup 6 0x144035806d00de013415693e9007e023c10884d31cf23c1c39291c9012a28743cf8941163e042c4f886c708164dd41a48dbf061a0f8c4fa83b302d24ce2363c04f00a201ac036806f009a0ab49f4803f011e08442698e791e0e1c9435b89fd23921b1c1f18b308d8f023c26991c907591ade01f808f0422134c8e4879f129a20144a08b1f1b864af435b89f9076e1fca269c095143a00fc3cf894d100a250458f84d3041627f2269c08f042200fc26986639cc227e2269c10b13e21a641828df50e82023c113834100d21fb40df87931b1a1a2a04ac03f009e0144035806d00de013415693e90f3e253440289491afa024c04a876b0db21b9c50c8a25041638ec4fe42ad89a62874035806d009e01bc0268051055a198c73c42ad807e042c4f882ad0f3e2524648869521863aa2156c6d709a6287401f8093012a0ab2269c03f021627c40498a050ece27f436386d70e161c3438d8a2509a63ec41e789f913ea080c06a92408d8f1d9c4fe810b13e21a7c3638fbd13e91d9e502810b13e21a7c3f68305188a1d94512808f042200fc3b386d70e3606fc3d0880d12820edc58f827508da27d420591bc8ecf1fb408589f1060a023c85d892d0f2a1c947a684e3163227e23b2c70b177e33e2363c08f0422082c20a90e7114d1a2e2af80108ca317ac5a8408f9f5a280401f806f00da01ac028804d009e162c0478e7916ee3932047ca01007e023c04a8651021627c4253868f0d161c9434c86c71439082e01f820a8cc700fc04980950cc51ade01f8afd182646da331c72d174a1e7a25cc13d00d100fe08589f106b60d9c1b089f513da27f40e0803f060a1fb42fb84070783102c15b8561074e0ea65e88634874f14846b187d2807f042c4f88a1d00de01b40358051009a013c36387290e5a286450a8e3b007e2894985866327d10c1e3f6830512862f9c3e9840b18ca30ac23481b9076e1d143de8073049b1a7c622423b9eaa07560fa80808217042c5108365021628845ba81d482170934504823b143a042c035806d009e01bc02680511cf21cb483d91bf1419093612689f504762874035806d009e01bc0268051021639e4801800d13f9093611d8a1d00d601b4027806f009a01440858e79012602541838c4b04990c1e49490548477042c11d8fab24f508ee11d89f5118a219c126c06b00da013c037804d00a2042c73c8093011e0d5c92c423b847627f485e806b00da013c037804d00a2042c73c93e90c76086c11d89fd1402400c5048e4d0962303445d423b86ba082c4538c4b03ab01ac036804f00de0134028810b1cf2024c04792588217042c1d38a2082170754027805100d601b4037804d04764fa408581dd049a013c037805100da013403593eb0126025475e885f1896307c4948fa3144a049c50e80b90db21d92126c04f00de0144036804d00d607549f5823b27d218f408581dd012602541268697143a02e436c8f810ec909361a983a90f5d08ee08581dd03aa024c047809514020e9c51086930782287405c83070476084434584a7049a3e3a1d4c3a90fd627f21e0c3a70fd228821d3c10b03ba0d941d3430792623e3a085c04f00de0144036804d00d607549f5810b13ea0c1c51083c1144a1adc25c8a108d6f0dc40f48cab186e3af225cc04f00de0144036804d00d607549f583071442042c4fa83710782289425c8a1d0d2219a41838a21021627d41b88ca68973024c04a86db05590f0608589f5060e28841b8804f00de0144036804d00d607549f58093012a12e450e83c10f3e25246be8c911d52123433586d70e521d9225cc371009e01bc028806d009a01ac79093e903d20e9a1e0c06f00da01ac028804d009e4fa47c38c371ae10c1e1838a25024e28740ea810b13ea013c037805100da013403593eb078224a44808da11ae2284434986b70cd10c1e08589f5009e01bc028806d009a01ac0ea93eb060e1ecc4fe8093012a1fa450e80b90ece24a44808d7114221a4c25c47e9867228123e0c5c714191ece1e7836909a73ce495e430780de01b40358051009a1b5c7a38d42821707541838a2102160cd419b835307020edc4fe92bd115235f4269410b860e28840ea810b09a70f0406b8a1c87831d6405c8f8e82171fa44f680b7011e0244494883506c6042a183c04f00a201ac036806f009a0f049f481d50f66289418393eb0f3a134c4a683b7100a0cc405b83530f8220521e0c7b3144a0c1c05b804f00de0144036804d00d607549f5808f012220c485883530f420f044a58a1d10722d8c08580cf13d920c604980950d22287436d8be28f83023c048835306fe1e8460c89ec8f671ecc18380b7011e02443ce894b129a20e4402810b13da1f04198837f102b082c4fe47c1876e0fd495e89fc8f670d4c1bb833107ea27f235bc48d1d510c1e35b89ed06f60c1c512902b066e27f41db8830860f1adc4f6837b03aa1e844a18be7009e01bc028806d009a01ac9f58337076e203471186d7060e02a235bc86506fe0cd2269ce170f390c1e74b8a1c83ab024c04784d303aa0c1c93a8a2106ca1e7c4a48d7d17ee324435b823f04221a24253808f012a134450046b78126025439287410ed22872331c093012a34221e0c093012a0e9c3cf81dd1292199c6be8dda860f27f418386b714410c1e4fe84d3060e0ea61a983750f6616c44f6430783aa) (q (ReplayFast.packedGroup 6 0x29ba4fec0a90f751b263648af093f30d6c5e549f58dca1b8c19e49f1a5ba249a4f6ce3126b6296a4f4c1fd1f4d10ae3cb8941163e0d94023842b0fee1ada4f2c0090d6d27865698ccd154927765a1847e805708cc619802a91f32dac58f88f8847b08f411f829105e522461aa8835111222424ecc767067927565268a33156626e455049d3930e28cc46b8a6493a3198c19e49cd90f61f52105c20b15b927265678c6f22b527165278c7d148a28a452589251a6238224e0cedd1fc926e6258821b01ca0d8c6d48fd511c21e5c81b41498d460e140a4490f8c7612c467b890f104e36a45178d3d146d26d609389b518b62de42ff898f11c629a24dac98b159e238c53349b18476048a4d5d2db18062b4a4d0cacf1562290c8a28a74930b07a460f8be7184a3f8c19284cd0176002215aca59149e29445858a54811f2c4473a40338066023a01fc03f0569255601f8954930300fc8494971806600fc4b84933807e46c2046c03f0119003e019803f001d188e019803f0c4507fe01981fe892300fc0198490926300fc0198b5a8a6700cc299491b807e00cc5974727807e00cc393456b806600fc2b5461b807e00cc30d40e9806600fc07448cb806600fc4654429807e10a2483c033007e4e5247bc033007e3202023c033007e011a259c03f006612ca020c03f00660102471c033007e431246ec033007e3cea2bcc033007e15e2255c03f0955235e01f80332309231e01f929c8d9700fc36548c5807e387245dc03f1cfd22ae01f803327192246019803f1e1d0b96019803f05c921b601f903285e700cc1794823807e00cc41144cf807e00cc2674865807e00cc8b04835807e00cc499483180663fea030c033007e01822bfc03f0afd205601f80331155204e01f915c8a6300cc01f853087bb00fc1ee4189806600fc0c44811807e38b23fdc03321311fe60198f9e885700cc21544b5807e12d23fac03f1f511fce0198ec88fe300fc0198e808fd300fc77647c1806600fc71c47b380661fd2004c03300111d9e01987f08d8f00cc01f8b0e8d6f00cc01f8d408cc700fc0198db88b9300cc01f87fa8b5f00cc01f881280ef00cc01f80768ae700fc3fc44d3807e2db202cc03f00b1133601f8810898f00fc596433d807e3372156c03f1681098e52a8a5318722962113c1a50c65082e5368a5511ae2bb20f9c3df1e7901c60388d54836b06d457141efa16e144c4ae41b595d618ec0da8aea83b300fc01984b125c203a43d141b595122a749c78a5a82230c5454440958daa15148794093836a03c40904091884a0ec201ec03d024100de01f803311260c5458c8d3b0836365c809904b0a6e38e403b80a710e222bc6ec83a5051a3b6200ac3f5169e00dc00a4039873e0e940aa8186806f11c41548b4e806b3f9419e8c02806700cc4f28035007202544e68c3d0f3900ce08889c90122276404989b10b3226d42d78037006600d479989c103b233649238353137234a460d8a0a83b307bc4f48111012626c44e4809113b23ccc4e08599136a07644ea41ef812626c44e48f33012a2734005856723a6300c4e841d983b6048c4dc4093939202544e681d90bfe024a0ecc095139a00d401c859511ba2fdc0ec89b90222272404889d9006e00cc09585ab138242b44da83751a51076601c8095139a00dc7124111939202444ec833913c1042e101837d060a1a7c7e4826304b6042c7bc93750092044447b410b8d3e080c1f98b628123024467240958aca2722048c09513a202443378037006600d401c810b13ca17fc2cb88dd19222d0c61d867b0cfa2754321872513ba052c332848d0e5a27843f3878b0aa213344e24095812a2794085c9c5006a1e744a08c791755025633791be8123272404880938ace2742048c039006e02444ea8c3b121e209c01a8d82812302444f2869d13c200dc01a80390e5a19f448788271392159c6c189d0812343047ba408f862e46ba037c27f04ee050c09c84e900d101b6042842c80d7049c3f18cb7157d014656b812715b1013e89a89c6809b1a149a892a5138d00fe661803f144221b401f8a21009e01345b88a1c809f00fc510810b13e21a8c50e804d9f562824035806d009e01bc0268051011e2c2c73c408f807e288408589f1011e27d434d886d176d023e08589f1007e288434d85c91f5628240478a25007e288408589f1012210541aa91910126229407281d913da27e460185990f81024e1aa84c6811f042c4f8803f14421a6c0f7810b13e200fc510809301220d4c1c2838f071627d44f689fd082a0c3422088a7111243447d6403f811e042c4f88211007e013c028806b00da01bc026879f12922d0c26993eb19c628541128095143a2534402820b13fa0c144a08b1f0cc607cc2058349069e0c344fa83df20ea2824072840713d907ce08589f1012a287401f879f129a201410589fd060a250458f866303e628943f183e510b211b20f9c08f021627c4108803f009e0144035806d00de013415693e90f3e25245a184d327d6338c50a8225129a201410589fd1286250458f8095143a198c40e8be71b5e089c39287490fa22d540f985b70ae62832113c04f00a201ac036806f009a0ab49f48cf3076e042c4f88699011e089c182868b8fda11b43c981b90d15198e0478211007e198a269c03f0f3e250458f808f0422198c35b89fd009e) (ReplayFast.packedGroup 6 0xb5e0b88ad703861f9c5d88ab50aca0b5a0e1c171156a10c43cd805115b62b5c00381b3071e29440c68ad1067204ac5698a69078a14ca0b8c75902e22ad409581c282e3001c1c781708387100451b81c3000e06cc1c78a51031a2b44549932106ea221456a89bf07dd10063ac8007071e048c0b843ef95b60efc19742e39cee2b520e1c1c312260b8c56d81c3000e06cc1c78a51031a29a4495830f110e0fbc56b8401146e0dbc55a800703660e3c52883391e2910067998ab487df001c0d9838f0eb216e2171c1c3076e001c0d9838f14a20634568879b00a20fd471d8a6915aa07a46b88905110636cc1a9836f177616c451b41c3876e001c0d9838f14a20634568879b15264c840e180511fd622144538ad510fa135c4d98a6883870e3c5288a9306ba001c0d99321076e06345688adb08020cbc56b80d715a618ec1f74007930a2b6c0e18a690f5a0b8c1db838f14a2063456881c314d207a44c28adb000e2b5c37383570aed001e17191690fd610c41db81c314d2001c4c28adb071e29440c68ad10eb21ebc3d589151b561a5c569853383d20c341ab8321176a30943798532922b1de45ab47ab8dfa15843f591f10f2a1d140dc846f0f56194455a47afa2d21bf42138425088e1d144c642e3838629a41c78a51031a2b443d78b650dae24542058d4705c524564c28adb038629a43d687af0fce001c5b287c9037e4c041c7891508da0b7c3c08b5b1eae2b4a5b2c98515b6070c53487ad000e2dbc5b284251bf52dbe4c28adb038629a43d687af0fce001c3a28741084e06e4569846d05be2d6a5b2c1c30f5e261456d8a690f5a1f9c4c682df16b60b8e1718ad296b7070c534838f14a20d5c186818d15a207a431d821b047222bc42f498da3e2157c2b0898d00211ebe00387af0816243e6ff88f181022ad23d7c1c301ea261456d81c314d20e3c528818d15a207a456b86e706ae15dc1ea83d703b62a4c3f5898f15861ebc51b81c1071a11ac02584271a951ebe0f48925110e307c32b863f0f5d070e0e18ab4865f1b9c1768f6a83872d6c1c3818d071e001c1fd8a9315a2261456d8a510aca0b5c56b81c30dce0bb459a8b4e85af2b0c1c78a51031a2b4406b8ad3121e2a920e1cb5b031a0e3c00385ab070e15941fd8ad7065e2cd416b842d075a1ea404488f103852d6e0c6838f000e0fec5498ad1130a2b6c5288ab50b561ec43f38ad70dce0bb459a8b4f06660ecc036908e969f0edc1f492851bc919a6199833117be0ecc036938902d2005c0a680c687f70e041ef8b65248a04ac1fd4007800e29a43348a93122704ac55a4669800e29a40c68ad115aa18f44c28ffd15b60e3c528898f0cd22b4c06b8ad701720bb46928de71252249c1e8890117ce1eec481d33b1409001e56a818d15a2261456d838f14a2001c56b8cab11fa2dac17185279b3e2b4a171c3391569001e0c68ad1130a2b6c1cc838f14a2263c3948d71126e23f44818c1f1226256c4938b5d0fb631fc71192371d3e13fc1eb82e30a4e0cf443484a504d2001c26e498580162ad23d7c36f0f2e19044c247ad95260634568838f14a2263c65f87268cd31cd433443b58e621b1a1c7cab5031a2b441c78a371ba216641548ad30d462b5c3ee8ba8871f03ec0c68ad10b560e3c3f387dd0fd62b5c56d8a930dce30e456990ad14d232fc8a88d9d01c6283c007438f8b56063456887b10f5a0e2c1c2869b152629a42b28ad3061a2b0c9cb90d085530e3c5be425f867a4364331418d831a0aa43f58a92822f0ed4101824504be012408b8dea8b430844392912c8553063415487e715ad0aa633484310b420aa456d898f0e4a1cb45698693248e1a1c5348211197e15aa334c43127e10aa60c6843105521f9c56b832f997e3d7a154cab50d260aa421885ab19b20cbc5c08390865f16ac66c8693055206343f38431197e0e441978669093a1ebc49d80d50102490407b91628f5f2d3c56b45a99352442212fc2030d420e147fc825e85532ad470780490b422b6c2d482a914d116a651b898f0636235c0148ac28b431f740c6cb5b16e22b4c5b78b7115a616a451b8b5b15262b6c0c68ad70d3a1ebc2d08a69070a29445ba8ac31fa62a925bac18d15ae1a747fb45a1946e263c46b8ac30b422ad20c6cb5b152606345b8cb890b562ad22d4cb710b522b4a5b8cded14a22d6c5498415131e086c5b78adb0ad629a45ec869d001a2b5a5b7ca930f36003402846a79a1e06ca2d4cb890b521a9a5adcab502562ad471e8a6917de294451b8b5b15a62a9455a914516db15945614b5b8d262d5e32e8ab4969f221456a40ed836e03b408f4b419cc612740414231810e0214260801b04612cd613f8080965f41ec5334b0f961e137a596c4a506792c4e069917101012c463a586d4961f23243634a2981a60e0c1018334944b2884040466d893a19b2154ca1927ad094e1548252944308947294a1d80c64a841528b629433080c85683851aee161419a4a15851202024f8c0d102f523362cf8ace8003000439691b30fa1000668680011926245a000c9f1175e06442e488cd0d8e1cb46ba84c3000225644858c1519c60cec3cf40018f7a1eec0b1828d09fe16dc263800109b927c6321872d110a300415f89f1246d1b2605c86c88cdb1c343364a1183ea0e8a506c5091409282614b8a0582c61fa2500caf106b6)))) (q (q (ReplayFast.packedGroup 6 0x30c49bc418386ee086c3cf8b211f9d00861bb879f05da25244a68d7d17ee201401086a70eda060c21e912108821ee42638d251b5a2124469852d0aae0614350418386ee0bb43cf894d100a1db44a48d7d0d4e2fdc01086a31e6e3eec69284c70f7221242218183035e1dbc46987f90a560b0c30985568edf0ddc176879f129a20143b686a30fa11db61e992c28d470ddc3cf89491afa1a9c1768bf70042106435146a78dda30ba010c021004a0902351c2c706ee1e7c4a18be70e62198c4ba833c8d430ddc3cf894917ee250c5f382ed035e18a416286128d03131c9aa46298eb614b43de866307a20cf2309c37b1d4115f64a1857d102a29a22edca3714fe0d9c5b3841b062a411c007405980b223bc2ed408f811e00522e5c3031b19171603b88768b330e2460e453fa41a37321f7c3051a590d564a08b1f12863984109803684171fb434f8305123e42ea0ffc90b07de4afa0c6c08f152e10341aa8a4906ae06343ac8d3f152a18ec29983d503fd06360478355081a0c6c3db830b1d6a16e43e981b30816159c0c6820b0a7e020424fc27f1bfe23fc4ae4355811e10342d587b720ca0c2c2cc820b0ace0632105d2bf0bfe3df2047c40d0b560c6c3db849f011e082c83285670b8a159464a408f881a1594206808f0ace0c6c23f80231369023e1aa840d0b56419424f85650ace1edc0478c5a893f103469f849f00621666350853f02fd15d61e78959198e1ef41f885d713e9127e2068567093e26ac2b28ac6893f103469f835586aa0f3c186841508fe00944cf937b12e511fe20a8890881b2a3c4c38ab9081a11fc98e8487882a15aa23fd3cd0d420c6c3bf8bc513a62aca206cab9151e261c55b863b11550fc604d8f5b0cc50e065b38a38841b1fac0588bf10b8e49141c0820d066215d40df934d24c508361f882b707e64934275820d0eda02148f7840c88eb375433142d781420d2a026c69b22660b5c026439182960e421f6c3ed11820034563419588ea021c30a8637032a15bc6e244758022184c6a643ff8022157c309931e87db2a445858a96871b300c51a422f8d26127a116c69317ca0e32087c22d045e043c16c8e1a872341d413f93c10d9e0b641174387a7123dba180c9890765045e3b7811685534dbc0084013802602c2150c9a9076109e605c87d0826b04d40bbc83f0d8d03361c386688027171c0098be0802b02fc3ee8177002a033413c82a105522992106cf270c1e18442e5820c85531f74675812701721a9a13cc0cd002a02fc13c81b3024e0aa49bb937d06010aa60939377275d09e600a80cd017e05dc3ee827905422adc0d9812705520c0605c8d0e855306cc15486af07720c3c207843102ee28cc559836b24fa221c446888901ca30944498839114e300c65c8f9710dd0aa60bb87dd114216943d8831b08620e4434d8f6484f302fc0bb81270d022af2066c015017e049c2c78031817231d200ac0bf002a002c01880cd061a2992066c00b04f200c455b8a8f0602299200ac0bf05520bec00a89572229005605f81b305520bec00a80cd000e05dc4ab8a6b14722b141ac904316cd0e3631386930cba127a00ac0cd200249d4801838d070240043ee81270c4e005431481bf17e64a221c6c17714722b1431284830f4e294a17dc0cd000e38ec1c6812b20062acc09380b905f606ca1c6c1770fba0a840d98a65061e0c0671d8abb0c7a049c55e87dd1f6a22bc526890907162fc43d885a508fd0aa60bb82a885f717fc69a42a98d022a3a0bbc1770fba16c43d8838d1762049c2f083ff0602344c94f8dcb163a06f431986390c1e158a0bbc12702ee0aa43ee89390b621ec41c680d9090e3fd45d8800705f6163c05c907b27050bee00381b323a6251c2f242a98fba16c43d8838d024e3fd45d883ed171221520a1c143075d09b622090211646048e15481ae817f02fc56041019a7a2a7a05fcab10aca048c576810114862b3c05f89b914b902fe5cb80be82470ce405fc56515ee040452182fb15ca2b3c0918a5d04da10c40958ab114ea345c23a804301ca0c3444089f7017e085c2b3800718061ce480d842303620aa62d7884a84db1eac5674123959e048c34d865d0f55048e2b385650fdd0406080859905521a8c06c85670fdd0406799810102462a7c52e8aed04360bec5728a751ab2348455841018202297417d8ae502461a5c53a8d1715ee159c040856920622bcc7998a9f05da48ac136827f076e0bdc6ff87ada11243ca080c1010aca2b3a080c1010f5731bc2b3915a85f73cb456787ab153e1eb43498ac11a7e2bdc3d792471c1e29d417d8c6f14ba08441768d3d12ce2b6c1dc830115151ebe3d68ac11a7e2bdc7968acf0f561a4c44185ab19b231bc1c8915b110a1ebc5c048839e5a2b3c3d68ac10f5634fc57b869302fe31bc6018adb110a1ebe0098af28f5b1eac79687ad016227223d6c5671a7e3cb43f747ab8f562bb47968f6316f2189c52e87ad0d3a2b04799812b00551eb63138a5d0f562bb4796927519fe26823d5c6930cba2b02168c2d124b91c2697087a089af1c3478144019bc21efa1f7c6db122e256438441179432045a1c7cc8b21990b5e27589ac82e30dc40b841c389a621da0b8c1e9177901464988440800f001c0d9838f14a20634568879b131e05c40288adb03862a4c99082d714d207a418783690c35) (q (ReplayFast.packedGroup 6 0x2f9c6128d7d163e41244cc876b21b2303c82586ed13a10b3616680ab14d2001c1a78ad8853b0a542a88447059a11540038ad9015629a414e834f860a157c3c4878514a2004488c842715b614e453f429d95a20b7c0038ad915ae1e7c4a48d7d0ed61da436b86e70c3e2b6c3e686cf053a37321a3c8850e5e2b52179c88513390a5614a8453059a115420582f305fe085a183ca7f0afa1e8210bc7d50bf6085a179c7d313ae187a14acfe10606114c22a82178c6a04de89d8ab4821318f40038ad90fde1e7c4a18c1f15a234045f3898f15aa27f46798a091f4502ae4348ad70fda001c56c850301561c943e9840b163229fc1ef818f14a21f442fd87ef0f3e25245a18109026e35540dc84e31a3d063e182837d08d104260558725163229fc1ef800715b2140c4348ad70fa6102c3f687ef0f3e25245a1818f14a204dc08481b9146e0dfc235418f86fa0c1a084c00715b21fbc3cf894919222fdc4a0886901561c943e984210fa2063c0848aa4826f1d143a481368213010c6d3843110460d3c14a82f28157063c4348ad70fda140c3f7800715b20c6c218898f0f3e250c4a4894112962f9c6488839042e0d1c2038a370bb60e640558551154a01242958a5100862e6c26884a7107a1b5c4c69301035218b4310810901ba1674202483d8f3e25245fb894317ce35543de850902c621b429ec2970a7902ae0038ad90a061fbc3cf894110d22b5c4a18be7068e101c2ed8399146e25245a18bf70fda10c43c991f10dae35543de80ab15a22d6434886f914a204de5698d9f15a902ae0b18c1f0636263c43781dd052e21b41ec933b11321e5c320863f107a1d9c09b80df24f202aa437c163000e2b644c78b690cb62b4c284869910da2a94528853d852638021a3c3b7056e1ef42b086d723e1085e0038ad90fde1e7c4a0894917ee21a456b82df060a29445528347042e2b0c1a78a3706fe215455a434f800e2b6407d8e0101ca176c0ee8c1707be49e21a3c86915ae0c1402582fd0606001c56c87ef0f3e25043f6855f0ac2004415b8069037236242ed8139084e0eba10bc86915ae0bf45e4858b154a0c1452882df000e2b6428187ef0f3e252c41c894917ee063c3f68431131e4c7c51b8e010086184c10882170436003c56983470212305c89681a902b22b4431a81b103ce174c4248d5505bb1bc4263418f800e2b64281886915ae108c3ea818f0fa61c940be87ef0f3e250458f904b1b2e0d3c3cb8a7f042221bc29e8011084a09f416e486f800e2b643f7879f12862f9c60f87d30e4a263c56a8f9d15a644b456889fd1f464cec5048cf28a7b21a456b84230faa17ec6ea8ac30abe4c7c51b8089031e1fbc6cb8a7f07be0d3c3e987250fda14f4569821b14a20c1413a898d037e1f22434c869156914f66ea80e3158614f41a74869800e2b644378869081629fc8f18a37110237540fc4881800e2b643f7879f1282303c86c8c79163e263c00786b7167a039401984a9154921be0038ad90fde1e7c4a08b1f0732365c2ed80dd06fe07046508ab490d329fc218831b0a0621a41ef890e90d3001c56c87ef0f3e25246be894317ce1d644c78ad50c3e1b6c7118c7f246e3f040b182930a0a21b23edd3230361140e56d8e3b15aa255c56888690db218f40038ad90e521e747d08943183e207467787db0d7e22146868c290a0611dc26e82bf11921fe2434cadb197a2b5a2edca7f163e001c56c85db062a404a3f7c00715b20d4c3148ab50fde2a4c4348a5106f628dc0e085ad0096355a434c629156a001c56c8367047628da42ac1c10b5a19446ab82b704ea012a3f7c00706c22b62183c725060d1f7666286628e5718ec4be891a8d87174c2914629800e2b641ad8a688c17195c18f87bc88670c1495d4413800e2b6418d8cd5040e2a4c18287ed2602363449680108393104c36340219872001c56c86e715fa25246be81c908663a7c1b08b0d0a0a0082219c00715b22bf44a08b1f1286307c1b08a07062e341a0e4c731039100864c7800715b22bf44a18be70dce2c543de83d106c22c340b189491afa250458f860b203a307c263885700422da43618221069210cc20987630c521daa361c00715b22bf44a48d7d0dce34946d6852d0391182e0038ad915fa250c5f38c1f06c21b9c3cb872b0f7907260038ad915fa250458f89491afa250c40e8be7183e263c2bf836108621b9c30583d307a207245078cbf04d21b0c3cb872b8fba195a361c3610692412c47b89790d6d09a65038317069107263738c7f1f46308c31e872b0a120cf443484a520721b0c0e482688043008446347dd800e2b643cf8943183e0a5c4c7879712062c32305cde9128504d61dc8399000e2b641b684312642343c6998c0f026a10fc21e8185057616bc47987ef0fba182a3f7c00719362b6209ac3b9061e229c452887d11260c8c1cf92230582062c051815302691f763ee800715b20db453f830f0772250c6128323129a201444984312642182421e843f244605643fd80a317211f766998a7e8f5f001c3d08ad88f5715cc4c0889d1aaa0f6a3d3c74922591dfe1be90ae8edf07dc34a910c8edb068c75247538ea628a489b46a3860a11a45e790bb032e1d2201dc5d50075116e22d92ca8077239c4ac803a8d4325344028941163e104c991843e8a57157c2b087ed1d4e0adc5e78197037e) (ReplayFast.packedGroup 6 0x44c39280ab14d21fbc0038ad91aaa1e7c4a1894917ce35f482487bd07ae0bca084c113000e2b640558a69131e1fb408486d70ee20afc56d87ef026e174c171863501de06e43e4871b0e921e7c56a8ad1101a2b4c4a186b5126e2812171c5fb1946044a15fc7710ee61fb43888c43177e17cc0df846d0c6a0b6c0d2854d002104de3f781090dae001c6aa8ad882132a9409b810915b60afc0558a69026e2b441718a5103d2001c0848adb088e2b643f687cd076e0f947498a7e85c704dc56882e315a618ec0038ad902261c940558a69069e17dc51b8cd112922d0c6358b6d15690d3e09b810915b61fb415f87cd07ca044c16d834f24aa09321a7c13702122b6c3f68449057e1f32171c0ab14d2001c56c835b026e042456d800715b22b443f680ab14d20afc3e691dd076e0f942b08a7f21363a5452842bf8bda2ad2126c7ed10324772084c00715b22b4408987250fde1e7c3e88949168609345698741021109363e981910c764c4c4ff897d104504de09b895715b505de182824c8273365c82380df055904de09c8ad50fda044c392800715b202ac53487ef02ee2b4c3488d5b03721f443cf85fb1286007c53f84e30c6a1e541818136853b0c3480941778fde001c56c879f0c86044c3928949168631b48f08677095e1f443e981910586208a09cc64f0fda1d640898725000e2b640558a690862263c3578f5d0e8a2b6c0dc87ef0f3e1f444a185fb17ce007c53f842709c618d42e987bf076e0f5c1ea87ab08da37fc27d87790606104c3334113815629a40bb829d15ae0afc56d82e3069e044c56a86f903a6250c00f83a914fd044e0e9811302722b4c0bb829d15ae0b8c1a7820b14a20a869668948827305dc14e8ad705c60d3c1058a51057e2b6c3f680ab14d2001c56c86911ab61e2c3c68561060601a429c8a7f02720a8474b4113800e2b6415f8adb02ee0a7456b87ed05c60d3c38d81bf08da1e043c282fd0dae1abc1058a510fde02ac53485391aaa29fc2e986350bf6357456983ad08ca389c0088e1302250d3e15f8adb15a22a941a7810982122b521a7c0ab14d20afc56d817715a2074c4a1801f14fe0b8c1a783a9875a37fc1a3c3470d990d3e0558a6902ee0a7456b82bf15b6074c4a18be705c6357c60f87ed131e1b5c3e487bd0f7606fc236830514a23f8c50242e3857e2b6c14e8ad7015629a4171856122d229fc00f894303a50b8e1db82e30dae0afc56d87ef000e203456c42e3876e0a7456b82bf15b61fbc3f6800715b202ac534898f0f161e44182845d05fa29443cf8cd30a72250c4a085d314fe2f9c63c863522d217ec5e484fb15860b8c56881e91abe22cc3f442e38d22278215fc29d15ae1fb415f8ad1133a1c2c71a9119109a29fc3488ad314a2001c4758ad8857f05dc14e8ad7057e1fb41a783a905c618843c2846c87530d3c14e8ad70fda05dc0038ad9015629a429f87cd0dae1bec6218ad5037e18f4235846d06a60c148058a50869f0a7456b87ed000e2b640558a69076e0f945df8a7f0ac21c443c883051eb2294215fc7ed057e2efc2f885610e2218d422e8790857f1fb415f82e318861e1470f42e38ac21fb488c91dd0f124c1215fc7ed0a7e1f340778c42853b001c56c80ab14d21d641a78adb07522b54171839907ca255c568863d0db2187c2238d15169a1e7c3e881e303d6250c40e829d21722d7415f88ca888f02ac31442e387520b8c53f43a9869e38ec56d434f869e05dc055898f03a615f453f8e1b11e10d1e1d7806f84fa09dc037801109ca13b425c42f3800e2b643f7898f0fa21f4c1a382f318021d8a1a7c00715b21fbc3ac80ab14d2263c56a86db03a6187c4a1894917ce20746be90491c4631fc4428d0d07ae0a5415f82f3068f14143b042f3898e1fe47e042958d7e1b0432484ff0a5e2cb426e428b8a3636da0e9c7ef0f5d061e3f28bbf190611a40df828a82ef001c56c80ab14d20d6c0558a69000e2b640bb8adb030e074c56b855f059a29fc10bc01f1781074e0c38551000e2b640bb8adb081602ac534898f0eb22ebc3d78943129225042be8c91163e29fc3e988850faa303c166861f0e6614ec2ad830d20961a9455289c706921adc007858d0c9e40bc26581d308f219320c3c29502ee061c56b82170f5d0a560038ad902ee2b6c20580ab14d2263c22884570fda2b5c5d787af128625042be8c25163e29fc3e98885181e187c399830d20961a941a486b70d8e003c06e82111726276c07388af03a61fcc326822108e608cc81480b7064a2ad40ee82550191085e0038ad9081602ac5348941163e1f4c3ea87330bf60c3482586a5001e276c0e08635042e18dc2d68c4e830f001c56c817715b60a5420580ab14d247c436b8d550f3e174c4a08b1f0fa61f542fd8635061a412c35287f70382276c0074177852a102c0bb818715ae47c429f8c4317a203ba0c3c1770816061c14ec7e5068d061e3f2840b177e11242f883a882ef102c0038ad9015629a414e830d059a29fc17983b7177e158456b8b4b0f3e250c4a08893163e37648258f85181e1a940a98177030d0bce3f2834f05e62b5c5f58ab4869f17c428d87cc85e71d642b142cd884a364a14ec7e50abe156c56b8bbf068d0a5614a840b053a0b3456b82f3000e2b6414a82cd15ae154416f840b015629a44c78adb061a1e7c4a189491282))) (q (ReplayFast.packedGroup 6 0x1d2c3a6808b009e02d41fd8a8f00da0bb45a740b5811600540058a4d0b8e03fc55e86e70b1e299497a835703b615dc54783b7059a06e4804846d0612019c6279130809f002c2e3827f005e1c94003907520f62aca017c00b0b8e026455c80ff149a163c00380b504fe09dc13e802f009e0a2c55081290d9a4dc483a8489156612fc2a486350c5e06a42d88a3319fa0d8c0218738825313942749075097d02d600585c701322ae407f858f0d9e1b549f78b310016171c1d98301091602d207fc7410fce1a5c6d58685033e1a1a04cc0150016171c2c780070cde40343f38099081a2a3c532841518ea2ec46018725156642342d2812907d21bf42b081990f2206541648196813300542c7800b201a1f9c55b8c39149a4c744c3843107f629940f092f515420c341ab853314660f5c1ea804301fe1e644fb885d01c62dac3f88098833f0b4489a86d4832709f4831824311a9033600585c7019a423204ac2d1232e0ec2017c02f0d09002e04a8081259e159c6ff816b002e064c0f7819f0b56002c31886330fd61124859851b0a1e42da224d2cf1bfe05ac24f43ab904a16420cbc5210a261b4204ac08121ba11242b3819713120b340b681670ad20eac5af80950a761282224c1970756159c2b4819d12d61eb20cbc567010209fc7b781ef0892257485b8a2323ee43e428791870022065c25044498ace02047b781ef04fe12e41f1844b22d21124598851b230e18d225cc0810ace09fc00d908921ba43ca0f7c27f00b607ba250c5ab0c61127e9e8849e88f342cc9934465831a299222ec5c71ad9115e7148068888f008c012832886030c041d6441383662a22202c4db09b227621a3ce1b1bbe1be409a834687ef12d418988ae85af48c43664037814a0b5a001cc0f062a00dc00187c087530c4c004434f884230d2171c3df066e0ccc1be8208846b1b941e3880c833f37fc967819f02d6005a0e9c1ab01c604120a8c419104504de83e8e96826b42cc24e8a148157198c40484ce8043241c33d400781562a4c0038ad9156a263c1b08415026e074c568879f0042250c4a0894d15b6200c4498b1f100a221456a813514d208d458e91c3144e4d041db8a7f09f610fc21e8dd9062a303c825815105c908d60038ad901562a4c1b0813703a62b443cf8941163e2524648894311262a9455a898f029e1594561823514fe32ec18a8d970b1a039c457911f0c7e1b2a11ac0ab152604dc0e98ad100422b6c55a813514d203542b28ac3000e2b641b0879f1282200c03293410dae2c7c17189a5146e077486887971a2904d60558a93000e2b6420a813706c2074c568879f1282221456a8ab500422b6c58f8943184a307c401898f026a2cdc6748a7f046a470c171856508090b8e03285ad01a216242b484a08143250458f8ce9061a25344028943184a307c21f83230d4203f405081af0922212211ac941163e33a4186894d100a250c61283b70af610fc19186a109f603f40ac868083a7001c56c813701562a4c20a8361156a263c0e98a69026a0c343cf8a7f1286305461284b3110a2b6c4018ad50e023c4c1db857b0642127459f41d3800e2b6409b875901562a4c20a8361156a263c0e9857f0f3e29fc11a83b70fa61c9430f82e31fba0c1e06a82f685c72ad4102cb350d9d074e55a82eb15b504de0558a9315ae04dc56d8e3514fe04d465e8a68826f02ac549800715b22ad4552836115ae08140e987af12862f9c20a88e5183e25246488941163e316c4c78c15096629a43e98725046a0b8c3dd86d707a20edc6078b43060e2b4409b86f1067a13341a78565066e2b0c0ee8dd5209e198c01987f6869f44ec06a80691b7e158403f84e9160e148a183c6d715ae263c32782f701aa01a463884fb1db62944293898085ef434c04042e381562a4c1e883b7156a2a940038ad9131e1ee4502893309f6142403480d50aca0cdc56181dd0cb6132c56884a7096216345698fcf0d221a3211ac00715b202ac549841506c2263c11a8943129a0bdc5f3880521921ef20e9c00715b202ac549841506c2263c53f81d3062a0efc3cf894305ee2f9c449828e840b02ac54982e3077e081453f42e385c60a1c0038ad901562a4c20a8361131e1e8417bc94311ca2f9c97d87e8840b001c0558a93040a2ad2179c27705ee1b3a171c00701562a4c55a81d3046a08161db83cf14d2081409b834104ee0bda102c0630e3608146388d48846b001c56c836119a5074e0038ad901562a4c1b08c4714fd04de3f7800715b22b440558a930f3e250c60f8be720c22b444c78ad5015227f46798a0d1845044e1e7856b061a08d2055c113191e02aa084c0670b5a44ec318850f216e0202055c2e315b604dc0e980ab0226042456b86db15aa0bcc487840b059a2ebc3a58ad2857337fc04041d385c62b6c055810915ae04dc3738ad105e645a40e9894314d20edc5f387bf0dda1bbc3f782b9131e2ad424e87e90cd6077445942f38fde2b5c0038ad9131e0c1a171c2b90fca1f0c3f282b91b9a0fdc3e242b9800e2b643ce86d7026e2b6c0848ad702261c940558a690862250c4a482e3183e35f40df8b1d17e62b545688d711a1a22146b587631aa6064415c85c50c550b8e36b813715b61f940848ad702261c944a48d7d05c618d42a8876085c71f940848ad70be6373458e93111a0a2b5209bc10915ae) (q (ReplayFast.packedGroup 6 0xb2005c013005a00c400581b3200649145598a33002a2934994831519fa0d8c1a5888d104e35cc7f28ab9000e035c55e8885041a2aea00ac0150f6e004c01692750d36189c6f79282805b002c016808f00261fac0268bf12469023e0098def005a049c05f8013009a1a5c67f8a33001606cc532801f110e29341b7808f16ce2aca047d3c7009900b60268013005a013419c800b2572004c57f800b011e2484522408f8026002c04782fb011e002c0d980bf139e1594533800b0366106c039408f811e29ac0058920811f01341168012809b46fc026808f0aca2ae2047c5a50aca023c00a87b700261fac005875925062fbc91a408f801606cc00a8a65078a004c2188abd08c2419c55b85331499013602687eb002501360038013001606cc0268a6714ca29b404c85ff0b5628ac89c841b09062712026c015000e004c00581b3003e236402685ff011e2ae471e8408811f001c026800b0366005400f88d920ae00c2026c00b0366005400f888700262acc71e85ab146a1ec420d835907163d12018caa10062159455140318026002c0d980150fd63ccc09585ab0f6228c48818a6308360d4c00f89f28053229c8108441181e026c0914013802a1edc00581b30f3600c4547840f002600a4532808f01ae045c85685a51a1e1f5439286c9009a21ea047c0b1000e02bc00a87b720ca09149414029802600c44c38a8f011e00a42a58a328053005400581b303a2229444383bf081e0dac21f836b1b2e03f44714013801606cc00a8031151e29340098a65011e07444528e57157a00a46c58a3280530054018800b03662a3c526801314ca07444528e57157a2a8420783bf06d210f4170843f11b20c3c04789870fbe4f1c5598c0f0c36237435b81df017603f42548008802700c400a8a4d001606cc54783bf081e261c18d8029154203645198375008603d455e832f05da3b7c5ff8ab7087a229c45288a918962f9c6be8d2917f2388c35381c7157607c40098853000e175c26940f5806200545268a8f0052036451983750b4a002c0d983bf081e261c06b846101622ae455b800725aa31d410d934711121cec6d888a70de2026c2bc40d981b21f9c5d8402980622934547835d006229340188015001606cc54783bf081e00a45d887e7157a0cbc4b68ab7248e2ae2014c31515662a3c1df840f130e49f4519888711122f9c44988a7219a2fe41478c0f164600a205cc5670aca4752018c00b036621fc005802fa3a601ca015c86100f100a62868578801700bc0148015031a1fac005845f07163ae2005c0f50ace00a400a802f001600ac52a80311a5e02a43838adc806300a4018802b192a0054017818d01ea1974005869d04f100ae014802f061a00c4005802b1a5e207c5a189911b3e42aa015c00700520054017818d01ea197407f830d063600c4005869d01720ad40158bd70bfe190c56440f581fe00a401880f481ff00bc00a8029031a0c340058f3308be477c9f68ab917ae2932017c02f01fe298454781491362052a0a4c015005e03fc54785ab14c21edc0148149048a0c2a0a5c02f01fe28bc0148a9700622a4452489b9151903fe01880290016026407f8a6714de29b45328d5d025317fc03c40ff805200c4095845f01eb275455c40cd83ae0a0a017c02f0b8e001c018800b005210c420a8c03244900be0178127017e033421880310052002c2d5818d0fce41946dd8415244a3e745378a5717fa1ed2066c03100522b1c045c41500e7300c03c40318aca002c018808b024e02fc01480731a5e4fb455d8ab9149a2adc69c8e831212400c18e8a648117022c3db8014811700c40148ce080e71594018802908be00542d2840d0f6e29949e2928280631594018845f0aca171c0038029001601ca018c5650b8e001c014800b006201ce00a85a508c22aec55c91df149a2af49f681ff1a7100c62b28029054e0b3c23280be8053022c0058029067202e40398031045a03d40b740318116002c0148339017201cc0188565000e2cbc003830d0fa241ec3128ead1592293c7ca8aca816b348c51c408b8ace00a2039c02900e601e62b3800680e716d4014812b0672002c05c856502dd00c6014802d0062159401440318052002c19c80b902de002c195402980522a3c20a85c700621a5c5e289cc806300a4547802f801600c2014c029278e00a422f8a4d00162aec55e87eb0b4a400c5c48a650d062ada014c5c700162aec01480d7157a21ec686402988be29340058abb14ca0c341178ab70c7a3ed43838abd00e6049c05f400b8016171c01780790d26064c014845f0fd62f745f2841e8053002c547800b005e01e40458693016a03642b78b6102e600a205ac00b0b8e001c20a804e815f1694027408b8e821be416b93ba80f300bc00585c7157201e4045839110f64b9c04c89d4811701e40058ab9005e171c04580f5015d02663f581e08117118434e8bc50b62275203cc02f02960054005845f275a1192017c0150b1e002c017845f00f24a0c20687e71b82299203cc015001600bc22f8a8f082a261c03c8a650ad608442b840798016117c54784150b8e001c1c28079009f300c559402f802a002c55b85c7149a026455c80ff157a00bc3f58a8f082a076c1ae832f14ca0edc33480cd0f5211740c9822b003900be00a800b156e29342e38099157203fc55e86e7005e) (ReplayFast.packedGroup 6 0x1b9c80a43718fca373431c42d786360dc416b4519a0ae0522279d07b029113ae240848900d111a63f6855f0a8e03bc95341778fda05da1d0c6911ab50e7e240848918420e7a11fc04306c608fa1cfc7ed125a1e54166930485b3157c24886348563051c1d742ab831a11aa137c1230fda0a3c1ac869f060a045c49682cd0bed099e1f2901e84bb1a7c3f68305037231146c641ff856e158498f41c782760b3a0cec359022d04b644a83a1073e04bc09686b304ce0cf43ec86030cc5046628c819481db049c36b81ff0232067407681b196723a5a076c19d023203b40ff86d70362044459c8c71038e0f9c1f48df68363067436b81ff01da046407e819718e2067c1ae821b01fa06540f8800b168d06760ca86d703fe03b408c907f02de065c09182a7061a066436b84150c36077474b84f2823303b40ca817303e22212076c1ff01da13ac4ab816e81db1b5c3f680ed033a04642b085eb0c5e148c2b480790a8a036a08cc19d0dae07fc07681190cd60aac5e38b84823335940ca80fd0fda052c08c811706d20fbc091819f061a15944458148823311546b2814b023206520cec6d703fe03b46b2814b032a167c2d68149022e046607e84b1137236a40cf88d9021644ac09140ed83fe065436b849d0eca05bc37286e301da167c2d68149022e04648b482b70826048c00f8359110e2d9a08cc5ad022e167c0a48585093a052c08c8e97245e03f409191450472067a08cc5ad022e167c0a485830b0a12740cc8661033a0c14181819f00d20d8c021814f037e05ec2638849029e198407284310232356c0be813b03621ce20cec0e50fda24b43c6879516561874316846d08e20b3416d8353082600445b3819d111a2d1416740ed83fe1b5c299849d01da03f43f681950016046411c819f0436367c488888f0cce097429d8069056209bc2c3922f02460a3c1868b3b081611b423481c1031909be3f682d90372070408b83631cc2104c137898d00221ddc969862e8a7706fc2f782d988da18cc2058bc284bb1fb41818789227637dc0df863884731fb41f7869f060a2134024875705b2097208cc49d0fda198408c8305109a0e2c3ab82db1c3d046633081dd01fa127424d87ed032a067c10d8d9f1222219c08c878d0eae0b6c2368469037e070471b818c82330b7c181823900d20d4c08c828e81db127424d87ed0d223a5c6ad81b90a7617bc89d8587071638dc18181fb009611c4076818c8a77356c0dc80850fda18cc31c8dd71ac21dec18291730a732d24344453383fe01e424e9169082613b669d85ff08ab15940a441ff8dae07fc83f84ec875b0ccc19b8203035102fe18280bf1d110b5634f87570f1a0b6c16a83ac827b3b6c34884b922d23a5c09e8427084a1d245a4859b22e633b422a878a827b1a4474b8c51097216a41d7813d1c6d14be13290268973126c33242d389720b4a293c33306624e240664519910a05ca289c1f10fa5128612c90d28767206c0a542d3894201a2066c3b305a60332287c085019a0e12281cf9d032913fe3e287c309422efa27ccd0f032d13ce7ce80fc89e307c43ea407b82460a9c03d44ef873e0e94214812f0d8d13b60ca81730db203d2275c1950db605ca271c0e70f65137686d85f7051d0d761b0835d033d05d61c4847102ea048226dcc310f4d0bd631582f487f71a641fd40e9896203a226cc6950ea500b6511802c80031b6c00044d19ec224fa267c5b50c2d132e2da85f8802f16d400b414d8b6a053225dc5b509e5036e2da84f8800f036c003413f827e001a25cc5e9000d04ee09d8006828305040034147828e001a254c5cf000d12862f38006893f184400344918c1e001a245c60d000d12262f180068907178400344818bbe001a23ec5dd000d1196277800688c313c4003445d89d6001a225cf27000d11262b68006881b006c25d8eb2874f14641d3434596d60d1214ec35b05390fee1be86a28763425424843978fda24621cac06512c90db61b68b36872733240934391a01e05ba1c5c69f243d0d7e1bd8ca483a70d7c0e943859e7a01b21bac7e50c8d0dbe01288c686d71e740b7436986fe21521abc56514490ce62d68d80839b0a640e6432f8e0a4c32195cb9502950c2692f80f4860324f409342fb96f60662170c48123690b5e718819e859f174400342c986ce28ea065c069019648bc92182088017002c77142b580162802153c00b15f50a3e00589ec8517002c4db411180160442141c00b12a909e60058e4a848b002c78f424380164aca117c00b19e908b60058806841b002c59441ff80163e2a0f8c00b25d507be005933083c3002c23e41df8016481a0edc00b245907460058f16838f002c6a441b5801647ca0d9c00b1c9106a60058396833f002c52d41998016268a0cbc00b153906560058af08327002c1c9418d80160e520b9c00b15e905be0058af88297002c557414980162b32095c00b0b65049e0058abe8247002c53941178016290207fc00b0d5503f60058aea81eb002c57140d980161ab206bc00b0d5102fe12e8389009102c60fa928e815f002c57c8a8b15ca459452e4099801606d2047c00b226e4c5c54e406f80162b345448cf1148101360058acd155e29cc4318ae2806334bc3cf8943103a1afc52b8adf21ee29ba016c6cf00de1b3200ac5c91245004e0058d231599002e009800b0256))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c2a34035860207e41a982a7051e018c07c83b7060207041ad819d04ce297c05c846705f21e744a08c79006a0ac4008858b0b5a021c056825706ad02e620580b884cf0c041ad841b0171078e3f28d2d0f9a0bfc6e6419d86b606747678a6d06020cac3ce894912822d0c63c87d31ace07e2084c10923c1067614780f9076e0d4c0318433054d042619d87d281f30c0403182a701f207042d684dd0fda042420587d5180617ec23e8632821307e418040f982120c2407c830106b60a9c91e8ecd18d2148c53a418b83161b1c00781310fe62082084c0f9051e0d6c084869f0d2a3b3a084c301051e016c0bf40f98602018c2d682a703821e744a48d7d12862f9c147835b00b60d4c58c8a5f04ce1f443e980f90bf6102c31884dd0aa248f484e876905be119c084916881f344ec17f913b16321f4c52f840b07c2119a02dc2a7051e018c02d83530fda17dc2a6830103821fb42d68651022a01a40d280f882330c1462187e307f1018e86d819d0245016e031805b017b15940934063854e016c218828f0466018c1848123029204640a5830d02e6066436b816f0e3230e40dd8359163e31e46ea901b21b2198c35b86c710e62e4c05e831f03c607ac3de822105ea25646f288210fe6039c1a887cf0b2102f60b9901b0cc621cc363816f0296066436b80bd0c32196c1ea83d7183e0bd426389270aaa1daa05ec66311d205bc0a586d7091a049c249848f017a014c2ec8370817b198c0cc833d07ae1ef44ac890110fa195c19386410332198c14180bd06790dc636b816f0f76256443e828707aa4dc419380b7106d0d6647e89531abe1eec3de831f0cb6124c502424f8e660bba0ddc16f061a05cc0cc81870baa175c0dd89531abe089e263907b0e661cc426286c6837731e401a41878bfe1abc0b781730fa244045c587250e661cc431f84d5138e375427d8b0e82f7307c5f3860a82d70504090cf6f0895016e02d8119851e0a9c0e087e50a9a093c6e687e506e20e5428d806880b7093c1a982a7051e018c1ad81c10232016c3e887d3163217ec2058a5f0c62146c3919169266d016e02d93710fa6102c99b411986561e7491e828f06b61ccc53a897700c60c2436b8233054e10c44a18949183e2f9c6be87bb0f7a058c086876b0dae0d6c91e8a7500c6250c5f387bd0f761c94153871927de04641438f5100d2297c28a830116be020208cc50502c629d44bb84310ae621b447688150bb1043614988c505ea340424988750c82483c32d40638602043486d82a706a6018c387871b037613743f685ad2276089c07c4063851e04341ad8119056a0c0486d8063054e48f40e085ad02421c5c38a856306e104862ad8a7482330c0408690db00c60a9c1a986f90e063f7438281bb01a2158c2d6913b01f21db4090410d80c60a3c153835302460c341ac8117021a0c14385871b0e1a1be40b781bb0a960ad408b86d70bee0b342098d9b114625643e986bb104104360b9812306b2045c031828f054e0d4c0e0810d00220be40b58467081604620b5c063021a0044147817302d6104c20d811882d7016c153812306b2045c0e0817307c645a47ee851b056a34340a2c5fb0277093c31841198fa61c943968f6101f904360918359022e0a9c0e0811902de05cc18680630dae0a3c119817d030e04341db87bd12b2222409d87031fba45a40b584130836228c3ea8f851cca303c2fd86b7034e2e4c06e906d06a104ee08c810d055e016c0918359022e0a9c0e08173056a1c7c686851b0bf612f2086c2a7051e018c0918359022e05cc08c816f030e07041a99337021a3f7403482b527ce146c73b8d0d082617ec15886311af6169c0a4410d854e0d4c0918359022e0704147806302e604640b78187010a04342d38bc922ee024a086c149021a2c6483d82b10825043639680fd0292043420d8145082504363ea8c030bf6122409d817b034e112c086876e830f05f418686d708160b3420983c51b36465445187d512b222143e98c0f1f0a399443e81950e4a16bc36380fd1fba210c435853b029e20cc0a483270bfe3a7208cc701030e102c08c4187854e1c541478353030d153617f82af1a59018e2a68087051e0a9c1a9806321b60d6c91e81c112ae29d418080f91fba0ad42adc00114da113e34a835681f316b40688565024203e404040638a9a0a3c153835302e6048c1ac81170382018c5f98fdd056a1b2450b844f00d24f9c2ad84bd84f218c2227c06705fe152c3e94249889e112a031c2a702460d6408b81c10a9a05cc04386d7051e0d4c03280630ace255c38f816f097a052412480ad049f16b4180424985be095c127824919ae03f47f883c508260954585844a897b0a9c14784bd01fa1cb43e9840b0836104c8b48dff20e912f634a84bd1605159e0918359022e0a3c15385670fca0fe61fc85988acf0d4c153806502460d6408b81c10a96018c2a68173051e1c7c2b590970acd15ae1a982a700ca048c1ac81170382152c147856b0ace05241478c030a7d15ae2b3874b0a75159e5d780fc8a9b0a3c1538353060a1a7c2a6812306b20e5c08b454d851e0a9c1828353072e436a2a5c40b0836119c8b484128a8f1194366453f9442112a29dd19907cb089483a424d8fda2efc1fc83e5188626bc2b091e9231241c41264533860a4c7c2d385610c6605d45df8cc08a47) (q (ReplayFast.packedGroup 6 0x40fc53e41ab80321e844a5883912de2534402894118f2250c456826e814300bc10f807904b60edc00c87a1129620e44b7894d100a250463c8b1f128622b413791d3088a094c60181ab14ce2a4402b80550dd20282137c3b70af62ccc27d81ab229a337c50184fb07321abc83d85ff198a1c9416380f9276e23240208b530d99096e01780190f42250458f8943184a307c10f80790bda470c3e5814f0dae096c8e9814f04b6102c15c425b89460e34601917d0faa1f4c5338a910c0a03e41b686a501be0ec210fc0790aca090a0edc117082635bc0a4402f83c6087c96081db15220fac01741db843e3f442fa81e303b64b0406982eb07d616b403c826f0b1233ec7a0825b01ee1b320d5d17d071a337c0ba8c03152105d621e843f035605d2132cae1150e2bbc51f8acb062a18f450941db843e09cc03c8bdb1fa213ec1fe83eb03c6076c2b291d30f4a250c4a0894b11262c7c41c825312de1f4c6078c030e4a1ccc5488a7d180a2cc413284ee84e732f42b2821f07d6053403c424d974e196a125c27321d20e1400b4243849a092c548421f8bda090c78987cb04de087c040414d829a2a645488d7b153505360a68ac91596344453e414d8bfe300c699926d1af62a1a00dc01b1f7e05340428e270709096e126824a848715941218cbd04b509be06985ad044a162212dc24b049a01e2129c9df150d09362ff92ec84972b241ce8aca84872a643e3856515221f8454d82319af601e2112c4852109087e8e180d5066e0ccc0fa81a883c707c42b280730291076e047823b06ba4b840cb41c9838216b432841bb8322438a0bac1ad05c9059e20881c882632fac093412f8abe36fc5af827f02ce0f8c2a28fc50c69042600d8dbf16be019425d40eb81aa4c2c34a8d77093a126c034807f044a094a049c1bf08a64ec2035c48109d60adc18186ff095a11c2031cf2300fd016e22e86d2808b00b458d403587be02e483182cd05620042003c14103c636fc003401980d6006423e8300803300d4153804506a60a3c0318433038201ac2fb824d02de048c04991690826007c48488d9117a016c0a587ed003205243ac80fb046603ac667884d01fa0c242588c3b0c763ca419f89bd015618242ca40eb806a0a9c022828f00c607042fb840b0fda1c943ec85fb04f218ca049c7ed0902469c16c82cc811b34d4209406b806a01ac20982a7051e018c022830506a6023407e86990bee0e5c166408d806a01ac20982a700b601141378035003205242ff804c80d700d400c803d9c82052200cc28f054e0114182803500b6018c1a9810900d605bc0dd80fd086617dc1db8019061200f48f885610abe45a4224814b0c76048c209840b0b160c3407d8093108a048c209801f121226f4443819903b6480c0978265011a1b4439e84bb0d6e11cc41782ad01d6445a049c131118500f62d385f708660c143a287430aba185421380930b3a4c7c8d38bc704621ddc12d40198b4e17dc3f681c103760c1434f884d007a4e841cb87450aba2f24049859d02ea006426041e388c21b3201ec69f00790426022805b00c60a3c1538353021206ee34c8305038210cc3f685f7224a0e5c3a4855d0c2a14ca084c03500160424121418b849a17da084c035008a0a9c147830506a604244b0816e82f715044c64109806a002c07e8045054e03b415a812300b6042413780f48213190c0bd89090211011602282a7051e018c02d81e30fca26bc3e14145843a02343228008811b087433c8677043e241a022c03502de05cc091830d0332016c031828f054e070402287250d921cb4399873101fa023418486e7028a06ec2c5820d0826106c94591950faa062c4ac420d944641d20ddc16f02e61b9c366835302923e340dd868f033a117412586cf0826152c13288a2828b1b34196813b87ca1a1a046c6950d9a19941ab9230808b02342e98063054e070401a816f029605cc091804507aa1bbc6f18551028a1f42022c5d300c60a9c0e0803502de048c02d828f06a643643e887d3163217ec20980450aa204ea022c277033203ec1198431041a011213bc5d504cf01e4093420d87ae175c6f1832b01d9011646287f5098e1da44058929008a22fa0fbd0d90fa21fe43e9408d806a05bc0a5817302460c340cc8063051e08cc153843104ce154c2aa81f706121b9c3dd87d312b2256c2108423120221f46be80770cc61d8c43b82ef00a60a1c1ea8291011a0c9c2468127016e16b45c241f78fa200d40b983710aa22c642098063054e070402d828f0bf617fc0a485a70c6207dc13b913b060107de01a816f02e60a3c1a982b501da31fc3e9895912b60cec4858d7d041a1d8c34a82ff05be07da1b8c553006a05bc58c841300c60a9c02d828f06a60cac15a8c7f1a1a1f4c4ac895b0842108c4858d7d104632cc07e8695246e0b7c0fb844a84cf00d4091816f00c60a9c0b9805b051e0d4c13341f783ee089412d435983ee0d46112825485ff17fc83a814884cf2c642098199046610c46c280ed065643643e886050c06099a13bc2ff07c209dc9ac432b83820be4166832b07c24cda195c28308ba45a418fc16b00d10be62328283a16e112a133cd850dde1bb403b86c710ee131c17783d708021da212bd2ef0cf906768318a230d9a1194230845d059a00448b4814281f31ccc1da403d897236f4064803c8173) (ReplayFast.packedGroup 6 0x2f9c6af8c1f130e293497a8fe311664cfc19e805f0fb90afe4b88a908367049c00d801914ca261c55b8a3315820c3455087a11286305460f8be7184a007c4b88d5f1bf229ec547845f149a4bd47f1936917aa413c1b6408d87c60e72017c4cd209e002200dc02f12ae02341938127011a32f400d4119945a116453e408d805e1f9404681190bda43bc15f819f024603d40d98413061e0e147da8172857f00bc08c8beb003504661ca802f1c7604620c5c4ad08d904660938119156d04c61668011037211aa08cce351576440c00c911c811b0cb40468e35011a062c65e801902320e5c0988a7d0f46250458f8d97005e2fac67e413185a617fc184808d005e04640c583050fc6440c1d5869906ea36d409884a704221a242cd8725057e06e43ec909b081615845df846c86eb440c00c837524362a021bac3a90c7a0dd451c43a986ea28f2098d103003204c445783a924910eae69788250811062e01787e303150ea64438e6085a70b4c0464397872e049a0c5c1c103160fba1cbc08d070b2fac017437588360592046c01b005e1f9408c814906121b2409380790bda17fc877808c826317fc1d54119870a04c41968118826300bc3f183f510b22f3a08cc02f070a04645f58130823300bc0e081190712169c1ba8b5123b904c61cb8385005e0c24098844900321e8c4a18941183e2c7c629801908be2aec9948ab9146629ec8818e73069230b409c4131826200ba169c02f0fc613fc3898c4305a632a21cbc565070a00641cb812714ca2adc55d830d22390e76166846c872f00bc3f187410df6333a1cac01b024d0e1600d80bc86e33994209436d842627621aec00316310cfe4428729081614bc5ae433b9cca0b2219acc010586184a00dc02f12ae0c2400d431f861a40ba00dc31f156e0c7c19a801b00321e844a18c1f067600bc55d8a6508be470200dc31f00360cd419dced715750cd618f8abc803700bc3f2801b21dd0c2671d802e84ef1e844a08f85163e412c20d8b191b2e003c07c80e704ed09960738fe480bb09941848e77125e17fc564401b8be600bc71d87e50036017218fc565063d09967518264863f0c7c196c957005d05960b28d22863f01e401787e50bda43bc634832722060cb419a831f220639dc19aca81247e2a12196c01915c22bbc5438a710c7a346c5b94327805e17b4702431f9c822b22184ca851af629f2132ca8708360992180c1a90a4d0bfe20a8943128222bc31d82ea85f71d0489642efa096003a150c2a10f410ad6063833483cf18f437081e70cad009e0138023004a42fc4bb427985f625da02ec3eb0f8900ce533910b20f500be13c802f151e00cc02e8449056a32f400c86af0eb238d48e9910305de00645b942ef963e0bac8fa93db069219d4338834485d72c7c04d82e5a026219215ac2eb05ca474c02e8033056a0bbc65e91030f42250458f91f50b420d2215ac449005e32f400c87a10eb22a3c1b0866f1286250458f809b05fe1e5c80982b510c90bfe53d80a1862a22ba02ec0a105ca00cc01791d3009e1f84241805c85df32f400c40a181420bae0198e3523a600bc92540a18066028438587e10d2223d46b242b58c7a2ada050c02f1d060ad400c87a1128200cc17291d3220647d465d87250bf602842418941163e00643f087c70f861df462f40a1814245ea172ce3500650ad665e803284b32b1c7208a82849706bc4b4409d8882027421f401b87d6373424191110496006c0638258856305cc147c0fd0e5a144a13cc02f024d09ce5078028806700bc019812684df1554286876a806700cc0178a8e8067105401941d7893e0042019c26f04e600bc01987d30e021c9436686cf24623c140eb90750e021c9436786cd24623c1414f8dcd1e260edc0eb872d0f3a25344028e690896300c5638d69149d00ce3e9826f04e600bc019417582aa1702019c72d15722adc55089870e620d8457e8943129225044a68c91163e2014147858b006629ec18a8c892096129c07c8003223e05d2019c72d1572307c55b8aa10e661cc43928e8b04f2373435b8b9301b2261c3cb8033091e431a06cc349115e317c8dc823301b10a3e58f8361130e1c945598c03051e29ec18a8d97164622bc07387f301f10a3e745828f08ba15ec18f429184fe050a147cb5f089509e604d8448802b005439f4175885205d213bc7f3205d09ce01791ec84df00bc55e425b95762af46bd8ab284b309649c48fbe820b07c460140bb8176037c082425386220ea2112c543097506ae002847b0311034627486cc800f001c0a38744814317fc53e8ead1a3501ce8be8c03175e2b1a017c0731c6a01e48e9802f0826300c43f402f8aca01cc71a91d301421f842f69141005e01e42d685ed0bca03442c4822519f5034671a802f2206006405b80d1188633e41db8b4a80e706ac22a81ab03e201ca0d5c5650355087e60181f8835700bc00c879f12822c7c4a181ab014203ec10f91d319761f4c03c8c030c0a000c53e421f80f207e40edc5ff276e02020d5c24300f102860508bdb1c6a15940d5819703b601e20d5d1d3005e440c00c87a1128625046128b1f25521f54607807918060e343028a6715222b2453e829d0d4a356473983b90d6e037c73380088143078c2b2821f00f217b40508f13076e1c0401780190f42250c44981ab2206474c8fa8c030e4a))) (q (ReplayFast.packedGroup 6 0x9e01381e515c2047c0fc801b0fda2b9410785ff0f4220344a083b718f20fbc05a41e583ca1e8217fca9b229a20d215fc25300be0afa129c971151907960f280c5004e250c4a0811f063a094c2b2866f05832b2c02f8aac84a705c408f422b98f217fc83d8b8f198a253c00a420f8d32083a080c1f9003604020f2c027023e006c57b81718d320d5a02cc9410bfe1ac42984027818a047c013805902e1030602981e505ce26541948443062606bc8a180c082e3006c57289930cde1e7c6aa8943128217542eb8be70f7a0f54553833d03f2054e63c83a90376300a02cc11f0f3e250400d8ae501521abc3378aa700be3e4a013c0c5023e009c0a9805882bf026c11541538f3e250c4a0831d014a19bc52580f380be07e2057c7ed221e2f22052cd550bae1e7c4a18c1f212a17545f38d5f067a131c4a08b1f12922fdc4568c2503d243dc99f8831164a315c36380a30c06413202cc01b004e031452e8d1707221e7c12687970c7a190431f8943091a05c450d80af00b20bfc54f4059816e1e7c4a188930862029402c40af8036124c55840a58f3e250408f8287003619bc89d85891562017c46640598036057c4d384d3067a21c444f876707b6028c20d83a50fa60b041354027818a03cc02c866f0f3e250c60a8c1f184a009c4b8879f12822c7c524829d0525016600d80f3018a269c52e8d17153e1e7c0578943129a0e6460f8c25115a2014052805900362a7c63790c8814b0154285850d0a02196485f86410c7e16ec2e088410146002202cc01b0f3e026c4a68805128622b46128c1f134e016412983cd212234ac1908659014a054c0ac83110b8210fc2de8477082e180c4f242538036026c4d388bb067a08ae03089ef0c45016600d89a704aa0162079c6d7018a19bc3cf89431282307c5f38c25163e009c12980a90dba1bcc378801f0c0e0a74263829314b2291c3a08b2520c6288c01688650d8e08ac2058525002219bc525805f149e46345e481b901e6069a149c6f30f3e250c5f386070de2131c36e8941163e07a48398b250f721b1c301853084a7006c3cf8943183e30940138d1700361e7c4a18c2518ae41cc0af829b12822c7c592829d15ee1b5c337825315621b7c02f8af310ca2b3c3a0820d1375094e00d8c1f1176133431e8ab1209e094c5e9425582c2058c19440c5803619bc08f8a7512ee29ac062823304aa01e4110cb0d0dce1e7c4a18be70f7a058c86c89491afa337c2ea8293098e088404d835a85272c342ea879f1282436458f89491afa250c4568c1f0dce0a5c1498fa31a2a1d8c3cb863f20960d6c35b88c90fe62e4c26f91b906920d343e78e4284ab09541cbc079023d0d5629a801484ab29c408f82550aca45ea12ac0c50d3208cc535830504aa006c218897714ea19bc3cf8d55128617542eb8c1f17ce1fb43de8221050e0a5c4fd8fa314be29bc3a08df50f2601a4172c55f050b06fc04642218f3e250458f8943183e131c4368857062a106c730901304d2088212ac01b018a1a6453a820f8dae02a43a09124818b006c535897714ea29143cf894312922f9c6be80c50dce2c341d587bd02c6083c83089331b59083e00d8a75161a29143cf894317ce1b9c3de89770756250486c8b1f129235f44498c1f00af058c373839d0f2e18f4320904b06b620fc435889b119e176402b826b07b2106c01c8d96818b047c06280788193106c82582e4818b0a1400d8a7114d629143cf894917ee250c5f38c1f128225dc53a866f023e10c40628d550f7a174c2ea85d714c60e5c533859f06aa0a1c14b89fb03ce342c149820f0cb6297c53782111c0209542468741231a28ac064858886ab0d5443640c5803629ac522879f14ea02a436e86f30de20314669801b14e21d0436b8431128225dc53a866f14c6017c53383b50792083452f43b590260d561638354818b006c53887410dae10c44a08a4512ee29d433787b90bae1334531882b00be299c16380c506aa08345bf42c780860b1a1d5cb0d0dce1e7c4a18be70f7a058c66f88150baa0eac436833d141e026c33143ab8f3e25245fb8d7d1286307c14b82e90cb61dac12084c91c310ea602f806120f50e760b1865726760a5c3f4439780be300c0f3841b10d90e5617e8010858f252c41c84c7099a21244158bb90185017e63c8c0320f6331402f82c700290e1650782cb06b5047e08f812686b71b1c07c8c291d3d047e55b8a65023e2af41ad801b158229944f18a8f0dce261c586879f1286252460f8be7115a007c18e8bf71abe1ef453d83d708be293497a8fe321ee4cfc3f484c7067a1e5c31f883119be1b1c252837582e2137c05186050b850db64c9832d8f3e30544b841eb87aa07ac2bb42c39766338c7ce82c309690c9e592891a861f31cc4ff8be71abe1ad400f88ad0bfe181c601833d123606243b3847b220d0c261eb8cd302c22d2a003c1410f92001a169ceef0fa9047e08f81268367006c0b7819903e21c9c0cb411f80362b045328019156e261c0d987a1128625244a08c15183e2f9c612801f17ee2c7c6af8a7b0612293497a8fe311664cfc19e82d31566169c0258971164a315c8398a8f0cc602dc1db87ed0382149408f930123350b4e00d8a65158200643d08c151286007c53d8309128231e44a48bf705a62a82184c01b1582261c22f8971151d0b4e00d8ac114ca) (q (ReplayFast.packedGroup 6 0xd0489d8205033e052c07385d50926272a073c707061a05bc0f4857707ae07ac0cc84c7067a21d441880e7041e23f442e88791d223dcc192848d008602dc41b8116841f17fc63c907b129e37541aa8596840b1d043f683050d32333c3c982e50f91061e3a080f502de066436b820f033e061c1028412809b00c407e8149072e17fc026418b8fda44ec18183e103150136018804c88a7159408f418783d2007c620841b10be175c3ea87d3181e00ec3028ebb0d8d050e030890d0cc5025604a868f160a46348bf82cd0285006e00d8186888b006c265419b8036066a221c01b1d1d10fe00d84e68853006c8ed4421803631ba185c01b06150e4e00d83928823006c92d4409803639d2200c01b1fcd0ff600d8fb687f3006c9e143f580364a0a1f7c01b25c90fae00d921686d7006c1b541df8036077a1f2c01b23f5074600d81d087b7006c4dd43cb803649c21e2c01b1fad0f0e00d89a6874b006c579416f803605ba1cac01b153d0e4600d8a7486eb006c521436d80362b02193c01b15ed0c8600d8aec863f006c56742f180361c8216ec01b15c90ab600d8a5c839b006c545403b8de60b72018c031004e00ec0e6811e84ab090403c41cd95ba2b842b28ac503872c2c03c40a797ce331c58a850d003e22b46128941129a305463c880509663b4c59190cf0d8e198c46488cf11be211c37a805312d20a642ec81af26d2010201dc01b00622b94535803b06da2a5201dc031072e00ec562802715ba1e7c4a08c79014b415c553403b80360e5c0188ae5004e00ec8e78d2f15be02a4051c79f0fa235544a185b70d7900ee00d839700622b940138add14d6264c08f879f128625244a08c1517ce309400f8b43163e181c5408f5b154e02943028fc3069e23ec36386b7109e02bc457875527d2175401d87bb0146029c192867322960732057c2ad028a1f3c1a440a58fda2a9c057879f12922fdc56e87d10faa1c94205809f05be0bf418283031792294c89d8e7d0436184c51c409f8fda0c82019cb251cf100c600d8027023e00c405280332226027c3cf894312822c7c4a48b4304aa01e204fc01b0f3e250c60f8c53063a007c0cd8be71abe25246be823315d22b9c4f186e7161a1d3c3de816303861fa41ce893309f63a7c3b5872505ea271c439846108ca20c41668e1b013d070e5748b0d0f3e250c5f386e70f7a058c4f18d5f183e314c4a08b1f129235f411983cd074902763cf8949168627fc4a186b50c76307c5f382e7129a20141788185083223940e1809c85e318ec4be89ff0e5601dc1e9887705e2334a019c033014a009c08f879f1286307c62980790c761e7c4a18c1f17ce0b9c4a08949168625f458f831f0c0e0c9a190d1f1131a158413e8d94863f1e7c4a08c7914c6415c0fc42e78de61ef414b86568527181421187d4849f1e7c4a48b43128608541e48c84842b2f9c4fd863b12fa246c079c41b20a100ce08f8079004e00cc08f86af0eb21e7c4a080f3155102be2cf87c90bde06fc1f180af0f0503063f683ef039245a2019c11f0aca029405480271a5e03046aa879f128625244a08c1f17ce2d0c63c8c5316d24cec3de8297140a25f40198293063a2b22060c0a5004e29b4573879f063a250a052c01b004e29d400d8aed0c761e7c19089428063009c06080310d5e08543cf8943183e2f9c6128c53014a0b9c1274255983e2f9c6af8c530c0e0c7a127cd5f15d229543738b0d03d23f8c12a87e9067a337c1ba824e814b009c052811e863f2c94395430f8fda1d143c5878d0abe0e52173c63b063d02963cf894312922fdc60f8c53014a18ec5a1897d03f2250c60f8c53128231e44a48b4300f20a4e31d88af06260c3a052c75914aa07a499f80790526029210ac027023e29b410a81f884830fc419e821987a6321210ac79f148a25dc0748a6283cb44fc03440318182009c01880a91a5e1e7c87b8943063a295a018c0a9004e29b45378a4522161e7c78387d10062250c10c8215183e2f9c40e90fb12c61ef45aa87d30736232a060c01b004e2bb431d8a5d023e1e7c1c889431292253460f8c2517ee2d0c40283c501823a3c5fd40c180361abc5768a5d1a2e2e74285863b12fa27fc53a875903ca2a7c0608b2303f103062e4891d0dee0f2c173896920b20304081824083cb006c53a8a5d15da345c5ce850b0d5e1d641e189a7086207921e1c01b134e0f0c74288ba878b006c576863b242e34e21e1c3c31eb10ee600d8ab0804f047c013807883ef07dc3b443a5898e21d41dc4027874a009c06283db13c60f121edc027074a0f34062879f12862f9c824860712822c7c66f8993067a3f0c86c904b0cc50f3637685d51aa90f163cf894317ce41243038941163e25246be8c1f19be1b9c586824f212a175418e84c7067a21d41ba83b985ea1d8c59280f886eb12943cf8943183e42544a48bf7115a07a487b933f209e1e5c41883750cc50e9600d80270f3e2ac4572894118f2250c062811f03f2006c4d385ff1e7e0e921dac2ed141e105401443a5a0f6300c63981bb1fca138c07c424f8f3e250c5f390490c0e25246be8c1f19be278c3738b0d212a175426984c7099a21dc46988b50aae125474f876b03d2093a05cc0b918210d3600d8c6f24b5044e20a811286430c3445741e5861a12aa013c11f00f20794013811f0aca02d656285ff25d1) (ReplayFast.packedGroup 6 0x1042060c01b006e1a441ab404d882601340a440bf8e921a4434280bf0a92133a05fc5ad03821fb47cd8115014e157c26d935e80f71594093807b013f15943d08c1506da027c53240a78d223a5c130878280f715940938089006e1594532801b00f618540dc80850aca1fb43488c8d01da0b3412e816d1962056406d818d02620edc1f191690ac23f34053871b0d85029e669836c80f715943f68691191a004470685cd195e427c1708e6e806f01ec07e80370332065c0b7847f024500de03d812700f6029c0a480fd0462006c0a580bf022e00dc12e80c0806f052c07e8149017e045c01b80c19372067a05fc0c102f6012c07340a7817a01ee044801b00f608e415180a7017e29b2053c759050a0f3c0538997158e2aa43d08cd5101a25042eb822b02a627d2053c2850c9e1d641e787a119aa20344a189491296253460a824b0baa175c6128c91107220147708f5b219e0fc42ba88b111a20cf40538559053225a40818aa284970f3c4a1894d17ce30944028607198e2c54223809b219e0fc42ea884704960cf2142ca9715220a8454642398aca29942b2807b04720db211fd0cf0481040e1948103092d08e63ff809f951e261c4b8407b811201ec536809f017f299c1508a62813f4b04532407b8462022405f809f0f42250463c807b04032ae455981c9a0ae2a8203dc2a3003609743d0894317ce181c4a58839128231e44a48b4300961d64073896f00f608020c5c153036501ee213825d03721fb437c807b03160a1466d40e783721fb40e485cb01cd027e05f8231013e2ae43d0845f04f22acc55080e91499027e04480bf054608c400d8037003605ec3ac87a1128625244a0894b17ce2d0c63c88390c0e25bc04f820182ee2b1c5548ae702a63d240d94177a156367c56485ff2629027e37c874500f6027c1a086cd0bf644ec2728468806f1fb40bb8037060a45a410085ef037e0af411f420182ee1c6c0348201047108fe182869f02ee1fb4008838b0abe2514077417b8fda16b406081c10392012c8b480e726021c3c181817b002102fe1188089017e109c30a823f02da0db400d825d03721fb432787590f42250c4a4894b17ce324441c860712de2ae411386af05560a1468f42ab954229345198cd31aaa0f544c0850b0a0e3a62142c42703721fb42b081a7a2d20aaa0b6c61503721fb42d380f1263e18cc0d3856102da111211fc61503721fb42cf86510c6636946c640bf817e4b041b640bf84624b041728ab90f4225245fb801b08be1fb4161809f0df202fc16f8aa1149a4c7411f8a32813f1d143f68011059a0bf4142871b013d0b963f685a703820ffc17e9301057a0edc40b42c388be089a118c2310586104a16acc0308a90b0e09380890246052c0b7801f11b203f42b2851884c317bc5b14249831a11c2118c089046209245368a6304c2299a124c24905470c8418f83b905431ae482b4249842e09165418a7d04c229e2118c0ed08c5061e2b2836c811b05240c381968113006c04684490d2201e404480850492107a044c0790d2208c404485cd0895022622486910112107a118c691049105460a887a0840f01e453241ef80f20db20a8c941163e2d9a076c56501d904de34885110df24e8409b408d80f2049c03c8a6500f202340f7815115720db44c38a8f15662aec3d083cf128625245f38c2516862c546638f49164614343f4816106460c4418982c282a302340a8899706420cb454b41518b1607bc0468207072a0fac1d2864307721f443fe84af219e05447ce420783de023403c858b151e4fb48ef83cf15421e7c3e88949129a2d0c40289bd219e0b2c41141ef811a07bc0038231132e0c8454b87a1182a12cc20582068463006c046844900f20db4357864f0eb2261c5478ab30f42029e0538942811b01e455c801b03de083c0468079044f29341508aba841f1be400382f9059a081e967844a811b05dc34f808d22d2122438d839e83df01e40f78126840b2c6482587f7001d07be03c81eb81da299204bca77012e291a076c79f01da250a046c30502ee1fb48b482d50e3606fc16c808c83d3181c7a481b3053a2c940308d1d0cc506ce4fa8d99067905fe6a884e282b314444d48e9a81db0db400f8a7a80f71be43e887d5276e102c3928341005a081c6fb83e3075d00de34f86f902fd006e018812301ea05bc00d819703de03b40b986e7162e07ac4ac895b12be240443e88891afa20141c281f100f600dc8c88159076103b600d803102de065c09180f5033203b40d9819f0d3207a412288aa83d306640b7843b090d061e46b8116823f0d0422b40ed806203f4091801b032e05bc0cc847e81cf44ec0e081c922d201a419c80b313e102fe0448743131901361868699060a05bc00f841b110e0d241a58b3d0422037408b80bf0b5a07246968bc71939006e018811f08a6052400d8195009a08c40b9404d8062048c0cc80f502de065418e888701da07ac12283970bfe300c83d894f0e4a002c39b8d3b082601340cf81e9195615dc75f88fd07ae0c441898897080a0622026c7ed0062048c08f80c1060a1a646678117187e0bc449291690546102c80c868a803700c422981490246047c026807902de03d40b986e703d60664186801b0baa175c113404d8d5e00c40a48431024603d40b7811f0eb201343378741072e17fc0c38d3b0826)))) (q (q (ReplayFast.packedGroup 6 0x3dbc7ee80b30671015600d8055004e113c09340ad804e02f200fc01b00aa00740138123036a104c0b7801f110e1a5458c8bcd1cc10256013826681231c0c22e828280ab009c0938565004e052400e8173038603f2020c09504fa0242019c3e322d22cc47ee849d1385009e00c80ad06da00740568327004e0ab43cf894101d20c7c80d8391163e2c9486c86c7119220a435b8c79128622b461285b907860ee403c85ff08b2300c6bd82651e7e010400480550fad009e0198027015a0db4227803281d3061c056c019015902ee3d0894b107225245fb894317ce039c02180bb02b61efc0ae816106bd036e63c81028177406c02180db0176131c4a48bf701f21b1c19a87d281771e844a588390c120b4a056c0ad003a02ec074897714e2299c2ff879f0fa220547668a5f276e020453240e9817602ac05d8033015a0074337899f15961e7c4a1894117ce2c7c07440bb840e02ec0198027015a0074077879f128625244a08be7184a35f458f904900460c3459290d900f2045400e9234822b2acc80d86c70612131c27d86ed22d2355428287610e4a3c940ce816b1fb9040e5658459147d03be00e8f66817702ec0198027089e299205dc033004e113c05d40e983d208aa056c0190159039e37782e90f7a0a5c70040db8dda15546aa8509173502ee3d08943003e117c53d40ad88c6112405680ab8f3e250c4a08be7184a2c7c82486070046436459280a799be0f344e840338066029c1ba80bb063e0074190839106e61e7c4a08c79163e25245a189430786110c21487d10322039414e821d0b2619cc1fb40a7803a00cc1c880a705ae1e7c4a08b1f12922d0c15683210786110c3e885fb0156011c18f40ab8b4e086c12b8a0a814f02ac053801d00660c841c8844301760c7c00c87d1061a17fc06d8df3074902ee01981868157006401840a7806600740464033803202ac218801d006625dc536879f1d9e00045d7894312921f445f388ad1afa2d0c0c880a7079a337c1a786c71192435400284c71a72175c3228cd309be05d2002c79f069e198c46888730d8e232435b894916860f346be8943115a000405d82f50bae1da4669855702aa05142e0800509bd029e0198a6d01562ebc00e8ecf0f3e250463c894916860ef46b38a628067029c0558033014e01e455c40a781ce02ac07480a68047008c0128c5681d31e7c4a18be70c0e0f34824872d175e2c2c66f87d10322262c12f40a7814e02ac3cf8943184a039c396830d171a01e452680471565029e05582330f3e250c5f39049129235f461284310e5a0c341a78999171a029c3768d5512661d82073c0ab0892039c019c30d0f3e0f3466f8309128625045f38b1f2092436401940e7889202ac3cf894317ce181c8248c25079a1cb466f87d10c0a0c341a78b8d13a102ee39690d9014d02ae00e80ab015a2af400e8acb15d229c416b879f128231e44a18a59133e01e42fe830d24a222bc0dd842a815b00747bd40ab8032007453887a11286007c543845f003a02ac51f87a1128231e40568acb015f116403c40ad803a02ac51f8a710f42250c00f894b1072250458f8949168622b46128be7133e2ba4218830d069e2c945568df9015a11247ad88fb0b5e1adc36388431096131c3ed85d50176355405781330a0216fa055c01d14e21e844a1801f150e02ac22f40db87120cac7ee83e302d502ae07d801d14e21e844a08b1f129232441198ae9155a0d3c592856515963b4c8e580aa8183182473d40ad87aa1ef414c89f8814f131c46281f6811b0f6c044c4290641007600c801c810b085403dc3c920a501b6573899b15922aac52b80e90f4500de5598d3d151d00760368399003a01ec01b866f01121d640938ab30f4209e42ff8943128222b463c8b8f04563314601894f1fca2c040d5817f0d8d01b600e81eb024d01361e5803d98060c7a00ec07b003600dc348866f01121d6476d803d009a03040c9801d010a053c5b1806907de023414f806c811b1d2476d86910e362d8c03484b903f60a9450e8ced0abe37c42d4401d80960072042c279010a05bc0468122810b09e48fc8943128230545f38b1f22f60d3412982bf1e9206cc0af81531521007604281b70039021676d86910b5a02b40de871b00d207ec040404d807a474c03d80890faa17fc0a4831f14fa085c533403d806e006c76d807b0fda00f40dc80a7009a097421381a6809b006c044803700f600f4053804d01ce006c044803700f600f4053804d031a1e844a08b1f01b6021439280be810b06e404280870fda3b6c34880ed0bde040c36b880d076e11c42358785034a03ba081c69109723a5c25f853881db1c6c0f2404d803600dc03d803d014e05f43f68edb0716053c076804d024503b603d87a112822c7c06d894317ce09e4881801b006e04dc3f68089017e1c9466786d7101a0edc138820b00c2102c0d9838d167a08d453e40bfa0f641a2053c1b90d220d5c00ec0850d22012c0538b490039029e2d6869116c6029c0d18338807b1fb400d80371db601ec3488089017e030401e9169027a1c6c2f781bf26020924008878512a203ba01ec0c1003600dc03d8089017e063401e40e7833e045c2098861029100f603d80370112006c07387a1007a104a073c7ed0d22250c4a08be7163e036c6ad86d70e361ef40df83b708d6260c23840db87b6) (q (ReplayFast.packedGroup 6 0x46407640c5818a29ea05fc13d02321e7c4a08b1f026e1abc098800d0f3e250c5f38c1f02ae02fc3de83b71fb203ba0abcbad048d0556009897b07562a02062c987018905163cf8145102a106c601898a828b004c001866f12f60884540413d82321594076ca7b0f3e250458f81370d5e04c44a08b1f01d904c6001866f01922a1a08cc13100061d6409b86af0cde04643d1894100bf2a8402f8ab2823300340988759026e1abc3cf894106d231e458f80030cde032408c41318eb2159409841398026250c5f385d70baa2a8453d8ab7149a27ec16341378f3e250435780030cde01e44c38a7b163e032455b831504ed04ce34c853e82631abc3d18941163e000c3378a7b01930c54064412381de040a08ac4a10019015e86c805682270f1c0b187a11286207455d80f78e523434442839b052903be4a08c79102a0462076c8151002365a074c05502a228ca062c815157902fe40a90fc81674efc00640ab8f42250c5f3934e81434714547409f89d6127c0e3409780c202fa044c7ed0372127c11740878f3e2fa49044073a3420032035d0cd151d00ce0098a8105ce21b2001c03300d60c841e58429001a01ac01983950006074463383eb18e901ae0358073010e265c5418ae9102a1e7a043c08700d701cc01991d300d62a0c54b8315077e265c0448ae70f42334c4068235182a175409640898eb21abc1758b7280d700cc8e980730006027c04b8089001a193c633879f00d625244b98bf718f5025e04f8ce7001a25ec04f803323a601cc0018c67012e291c53c894124a2060c47c8797062e0c641a2873d0136241a04fc00d0066474c0018a77062a49445248c67244102263d0840f128625340448be7100a43345fc8f5b1f3a03cc20e90c90a1a4faa039c0730066474c593809f132e2a0c2bf8ae8813f01cc043c03323a62c9c001864f175e2a1c4cf806a80e701e455c807300f200cc00180f7001a1be4366844b24620a22039c0790066000c32780730e6a4b42039d26d150a2a644cd806a80cf00340e0837f0b4e0492019c033014202ac033841b00e5019e0558003013e021c240806500cd027e006800300f2027c056c2b71b0d021e01980ab23b1019e033845d010e3f743a84087810e12442d182ce815700340508003021602ac056809f8f42250458f809e815b003400180bf0e4a02b41f98306815b00343f680ad093a03b43308581245d02b6006871b142902ae006800302161e7c4a08b1f00f2027a050c0330aca4e9400685650f3e250458f80030216027e55c932925a902563cf80f30b1603ec04a406780ce3f7422e8280812b250458f894308360d72045cb41001900ce5c18a7b048a01e200ec72d1ace2eba001c003003a00cc02681ee806700740198add152a2a044c9926900d72ebc3cf8c47128625340448be7100a43347ce90c90a1a2602019c01d000600cc4cb8a83152e4ac4563879f188e250c0448be713f6433460186f10fd100ce00e80030c761e7c4a18949129a307c5f38b43100a314c17389ff006629ec127806b01821cac0448a8e80671e7c4a18c1f18a600cc12780788113103c472406b95220efc20782cb001d00ce00e879f0c7625245a189ff1286307c5f382e718a61ad412a8a76803b0074006800300662b745408ac5062a106c9288baf14a62b8418287ed02a228e41b48d2d056e390469d84810ac217ec0f04033800600cc12c803300d61e7c4a18c1f18a6093c53d403380d62ae4035863b0f3e250c4a48941183e2f9c4498b4318a60b9c4be803314f501ae001807904b2003400180790f3e250c4a08c1f18f2314c127819b14fa0da42ff8d23145900ce02a80c112360f2400c87be800700742c5803315ba2a044c9879f1286250458f800300ab106c18a8b1f040900ce2b28ab90aca162c3cf89431292250460f8b43163e314c4ff8b83049e008a018c00d0fda02a41be83050a5601ac3c3801e80474ca418a82ee803f1b5c05487450f21007619082dd0c7607343cf80a11285006e0ea800c800703cc1278f5b252a0c5420d8e61000623ec09c401982ae3762009c31b001b006400e801f02e6004c0cb8123033205bc006866f03e2006c18688e3106a193c43e8889022622945f38b15198e41245078c0f20961bb40b089d0803f006400f801d002629c4530839112ee1e7c4a68805141e008c52282ed0062299c591901b0b5e212c53192f70176239496340318026027a011c01f0026008c8bd82068047003400f801d0026031434a8a7114c21e7c507894d100a0e444bb858b25ee1f4c4729121181e1f543928f6109a2236c8bf817d014e208a00fc01f06da007c2b2831f0026022c1ca401f803e004c15380310c9e0034337879f1286253461288050046044a013ca0f014d007e0098a8f00260a9c02a400d803a004c158801301122a3c00f8013054e00cc00680268113007c00982a70066009c044800d801a265c196401f80260a9c0198027003a267c3ff801e8113004c1538033004e015600e8a9b015601e2019c013003a10840444027802600749e4401f8026007417f40138032009c0938095004e02b40a4907b00aa006c02580270296025405681490bfe067c00f801d02e6048c0b784310e4a1b24399873100660c3405981170086039400981650e722364470842317ce223c3318607108e1f6a059c0811446) (ReplayFast.packedGroup 6 0xe00a81cd000600cc193804d07b600e401e879f0026303c7c280f30b9222e42d7884b105a1f4c39286c7062a0ee44a489411296253460a8bf719222c7c41c88051cc2365c6448211094e4664156804b0426014c1ca82ed005239a41dd8c5480a7004c06e858b0cde10c40338375008612dc3af8c5500a6025a01cc449063e1e944a1894111262c7c80d8f85018222147308d970b5e01dc42188710071013600a8033064e073400182dd0f3e250c4a08b1f1f0a0f6c18a8b192096303c392807710b6036201cc3150072073c135828d00a63c02019c01506da005401980790aca0132019c01506da00541ed821f001a00543cf8941039a0da4030837480330254006401580aa005400c854f00aa00543d08941163e00643578131130e29ec2bf8a8e802b015400c87a112862f9c0508003002a015401980590f42305400c80c901550166006801500aa000c34892190895015600c807900aa01642b2814c80e300349858d7714520fe428f804900d203ac15783ac80b3003400a86af00e21e7c4a18be70f7a0edc02c809581a60bda02cc0190d5e01c402a8003002a02543cf894317ce4c6403c8565129620e44b78058812b003434a8203127603544f5407180aa01e400c879f1282253458f880523a604c43ea8c030fa61bbc86c86050eba01c404a8815077e25fa04ac79f129a201400c897b14ee40840534071887a3df202cc81500e10156006801500061a440598edb00d2035402a8ccb001a1ef41db82f680ab003400180150dae06c200cc059013e1e844a18be7018a027c4c3879f013e006436b87bb00aa1ef404a80ef078e02fc55d4095813e016455e40558032027c02c801500061c1438184490f422504011805501d201c202acee70019008e00686950efd006604f80590f3e031402c809f2722003402c801500064c2c3cf894317ce00643de80ef078e027c4c38941163e1abc09887bb02c625246488d7d00460cf45508a4d265224cc284826f1ea638ba00cc059013e006404a9228803301643cf8941163e027c35781310dda1bbc00c87b901de261c02c879f12822c7c098894317ce2044011c09f0f3e250458f8f852652008c8118474803301643cf8941163e1abc098894311262f9c04f87bf130e03bc7c280550182406c3318019067903be04f8a7a817f058c4a1881d01ed027e00a808900b21e8c4a5883912de250463c80790aca048a04bc7db01850226006837f162501c63cf894b107225bc5438a79148e28b405d8a7c80c3054402a405d801a017438d81bf0fda0fcc34880b309d6486404b8071009603b404482d900220bf4236840b17a208ba02ec691013d0166009800d0f3e250c5f3805d000600540388033086202fc02c8d550f7a1fb42eb85d5076e2aec550898714f6293407983c7058e06cc519806106fe07040bc87d280b300340018015006602fc3cf8c150d22017490c87590cde1b5c1d0817d019241d402c8ab2819314343dc8abb130e29ec99486e5062a04b205fc00d0f3e250c5f3801500061a4402e921900e2012c01980bf1aaa1ef42e983b70fda025c076812b01120e8438d81bf0c6618e42fd87851a6d025e0388691091610340778097059e04fc38d40bf80ba000c00a86910dae027e3329231012f1a4433280b30fda0e8424f81b9013e3f340344071801a1a443bf405d801a000c00a8edb056e1a44059830700d100ce34880b30a223b0c17d4015802a02a403880870f3e35540b189431292307c5f38d7d048e00cc6e393190e5234341fe90d50ec216dc499403380e21e7c02e80c500e2005402e879f12862f9c0438c1f086200cc05482471aaa044c55e40959e4a2c6202ec00d00e2005404383b700f215947ec8071002a0172038c01500e202545e080a917ce028204ac565012a01c43ac80150152000c337879f1aaa250c4a085d7183e2f9c12387bd1b8e025c86683c7151a062c548409794ee057c1e881b2812b01c400a80a90f4220344a18dc7183e2f9c4fe824700d64d22038c09708621d6400a80a9000619bc038879f1286250460f8be7048e00cc3de83c9078e025405f85d501e62a8455983a9067902fe04b8095002a03243cf8943183e10c45f3803301521ef41db824712822c7c00180710ba6012c3ac80bf01db00343f6837f080e070417e830305b211ac00881a1093e04740f080cf0cbd025600a843101921e7c4a18be7183e00cc05482470006025c038809501da04e451940ed802a10c43cf894317ce307c019858b01d903be3f6840d09ea158428a86350372356a04ac0950891032600680030d320df400a80a9101a0edc3f6843304ea063c02481b923d20aa204bc07908621d6400a80a9000619bc3cf8d55128625042eb85d5183e2f9c58f824700661ef41e3833d0aca03cc04b80c8817f00540548d55000619bc06480ed017e0e02076c79f00aa250205fc79f1286307c035c63d073900ce054824713fa1ef40b18a85150218f499d8032802b005409b80030f3e250c0628565183e2504357866f0582055c40a806b02aa291a035c003002a1e7c33786af026e25040628565058208cc0a24015817e04dc00a87590d5e474c5b980030cde2c7c60180c914f9005609b80bf0f3e250c5f3856514f601ac4a688050eb21abc001866f24a603cc54787b925a2103c699843d0a6e0aec00a40bf817e))) (q (q (ReplayFast.packedGroup 6 0x32062d2410019030615b800c817f43b400640b180260f72056d0b3001902ae85a800c81432d64006409f81aa003204bc0d30019025658d800c8127004c1ec408d802607b2045c33700190216199800c81030f7c006407b84060032039c1f5001900f61be800c806f0e0c0064021801a000c01e804b00f600843488073243241d401b4073801a034c76d90b305ed008603d8003007a01cc02592e10f3e25245a180210aca01f4036926b0bfe49da03ec00d021e4f04040402180964b843cf8941163e25245a18a8f130e29345508ab92356026c1a7821b22be2cec3cb8319004101ee0068003007a01ec03e8e9703fa112a03ec00d0df21c6c1f48141019e434c7df407b8006112403c800715721e744a48b4300ef2a8455990cb23be31aa039c00d070601ca028c00d0df24044197878e807b00f41b6804b007a040403c403d80f6012c01e92e10f3e253440289491686250c5f3800300ee01446698d5513fa0edc36b829b00fa1d0401683af0816300c1068ab280fb2adc60f8c5300962a3c032cab901360192028c04b01f6175c54785d5130e2adc830809b0ae60cf420a8c5b10961f4c0d7805080ef012c970879f12862f9c001807700964b843cf894317ce307c0018007015201343de407b801a012c01e92e10f3e250c5f38c1f0006034c03d800d0ba644ec4fe83e722220bca03dc00d00f216b4069804b000616240fc8081091a3d0424290850bfe42dc97484030152308a02cca8f0baa261c5268ab700b22ae49a3823e80ef001c4fe40718006001c741406587a61caa01ec00d00e20194006823b04661d6403b800d0d3208ec0258a8f082a300c3e9803d156501de3ce8943183e012c03acc53151e2adc55c836101390196006806500e308ec1b64065801a000c00380a90476013e80a879d1286307c5f389fd009b091c55b930f0739001e225800d000e09fc7b790b30dfa016a025c00d06fe000c1ef804d0666489c7c189e9018e478c025804f0382019483a825a80cb0034032800307be0cc47ee933301a245d43928d90809f0034001804d13d2112a026c00d0006478c1b6800d0096013400191e3009e012655e8013130e293455b80490755013e006804d0006012c8f18431009d015e0ab899e809f261c55b8049157a1e7c58686e7128625244a08c1f17ce224c6be8b1f0f7a004c02b404d801a000c8f1845e80970034001807123c60dfc1ef804b03821fb4203930108d6102c21383ff009e0132038c00d00060dfc1ef843280b30164547401d86160de421f400380060074038401f949a0dec519401d803e0074001804986ca293200fc01d0006007c703403980ea2fd41bd8262803f000c1a9801d009600340e0807c803b00e400e82330862008c1b6801f14f6261c55e80130f3a20547c2894317ce3d4460f839315422adc3739015079204344998be28073003400e801f00060d4c26c805300aa48ec75186e7202a0edc774401d803e000c024801d00720cec75140398072000a024c01f0119007602480771572007c3ce89491686250463c93a3003e2a0c5438a7d003a29e203bc00300ee0d4c03d801f24ca499c943927300024be203dc00d0b4e080c0e0807b0e0619ac28b851d093218c415a8bc904f602c203dc0ad001901de024801f07e9012600f800300a600c404592650aca2c64116403186ce10fa00fc00d00060d4c00f803125c209440018031003e0124970808f00ce014c03b813280a708ec006404980064b8434c91f5007b1c9409d4031801a007c0018353007a00c470383690382012434880b31f92014c3a3874900f6158438684d71aca078424c81a3018e40a203dc00d038230ac034855d019e40a2029c6910fda014c2b0870d0f15014e006869101663b9a024c00d007a000c0188e0706d207043f6804b00f60d4c03b80528063003401e801f00060d4c34c83050fda0214024852b0f261e543a48031068614840dc812b16a1021600687ed060a1a641b485f708660adc2b08c3f270e1d240d281e080f70d941564077803e19bc3ac8a7b0f3a250c4a08be7130e01ec5598aa1156e017c0a989fb036501d6156837b06e9007e001801f00e301c40018361151d01c6006808f04764b82033c361072901661bb8a4c806728e41bc8a94803f000c00f803300ab0d9c1ba4033801a00cc00fc00d000600f400f805500b2381a030c22b158d01661b4879d128231e41004055801a007c01e87ed00060d4c70381c10096014e02692bb078211ba026c00d06d20bf4181804d09d603b49ae81e0809b12440eb401f801a00f4001810b003e0134164923b048a1e744a18949183e2f9c5a18c5301090136006801f007a0da42fb840b009d00c600682b71d4e09d48f482db09c1007e006810b009a007c0018305007a1fb41a980490f3a14ac4a18949183e2f9c5a187bd076e09d40c781b923d210bc61882db22aa024c0ee8d2f0cae475a00fc00d060a1fb4024852b0062127c00f404d801a00f4001835306d217dc219840b056e12042b08bd103c100f600687ed00060d4c01e8e070b4e0704025812501e20ffc17e847108de0adc20583a716a100f60018353007a15941b38a32807b00342d381c10bee10cc01e81a5085e0adc2b08c5d16a100f600681ff086500e61b38a2c80670da41b64029801a4c2c1a18070802b01d41628613035d) (ReplayFast.packedGroup 6 0x1e7c4a0806100ce250c60f8c5318f225245a18c91014a3554669829b07a62f9c00c80a3013a142c28392fc814b00dc2b2800500f21abc3ac801908b61e7c4a0806100ce250c60f8c5318f22f9c2ea80a3a19e090483080a51589027604d872a806f001400180370ad2027400887450fda035c187812f1b561bfc065409d810203dc213829080eb3bec0ab4063815227f400e8ab6800b00141fa8063000a08cc00c875923f2250c60f807480c70014025c45f0005012606982e7051a2b7456f91cf098500de212827d023900762eb85d50091001601b8005046600746978019011e47e46aa89431282307c5f387bd02c6474499d804985ce195c06c81cb17a5007601b85650032012421f8409003a1e7c4a08c79015d012635780370aca08cc00c87590042019c04791f91286250460f806118a6012201eca3908b22b1201bc003010200f4095804b0ad2018a019cae115ba000456f40319a5e006456f91cf0066028a002c0370dce2b744c986ef0eb208cc00c803126e62ebc20a842300f2337c002404b81d204e201bc03715d22b844cf80190466000c751809d1536006e00d8100806f00640258037011d019e3ce894118f2011a025c07901521abc119879f1286250460f8c7918a6159401b8061008e012604e80b4808f00645178459152100de054800301a204ac0a281388043001c0014019806e011c00c804b00ce0084193839501f61e7c60a804902da0ab417680ce809300640248320806f011c00c804b00420c9c0588421055a00dc0988baf064102c60258019072a008419382ed00ce03ec224831f06d610844a68805181e03aa024c019009610840108428808f0064025806700420c9c1ca80fb0f3e25244a68c151afa201402382ad05da01242008dad0a5a02c418f80eb872a1084507826c8163012c00c839500420c9c176806701f6162c05880cf872a108413940b1872a10845078c5b0882061441140498032011c156804b0042019c3cf894d100a0b7419386e90dd610840258019072a008419382ed0786000c1cc8e69204202c2023c01900a60db200cc047009603ec00c810d019e01244c38a8f06c22bf46aa83cd128625244a0894d0bae2f9c6be8c79100a1ef41db83d10ae6131c42580eb156e04ec07c8a4c81d7011c0258019021a012454783611aaa175c4c380cf079a2bf44a18be70f7a0f442b9884b099a2e4c42884c7067a2534402894118f225246be80fb01d603e669282ed1b5a14b40b38441035e0604300859081d72bf44a18be70f7a0f444a08b1f129235f460f8361126a2c2480e88312372287a024c0491565031e0098a4c812f04d40994019808e00642ff810d18b6031a00cc10d018e025c37386d7008e0064024804b01f62b1407592e115fa305407c410d812e011c024804b004203ec001805325c21e7c60a824303b603e654883b5149d031e0258a8e812f011c024804b00422a6c69e8aca808f012c02392e1018e355403c870912862f9c3de8097129235f44c38163151e293435383d10fd1031e025804900f2011c9708709012e1bbc3768987151e2acc20a8a0f20362c8c47289d0808f025c0238019006e04c411980790092012c547898715662adc8d5836115fa35544a18941183e2f9c58f82690f7a41843e98b23140a03e4284884f011a196a04bc079019d011e00c8037026201e40ba40198032012c063804680db2b1c0008ac88033031c036804b0006025c2d6810d25c235542e980190b121274056410d8b5a025c063806d009600840b292e10ba61e7c2c48943129212345f38bf70f7a0edc0a681dd049a2b8456e92011fe6294a063c0c700da05fa063c05302f101b6036804b018e011e3848a4d009200844c38ab315723bd402340cf80422af2036c0c702f60124025800325c2033c36d807d00d9033e0248021009629644cf8ae91596076455640c782f61b5c0248021000600dc092807b021a033c335849924621e740638949216e27720bdc17b0042012402588c1081105ee01080a780f20fd2024c44902f61594025802100924b843cf8a8f12862af45f387bd07a2029a024c17b009205fe62c813a82f705ec02486d70aca008402580eb25c21e844a6880508922af4377817f19a6029e0258a8f130e029a0bfca8f0f7229348d58e6882f7012c0108565279d009e04d8026809300842b28449009211242b2802102f6012c55e82330cde2a3c4c38ab706c205620bdc56502f300841fa40a781360f4c05341758042192a053d0d9014d05b601b813082cb012c9708d5482c31b5c05c83e482bb46ac5d7401380260eaa0acc0130441055e00982c6801b0cfc0064155860200320a9cc71001900d601a800c808b0114006406380c600320a8c3ad0019032e065800c829b340c0064145989a003209fc347001904f6633800c8277489c0064135826a003209cc2e3001904de1fd800c82670bdc006413184a20032096c369001904ae508800c824b28a4006412393d2003208ed02700190466145800c8227434c006410d9f060032085cc07001904061d1800c81ef07cc00640f39276003203fc07f0019031e063800c8187004c06140f19c6e0032077d219001903b61a1800c81d74c2c006408381060032074c7750019037623c800c81b3004c1b740d5a7820032069c01310d90346362800c819f37ac00640c9a3c6)) (q (ReplayFast.packedGroup 6 0x41ec6018fe50bfe1c940708f1b03110086002813d002e1e7c4a5883912822c7c00c802112de159455c8a33149a433c98e91ab22be341c0c187970632038c1a28907154100867b48017800a000c050879f002e01d40108079128231e44a48b43003205dc95785ff158d008600280030142005c2b28074802f1e7c0028003128231e400b8021157200b455981c9041d00b600280030142293421887590f3e25245fb84491eb62a84021931d069e0a4c11e4021800a007e00180a100f9005e00180a1003201f45194005800a0db400c8005002b0dd403c856500aa0c7c35c845880270d040188139013e1f22006c12f0211001600c80130f3a250c5f38005002a48241db801700060554001800500261e744a1881d002a2adc55d800d1579001600b80150032004c3ce8943183e015c002801f156e031c55e4005802e00640098003004206a40029015076e112c1c38084800b0054002800302c2051c36b8283089611740568f6e8043000c002801d8102112c13f8f6f1bfe12a458882cc802f004c3ce894317ce307c4a08233002e00749878062803b004c3ce894317ce005400b9209005a27f200bc01700320054009879d128600740478c1f00ae250463c802f0c96040c023901504320082017c003000a112c0398350805b02a4019401d8032005c0478233002a0014009879d1286307c02b866f08922adc0ac8abc802f012c009c079002e1594009401780f2005c00a85650486005c0548565046601e400a801900060e64218808309f61e744a189491282405460f8be71afa31e402b89fd0206175c06990d51d621c7400e84591d59005e2b28079002e004e00a80050cde0064703879f1286250460f8c7900ae040c01e80191c0e004c0ac401780f2000c2b286af002a006400b801b23f2023c4a189411aaa307c5f38c790bae015c3de8103008e00861e88026802f0054002866f00321e744a08c7905821b9c01e4015802e005405480210f3a40544a18c1f17ce091c4fe8163005a175454783d11576057c19e402d802a02a40278021802a02a400b8759000a19bc00c8003073200b422d879f1aaa250c4a08c1f17ce091c3de8163005e17542b2802114922a5401c8a98805f00540548017003200b422d879f12862f9c3de83b71aaa06a404280b70aca0122016c171000900861e8833d02be08ac5644015802e1d64002866f00321abc016879d128625244a58be717ee324441c802f08b625bc0108a33156e2934547906101362a840218219006e1eec3de85d5098e1334424882b018610d421c87d3002a219201bc6f1008600ec26688d3105614a4061865321c210dc3fd402f80320014016879d129620e44a0894317ce307c35780170eb219bc119808f12de008455b8a8f2356418447282eb0f2e0c5c18c8aa11a020364017402d800600143a08341002e006401681a900c200640d480030d9a288c08c820900fe13a4055402d802e01e400285650d5e1d6433780190466023c8fc89431282252c60f8be7107202d4115896f15222a8c8308415007e239417588530f2e0c5c18c8d01011a00ba00bc003073210c400b879d1286307c5f3802d015227f480a824702c6012c01b85d5156e2aec01c8a4c806f005c01680a9009d00ce60f804c805b001400b879d12821d6433780030d5e00b402f8006805b00cc00287410032005c3ce894917ee250c5f3843100061124550801f130e28cc526802d0dae1f2480a87bb029e175429e8156805b02040168a23008100ce0258017800602042188005073200cc05480370aca1e7480a8943183e2f9c12389fd02c601e42ea80d3050e011405b808b010a04e45ef87ed01020334287811d0e92005c212844d078a2632022c0a90032405400183990f3a250c60f824717ce27f40b185d501a60a5c4a08c79008a3e8c01e404980321e744a18c1f048e0114035811a808b00644f3403983ce034a01bc003010203b43f681368067000c04080050e820d0401886fd0f92037404f813900f237fc0848451025d00c61a0804514460b3409c809f023d009608e8bdf011500160028003073200dc0548d2f004a00cc01880871aaa1e7c0b189431292307c5f3881d1afa2d0c62982e70caa4cec26380d3067a129493292bf24ce01c427e8419082e2d541ad8aee8063006401c402580ce00dc69780a9000a0064024845b006201943d18d55101a32644a189490baa175c1e8802516860cf4038c09d02be2b9a024c067086200dc69780a900060e643ce90151286307c5f3881d18a627f42ea85d70091019e033807900e101d600c801f044e2ae2032c0050032116c0328a9480cf00dc00280190862381c3d189491686471c032c7a31286307c6298be71a5e02a400183991aaa4054173933b00b3058c0694037806e0fd402c8019006e10fc0028e070f3e250463c856508b2102202cc0a7006f00dc02c802100321e744a08a3309ee2aca02cc037000a0064033845b0f3e250c4a48c1f1686314c22480591aaa334c14d8a8f00ca2ada033c79d1286321c00280370892019c4a1894912962f9c5a188390f761efc36b829b000a00dc00c80d714660c3c00f8ab715722934550817d1eb6010c0ad891a80cf112421880190baa175c4c38a33003e2adc55c8a4d0f3e250c5508c1f00e9018637e80dc806f00dc2b2800500f21abc3ac801908b6) (ReplayFast.packedGroup 6 0x8127000a000c000800f1af61152001c00300020652001c0010016065c00a81491a7a001c00480030e063f74056816a8007000c00480070172051c04880ad0241002e0008127000200340058149000e300c205801e801b000c00e80068017001c040800920ea15940858123070d002600081270002003c2b281490bfe13c400080070aca0524007814b0012067c04080c9022e010c07283631382300c05b840b0049002600081270002003c00385650292006c08240078002049c000841309da003a001c001000a0a3c0028001000603f4396801509e5000e001800103be001c07f807901de112a003c003000a000407e81df01420dc2002c003000205ca001c001024e00042b2814900f2041400380051db61a4400180c10265001600081e3000a00040058009022e03d400387ed0102052c03c8565029217fc0728d2311b2238460f883b0022067c1b18043020e02dc04581dd1f4606543a0800d0025004600380ed026d002e000800b033e104c00481170aca00ac0a4400b82e2001a004c001025a078a003c001024e0004007800700161594279400780020024003800f0aca05242ff8ca300020524605813e8013000409380010826004427c8001001e03f42b2800902920ecc0ca40118002104c007800b0012065c20782d48013000400380fd0aca0524000814b027a067c04489b9022d001e0008015000e004407e8001029241ec00080f5032e001401090610e761cf400487bb0f7e0f4c00c4009800a00242eb85d5098e005a010c0010292256463b90570295005e00080170291006600080050012052401d801796461b1a00ac0010179001e0008015002207c400080fd000e140a00ac001002a004404c40158002049c0008009000a01e400881970826014c08b840f077e03f407a863b0222023c1a78cbb071e181430186c70076175c0d682b280230004093800101fa004400a819f025a045c2b281491372052a00ac0010036049a008c0110002049a008c001001e15940a485ff025a03f407a863b00dd003e0008266801300040cc4005800205ba001c09f0e3603c2000c00106da000400c80148003000400280030032023a001c00300320284703400180020044007800900321e7c4a5883912de250c5f38a8f0432008455d40018022003c00480190f3e252c41c8005000225bc0168029002e086400c879f129620e44b7894317ce009c0108aee802f1e7c4a48bf712862f9c00c800307322a645178a49151a005c54d402182be06cc4fa905e8023003c00480190f3e252c41c896f086200440108abd079a1e7c4a48d7d12862f9c00183991576388c63f872902c600ca010c01100020014007879f128231e4348802f01de41d200bc3cd1c4631fc07380588023001400080230862003c00480190f3e252c41c896f128225246be894317ce005c2b280db079a00446bd8e2318fe1ca451a8a4f1546058c86a81568023006451e80111591005e00180810d223b6c0598069013e04ca007c0170002002403c91ed000a11243cf894b107219bc4a68805128231e458f87590d222a3c018867f001e00648d58cfd18ea3f3c3928211046d003e00c8a35004210540074031803228f456491fd01ca00843e98fcf058a2192016c01900061a440168edb016606a40568069013e021200bc449086200243cf89491afa250c5f38079002e00c455e4033a1aa034a018c00307323c945598abb21aa406c6ea8e2318fe050c0b188990125005e03c800900020174002401194ae02ec5554009800a00040018011002e00240188abd0a221a4409e874105a23cac02882e10d1100c6547802780321e7c4a5883912de08640134009800a1e7c0008011002e002400c894b107225bc4a08c79008e08640188103004f435c013403180061a4437c80f3013e025a00bc019000601e400b81a9017e112a00bc35908950046002800100121e7c4a08c79002e0044017c0191566116451940118002005c00280090f3e250463c8003086200644a5883912de00440818cdf079a008c4a48c9117ee250c5f3864f003e102c1c687d30faa300c3998605149e2a8c2e4804301ce055c45b84970bae1d6c6aa401f81020ae200bc01d0005004601185110d221be43a082d11e5600d43668689101e2c1c11240098006006483a856506b202fc06a827f045206a407b8011010207147b781690225000600280190006005c0049267257e00cc2058001005e02042ff8095028201e408a844a80034b6c8fe80012299002600b879f128231e40028019000600cc018810307da000c0028031002e028400f80088063112c06a827f021e088c01880a1015a10b2019c0170f3e2534402844900662fb430286030aca2af41e68a8f0432283c0ae92db224239e2019c449002e001400180a10aca002655e8ab9130e3bd466f8baf21b2108c00486b680631c0c02d4009949a0064519879f12822c7c4a48b43263a2fec10e867d0c8a002406f8672805f01b4565402180320b2c0e983b7016e054200bc79f12922d0c010802f002e01dc55c4017805e008400b879f12922d0c0028003005a00c4094926a80632b1c9b1932a805f008400b85651d0500b603d869f02a619b438d809f0189008600b879f128231e44a188ad000a000c09e802100fa1be400c8003157228cc5478ab3219e3b4c00380030732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h42 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z3991 u100 100),Z884,Z884⟩,Z1529,Z2395⟩,⟨⟨(R u71 Z309 71),Z3569,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2627⟩,⟨⟨Z532,Z3778,Z532,Z532⟩,Z1202,(R u6 Z1915 6),Z2784⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,(R u105 Z2152 105),Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4009,Z921,Z921⟩,(R u63 (R u27 Z1552 27) 63),(R u112 Z2470 112)⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),(R (R Z4102 u42 42) u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u100 100),Z2688⟩,⟨⟨Z576,Z3824,Z576,Z576⟩,(R Z1291 u58 58),(R u70 Z1951 70),Z2804⟩,⟨⟨(R u71 Z729 71),Z3932,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),Z2252,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u52 52),Z4029,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1612 u64 64),(R u57 Z2497 57)⟩,⟨⟨(R Z443 u42 42),Z3656,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1126 7),(R Z4121 u42 42),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1795 u100 100),(R Z2724 u61 61)⟩,⟨⟨Z616,Z3858,Z616,Z616⟩,(R u27 Z1333 27),(R u71 Z1994 71),Z2833⟩,⟨⟨(R u112 Z784 112),Z3953,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1486,(R (R Z2301 u41 41) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3510,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z4050,Z1002,Z1002⟩,Z1629,Z2583⟩,⟨⟨Z478,Z3724,Z478,Z478⟩,⟨Z1168,Z4149,Z1168,Z1168⟩,(R Z1876 u5 5),Z2760⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1382 27),(R u112 Z2051 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,Z1509,(R u112 Z2358 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3995,Z894,Z894⟩,Z1533,(R u63 Z2401 63)⟩,⟨⟨(R u71 Z313 71),Z3575,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u105 (R u65 Z1681 65) 105),(R Z2643 u113 113)⟩,⟨⟨(R Z552 u44 44),Z3786,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1212,(R u6 Z1923 6),Z2788⟩,⟨⟨(R u7 Z700 7),(R Z3918 u42 42),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R Z2169 u122 122),Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4015,Z937,Z937⟩,(R (R Z1582 u91 91) u127 127),(R u112 Z2474 112)⟩,⟨⟨(R u1 Z382 1),Z3617,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),(R Z4107 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,(R Z2697 u100 100)⟩,⟨⟨Z580,Z3828,Z580,Z580⟩,(R Z1295 u58 58),(R u7 Z1965 7),(R u63 Z2808 63)⟩,⟨⟨Z739,Z3936,Z739,Z739⟩,Z1462,Z2259,Z3096⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3470,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z983,Z4035,Z983,Z983⟩,Z1616,(R u57 Z2505 57)⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,Z2730⟩,⟨⟨Z625,Z3862,Z625,Z625⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2002 71),Z2839⟩,⟨⟨(R u1 Z798 1),(R Z3957 u42 42),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2311,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u27 Z493 27),Z3742,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1176,Z4154,Z1176,Z1176⟩,Z1884,Z2765⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u121 (R u105 Z2098 105) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z860,Z3975,Z860,Z860⟩,Z1513,Z2365,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4001,Z898,Z898⟩,(R u27 Z1539 27),(R u112 Z2412 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4092,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,Z2674⟩,⟨⟨Z564,Z3792,Z564,Z564⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2793⟩,⟨⟨(R u7 Z706 7),Z3922,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1422 u91 91),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2909⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨(R Z950 u91 91),(R Z4020 u100 100),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1587,(R u112 Z2483 112)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3632,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1105,(R Z4111 u100 100),Z1105,Z1105⟩,Z1754,Z2703⟩,⟨⟨Z599,Z3832,Z599,Z599⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1974 7),(R u63 Z2814 63)⟩,⟨⟨(R Z763 u48 48),Z3943,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1478 u125 125),(R u112 Z2268 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4039,Z990,Z990⟩,Z1620,Z2548⟩,⟨⟨Z460,Z3689,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3868,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1348 27) u59 59),Z2011,(R Z2854 u127 127)⟩,⟨⟨(R u1 Z806 1),Z3961,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R Z2326 u125 125),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3524,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,Z1639,Z2607⟩,⟨⟨Z507,Z3750,Z507,Z507⟩,⟨Z1186,Z4159,Z1186,Z1186⟩,Z1895,Z2770⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u121 (R u105 Z2106 105) 121),Z2888⟩,⟨⟨Z870,Z3981,Z870,Z870⟩,Z1518,(R u112 Z2369 112),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4005,Z905,Z905⟩,(R u63 Z1544 63),(R u112 Z2464 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3598,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4097,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2680⟩,⟨⟨Z569,Z3811,Z569,Z569⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1946 70),Z2800⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u105 Z2198 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3437,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u52 52),Z4025,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1601,(R u112 Z2487 112)⟩,⟨⟨Z422,Z3651,Z422,Z422⟩,⟨(R u7 Z1118 7),(R Z4117 u42 42),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2712⟩,⟨⟨Z609,Z3839,Z609,Z609⟩,(R Z1321 u122 122),Z1979,(R u63 Z2821 63)⟩,⟨⟨(R u112 Z775 112),Z3947,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1482,Z2280,Z3178⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3501,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4044,Z998,Z998⟩,Z1625,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z471,Z3718,Z471,Z471⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,Z2754⟩,⟨⟨(R u6 Z644 6),Z3876,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1378 27),(R Z2035 u48 48),Z2859⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R (R Z2351 u42 42) u48 48),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R Z4078 u100 100),Z1041,Z1041⟩,(R u1 Z1650 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z526 u91 91),Z3763,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1194,Z4165,Z1194,Z1194⟩,(R Z1904 u69 69),Z2780⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u105 Z2145 105),Z2892⟩,⟨⟨Z876,Z3987,Z876,Z876⟩,Z1523,Z2380,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R Z3992 u100 100),Z886,Z886⟩,Z1530,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z310 71),Z3570,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2630⟩,⟨⟨Z538,Z3780,Z538,Z538⟩,Z1204,(R u6 Z1918 6),Z2785⟩,⟨⟨(R u7 Z694 7),(R Z3915 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2154,Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4010,Z925,Z925⟩,(R u63 (R u27 Z1553 27) 63),(R u112 Z2471 112)⟩,⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),(R Z4103 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u100 100),Z2691⟩,⟨⟨Z577,Z3825,Z577,Z577⟩,(R Z1292 u58 58),Z1952,Z2805⟩,⟨⟨(R u71 Z730 71),Z3933,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),Z2253,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,⟨Z978,Z4030,Z978,Z978⟩,(R Z1613 u64 64),(R u57 Z2499 57)⟩,⟨⟨(R Z446 u42 42),Z3658,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1796 u100 100),(R Z2725 u61 61)⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,(R u27 Z1334 27),(R u71 Z1997 71),Z2835⟩,⟨⟨Z786,Z3954,Z786,Z786⟩,Z1487,(R (R Z2302 u41 41) u61 61),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,(R Z4051 u100 100),Z1003,Z1003⟩,Z1630,Z2586⟩,⟨⟨(R u27 Z480 27),Z3733,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1170,Z4150,Z1170,Z1170⟩,Z1880,Z2761⟩,⟨⟨(R u6 Z653 6),Z3896,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1383 27),(R Z2060 u100 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z854,Z3972,Z854,Z854⟩,Z1510,(R u112 Z2359 112),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3996,Z895,Z895⟩,Z1534,(R Z2404 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3577,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z553 u44 44),Z3787,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1213,(R u6 Z1924 6),Z2790⟩,⟨⟨(R u7 Z701 7),Z3919,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,Z2170,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z945 u91 91),Z4016,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1583 u91 91) u127 127),(R u112 Z2476 112)⟩,⟨⟨(R Z391 u41 41),Z3619,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1100 70),(R Z4108 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R Z2698 u100 100)⟩,⟨⟨Z587,Z3829,Z587,Z587⟩,Z1306,(R u7 Z1967 7),Z2810⟩,⟨⟨Z745,Z3940,Z745,Z745⟩,Z1468,(R u112 Z2261 112),Z3098⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3472,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z984,(R Z4036 u100 100),Z984,Z984⟩,Z1617,(R u57 Z2506 57)⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1820 u44 44) u52 52),Z2736⟩,⟨⟨(R Z627 u69 69),Z3863,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2003 71),Z2844⟩,⟨⟨(R u1 Z800 1),(R Z3958 u42 42),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R u105 Z2313 105),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3519,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4056,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z496,Z3743,Z496,Z496⟩,⟨Z1178,Z4155,Z1178,Z1178⟩,Z1886,Z2766⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u121 (R u105 Z2100 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z863,Z3976,Z863,Z863⟩,Z1514,(R u112 Z2366 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),Z4002,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1540 27),(R u112 Z2413 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3591,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4093,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2675⟩,⟨⟨Z565,Z3801,Z565,Z565⟩,(R u57 Z1226 57),(R u70 Z1940 70),Z2794⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u91 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,(R Z4021 u42 42),Z951,Z951⟩,Z1589,(R u112 Z2484 112)⟩,⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,(R Z4113 u42 42),Z1110,Z1110⟩,Z1760,Z2704⟩,⟨⟨(R Z601 u5 5),Z3833,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1976 7),(R u63 Z2815 63)⟩,⟨⟨(R u112 Z769 112),Z3944,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1479 u89 89) u125 125),(R Z2273 u100 100),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3495,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4041,Z992,Z992⟩,Z1621,Z2560⟩,⟨⟨Z463,Z3690,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3873,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2017,(R Z2856 u127 127)⟩,⟨⟨(R u1 Z808 1),Z3962,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2329,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3545,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,Z1640,Z2610⟩,⟨⟨Z513,Z3754,Z513,Z513⟩,⟨Z1187,Z4160,Z1187,Z1187⟩,(R Z1900 u69 69),Z2771⟩,⟨⟨(R u70 Z674 70),Z3905,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u121 (R u105 Z2107 105) 121),Z2889⟩,⟨⟨Z872,Z3982,Z872,Z872⟩,Z1519,(R u112 Z2371 112),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z4006,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 (R u27 Z1547 27) 63),(R u112 Z2465 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3599,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4098,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2682⟩,⟨⟨Z572,Z3816,Z572,Z572⟩,Z1269,(R u70 Z1947 70),Z2801⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R u105 Z2207 105),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z974 u52 52),Z4026,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1608,(R u57 Z2490 57)⟩,⟨⟨Z424,Z3652,Z424,Z424⟩,⟨(R u7 Z1120 7),(R Z4118 u42 42),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2713⟩,⟨⟨Z610,Z3840,Z610,Z610⟩,(R u27 Z1327 27),(R u71 Z1988 71),(R u63 Z2823 63)⟩,⟨⟨Z777,Z3948,Z777,Z777⟩,Z1483,(R (R Z2297 u41 41) u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3505,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4045,Z999,Z999⟩,Z1626,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2755⟩,⟨⟨(R u6 Z647 6),Z3877,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1379 27),(R u112 Z2039 112),Z2862⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3968,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,(R (R Z2355 u42 42) u48 48),Z3301⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3564,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,(R Z4079 u42 42),Z1043,Z1043⟩,(R u1 Z1653 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3769,Z527,Z527⟩,Z1196,Z1905,Z2781⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1395,(R u105 Z2147 105),Z2895⟩,⟨⟨Z878,Z3988,Z878,Z878⟩,Z1525,Z2382,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,(R Z3993 u42 42),Z889,Z889⟩,Z1531,(R u63 Z2398 63)⟩,⟨⟨(R u71 Z311 71),Z3572,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4085,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3783,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1207,(R u6 Z1920 6),Z2786⟩,⟨⟨(R u7 Z695 7),(R Z3916 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2158,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3403,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z4011,Z928,Z928⟩,Z1562,(R u112 Z2472 112)⟩,⟨⟨(R u1 Z376 1),Z3615,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),(R Z4104 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,(R Z2694 u100 100)⟩,⟨⟨Z578,Z3826,Z578,Z578⟩,(R Z1293 u58 58),Z1958,Z2806⟩,⟨⟨(R u71 Z732 71),Z3934,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R u112 Z2255 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z162,Z3456,Z162,Z162⟩,⟨Z979,Z4032,Z979,Z979⟩,Z1614,(R u57 Z2502 57)⟩,⟨⟨(R Z447 u42 42),Z3660,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u7 Z1129 7),Z4125,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R Z2726 u61 61)⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,(R u27 Z1336 27),(R u71 Z1999 71),Z2836⟩,⟨⟨Z792,(R Z3955 u100 100),Z792,Z792⟩,Z1488,(R u105 Z2307 105),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3514,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,(R Z4052 u42 42),Z1004,Z1004⟩,Z1633,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u27 Z484 27),Z3735,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1172,Z4151,Z1172,Z1172⟩,Z1881,Z2762⟩,⟨⟨Z656,Z3897,Z656,Z656⟩,(R u27 Z1384 27),(R u121 (R u105 Z2093 105) 121),(R Z2882 u52 52)⟩,⟨⟨Z856,Z3973,Z856,Z856⟩,Z1511,Z2361,(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3997,Z896,Z896⟩,(R u27 Z1535 27),(R u112 Z2409 112)⟩,⟨⟨Z315,Z3578,Z315,Z315⟩,⟨(R u6 Z1065 6),(R Z4090 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,(R Z2645 u123 123)⟩,⟨⟨Z555,Z3789,Z555,Z555⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1925 6),Z2791⟩,⟨⟨(R u7 Z703 7),Z3920,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,Z2188,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u91 91),Z4018,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1585 u91 91) u127 127),(R u112 Z2479 112)⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),(R Z4109 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,(R Z2699 u100 100)⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,Z1307,(R u7 Z1968 7),(R u63 Z2811 63)⟩,⟨⟨Z751,Z3941,Z751,Z751⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2262 112),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3488,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,(R Z4037 u42 42),Z986,Z986⟩,Z1618,Z2511⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1822 u52 52),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3864,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2004 71),Z2845⟩,⟨⟨(R u1 Z802 1),Z3959,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u105 Z2315 105),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3521,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1031,Z4057,Z1031,Z1031⟩,Z1637,(R Z2593 u122 122)⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,⟨Z1181,Z4156,Z1181,Z1181⟩,Z1890,Z2767⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u121 (R u105 Z2102 105) 121),Z2886⟩,⟨⟨Z866,Z3979,Z866,Z866⟩,Z1516,(R u112 Z2367 112),(R u112 Z3310 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4003,Z902,Z902⟩,(R u63 (R u27 Z1541 27) 63),(R u112 Z2415 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3593,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4095,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u42 42),Z2677⟩,⟨⟨Z566,Z3803,Z566,Z566⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1941 70),Z2796⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),(R (R Z2195 u44 44) u59 59),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3434,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4022,Z952,Z952⟩,Z1590,(R u112 Z2485 112)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3635,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u7 Z1113 7),(R Z4114 u42 42),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,Z2706⟩,⟨⟨(R Z602 u5 5),Z3835,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1977 7),(R u63 Z2817 63)⟩,⟨⟨Z771,Z3945,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),Z2276,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3498,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4042,Z995,Z995⟩,Z1622,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3874,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1376 27),Z2023,(R Z2857 u127 127)⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2337,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3546,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4061,Z1037,Z1037⟩,(R u1 Z1644 1),Z2613⟩,⟨⟨(R Z521 u91 91),Z3756,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1189,Z4162,Z1189,Z1189⟩,(R Z1901 u69 69),Z2776⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u121 (R u105 Z2109 105) 121),Z2890⟩,⟨⟨Z873,Z3983,Z873,Z873⟩,Z1520,Z2372,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z913 27),Z4007,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 Z1549 63),(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3602,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4099,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2684⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,Z1274,(R u70 Z1949 70),Z2802⟩,⟨⟨(R u71 Z726 71),Z3930,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,(R Z2221 u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u52 52),Z4027,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1609 u64 64),(R u57 Z2493 57)⟩,⟨⟨Z427,Z3653,Z427,Z427⟩,⟨(R u7 Z1122 7),(R Z4119 u42 42),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R Z2721 u61 61)⟩,⟨⟨Z612,Z3841,Z612,Z612⟩,(R u27 Z1328 27),(R u71 Z1991 71),(R u63 Z2824 63)⟩,⟨⟨(R u112 Z778 112),Z3951,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1484,(R (R Z2299 u41 41) u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3508,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4046,Z1000,Z1000⟩,Z1627,Z2579⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R Z1874 u5 5),Z2758⟩,⟨⟨(R u6 Z648 6),Z3878,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1380 27),Z2040,Z2863⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,Z1506,(R u112 Z2356 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3566,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4080,Z1045,Z1045⟩,(R u1 Z1659 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z528,Z3775,Z528,Z528⟩,Z1198,(R u6 Z1912 6),Z2782⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1412,(R u105 Z2148 105),Z2896⟩,⟨⟨Z880,Z3989,Z880,Z880⟩,Z1526,Z2393,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z3994 u42 42),Z892,Z892⟩,Z1532,(R u63 Z2399 63)⟩,⟨⟨(R u71 Z312 71),Z3574,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3784,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1210,(R u6 Z1921 6),Z2787⟩,⟨⟨(R u7 Z697 7),(R Z3917 u42 42),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2161,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3410,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4012,Z931,Z931⟩,Z1563,(R u112 Z2473 112)⟩,⟨⟨(R u1 Z379 1),Z3616,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),(R Z4106 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,(R Z2696 u100 100)⟩,⟨⟨Z579,Z3827,Z579,Z579⟩,(R Z1294 u58 58),(R u7 Z1962 7),Z2807⟩,⟨⟨Z735,Z3935,Z735,Z735⟩,Z1456,(R u112 Z2256 112),Z3095⟩⟩,⟨⟨⟨Z163,Z3469,Z163,Z163⟩,⟨Z981,Z4034,Z981,Z981⟩,Z1615,(R u57 Z2503 57)⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4126,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1803,Z2729⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,(R u27 Z1339 27),(R u71 Z2000 71),Z2838⟩,⟨⟨(R u1 Z795 1),(R Z3956 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u105 Z2309 105),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3515,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4053,Z1019,Z1019⟩,Z1634,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u27 Z490 27),Z3737,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1174,Z4153,Z1174,Z1174⟩,Z1883,Z2764⟩,⟨⟨(R u70 Z661 70),Z3898,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1385 27),(R u121 (R u105 Z2096 105) 121),(R Z2883 u64 64)⟩,⟨⟨Z858,Z3974,Z858,Z858⟩,Z1512,Z2363,(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z3998,Z897,Z897⟩,(R u63 Z1538 63),(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3579,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),(R Z4091 u42 42),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z559,Z3791,Z559,Z559⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2792⟩,⟨⟨(R u7 Z704 7),Z3921,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z949 u91 91),Z4019,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1586 u91 91) u127 127),(R u112 Z2482 112)⟩,⟨⟨(R u65 Z399 65),Z3621,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),(R Z4110 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2700⟩,⟨⟨Z596,Z3831,Z596,Z596⟩,Z1309,(R u7 Z1973 7),Z2813⟩,⟨⟨(R Z761 u48 48),Z3942,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1477 u89 89) u125 125),Z2265,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3489,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z989,Z4038,Z989,Z989⟩,Z1619,Z2541⟩,⟨⟨Z459,Z3680,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,(R (R u27 Z1347 27) u59 59),Z2005,(R Z2853 u127 127)⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u105 Z2320 105),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3522,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,Z1638,Z2594⟩,⟨⟨Z504,Z3749,Z504,Z504⟩,⟨Z1184,Z4158,Z1184,Z1184⟩,Z1892,Z2768⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u121 (R u105 Z2104 105) 121),Z2887⟩,⟨⟨Z868,Z3980,Z868,Z868⟩,Z1517,(R u112 Z2368 112),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z4004,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 Z1543 63),(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3596,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1718 u42 42),Z2678⟩,⟨⟨Z568,Z3805,Z568,Z568⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1944 70),Z2797⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u91 91),(R (R Z2196 u41 41) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3436,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z4023,Z957,Z957⟩,Z1595,(R u112 Z2486 112)⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨(R u7 Z1116 7),(R Z4116 u42 42),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,Z2707⟩,⟨⟨(R Z604 u5 5),Z3837,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1978 7),(R u63 Z2820 63)⟩,⟨⟨(R u112 Z772 112),Z3946,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1481,Z2278,Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3500,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z996,Z4043,Z996,Z996⟩,Z1623,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1857,Z2753⟩,⟨⟨(R u6 Z642 6),Z3875,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1377 27),(R Z2033 u48 48),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2339,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,(R u1 Z1647 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z524 u91 91),Z3757,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1191,Z4163,Z1191,Z1191⟩,(R Z1903 u69 69),Z2777⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u105 Z2112 105),Z2891⟩,⟨⟨Z875,Z3984,Z875,Z875⟩,Z1522,Z2374,Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨(R u27 Z916 27),Z4008,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1550 63),(R u112 Z2467 112)⟩,⟨⟨Z368,Z3603,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u100 100),Z2686⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,Z1280,(R u70 Z1950 70),Z2803⟩,⟨⟨(R u71 Z727 71),Z3931,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u112 Z2250 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u52 52),Z4028,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1610 u64 64),(R u57 Z2496 57)⟩,⟨⟨Z433,Z3654,Z433,Z433⟩,⟨(R u7 Z1124 7),(R Z4120 u42 42),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u100 100),(R Z2722 u61 61)⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,(R u27 Z1330 27),(R u71 Z1993 71),Z2829⟩,⟨⟨(R u112 Z781 112),Z3952,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1485,(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3509,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1628,Z2580⟩,⟨⟨(R u27 Z477 27),Z3722,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R Z1875 u5 5),Z2759⟩,⟨⟨(R u6 Z650 6),Z3879,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1381 27),(R u112 Z2045 112),Z2869⟩,⟨⟨Z847,Z3970,Z847,Z847⟩,Z1508,(R u112 Z2357 112),Z3303⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3568,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4081,Z1048,Z1048⟩,(R Z1661 u41 41),Z2626⟩,⟨⟨Z529,Z3776,Z529,Z529⟩,Z1200,(R u6 Z1914 6),Z2783⟩,⟨⟨(R u7 Z688 7),Z3913,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,(R u105 Z2150 105),Z2897⟩,⟨⟨Z882,Z3990,Z882,Z882⟩,Z1528,(R u63 Z2394 63),Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
