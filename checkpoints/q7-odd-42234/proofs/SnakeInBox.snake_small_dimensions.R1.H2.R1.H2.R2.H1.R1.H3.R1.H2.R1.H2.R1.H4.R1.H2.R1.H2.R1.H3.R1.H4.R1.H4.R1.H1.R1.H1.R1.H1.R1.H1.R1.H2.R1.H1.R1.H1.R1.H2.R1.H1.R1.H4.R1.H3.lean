import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2472094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 15435874311) (lf 55528894275619) (lf 55528894275619)) (lf 4228325409) (lf 53332690051105)) (node (node (lf 385031) (lf 3457325) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 12080185396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 14698504347) (lf 2039929))) (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 12482723857) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 9445746397716005126304)) (node (node (lf 139273) (lf 3506491) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 128655343566906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436448837) (lf 1925227)) (node (node (lf 18143619751945) (lf 3539297) (lf 18143619751945) (lf 18143619751945)) (lf 31339638579237) (lf 51132995510293) (lf 7449960551)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 68725987057693) (lf 2072811))) (node (node (node (lf 1237127) (lf 3424537) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 3422773267) (lf 3227973) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 126458065109076) (lf 11879686309) (lf 11879686309)) (lf 1695823) (lf 62129722712165)) (node (node (lf 7969822190145161576596) (lf 3391851) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 6376022087) (lf 1076488969238724782)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 123709890928797) (lf 17249050845))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 131951596797976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217785703672605851654) (lf 1892455)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 120407194820755) (lf 3506545) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 136354476007576) (lf 141303419363505)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 1135011022429847708) (lf 6510338079) (lf 141304224751841)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969646010416) (lf 12986944728738600452128)) (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175328519692063694914) (lf 132506789404841)) (node (node (lf 10256524826167014998022) (lf 3178845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132503030849705) (lf 696403) (lf 8855504637150434525356)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 53332555817037) (lf 25233924152))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 14227767313) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55530236715075) (lf 7181475939)) (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 14227767368) (lf 4094009387) (lf 4094009387)) (lf 7315497029) (lf 59930565173323)) (node (node (lf 10330428900450345598984) (lf 3391845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 29140480991253) (lf 12544200348022960848916) (lf 7449960495)) (node (node (lf 86441664369572614550798358) (lf 11274616837) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 105181121531399715726983196) (lf 1925307))) (node (node (node (lf 79790579942186610048679940) (lf 3162395) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745419427) (lf 16912449553) (lf 11745419427) (lf 11745419427)) (lf 1026932878448541828) (lf 1603336999258325028)) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 5302214727) (lf 68726792478821)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 188022797254726) (lf 62129856716849)) (node (node (lf 2214830105) (lf 15435874309) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 139103053717661) (lf 16980353213))) (node (node (node (lf 1417361) (lf 3309863) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145800) (lf 102265856147496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 44535120453701) (lf 1612345298024710182)) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 1712209) (lf 132507057873125)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 51133398278171) (lf 141303419314353)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 516155) (lf 6376087631) (lf 141304157634784)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 16912449543) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1441184869865881632) (lf 141302345490649)) (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (lf 1080961229026295952) (lf 745555) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 3539325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064422427) (lf 68725718605909) (lf 141303956185273))) (node (node (node (lf 1220741) (lf 3195157) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 15033171985) (lf 25841275035683) (lf 25841275035683)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 15435874376) (lf 7315267629) (lf 7315267629)) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 119307280507029) (lf 3539301) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782356) (lf 119311307415701) (lf 132507192090855)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 123709890977997) (lf 68726792364093))) (node (node (node (lf 756683911430455428) (lf 3490077) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 130307766132901)) (node (node (lf 15944596496403) (lf 3490121) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (lf 7449731143) (lf 68726792478765)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 12819161239) (lf 1540282755110715414) (lf 13577312605488510795824)) (node (node (lf 87046200935750735069642768) (lf 16107044869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 9298167940976408625308) (lf 7449862207))) (node (node (node (lf 1679493) (lf 3457321) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (lf 12101424440460528091144) (lf 131407277777063)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 131956831289446) (lf 16040452263) (lf 16040452263)) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 12765570287955625000986) (lf 8892402629997261095088)) (node (node (lf 6644129827) (lf 589831) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 123710025195727) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 141302345441441)) (node (node (lf 1695903) (lf 3522869) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 5436448843) (lf 1080992019110461608)) (node (node (lf 13745439023113) (lf 3440993) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 6107586579) (lf 62129856897103)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 32439015923739) (lf 53332555767885) (lf 140754200363192))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 10846892702916925472774) (lf 15435874321) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97926090784102505085681668) (lf 106993846205060452603936802)) (node (node (lf 5570207763) (lf 3457347) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 16912449608) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 119309428007061) (lf 3457383) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447589) (lf 120960776315028) (lf 131407411994799)) (node (node (lf 12819095703) (lf 14227767301) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 237573) (lf 3277089) (lf 237573) (lf 237573)) (node (lf 31339370061863) (lf 123155503644696) (lf 31339370061863) (lf 31339370061863)) (lf 56630151028807) (lf 129757943210148)) (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 120407194837147) (lf 3408241) (lf 120407194837147) (lf 120407194837147)) (lf 12349390998) (lf 136904298930329) (lf 141303419363565)) (node (node (lf 123705863938201) (lf 16912449541) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971869) (lf 6510338127) (lf 7382745150))) (node (node (node (lf 918828892453732484) (lf 3195179) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 1477224663142137864) (lf 130857454854310)) (node (node (lf 117110136348821) (lf 3473751) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 136355146301546) (lf 3288719401) (lf 3288719401)) (lf 101553310987325458780586000) (lf 132507057823949)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 14967087323) (lf 811091)) (node (node (lf 93469629776035) (lf 14630469639) (lf 93469629776035) (lf 93469629776035)) (lf 4228358201) (lf 123160269275294) (lf 3260675))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 53332555735073)) (node (node (lf 647175) (lf 3522861) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 1677910035) (lf 3440987) (lf 1677910035) (lf 1677910035)) (lf 7583703085) (lf 1008921229322190992) (lf 139104127590573)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 999920078253801626) (lf 3080313))) (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 12483436602) (lf 125906229502117) (lf 125906229502117)) (lf 111063963566275) (lf 9445746397715736690848)) (node (node (lf 270353) (lf 3522875) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 6241787981) (lf 61030211084387)) (node (node (lf 31338296188949) (lf 3228003) (lf 31338296188949) (lf 31338296188949)) (lf 31339638579221) (lf 1531274456545771588) (lf 61030076833871)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 68725718556749) (lf 2072795))) (node (node (node (lf 1368199) (lf 3473689) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 16107315312) (lf 11745435815) (lf 11745435815)) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 128657088397396) (lf 12685025453) (lf 12685025453)) (lf 5436465223) (lf 68727060930667)) (node (node (lf 7969822186296669536392) (lf 3441003) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 6376022039) (lf 1974385)) (node (node (lf 2214846489) (lf 15033475168) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 139103322218701) (lf 17249050813))) (node (node (node (lf 630829) (lf 3309861) (lf 630829) (lf 630829)) (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 127007486173379) (lf 61029808365639)) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 138553498501216) (lf 11879702695) (lf 11879702695)) (lf 16040714439) (lf 110016824881924623630434348)) (node (node (lf 837756402579759250) (lf 3539313) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 1794139) (lf 141303419347177)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 1135011022027194524) (lf 6376087631) (lf 141304224686305)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010400) (lf 1585320401457250336)) (node (node (lf 1302673) (lf 3195187) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 3195229) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 68725987057755) (lf 25233924152))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 14228267092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 6778806339)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 14630469704) (lf 7315234859) (lf 7315234859)) (lf 7315628109) (lf 59930565173291)) (node (node (lf 10330428900450345582600) (lf 3424613) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339638464533) (lf 1531274456545656852) (lf 7449927759)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 105181121531399715726917660) (lf 1794235))) (node (node (node (lf 79791760533807327459983364) (lf 3195163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 1026937276495052932) (lf 13134568224772871192612)) (node (node (lf 10403111059) (lf 3408201) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 123159932829786) (lf 15906349229) (lf 15906349229)) (lf 6375989323) (lf 59930565189709)) (node (node (lf 50029725442067) (lf 3342701) (lf 50029725442067) (lf 50029725442067)) (lf 12819308711) (lf 188022797254678) (lf 62129722499121)) (node (node (lf 53328528777241) (lf 15436128358) (lf 53328528777241) (lf 53328528777241)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 141304224653533))) (node (node (node (lf 1679505) (lf 3375401) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218129416) (lf 11274879016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 40136939708425) (lf 1612349146650951718)) (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 53331750412361) (lf 139104396091627)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 52232909905995) (lf 132506789224625)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 516143) (lf 6376087583) (lf 141304157569248)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 123709890961617)) (node (node (lf 1433735) (lf 3424565) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1053962173398221003) (lf 136905372803241)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959857203) (lf 680003) (lf 62129856929895)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 51133398294557) (lf 141303956054201))) (node (node (node (lf 1351813) (lf 3227925) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 15704342600) (lf 4094009381) (lf 4094009381)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 119307817394327) (lf 3359079) (lf 119307817394327) (lf 119307817394327)) (lf 11363446580124630417428) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 139103322218715) (lf 208915598770268))) (node (node (node (lf 237585) (lf 3522847) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 10201137176) (lf 1384489) (lf 1384489)) (lf 4899528771) (lf 128108474179749)) (node (node (lf 29138736029715) (lf 3539273) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954029718) (lf 136904298930389) (lf 1657386792661942320)) (node (node (lf 88521357631641) (lf 16107217008) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021037) (lf 1826911) (lf 901214))) (node (node (node (lf 1417373) (lf 3506473) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 125355600674856) (lf 128104447402149) (lf 128104447402149)) (lf 12101424440460528091144) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 2214830101) (lf 3375481) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 12765570287955624935450) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 1105992) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 123710025195679) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 97322144410151951708749891) (lf 9445746397716005191888)) (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167996997) (lf 1117020816129425576)) (node (node (lf 31337759301653) (lf 3473761) (lf 31337759301653) (lf 31337759301653)) (lf 3959840787) (lf 1744981) (lf 62129856897071)) (node (node (lf 6375612447) (lf 1106053) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 68725987057749) (lf 140754200232120))) (node (node (node (lf 319495) (lf 3277079) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 15436226662) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 1812127763) (lf 3490115) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 14832738501) (lf 16040960235)) (node (node (lf 119309428072601) (lf 3506535) (lf 119309428072601) (lf 119309428072601)) (lf 103916265447573) (lf 118761551593620) (lf 1080995317913796814)) (node (node (lf 14966579351) (lf 14228168788) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 121510733455517) (lf 1711436585126035516))) (node (node (node (lf 368645) (lf 3326241) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 125354526933016) (lf 26940786663433) (lf 26940786663433)) (lf 6912811079) (lf 127558718357668)) (node (node (lf 29139004497941) (lf 3293515) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (lf 104465954029718) (lf 136354476007636) (lf 132507192107217)) (node (node (lf 725166411895472272) (lf 16912523388) (lf 725166411895472272) (lf 725166411895472272)) (lf 851282596235411612) (lf 794719) (lf 7382745150))) (node (node (node (lf 253969) (lf 3244331) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 138554169589866) (lf 62125695688745) (lf 62125695688745)) (lf 101553901283135817486237712) (lf 132507057823917)) (node (node (lf 6241361941) (lf 3473785) (lf 6241361941) (lf 6241361941)) (lf 12416524441) (lf 14832853147) (lf 811059)) (node (node (lf 1351717) (lf 14630838362) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 122610177917086) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 1585320401457348688)) (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12175328513094859710530) (lf 128108608659625)) (node (node (lf 2080579607) (lf 3490139) (lf 2080579607) (lf 2080579607)) (lf 7583703081) (lf 1080978823360118928) (lf 9298240007368016167116)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 1810525) (lf 25233924152))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 589841) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 9445746396616225063072)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 7315529805) (lf 61030211084363)) (node (node (lf 10330428900450345598996) (lf 3342691) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661834789) (lf 1531274456545771540) (lf 61030076833839)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 12819341499) (lf 68725718556701) (lf 2072763))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 1603340847750594628)) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (lf 6376005711) (lf 62129722712141)) (node (node (lf 7969822190145161576584) (lf 3457387) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 5570617367) (lf 62129856946257)) (node (node (lf 53328528793625) (lf 15301640197) (lf 53328528793625) (lf 53328528793625)) (lf 8389107741) (lf 139103322218653) (lf 16980484317))) (node (node (node (lf 9887797121271134814212) (lf 3211559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 138548666662936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 113263053914246) (lf 1612349146651181126)) (node (node (lf 83418980732527781374738436) (lf 3342673) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 16040845519) (lf 110016824868412175078228012)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 52233044189259) (lf 132507057856721)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 778331) (lf 141303956250849)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 1585320401323032608)) (node (node (lf 1433745) (lf 3277107) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 10268893331) (lf 3244381) (lf 10268893331) (lf 10268893331)) (lf 797232803100295312) (lf 5704933443) (lf 9298226494919463764140)) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 53332555816989) (lf 25233924152))) (node (node (node (lf 565253) (lf 3490067) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 15033172040) (lf 3288703013) (lf 3288703013)) (lf 100344827939109294114947140) (lf 59930564976683)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (lf 93089501971846011145191444) (lf 121510599237829) (lf 7449927727)) (node (node (lf 10805829783) (lf 12080021509) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 105181121531399715324264476) (lf 138554170359994))) (node (node (node (lf 79791760605864921497911300) (lf 3244315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503515811) (lf 92369177608216) (lf 15503515811) (lf 15503515811)) (lf 8412670172895966150788) (lf 1603340847750348836)) (node (node (lf 84672462880915) (lf 3424585) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449731147) (lf 59930565189677)) (node (node (lf 50031738724379) (lf 3162479) (lf 50031738724379) (lf 50031738724379)) (lf 12819308695) (lf 188021991850006) (lf 1657386792662171728)) (node (node (lf 6509830173) (lf 15704342533) (lf 6509830173) (lf 6509830173)) (lf 103916399665325) (lf 9298167940976811278492) (lf 141304224653501))) (node (node (node (lf 1286277) (lf 3408169) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 44535120437257) (lf 13208364209366475784230)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 62127843434569) (lf 132507057873101)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 52232909905947) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 12482723847) (lf 3422871587) (lf 3422871587)) (lf 516127) (lf 778319) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 141302345474265)) (node (node (lf 1695879) (lf 3473717) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 12482838586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1053962173263995074) (lf 1117024664621465828)) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 679955) (lf 7584211051)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 68725718605901) (lf 136904835801273))) (node (node (node (lf 1613957) (lf 3277077) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 15301640209) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 1812111379) (lf 3359043) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 16107044936) (lf 7315234853) (lf 7315234853)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 101715631349909) (lf 3408231) (lf 101715631349909) (lf 101715631349909)) (lf 11363464594523139899412) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 12819095707) (lf 589829) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 123709890977949) (lf 208915598770236))) (node (node (node (lf 368657) (lf 3178785) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 56629748359235) (lf 130307497435301)) (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752191654) (lf 123709622493337) (lf 1657386792527724592)) (node (node (lf 123705863954589) (lf 16643981317) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 6510338139) (lf 901182))) (node (node (node (lf 1679517) (lf 3522857) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 126455112319016) (lf 128104984289447) (lf 128104984289447)) (lf 1477220814650114056) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 138553901154406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 4093911069) (lf 3408249) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 12765561280206010400794) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 14227767303) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 123160269373646) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 8302034753247350751392)) (node (node (lf 927837191354318982) (lf 3391803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6241755211) (lf 1117024664621465768)) (node (node (lf 18143619768329) (lf 3490145) (lf 18143619768329) (lf 18143619768329)) (lf 11289668610479358230546) (lf 51132995624981) (lf 7584211023)) (node (node (lf 2080595991) (lf 139269) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 53332555767837) (lf 136904768684216))) (node (node (node (lf 581639) (lf 3375385) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 15704342545) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 97926681115943859833552900) (lf 59930162520133)) (node (node (lf 3422740499) (lf 3178821) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 123159530176596) (lf 11611234469) (lf 11611234469)) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 3539303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 120960574849172) (lf 1080995317913796782)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 123709890928845) (lf 1711436585126035516))) (node (node (node (lf 630789) (lf 3178789) (lf 630789) (lf 630789)) (node (lf 31339370061861) (lf 126454038577176) (lf 31339370061861) (lf 31339370061861)) (lf 6912794691) (lf 129757741613220)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (lf 12752044182) (lf 123159866671256) (lf 132507192074449)) (node (node (lf 1008894837821505680) (lf 1187847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1135011022429913260) (lf 6510338079) (lf 7382745150))) (node (node (node (lf 385041) (lf 3260715) (lf 385041) (lf 385041)) (node (lf 128104447385737) (lf 138549740404776) (lf 128104447385737) (lf 128104447385737)) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 7822122132367603810436) (lf 3539287) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703087) (lf 136355548954736) (lf 7583703087) (lf 7583703087)) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 6241624093) (lf 3506553) (lf 6241624093) (lf 6241624093)) (lf 16711622825) (lf 14967070923) (lf 679987)) (node (node (lf 29139809902627) (lf 15033171975) (lf 29139809902627) (lf 29139809902627)) (lf 4228358177) (lf 1843297) (lf 3293443))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 11806195463340117327904) (lf 1585320401457348640)) (node (node (lf 647199) (lf 3211569) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 123157382692916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12175328519692063703115) (lf 136905372803303)) (node (node (lf 2080563219) (lf 3539291) (lf 2080563219) (lf 2080563219)) (lf 91882494582086001678942224) (lf 1080987069898653840) (lf 9298240007368016167084)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 53332555817045) (lf 25233924152))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 1187912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 6913040483)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 6241755205) (lf 61030211084331)) (node (node (lf 10330428896601853558792) (lf 3375461) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834773) (lf 1531270608053633044) (lf 7449960527)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 1925339))) (node (node (node (lf 40134926082057) (lf 3522841) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 16644186232) (lf 15503532199) (lf 15503532199)) (lf 954875284410613892) (lf 1603340847750594596)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 7449747535) (lf 62129722712109)) (node (node (lf 7969822190145161560200) (lf 3195245) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 6375923735) (lf 62129856946225)) (node (node (lf 6509830175) (lf 15301910628) (lf 6509830175) (lf 6509830175)) (lf 68723570810925) (lf 139103053717709) (lf 16980484285))) (node (node (node (lf 1286289) (lf 3227943) (lf 1286289) (lf 1286289)) (node (lf 10920724715757726105608) (lf 98967321215016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 126457193447558) (lf 1612349146651181094)) (node (node (lf 83418980840616371454885892) (lf 3375445) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 8781650092566125297862) (lf 110016824881924623227781164)) (node (node (lf 981886983818403986) (lf 3391859) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 52233044189211) (lf 141303419314385)) (node (node (lf 3422855203) (lf 11275395112) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 6376087583) (lf 141304157634800)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 16644104312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969377509408) (lf 123710025179345)) (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (lf 1080961229026328720) (lf 5704933395) (lf 9298240007367613317292)) (node (node (lf 14832607389) (lf 3506557) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 51133398294605) (lf 141303956185305))) (node (node (node (lf 1122437) (lf 3178773) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 7181492323)) (node (node (lf 1712273) (lf 3473729) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 15301640264) (lf 4094042157) (lf 4094042157)) (lf 14027432139) (lf 61030076801099)) (node (node (lf 101715094462613) (lf 3506533) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782372) (lf 121510599237781) (lf 110620845065368920025317422)) (node (node (lf 12819112095) (lf 12080685108) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 123709890978005) (lf 2072701))) (node (node (node (lf 684626317392527492) (lf 3277083) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503581351) (lf 98966247473176) (lf 15503581351) (lf 15503581351)) (lf 1026937276964839556) (lf 130307766132933)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (lf 6375989319) (lf 68726792478797)) (node (node (lf 50031738740763) (lf 3211631) (lf 50031738740763) (lf 50031738740763)) (lf 12416508055) (lf 188022797156374) (lf 1657386792662171696)) (node (node (lf 6509830169) (lf 15704563818) (lf 6509830169) (lf 6509830169)) (lf 103916399665309) (lf 9298154428528259072156) (lf 1153060608667254972))) (node (node (node (lf 1417349) (lf 3424553) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 1477224663142154308) (lf 131407277777095)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 4093878299) (lf 3539315) (lf 4093878299) (lf 4093878299)) (lf 8120639529) (lf 12765570287955625001034) (lf 9445818464107210014896)) (node (node (lf 3422904355) (lf 12483354682) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 778271) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 141302345474209)) (node (node (lf 1433759) (lf 3506485) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318601250) (lf 116560715481146) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 18143619768341) (lf 3408225) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 6107586627) (lf 7584211047)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 34638576050203) (lf 68725718605853) (lf 140754200363224))) (node (node (node (lf 73735) (lf 3211543) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 15302008932) (lf 56628003266595) (lf 56628003266595)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 3422724115) (lf 3391811) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 16643981384) (lf 7315365933) (lf 7315365933)) (lf 14832771277) (lf 13355929156955920744490)) (node (node (lf 119307280490633) (lf 3424615) (lf 119307280490633) (lf 119307280490633)) (lf 11363464596172608667668) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 14966579355) (lf 1089608) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 121510733455565) (lf 208915598639164))) (node (node (node (lf 630801) (lf 3211553) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (lf 5302198343) (lf 129757943210180)) (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 14027448519) (lf 62129722662957)) (node (node (lf 87421711769747) (lf 3375473) (lf 87421711769747) (lf 87421711769747)) (lf 12752191638) (lf 136903762026649) (lf 132507192107241)) (node (node (lf 123705863954585) (lf 16644087928) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 6510338139) (lf 770110))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 1477224663142154248) (lf 130857454854342)) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 6241394717) (lf 3424633) (lf 6241394717) (lf 6241394717)) (lf 12416622745) (lf 12765570287405265141786) (lf 9445818463007429755056)) (node (node (lf 11476983971) (lf 14228185172) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 123160269373598) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 9445746397716005191840)) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 126456320278586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7315497035) (lf 1117024664621449384)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (lf 1482805) (lf 46734814781461) (lf 7584210991)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 68725987057741) (lf 1153058409375531192))) (node (node (node (lf 1122439) (lf 3408153) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 15704662122) (lf 11342766243) (lf 11342766243)) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 125358553464916) (lf 12684992683) (lf 12684992683)) (lf 15906611405) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 3359083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 990910679573102740) (lf 1080995317913600174)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 139103322218709) (lf 17249050861))) (node (node (node (lf 368669) (lf 3195173) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (lf 6912860231) (lf 1062977070777794724)) (node (node (lf 46732801155093) (lf 3457357) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 16040714443) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 136354006204568) (lf 141303419363537)) (node (node (lf 1008894837821472912) (lf 1187975) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1135011022429913244) (lf 6510338127) (lf 141304224751857))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 138554572243056) (lf 3288703017) (lf 3288703017)) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622809) (lf 14967070875) (lf 203416228479026)) (node (node (lf 55528088969251) (lf 15301640199) (lf 55528088969251) (lf 55528088969251)) (lf 4228325425) (lf 53332690051153) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2472094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25d44bd8803100e2244438833704c226b44d4837506ad150e2a181cf138208ec08f819d020200ac0148be113aa2fa44ec8b8717e226b45f283c1066d2e1e4e087e513a22fac5c389ac97fb17943eb4beb805600a41e0833711222fac4494b878fca274402c899d000226545b68bf9076226c40a98b87109613043f9882301122fee38f87d497f31f944e8802b004e2fd44d48267060a2fde4388409100e22ba5fac247174627225f9c02d00522f9a5f5c803100a22ac4c587d508121d1c3da4be9820200ac0148be917e62fac4d64bf38fc22fc6016802b0052009c5b683790f36154c4dc89b50a12149c474880310da232c1338bef88ea26a422d824713912fb622280788a87040408f823b039e27040ce805d00b22674016802b005226545f089d517c626b45f689d907820cdc4488893112e200c40288091156262c47787d50fae10243db85430bda179416a85270112169c410898112112fb60808be3135a00ac0148be917d70cdc1d587a513612fa63f08be5805a00a444b880911de2f944d4837d0f36154c4dc8be78a12149a5f2c891100621b4015802704cd2f8e1bc835697c3073c08f819d00ba0164016802900021e1c4ba880311d2261c3eb85430bca149c4de815510921fbc3d587a3121226c44ec85a717bf0ec43db4bdd900e21c25edc77f111e264c4b24bd9887e14d2381c70300f12f5e2cd852a97ab1cac5e9c5df0fa52f462e987d2979f1edc5e6c975179726244c34bc786f22f1a5e4c72d0fb92f1e5d1879a978b175c3eb4bbf935200ac0138b7196e2099a5becb7d10e12d9e2e987d6865b1c4433c423b8202067408f832d135208bc11d89d506fa0d6211dc23b135208bc02c8003000226541f282dd047221943f9884b02a60e541c78b67135a0d4e1ba8352847726a41178059000600044ca8bbf178a08ec43287f31776212c4d6831302a52f165df877d0f1225cc406893311e61dec3fb8059133a00044ca8bbb135a0c4c0a9884b0fe61f54411872d011122664058898977f2efc5dd89ac978723a44018bc192ea1e1a5dfc02b00522ef63c48975131222441994bbb86ea0d625dcc80911dd2ede3248bb58a4e2ece496895f11d92ec64778baf923e225a5d6c8cb175726244744ba987061e725d3c649174b2cbc44a4ba38fca2e7a5d0c62f0e4219925cfc9d1173b1c5c3ea4b9b8da627125ccc665172f2d6c4b94b95967a1e225c9c97712f2256a5c8c58b0f6d2e3e22c8664971b189c3244b8b919e2df64af897a96f70fa42044b6f8aa61e5a433c99d00062654044823d104a0e464b88866865b0e44117811f033a040402c899d0056009c000899516de2754196826b10da200c4488b7b1362054c5be884b06ba13043f983e51046022416f87d496f72db45c089ac865b08bc20182d116da26b402c899d000226545bd808910461fcc4258153062610141968b8987362e16406889a96f713045be8b7b13612df65c3835c96f710142018b6d135a0c4c196899316f92dbe08f802b004e2dec08f819d00b226740018001132a0b445c289b102a6212c3f9882310ca1e34044823d12e620344798b6f0f5626f25c3c99f132e0fd41f9809c970b0b441c8811f033a01744ce802d004e26545c2808910421fbc470878d12f6201c46781cf060a13f423c89b4970b06745c28403080a1e344b9880d113623cc499839b0ef61df43fb4b8585a201640018001132a08f443287f310961e340aa89730a22178c40688f31707152426887d297030c4c5bfc02b00520cca5bec89b080a0e6a5bdc26b16e32dc44384b7988ea2dde3fd887296eb1a0c3cb4b738e3a1f525b1c4750ff7202446847f788be1524269866487331c443ee43978e221f521c8c19d05ae2d8c1c88399072e08bc08f810100b601644ce8003000226543fd81550a221fdc196880d11e625945b7808910461fcc43c82950c5e1dfa5b7c5110bc6117c2a4432d805600a44478973065a2dbc4d647f785ae26740018995047a219c3fb88250112178c3eb4b71900e25ec3c44b6992e61e225b3c02b00520cb45b2c78916772cec448487d805a009c5b347fb85ae08bc08f810100b6267400189951096213c3f987fb1046219443e8089052a2da44d68b65126620344b98b6f96da1e344ea4b6d86f20d625b5c7e50f2d2da608f802d005600a4013832d1122200c46589b516cf11d4261847896cb000c4ca823d08be18bc391866496c7016c02c80030002054c149884f16c3254443e4b5f86260edc1974b5d911e2d6e4c9893296b310d43244b578c4e191a5aac6d90db601925a9c50b0efd2d4632d8659097a1bec03c4b4f8cb6196425e84469687138c5a14b4d8c521b043594b4b84821a2c33e4b498c521b243584b47930a2d164c9893e96870bcc04e4b418c521ae259fc933132621aa59ec929167726244ba4b3994b2037c5434b3792be24e2587cb0f001d2cd60678524966707ec32e4b31885e1912597c80712592cae59588f2965b200c4748524965720344734b29801e082458c4b2780ca074440b898310ad2c964118b2380ca1fcc40b4b218e26199a58fc7ef01b22c763f6800e9637003c58cc0650fda260440a4b179266199258ac6d316270f043da4b11886a2ab2587c0890fe2260c4114b0d90460222585c7b3161320144c54b0792ca264c4b94b05848e19f2581c0f70a75) (q (ReplayFast.packedGroup 6 0x182a5f2c3c11851265e4d6886713aa0d7c625878f00022694080899f132e00ac013802517c62db41178c1713a22f944d4830504ca21b440188e900a2050c07b8c3e982f1a4c60b4c59988219a260bc78f00022694080899f132e00943f28051028a050c0c381af03b9219e4ea8867000226941bf802d004e1e643cd8bef8ab22fac4da89c111d223b44018807119624b460b847897d7155c61f486793aa219c4d6810118d62fbc4e087e10fca27644e88c6f17d530ce4c587b297df219c4d68001134a00ac0148bef0aae26e44da8bf318b230cc477880313b2202448b87df112e274419b84f7188a176c1fe860a97df31ac43389ad0f3a318c3ef8bef13a131ce1f48be897df0404015802706ae0d641f2822f17462fba631c5fd18e53166016802b0052318a619c3c10b36316260bcc33182d31ce015802913b21fac1e08c33174a0cda62cc02b00523162635c00106fe269247bc97911ed2cfe3348b3f04cd314e595854897c3264c479499d89ee23ac615860490cf219c00089a5070a04046348be9138215643cd486798960404015802718d226743f087e510ce27444d4830517c209aa625c001134a0e140808c690f3a31162ac899c98870c141354c4196b6249a619c6870d1a307e60f89c897471a2c5ce89c890cf1a2c34989c917461faa000c86713aa0dc40004c1f982227125dfc2210d1e1962468c62f1137116c332400190ce275401580290f0e25d4401889111a2219c4ea878712ea200c4c38973101a226c0008101135a2efc1f287d70faa17944de87a30f561e9c4ec89b1139a0ec43da86a7073d2fd6110868f0dd219625ebc4c5183d2efe1ae8357045e0dd45df482b805a00a45eb48018112200441548678202219c5fa8c4a97ff30045f14bf9876e0e725facbf506c626b25facbe316da0f941b689a9048e27246008ba313812fc62ed8c3497cb00b4013868b18852f1e49989931191219e0808105178e2f944334bef9352099c5f0cbe113692f96015802917ca073c4e0855313722fc44d68bf311de202444b88d1866e0f044684be58052009c0958843100e21c44678bef135a30cc63988d18756314a433c867039e27040e08c25135a00b40158029004e1e6c3cb837d136a26a45f2826b10da21cc4018809112223a4468833708f20f0427489d90c4a16142df852b13712f960158029080a0c1419b89d1112a1a1c3468807139227144968c1097c300b40138873101223443eb854708e9219e01380290256210c40388cf10e200b4015879b06fa26d44d4887d08ea099c13582f908b6219a5e3c02b004e2f944e087e10fca27644e88c4117c226b45f18b6d06f22f1c1f2822f0aa626e45fc8bf30752101447488ed0682200c403886d125a09845ff89a897c300ac014802707820cdc5f5889107ca100c401886d06ae0d741be822f17c12f1e3f289d10fc22764016802b004e2f8c5b683790f3a0f941178bf51352099c5e3886d1392200c3418929188931063f089d90052009c095883f1082210c4018805100e23a4456887118e626b46208c6a98e70f046194be597ca1e4c638cc0106ad2f960e78be498df0f941ab4c6d90d6099a5f2c027005204ac421880710e221044028919115a00ac63589ad18660f044ec87df13a2176c3eb860b0fa60f941f583fb09de1c5c1ab886717c931ae015802717c62db41bc83e5045e1e7420583a904ce0d0413989a898d30f945f14c2d985a14aa633c8e91312245a632cc2b1199318e44888e906661df42934c6186f21e7262fc6f900f121d6405887498bb1ba43b84c5b8e561f4a437c97910dd316619b8c5798aa1eda60ecbb516b1047e2ef87da8003047c00089d506e23072608c02d00562e321c7c6fd1821000608f810100020f945f1838f135931565848892871f0d8c619838f0782314e4d887a513b1312e1af802d004e0d8c1b689ad13522db41238799188727244da8c4b08b62d8e5b1893a9853166c6148bf2973f2c2447540018202067408f800118862e7a628c45b189f1c5c626c6270cc9312e11782470d2227244da89c51893116c623c6270cd12e7e1af836306da26b44d48b6d048e1e644e48693173d31164e286d30c99310e000836306da26b44d48b6d048e27243eb8ba30bb62702620c553187f2fcc4dc4c3d8c4e1c5c3334c3b848e19e25f7c02d0056009c5b6822f04ce2fbc4da4001804e00a40958841100a22b40004bf196da08bc5f8499d97d22702000c40f00b2267400089950fae1f542f685e505aa301261ccc1310d930de39687d4983b00a40138c1c986b1c5c3e94c33805600a4013812b066e30c660c883e985f0bbc04e4c2d91d61834615c805123130a647787b71012263a613c6870f2d30961bc879a984730644554c218bbe182c60fc4c70fa530760958c1b908a20244be8786983326244484c1789ee274260ac8cb182726244944c118dfe01e2607c91f108919b6390866c981b1e14605c80512ed21264c08848981325dc4bc88ac980f1f5c26987d4980b02240aa88231807260c4254c0187ca2fa25ffc02b048e08844e489c50da62d5a5f4c5db0fad2e1e2f2854387ca1f5a11dc71d0fa5047e11d811f0202150c20183fd170d2f961be8be184c226a25c3c3e5005600a40138b870f0e27545f189ad066e2244401886d04c226a41be8356970f0f940158029004e) (ReplayFast.packedGroup 6 0x287c0348067199a340c50b813106820d5c23583e09a07286c66680cf011a022c1b6887102020fdc1ab4cfd86da04ac12f8406999b07ec1a24b198fda291c58c8cbb86f2287a625c645164321146714b19840e0df450d4b098d821c543a684f7144d233e05680a904fe0a2411786930d16290c5908a3a908b2c24495480986f20d023f9c4f70e991fc627b87548fdf02b40548cba8fdb312c06bca3f12ce261c06b8a1b199a291c3f887ef0fe6285c1038a1f07520d7c3c4897b100e233c4bb8805115a07fc10289290c52338c52583d1144633f4678862913ba267c04f81c9144e011c3f647f3840e0ddc50f47ef81ae286c3f88207143e1fbc1bb8a168fdf035c50d8207143e07ec1a38ccd148e035c50d87f106be1e244be8809108a25ec40388cf03fe08144948a3f0c5227744cf809f019e2c6408187f30256072451387ed99d2003c3f687ef102a0194680c6cb19d710cc3224ce98852114c23a47f381ae1fcc50d4ce58a262c7258cc35f10e3049c3f9c047144d1fc606b8a1b040e287c0fd834119d2333452380d71436261c4b38a3f075233943f88a4b0d921eea3f8c1fb040e287c6818a1706e61e244be8809108a25ec40388cf10e207fc31489dd133e027c04589df07a2288c67e8a27008e0d1406780f10256049c08981971632114c22b800f0fe20d643f9822f104609a417c80889633011c23a847709422c62672c3a903f6035c50d8207143e33a46818a17199a291c4c38967125228fc314858519ca0f44511836f0f1225f4404884519fa340466e8a431a1233ac5194d09815e02ac047808b0fc6341e3108d058f4617ea681c0f7068934061038a1f03f6129c1a280cf01ee2c6450b4cfd8a2a33f2672cce5147d2c661b981ff040a27744cf809f144e011c214812b001e072458c4ce981ae286c1038a1f11d207ec5158d01197a33a2680c0d71436081c50f8ccd06ee157a67fc3a919c533f618d877e99f728cc67cc59b0f6533de3f187ce99eb109429e4cf3839e33c61f4840a99d7339c1d48cea99df18a436584370c8933ae1b981cf0f1a25dc4be8805101222b4422841104be04aa666c929147e18a46668cea99db1a1c3ef879899d7191435f86c90d82292c66dccdb148533a6284852719cf033c1a24ca1815e02b435f86c1194133965258ce38d921ed2666cccd144d336e05780ad011e02343ef8777199f1dcc3438740999b035c50d84351456190c1038a1f130e07ec2ab808b13be0de41a2834101e20ea40898be3199e11ae046808b07a20fda06bc1fb015a02a406b8a3b08d6291c3458ccc88d7035c51d892903f628fc05680a908d6336c6664ce18fa6337e388867699bb18a4360864499b718a434486450d82290a235c0d7147607ec4ee899f015a02a404f824704fe0d7c1ba837b144e1e3450f8a17086610a44b9897712fa0804104880d100a202447988ad108a336c66e8065102a1fbc3f6800f0a2a034c2a6846b024d33760e480db0249336e4ee899f013e0404081800f0fda1fbc40a806503920efc2058cd987ca0d7266bc9830fe1335627b87150e99334e0e7841099a30734592cb250111333e3da8a4a999b091c1414cbd886a289a58bc70d0ee1035e51f8629197a290c3608713125207ec05680a90c8a2c5c523878312e625dc40688051266256c333874f045e078c156827f01ae0dd450f4b17944e10d451585531466116c27b874d12ae264c58b40d784a623a444889dd133e02b4054809f0f0625cc4bb880d100a24cc4ad86670cca1d343a7822f082a1284234827f06be33343f987f1102e22fc007806508720c5c06b850f066205f42924ccd85a22774432823899971ae4359849f090533261c18288998b036c1984cc181be2f9a65ec1fb147e18a405680a9197a291c660835f04fe08bc6628667198f24cc40689730f0533163908a3e99871c843334cc1947e18a40fd8a27197a291c3c48973101a24cc65fc721113532f605680a90d2632ee1be828899730d9418983ab065d32de40a8064996b0f943ea4cb387820d94658cc9d0f6d2c2e5858976995f1424656c0df0a4932ae21a864499530dac3c34ca7976a191258ec7ef1639329622d854899472c2c4754c9f993e25f2650c7771485327e5dc8524993b30344c54c9b8f6632666258986992f0f043db4c958e821dca649c0df0661324621a8c8f8c8a3236585892a991710d43228bb30a453226044872f1052244c4a948d5974a191a3ecc3e90fb111364c088d487bf107c258844c87bb0f7c03983dc990f07cc1a78344990b091c14344b9897212d432b424b8e6a092c33c4c8382b2160a640c4bb088d31fe25d844c98fb01a403580af0e1a1dda63dc36718f3011c0954c778f762614406893f12ca1ac42b5877e98eb1c443e94c6b86ca1e1a631cb3d0f05312e4018c4592ea1e0a614cc0b0f05305e4af88ce97df1afc32b4beb883a14d25f2c9cd0d9227125d1cbab12e9265e1c2879a90cf0e143cc43ff93aa219c1ff899696c72d8c3324997800226944cb8ba306be1e6a5d1c02d004e2fba4cbc35f0f310ffe43389d5132e2f941b089a90d221a2c34989c5139226d44e88c11125224ac401880512b2262c58a89d90fc2270438b84f70ea60ffc5d14be586be00044d2879d0aae15645f589b9136a27044748803122e2f944ec87df13a213dc62285db0802))) (q (q (ReplayFast.packedGroup 6 0x24fe1b9893f1435247648f891c9b0b1b0c3d9466f8886195c33784229b0702ac05483850aae35ca6c0c4511aff04042a74d7d9af2181a6bdc6bf0cb134f61db87b699ff0dc469e8a17021a03dc67f4d7997c22452401c0af015a1e144ba8803130e1f4c3d987110d7e1dca585c7850da62c2a6bbcb5b130935d64c989569ae703dc0a34d718f0e291a6b7cb0b0f0935b61db8cb09ad72f8c50f4d6990ea09aa6b3c3c11acb181c3db8d639796245a6afc0cf1abd35861fe86069abf109429d4d5d840e2d5a6adc2070c91356663a87cb815e02b43ba87cb0ee1355e05780ad0fbe1a1c3ba4d55986a28ea6a9c6bf0c8935466a68c2b98561e0a6a7c1cf0c0d353627b86049a9730d45214d498e2e1f7249bc979126d351e103832f174a2d6264fcc9f0f1135161f487d69a870dfc2ae4d4191ea26244b34cbb81be32ea595c50908b610d42a48b2b0a4534fe047808b0af217ea69ec0ab01520d7c1b88d3b828a285a69cc371039e1e1c3038c2b985625da69bc3a90f6d34d62848683144e28ec22d8c5398a62c62698c207066d34b60238207188534ae22d8a269a3b0c141344d0786e61e2267fc0ab0152022c4ef811319fb0ddc0a34c7d97c225ca406c0cf01be0d0c50f4807901a23cc2a54805860a1d3a235c4350a450e4e494846b0726035c51f8629015e02ac63e8a330ab2154c50b8a271456037c284843516b2287c493892b125a2034402880711e6262c47685230b0a341c521871519fa174c31087930fc20d0c67f8a4a9a0f02bc05680ab0fca1dd431087110ba633f63ee8ca18a960f940808be298fb28fc494863b0bb6348c5218c7d015e02b403580690fbe1f4c38687110ee131f651f89290bb6348c5218b09815e02b467e492981ae28fc31489291466176c6918a431942289c3238c41092524a6494878f01ae28fc31480af0156023c0458553144e28ac284843516b224b440388ed0a4616146834929947e1e3c06b8629015e02ac52586c90c8e249c494892b101a200c402893312b2262c63e8b09148628cc38a87d30f66174c2c2862098fb31f45134d198a12148a687c37d190933f663a8774999f0df467e446b944e28fc06b846b1456154c51986290c7602bc056806b00d2176c6918a431942191c493880d1266124c3e987110ee21dd43ef870c994328fc05780ad011e023435f8ca10f1e333a686c0af015a1e4c3ca8d0c99fb02b40548c8499431b2465087df149511ae3148cfc8727035c51f8629019e0e4c50b846b1456289c67ec509086a3072631cc6316b111ae067846b1496155468c446b8c521b242358a2b0aae2c1c523446b944e142465f4393819e035c687839319fa11ac5234d1187061e6266ac5db0c092c66284852488d728fc31480d708d628cc03580690c761c3405780ad0c8e249c494880d100624cc4ac8a271a221e3c66a8b189a2328fc63e8cd5148531f603580690c761c3451f8629015e02b463e87730d0e1c4444d8a3a99fb28fc3148b0798c6191a49fc0ad015222c61af8c848e131dfc583878889271a1c6884393947e035c0678d0f19fa1c2431488b11a5a28cc3d18a2f0bae34843d28a231a5628ac29887cf011e01ac2498d1d124e2034479893f12ca0e4a3abc783148d0e4e51f89df134614442a4877f08a20c4c2118a1f01e2008c69887571a6628ec39083930d6534ce126867e9a6302bc056808f011a1dd43a08d2f849a19f21c9c3930fb934ae314850b0b0e34aa690c06b00ce3482696cd2d0f4628ba696c0af0156023c04585631a5a14bc2fd86209a5b033c515850b197e289a384ccfd147e343c45880cf01ae18a431d806b00d21c243e787a30b0a14bc5178a2b0a1634ae29288ed100e24b43234cfd947e343c06b87a50f46288c5178cfd14661f8c5218d298e2a349e1f487d499fb175c67e8d259486348e38a87d29a4314bc2e54cfd8c521f7c67e8a469a3f1e1c4ba88031252191a68ec0d7147e346e31486469a1f28fc36486c11496290c68787e31a3328cc68bc7a50f46288c5178d1587d22f12687c8b10d7e28fc3648a4b0d82290c08a80af015a023c0468ca10ee61f3c3a0852f0d0e157a458ca3f075222c45238d0f0d7e1b243608a4b148634541e88a2319b625dc40288ad06e202bc05683e90faa102c38881cf0ee61f8c5194d159162291c1d480cf01ae3452687c8b1148e035c6874d15943e0dac689cb65066d343e51f862919fb191c494880312ea336e1b88788997f32ac21a8bb491630ea451f8cfd11621afc3608cda9163033c06b8a3f0c5232fc2358a329017202c4584cbf875233f451f8d0b01ae28fc3148d0f0c8e249c494880d100624cc4ac8a27197e28ec3438b099612290a687c0d7147e18a4323892d100e225468787989a2332fc51d4d0f8752033c1af833b066e287a686c8710ee9342e3ef8d099486340e38a87ec99fb035c51f862914961b24671898b199b201449586469633290c467c77110e31c443f6c5db0fa511ae2a98a271456142421a8bb50c95035e51f86290c7602bc056806b00d207ec06b8803107e22ac49a87ed148e2c644678a1b040e287c23583450682033c1d483d114961c343648ccd142e0db4438810106ae0f9467e81cf0faa28cc388871514861f943b94ccd8aae15645158a33144e142421a859b0a4e2e7c3dd446b8c5207ec4678a1b040e) (ReplayFast.packedGroup 6 0xe4a479c3050ea90e4e47483950b5e28cc2c28a270726097451d8a2708b624e41ca43939266264c48a839291d3292c12e8a3b072a34fc05780ab00ce01ac2c28a2b0ba2142447986230ab2285c513845b125a28dc62e8a4311d21c5c49cc6650c5e2572474c509011a277c49a89391312257c47488f90a4a153406780df0202287c5b683790f320d14348821b04a1317651d850908b624b451b80af015a0234047868d0eee1dd43748740925b02bc0568627086a148c47388e911da264c4c4895f1266232c496866508ea212c38880471486286c349877491e71f94513825d1476290c38b8509072a161422d88f3132626146c2895d8f4e28fa479c8f31266153433587d5020208bc66c492b8f2e350c3cc4929815e02b43988c5c919b1b4c46648eb92f223aa466c4351083328c291425d84ba1e9c1ca43938bb6353212ec3950b0a28fc1c989290d061a2c3438a371436290c51386290d8209742dc8a2b0a12322a12ec6c10c52292c1ca85850f66262c4c6898712f2257c4c4892b108223344ae89170c8a191c2128435040e28ac50f85af1b0628cc29d8a1709ee35343f880cf008e0974093854708ed24a61c983950f2e24a43f28cfe925328fc1c989291496290c36185850f6626344af871512ba333c4028a1a92530e542d98a331a161e5a1c9c929072a0e4c30a8cff9466176c3eb83e916131eac51143939a122c241c94cbb92f224aa1c9c06b00d23424385808d011e1cfc33b89df011e119420e8657072628da584c79914960e542c28cff161228cc2d785591456285c28487b3131625e44758cbb0a492c262ed8b089a1324a468483950b6628cc2ed8d589a130e542d98a331a1228fa494c683125228da6dcc979108136de182840e9b6b0f0406f8363192e262c4bc88eb11260cc43be85249b431eac1fb4d5b8c4e356a6cecd770f6536464bc88cc99ff02bc05686bf0ee61ddc3988681147e1b2451b4b9982ea181a425c6270da632aa3e2c6d30f65173e21a852a8b9b26246ce45cb839e18321cacd3f015e02ac033806b072a17342e585cf0f82188a2e6ca2f0b0a17342df8a330f8a291c4258da09123081c199484b8f8a291c2e685bf146633fc5178b99146e0e544ee80ab0152027c2c285110baa36d43448a1b0fa61e0c4ba897712e626244bc89931122240448c8d9111e615bc2b886070fae285c2a584cd017606740b582e10202022409f882301ee260c50f884b040e32e40a94db58b9a16fc5198a2f0baa35626d4c45b1b4f15243328d25966e23e267fccff147617342df8a33145e175c3e98c95815e02b438887210ee61bac51f47c599fe17342df8a33072a28bc2eb87a10f8a28fc69280af015a02340478c27192933fe3e085cd872a28bc69f80af0156019c03585cd0c4633fc6d48a4699ff2e6451b839500ce01ac2e68d3f015e02ac3118da719fe290c52585851b671b4c64d4db18bca154267fc7e5148e0d9467f4daf827e285a6d3cd3f015e0e54055806700d617343118a2f14962e6451b85851b52291c3c289751312261c3d98bdf0d92369a6d4c7e5148617946d44bcf87522f3a6d6c3e506a9368e3418678973328bc69f80af072a02ac033806b1732173431185e51b46291c6d5c7e5148636a63eb8d2307d2369e51f8da58f52288a6d1ca2f0bca1f5c3e983e9144630a45cc8a4b145e14442f285851206262c2b787b30d4a1ea451f4d9d930e1eca6c3cc7d0f192e663e08d9d148e2e641ca8a2f1a7e02bc05585850c4628cc6c38da19486289c2eb8d509b0f02bc0568d869b3f257c4ae4d9d8f4228fc5d78a43145e366e2f28d229b33116c27b846e97332e643d0808d011e1cfa69ac7831746148a690c46d04d533fe67f8a1e97331c441ca8a2f1a7e02bc0558b990fc6188a5d7c6f7015e02b43ef868d0eed2e665198b558bae1f4a477c2210f931a1432d478b91de2ebc19843958f16019c0358395148e154c2e787c9146e1e841c9480d8d82346a3e4c395148e01ac033878b0aa6173c5138559142e28ac51785110c2a16142f28b55143e285c2c283790f3234d43e4880c96ab037c58c8d3511ce264c479854908a2116c6708a3a872b28bc2f28394904b2094044480388b61532357cb990f050e563c58a2f0a2218544ee809f133e1614690878712ea25cc4c4899311d2261c480896711e615bc2b887d30fae15242a582e109a2068c20c80bb0112208c4c1884b102e235c1ca8a2b0b7e292c40187b30f6e290c0b78b54872b2c64291816d0936054c24283950d5e1dfa6cac6810cad34866908d8f8fae0fa46c5c7a5144534863c5806700d6173c2aa8371142d1f2e080813c8f1728bc05580a900ce01ac51985cb0b9a34846c587cb027a0d7c2ab8a47022a363c2c285110baa2fa40d187d305c2277404f878b12ea25cc4c48993120223cc2b785710a92132405d8d0d8112209c4a8883b02111f2e5198d95148e289c28885d51b3234343ef80af015a28ec22d854911f2257c49c8c750f961dcc34686eb146e28fc31384929a1b1f7c3438d0d0f3136662ea8a431a46365e3d08a3e9b2b285c51985d7185236426c9c68f143536462c289191a9d362e0808d8b1b1f175c2c28557148e14442a588f3132624544b98d8d8c0e2fa4200878c9b17175c0808585142e14442a588f3132624546a74d898e421f4a6c3c6f70ee5)) (q (ReplayFast.packedGroup 6 0xc4c1b08207065d25a60e7836d0821259e15e822492cb08145ab402393a6008a4afc9bb12bd25464ed8950928f275c4a34925939e2492491c9b71245247e4d7891e9227269c489490b9396242a482c9ab120924064d9890091ff26fc47f409d93460272453c9a3114d00fe017803e809f00bc027404b8142012a024c0a100910136050804c809700dc0254049806e0122026c037009902764cd809c8037006c04e40198032027200bc0170139008e505802292bf27dc01149519426008a4a3ca0f004524965038022924727cc011491f93d6008a489c9e30045242e5018022920b279c011490193de008a47fc9fb0045229e4ef80228127024c01140918122008a022c0450045010e0218022812b025401140418082008a032c8a700c9003e453800e90b7229c42d4089922602223fec9130ff9236e48988da9037254440d47ff92a21ffa3fcc9510ff1214e4b888528feb25c43fa486192e2218241cc971107120ce4b88832902725c440948279306209a47dc983128d237e4c1890a91af260c46b4879930621e242fc98310bd20c64c1883090ef260443b488b92f2222a45dc98912cd21464c4885091732624480489d93122272441c993110520a64c988289167264c47f42b991660ae20d4c8b30351228e45988a2908f22cc423482d923e20b20bfc91f02fd031648f80c4916f247c48248b5923e23ea256c95f0959106e4af841a903f257c40f477f92de1dfa446c96d0efd222e4b4877e910725943bf488192d61dfa31cc9250c71214e4918638895b237c256441b9172106a428c8b7083520b645d841a905322d420d431d911a0c72413c88b06390ae644182b8903f220415c41a990a606a20bfc85102fd031641680c4811320a4044481b904e0222032c81f00c9206640c80648fff206c032400f8ffe003a3fec7fd001d1fe63fc800e8feb1fd40074b538c522d4a5d9c627176538763c38ae09b9301146e44dbd8c4e36f2667c71311a119b6317866c860f029418341d181460742072c02901c9039e01480e6841f00ac107420b8056082a108c02b04210836015820c821300e40844239807608e211ec03b0479118601e8460887700b421d4439805a10e221ec02d087913e605384f88097009c0254049804e012227ec0a709f913ee05384fa809b009c02640e38052038a494c6811251320601a8c8098ff1a2c6674467806a31fa232c04508c9112e022846680a300d4225403f807e0142283c0af0a0d140e05785028a0b02bc28240fb806203ea07ec03101f903fe01880fe861b02b41864311815a0c420edc0ab03b5077e05581de809f00fc0274b43808a2d0a089c0410225111e01a8446861f02b4187422d806608b20eec0ab03b909460218250889300d4224444f806a113a115c0330455089e0198226845300cc114422580660892620c4b118810f7e01a83de9c371a443ce4e19839e0d8c2054e1780ee0f8a70ac7150fa9136e3b784db0eed384e20e867c928b257c4a24e0f9c1e1e1a708c22f08a219f2702c32f112725e444949418bca2aea411c9891281205e70487270112208c4c188171c0a1b4436780649c1f261c4ba46ef8dda1bbc03c4e0d82f61eda410c8210111382e23b8479082a10f2704c5a11c0f0f243db4e058f6a1ecc1e483c70b3e0192701c5e10fad380606d83c9066137fe0bd8330903b0194489881c9bfb17946fdc5110a9137e63bc86449bef1afc32e4df58d861ed26f9c58b157537c65e588f49bdf167c3d94ded8c4e2afa66bccd7001d23064b888c0917f260c45f4deb88a219da6f4c58b0f65261e4c489870f69379e259870a9bcb175c6c44de38d221e626f0c3a90f69377e36987b49aeb1b4c6ed49339aea24ca6eec5111575376e3a787b51bb32f2c4ac4c5f8d7e1d52383c6fb18bd1c1638280770e0d23164c088c49baf191c326862b0871375612383549ba709341ae4dd188b61e0c63e854e9733262c48c85a117321eda6e7c5ef0fad37365388adf15360c145bd4dcb824e04940e78a71008e2ab26e4c46509ae138c3b84dc78b92171c03c45c38b86171403c4dc58bae34e26e1c07500ee0f6a6e0c1bd07ed36fe27b87130d861d326dec785172e19a26ddc3450682062c07e4d9d87622a825a7cb4f1ab300d432d4d4b8d2634424b3c9670efd350e21a8aaa9a83085432c4bad975a11d260acc1508e930be0218c2e9a1700c401a853a9a13142c2354cff8d1a197a5a9c43516a61914597896a9917189c3148aee904326044104c41883e12425d9c665188219124bbc77f1a8215224a6c031006a14f240ac25d148e28dc1ca8585102a28cc2d78a2b0a122eca40acc5d149609745238a37013e267c2c285db0f0625d44bb898912f2261c48c87b70f66181430387ed17d205d415b86d30d921b745eb82e100ca1cbc40a89811299317651b83950b7228ac284825d148e16145d9ccbd1a692ebe189832e919f148c5d98648872710d42378bad0a45097612e8a3b07260e542d98a33119e176c6a548e9822e2c62467c395072616e45158baf146e16cc519825d147616142ed84939656289a1c9c393148616141ca825d11d216bc51984930d1a28ec05780ad119e1ba451f89398e421fb2249ca27149628ec05780ad011a01a4047806b146e189c3d38a3f0e1a1d0436487711b3a124a496c6c90f650e4e12e8a3b0e2e) (ReplayFast.packedGroup 6 0x387a7bdc975113a0e742b387d69ef300f42a74f7795821c5c5624f75893218127b9c4eb08ae11da7b8c1a3033204a27b3c19f1e793cd679a85631e0e31cc53883e906c2301651889c113fa0c4c1db8f6715c23db44c5898511262e14198839d0faa1f5c603816d016a3ce40d08c049edf300c0aa4f6d86260edc69e87b509562e247b4817102f60e741988f6b9126227a618cc3102553da62d387ff121d3d9e64e83b7146227041898d3d0f6a3d847b2c17b1ec72d941984f618956169c4888f3b00c93d7e00c894697130c4c5c44e399c720392744c59f1d113d762a78549017e04227adc8450f693d663908af29eaf13ac3054f558d560a527a9c029004e00040934f518bb6181a7a7c539158d3d3605c80b30a953d2e23c8a249e93225c60781269e8f1e9c57c4f45975e0ecc7a1c1fd16353d0628a80bb0a953cfe22185349e7b0c4c1d983310ffe02d442781549e772d947514f378332181a79acf0707d22fa46e78f3514e23cdc79d835f0faa1c7c3968adf1c8a2b6a79dc7d51e730c4c1db871f0e5a0b6c56f8adb07361a1c44f88a3112626445d789790f6a07ec6bd8ad89e6f29c42b189fd138228c41b08c071e5f0c4c1db881b1042213c7978d3d0f6a168c2d28cb717130ecc1558b89111d3cbe189898b130a224c5c28f2f07393cd65388313076e2b841b48e1d12ea2f2c44e87b507361f543538f338f4e2b72798c0e106693cbe1898ec9066203640aa4f2d8a1e03642924f2b966e2202794c5ed0a952e0e2f68b829e4f13442a44f258bda316a791c36906260edc4ba89731796306444e8d3d0f6a3a8c5d78ec9066212ac0fe80d90a3a32dc40c87f51106212443b863502aa3c8614a83a09dc7177c7714f1f886e2c9278ec62915193c6e547871715153c665468715151d3c5e06e812a9e2b136c2814f138fa63c462ed8a869e1f189c5ac4f0d81ba035465b842b19ad3c2e316862b19ad3c262ed8ecc9e0f387c63987a315c53c1656d872115b93c0e1b083ab07d20c4c447889718322e145dc88ab073a0e6c3ea87d7081610240d082db09a605ac17f8821161a215465b8c0303a2055406f85151632129c2934f0195be1c5456e4eff8a1a143c66b4efd95fe2e7457a4efb83ee0a6277cc0e101b232dc40c8b1d102608cc02582669d9f0eac7674ef78f162c6277ac4350a4d3bce05080a504d53bc621a85230ef22d62777c2d505be098a774c78712ea2eac7744eed8f0e25d45d58c9f0a563a7c21b8cb69dd720845868cb71d4a10dc2954ee9904220945868cb71d4a10ac3fa850f01b2327a215c50d0856148a773cc0b113d3b96212865c9dc72f5c3024ee19da60a5276fc9171a993b76234860a9db710d43264ed995d21c545734ed798f6248a76ac22f13f53b4e2868ed18c6a222a767c0df1c32308c1984ecd8a12152a765c50911153b2618983b51d8f03841984ec58036005c0214ec3808e09a2760c6b3093e1ae2742c65b0cae07cc7424ebf980621e414a83a1016a055275ec6e91d713aee02384789d731a0432c4e4b8c521ca47254eb7840e2d945d74eb59a462bf2759c2070c993ac657f871715e93abe16d8c049d5b1cc433b4eab99b21f52754c7290fa93a9e21285269d4b16742cc8b229d470da41d9c31307653a86199851f8ef2147c3244e9f8a1a143c58e446b8a16161c2354e9d81be293228cc5190fe93a6e371806512953a661f887d69d2f28e45008b249d2b11a43024e93982630643248d5f06653a4631a851711753a3e11a8233161d3a3627487729d17362456d45898b123a2627886049d0f196c32b8e858592089225cc4b90a053a0e53d8e6115f93a06182840887670ecc73fc203065d39f6135826903c608f273dc30512d139e657b84f7156539de3e98cdf88a2337a73ac6051ce7319c2914e71958639be6918ac49cdb2b046c48ac29cd710940fd865a9af335e46a64e6995be30d456d4e6781be161c2924e6598e62b8a731caff186a2bd2730c30506c2102272fc1f31a5e19e472ec4e308c9396e63a8e569cb31e8457b4e578d0619da72ac68d0cb1394e6398a869ca322ec6224e4f89ae140a726c2fb0ea5392e3238b0d0d962c8a724c3f107de2c92723c3690f0d39163438798903f08141d682ff051a207a721c5571c830dfc3cd4e3f82020d5a71ec151163538ee3d08a769c7320cc40c4e3789ee11da71ac0a70146182a719cad90baa2b32517ca2f0036005c00c88fe9c6310ec00788c29ab335640a9481f8d9a207a717c37f0f31389e2648e27090a10cc24f864c9c5b08bc1344e2b8f422b72714c3130efe22644b54e27807a1324230800f118d38963d08ad09c471664710c4370a45387e27a8d449ab3300c5864cc38a22152a509c36f06ca299a4b5c3ab12d513d62ed85e5159513be27a84ef1649283e1b9804704d5282e3838079088a1972503c2ed05e207e2501c5610a7127ee3178cc293ef1c4c35849f3991627be364864493d718a432249bf937e2bdc3648ae893cf00cc6ac49e3812e17e22fbc03300620d122fac5f7013217d24efc095012217e24edc1bb022500fe054803e937f1b0c3698ae6934714ec0c6853492df00744b7499b876e1b4c4bc899398aa1ed24c4c07502c5260e02280430cfd259e0fa896693030dfc5274979840e2d7a4b8c37f14b525be078896d868a0d0c163822692d7)))) (q (q (ReplayFast.packedGroup 6 0x29044e88a090ada0d841d9c3b706262e244c5898511262e145af833107660e6c1ce87d5180e07f406c81a105b6209404487f510fe3b825c4c3b7062634f43da85a30b4a2e2440e8b2312923d843708979111e2e141cd839d0faa301c0d082db16193d861898ed111263b4c19880d91e893b4644f8f608adb0d845628a4113a228241db83130bfa3d9c4c5898511262e145af833107660e6c1ce87d5180e07f406780b503420b6c41280890fea40c443f8ad3052a15b47684f67948227447a4c5e51ed90ffe014802707fe2dfc7a489a49e7b04a447ec84711f93c8636987549c8f38ec7ea8d4507d217947238f2115aa1f5438a8f469e7717ac2f48d3d1fda16542cb8b2320453cbe1db8313170a0e7480e8c0703423cba791c6d30e993c861db831306d21e144ba897b1796306444e8d9f1a7a1ed47f68fcb065e40746ff86d90d8607f4790839b073a1f547bd81a11e7a3f1c5164f219bfe0c4c1db8fcb0fa23f2465b8f6710ee159c7904e47876e0c4c2fe8afd1412274452083691d6e391c79d89751796306444e8d3d0f6a37fc255881d12921b847918f6187361a9c3ea4f2392ea2f2c69e83b70f6a12ac60c83691bfe0fc41f78e490bd23c8c7b04fe58a1203647f2503f8b2a165c724503d930a22cc2b7503b9146264281cc7a715a92dde5bb84729d7f02640894e3b9d7e38ea81bc527206b2ee444650078bca29ba649c36319253e3e2848a6c9d7f0c4c6a28ebf1422292457f83e907560d847c74ebfa00e1e8c75f4ffd87d22e7275fc3130bde17b42f289f9145a0fa41d583611ffa22b44558893113a2ebc19883b3073a40743ea81fd02da2c3438a8ebea067107422450318b5e14e2817c0df1de9351e3148d46a05b1c843ea480d840e2032815cbb10a4d40a63e98d230e2e2bba741ce831c7729f471d8a7d0bca1e8c5375027819e149a741c36106263a0a7c7cf8f1ff940961c687d4a0472c347c28bfaa0432cbc440501f806e00ec4ff820704cd3f260538fc8a03b0fbc5fd47038e021c0a80dc43519b9406677982071469405e0c38624a02b10c4237500f8de200cc01a865c9a7f34fc8075013806200d44dd85bf0a7d34fe05580af1a7e1892808c9590e99403e05580af0c4540362df8538a01700f401c854ca0131e8c51650078bca3ffa798c5770ade05440a6858f16350ed618983b51e612c7e58f8cb6a00b10dc36a8eb29fff1e8c5694e839a8a3ffc8028a0d148a0fa474150058f0a25fc801c80b20030fa47fe4fff86c20c4c57e8a0913a229041f483ab0f0a25d460c889d076632e4198839d0736301c3ea81fd034202d40b682db0112206c5868cd710fe213c14a8e9102a93a0e74183ab1f1f22b44558893113a0ecc5d7839d1f1e0e6a7fec3ab1d013fee4b58acc9d070eac7414ff98cca1de42a44ff78d0e1e7279ac36d1e693fd67f68ff3196e167c36c87b29fe716847f8c3bb0f6d3ede27b8d4d1d12182c2d08fb69fdf24645cc8e89196d3fb61dc8feb8db61ed2474c8f711d623a47664fe9856a1ed27f3c6d10f693f96084854a9fc71a0c32c4fe18c6608cc3334fdf883e12c42244fdd917e2c8c1028dd69aa3176c6a84fdb8f462a127eacd451ac7301478846099ac618227e7c45b08dd3f167e2846e9dcb07ec7724fb38a16148a79cc4531f9d3c0e0e6817b0c0d3b26067853c9ca70b4c1344dcd8b7214e2602c3131ca63ecc63989fd138228c45388dcd15c60edc7ea83e906c2301455e87d7180e1f5479c8fdb1e06262c4c2899111262e144058ec9073a102c0d08fa19f420742781c9c114620d841db89fd1a7a1ed42c886bf1e0625ac5af8ad903f63952602c36107d230127edc3b706260d9c7e1888f11322e144c8839d1a7a06842c88f2e9eab07c47aa4c058fae146c6028fd98ac613d27ebc89306613d9e40e887f076e0c4c7b34fd59ca63ecc63987eb1b9b29c451889fd06260e2c3ef8adf07d20eac1b08dcd115a22ac449889d07662ebc1ce839b0fae3e3e60387d503fa068416d8b0d0e2a3e3a7e9c4470cb93f4662a8d3c9f870d9c6494f6796be3d9c7e14fcf8a2615227e6c3010db61d3a7e5c02900560cd27e4c0a50ea53f1e38f829510fe20743d38a3c89df029c2774fc597c223227e1c3a103fa0a527e0c54f11f2305c71b4fbf8dbe2c8a767c3631d9d3ef628485489f7704441ab4fb986ce33141d98b229cc30fa41d58e609f6f07145924fb5816a0e8a7d9ce531e0e1ebc3f44fb18dd2195a7d7ccd71f0935b62cd8d6c9f5b1a0437b86589f4b16347d24fab95f218a45754fa987d20eac70c46c589e61b143a64fa78f4613d27d2c14d0ae13e8e02384749f2b1c9c7ca4e3b94f2348c71d4fa1903621627cfc60b0946181a7cec24f0cfd3e6e12483549f3304542b04f978306032407d4e37807a00dc71b89f09bff0c4c6ff4f95840e392a7c9c62d0c5612ac58d4eaf86260cc41ce839b01b206847574dff876a37fa752cea516193e462558b229f1f21e414a4f8d88a23e2e23b8a249f1307f41994cc586260ed46624ecf86263b3a79dc3691e753e1e1dc87b505560e6a726c71f1c993e161f883ef16193dfe36f89649e6b0fa47bf4e539e6a394a7c1c7d707de0fc43db87b30c0a3b8c1dc84a516493e061cd839f063605527bfc3b1039e102a7beca1f002e006c00c891e9be7166c6f94f359e6a) (q (ReplayFast.packedGroup 6 0xcc3e4514b802a004c00891030dee383c4a844c3898613f28a4c9af006200cc84550f1a1e20d1a8a3c42716354516018803307a20d1a8a1c9a113320094334866709a22c345918437171a19140ff84ab1dfe148a8a0c45b124544fe2c887b6a27b142c2c88524984f1f94613513b97fa23fa89cc30509ee1d4a73fc3bd1cfd44de1de832f055b0ab420451358b3634f2899c59b192d44c6430820ca25f22ac896cbcb192d44ae1e084089e87080c7a14ec7877e3b1a604c7871812102a894c5ed08ae15227c9c9a11332009468c864d1f261922893c68b0f3944962c2894ca24710bc3fa4b3b87822cea890c3c101be166c88d4f578bb23d5a3c5c0df0f1632ba88fc015002600441e083ab12a244763d28900a2370cc444991199316325a88bc6d30f79445638a8b4ca2271c9c410404b917a203c02580df0871444636e8eb3221f129c3d9510d816a054a885c3c71fd544263c3910798fa1532882d0db1385440e01a80330d1e197a880c035006216e429e50ff9756142c293864111753a0e00a801300223a0c48f501380220054009895f0aaa404a87ec45b0c4e25da857c015002600442ac90af122543ee21a9080a1f30054009801112be154c80950f78b461eca757ceaf1ed143d620b84829e6f177479b50f388b626da878c3a91c1d43be2fb89ae9c070fc4701411f8e3a047a876c40f02ea1022875c4a109463462874d0e7081605dc0b98b18a1cf05f40bc8b1897a71c745e950e589ee248a871c5ed047543862ea8d4ca1bf00540098011213d437610483bd065d436e00a8013002216142cd894d12bd18f65e5863d0f6543662908332a1af2d64491463d975622ec31e8522a1ab1e1c4a350d386d2081c3148d1ea1a332ac49150cf840e347a866c101038204f2865c047124543261bf879ca18f081c4d08999004a401485a8b58a18b18ac3168b1ca18701bc017803321830a1414482e3061d40ae103843516b20ccc3bc902a9ab7005400980110d0e1a4c4858d5b120942fe1c3879aa17b0c1413150bb802a004c00887e5004641443698b131396262c34590b9a0f2241285bc7171bb542d6315862d163542ce6cf87f091fb23f409350b18c421e3c30e499393260cc2857c0150026004484f9080a15b154c685474b8e9609aa855c147028606b40ee4d798a1235e465250a9839e32bc63386069dbf142400a801300222cac21a89cb0a461a1c5d58edf0045429e21a8207119d4296232867ea14719a4850c1051d1d427e21a8922a13b038484dc437085e2c6a84cc8831309425e0e08606a12b18bc6d350938dbe0f0c3de4d1b8412346a37ac6f50de601e2848c385211f03dc1a1508d80ea01cc386508b87520d1a844c54d210f34943344bc788b6011c3348bc708ed421622e845f161d0f661eb83d900f1399e2858e66a107262c3da50818a12037c3c58526a0ff1d345c9878485af0b5c0f58292a0fb088432c507b860a1d4a83cc3c106c2081c83750778c521c543229075900a41ce60989589fbb13e47ee88e2a0e30f140e48410a0df32ec449906d8c8e41ae3bd832ea0d306c40ed506786f22db41aa80c707ea044a832d0210c89418e11086f50de60d041a2818b00f141861e08363066e4114594c2011651417e3ea905d845e36b282dc3c720b31b7c3da50558c5a0c5445d50518da6189c38b87d520a2199449a89371796256c3da83fb0e9d414638b87d520a20f943e986270da641544ad8959197624dc6058bcb16ae19146088c3d0f661ed411784a702fa0acc82985410f06222c5228325143a415e1bc8354a0a700f482950558e2e1f4c267845b007a1f5482881a70c4e1b4c7e4874d1042238482a8645165e26343d984a30bfe13e282ac4cf0942176c27c505396464132828c7170da60b741698c3d126724cc3a7504f86622ec4292504d899e412e0d38b0ca093144c229854ca08f091c1be8284a08b034c18b8330a0870f041b1889319760cdc19780db01a61dec18a86470c921b7436f842916352fb629c853b031e2fb2820c019003601027d7c45308ae3eba811c5e918b5337e3408cde9d6f0da475b50038e6219e2800c031006a14fa7e5c4250a692e961998ba517193f1e2128d949ef711146ca4f6d88ea27c27a5c0a701423d2a7b3c5e90fa53d862128ec89e9317945664f3b8a1615c271dc5e515ad266e0678f62915314442bb43b59c760ecc53c83e91336279450c83b706261f5c454898b130a224c5c2839b073a40743ea8c0703421c545868c0310f23b8419a83b501b217940aa48a993ca26a450c88a89677037c6548b3b0661266e4f28a19076e0c4c3eb901d0faa301c38a8a771336262c4c28893170a0e6c1ce81a11036022441a887f1dc22d7c19a80b502da3cbe1b180e49dc307941538294933727944d48a191e76266a723cc990f692e260f4820c93371e9c537456d8a12361c2a543b39c763f547238d4507660fa41b0856c915334f47f685a30b4a2c8c2f785ed204515b64cd856d17123b8479788a920013cbe69e85a51fda168c40e887f076e1ed4361859106262e14797839b203a001c14a4b899dc2266c5c44ee186262dfc60c88ab2001266e4cd83b7146a2e7451c8683200222b4455889317962d7c3da81fb1af52e262fe8f490adb400c4c843b39a8a28244e88a4107d215b42ac855314c22b141b383b28adb) (ReplayFast.packedGroup 6 0x44a464b8b1520b6168c2d2806520c2239422984fd08dd42e603889c7002a004c00890510da62c544e5898b2143457c85c4eeb8b3642ea76fcbe11e1124860088013002a42844a889210f3201c44e3884b137626dc2ed8edf0b0e1e8c47f49218022004c00a90a112a217f42fb891f00e2271c42589bb006200bc3ef80230a1224844d38eeb22ae1e3c4db813d218610d408089051e1223d46098bab1d66149c36b80d9218e05ec2914eeb80da00c401790aa9243176c00a8013002242844a887df0046073c490860b002a004400990e49243212c4dd85db0026004400a85f7123e01c44e390a90b3a073c06f90a112a21f7c01187c9134226640128919124223ac6dc880b024a0404082835707ca3864207811f077a0bf477550a18026004400a85f7123e212c4dd859b192e262c4c788eb11ee247485050bba2421df465650a1806200bc2ed8caf1e12181c86689a69097005400980110bee247c896884b1226428485d89c3039e176c8b787df12a244146b350bb8026004400a85f7123e146c03889c721f2154c4a890bb0f3945be00a80130022008c89690a11096244c2fe81cf0bb61fac88088ff22de4394305516f8a22246447b854b17fa31be0808c6ea143005400880131096244c2fb891f0f9201c44e3879b0f32154c4e189b7039e176c850802309ee182c48c891722de2f2c2888b1511fe44044a850a19386176c0e787c900e2271c4d08999002a004c01280110d261a1c482890b040e011c8928607123236e44378d9122de04a41338ce91ee602fc850516f80e2271c00a8013002221bc47b8ca51396457c34389051a5a008a896c0150022004c8968951002a004c00889470f921e1c4ba8bcb0026004400a85f7123e449464b516d87da2c92896d12d006a00c42df853ca2d717942a5512d802a00440098947225a244c2fb891f138645ac4a8910111fe175469c85850ac240028b5c7c90f0e25d45e59105192d303660688aca2d3175c30351678f921e32896c071138e004c00880150bee247c018802f225a15544e18c6b12ea25cc5e58be122ae04f4080916311fe44044a883c119c61e9c49251638a2217542a5515780da04cc0ee81af06ad44b60098011002a17dc48f851b0f9201b4018802f028e050c80081ad0b0a07743c3901312ea44b44a84d0b992e25423e4c015002600441af87c912be342c4a385f706ca247a685c35f002a004c00885f7123e455c425c5571a151f26425898b11ee302c3c189d70f92004c008801506be17dc8ab891e90970d7c00a8013002217dc48f884b22af0d8c489484b909623d48ab89d70f931f240098011002a0d7c2fb891f00da00c401783611356458c8b347c98026004400a835f0bee247c1ab810106c226ac8af87c91215459e037802f006609fc1428693219545962cd8d18a2c70d4409e8143035e15640ee484b8026004400a835f0bee247c4258361120945863d289509097455c4eb835f1096430c1af8015002600442fb8799123e1f943ef89c322662542425c071138e0054008801322be242c3138c130d26008c4db884b086a254432286c10f4224928afc02f0066411e3459046a2af0d7c018803322ad450603889c70c4e25ec59b802f002a004c0088033050a08bc8a08668a2bb0d6433f810108a2456e284854ca2b3091c6ea90cb04fd455e1b29155868a26ba6efc3a91bbd453e0cc819b0fad432e172830ea01f094404b811293cf0bbc12842d7802a004c00890cb024e04a406f81cf21f2270a038c0130022005416b89d7201e247c01a8033229e279c348890507662404038865ca29f0b5c4eb803500661a3432d50ef860a0f046ed500f806200cc1bc83449d0710243e3c7b50ad72f2c45542d7806a00cc2b589cb0cba196c34082d70f0200c403889b3201e1ebc3e383471d05403e00a80130022254480780350066197435f80150026004416b890521de383a038c06f00e21ea43d2870aa01f15ac4e58033006a196c00a801300221a0432e82d7120a00c41d48347123e453c492900f12a20edc8a9c7a91201453e0098011002a1afc01190ef0f1a25ec6cf914ea2a308bc1ae514f860a1c543a7456b85ae1e0401a80330cc2453c2b586bf0d3a197a2b5c0150026004416b890521de1e144bd8d9f229e008c182856aa29f0054009801105ae24148778035006200cc32e86bf0dee25443c2897517961ed458983a9068e26ba881c25106b943be1af836921dd43ce2c287b28f971f2c2a647c98a1243cc2a6456b8e2e1d3a16bc013002200542b5891f06ca0b5a35ccbcb162515ae018803309330dd41a242d7802a004400987c9121600c4019878712ea25ec4b98823166e12641d48347123e0f041de83bf0756254480789cf0c5e15ac011871305ae199a2b5c6f722050b5e00a80110026242c4e7862f134200943328df705ae00340f681eb0d663b0435c88830d7e32dc2649103089a008c241856b20510b5e12982d710ca08e26fbc2dd0fa90b5e4d0802510f22c8c16b8ec0893300d40198df70931452e16e914aa29b07b40f1832ea2970b4420444998f0e25ec59b8d9f12ea208c60c80150022004c3e4890b04a6268401780250066452c0118e0f12a2403c4e787130c5e41fc3a786b10d66199c17b82fd060607ac117823904fe0e4424c837b06ea21ec40c8913123e331416b47c9806a))) (q (q (ReplayFast.packedGroup 6 0x1c44e3801500260044482809d006a00c44af83e706f20dfc48f89130a7a081c0e78585136e116c4a68951220223fc28885d51afa15224a6c0150022004c04e837f12260de448f8071138e26844cc8025208644621f3c011002a004c4af804b1386241404e87c900e2271c4d08025128e1e0c4ba897318262f2c60c8be107ce23fc8808951129a04541bb891f040e35741e086dd0dbe0cdc1978e09062e38e24a6c015002600444a3891321b61a5e2ed8d3887cf00540098011138614442ea86968097027400a80130022012c47f83e712be42b44a3878312ea2f2c4a6891f0712404c2aa89512002161464b494d802a004c0088035006200cc1a3853d075216142df87b712a10f9e03889c7002a004c0088905013a1f2442583e712622cbc44c897b0f1a275c1bc837f123e244c10380df223e0cda425c09d0f920054009801110da2f744bd878d13ae0de41bf891f1226037c8aa43e780e2271c2888015002600444828627013a1f244d08999004a0494489884b040e08140ff89af06f2251c3c1897512f625cc4be897f1756227459b8be1181e202c3fb83e7129a36f4333845d163e2c6489e85930b1e25445918cb7228a2c3458e89b305c20b6c8a48f0d86360e6a58fc9a11332009406a908505f20b841348121081d253603889c703fe08144d08999004a08d412b8b0d104245cc06e8f0d0b1e2c8a425c0150022004c03889c70c4e435a1f3c105109506a60a783e70351212e2f38ecc824b01c44e38015002600444828627013a1f241bf8377128e247c3c190cf040e25d45c68b5918322c7a025c071138e00540098011120a189c04e87c9129a26ec092837f06ee251c48f8783219e081c4ba897b182630648aa8bdd171a2d6402541258a1201c44e385630bfa00540098011120a189c04e87c9122645c41bc89470f0625d44bd897318262eac5ee8c17166e2f843fb91751f7e199c3888125020a040c39690e503fe2d5c13382630d7e046417b83051e3e2c644e985a510961dcc3f18950824b01c44e387c9002a004c0088905013a45c41bc89470f0625ec5ee85fd0ac6244c7df8f930c4e2cdc33391750a1225cc5f087f712fe202c4be8c0f12ea2eac6098ecd0bde04940e4872d22853e4e17f820504c5049603889c7002a004c00889050f9226844cc8025024a04a406e80d51e3e103c13182e103fe421278fc071138e26844cc802505fe0be412f8f1f1f253efe8ba850900e2271c00a801300222414313878312f62cdc4b98be10fee25fc405897d181e2f744ba8bab18261f2411a823321ca3b347df81c3034e04a412d840e9f7f08d411990e50a1201c44e389a113320094586908511be035458c852722e6049421b8257039216ac7df8b56a1cb26844cc802521c945d62848071138e00540098011120a189c3c1897b166e25cc5f087f712ea304c4be87c913422664012854d1b7a19940828103046a3a3c586842f105a235c322849f0d4a121a8b9c071138e1424293842f0c4e26844cc8025024e04ac082810303923a3c1338269040a0be48a15171802a00440098913120a1f2403889c7123e037c8aa88cb22df248c8b5c45b22bb10d47d1494d8b5e253276bc1cf01be455441f8ed6963f4554025c4a9085e012c2fb8b1ea2af304c5ac515580e2271c1038c13183235745c6833706660adc1df912ca2930eac8a451418b2e1eda896c071138e268401284a9224310bc2fb8cb6a20b17ac3eb50e5820a040c84250cd8792036c19b50c789ea1f4a861c5911a6942ee288916aa173081c815877b16b142be1f2902c9f9f01c44e38207002a004c0088eb30c922e3435f8629139624943988ead0cf21144117846f04c613a417b87709df310a431586488bef26640128317062a2c7204ec013002200542fb809c98a304047844921845e0a12425c071138e13a44db84351f9d1a5e6528922813b247c04e8921128e212c4dd87c9005e00cc3c3897518262eac60c89b70d2e26ac14282472282272a215cbd709f90276018803322aa1f2400a8013002224844a3878d12f6305c4ba8c191756304c03889c7109626ec4cc8025013a274c62889ab0d1226dc48584350c4e19145ac82b50402356c06c80df01c23be425284ab085611e458e9061901e012277cc9a1133200945918cb710222c74024845508e9356e60c8bab1342266401285270a561df474f84ab1d8e32da628c0150026004434b8922809701c44e3842f086e081c4d08999004a037c0258ef9056209aa58fc071138e081c4d08999004a0ccc73f80df1df11a5e03889c7040e26844cc8025086a2d647788eb30ef21dec316862b0956149c7638e7f163d02763e480150026004449089470f1a25cc5f0897b17ba25d460c8c1300e2271c42589bb0e8631444828697040e0c14406896b04c62494480822f06aa0fd41f9809d0e6e4572628c743124201c434a806f005e00cc8ac492180e2271c42589bb0f92005400980110bee247c49089c320c225443f0879b0f32156448989b701be10d4284852711ce23b45ad8b2f17ba356c0118d2d1356457c628890aa0c324844e18013002200542fb891f20c21f9485c8022a0c30054009801112461f2442589bb1242270c0098011002a17dc48f83c100e2271c4d08999004a10d43cd90af0ab21df448980df0a4e239c47688f111d62f8460b88991316) (ReplayFast.packedGroup 6 0x10204ac0110129010e0088042808b004402249838022260a4d5c0111b8d1c1e00887068b8700442e146ef80221bba4d3c0111b750e3e008838e934300445a84079802201e24ccccc7199d25a6224853c92bf0b0c187495186e2073c6044923830a058a48fc7110cfd0a6615e8298922710d469a49058bca1f4a47fc011008601041ac47c9898a412a3dec343068e0e0c11345f7a16622ba16bcc0106b50b462f783ed0fb504961e087bc813b10dc2178b2880e304142f7854a80971cb43334033840a07fc58d403184020c54199402f9746149a012c5090047037c59d40158d262daa009cfd116bd004603889c71342266400a8013004a00443e4809d0046269c1bf837706f6251c48f8905040e1e344ba8973182622e45f0802f139e18a486786c90d9a2544018895f202644044e188ff09ea2d548b187d70a221a940d185770ade05c47ca4031982601c44e386491226147c070912d117500be0088015002601c44e3809d0046269c1bb891f06f62414103837f128e1f243c68975183232e48a94023813a008c4d780330392070c01891451366452401787c9002a004c0088379128e01c44e38375120a1e344bf880b12ea304c02589a1133200941f48c070faa102416a8801060a2c344aa872f164633bc01189af006245144d98015002600444af910111fe01b62f28d448067027401189af006245144d991490f920054009801106f2251c3c6897f101633c2018c023135e00c4019908b00d901be0238ebb098611d2036c015002600444a8809d004626bc3e48379128e01c44e3878d12ea2f2c671892500de01b40188033068e1ea41f0402f8f9200540098011013a008c4d78379128e01c44e3878d12ea2f2c0178951009b1b7c01ac3c30f6900be00a80130022027401189af06ea241417f87c906f2251c3c6897f101645144d9914916f5008e08a804b13961f2403889c7002a004c008804d0046082401788ad13560ef42fb8951139e18a436680351a3e251a01ac015002600448af90f9120a270c17f8968805f302c47b889310de01c44e380230412004400a8013009a257c08a804b13961f244d58b1f12a2440447f878713ae457c87c890513860bfc8b1811904d5008e00880150026013408a804b13961f244d58951005e32ec6dc886f1b22302c86a8011002a004c03889c722be43e448289c3006a008c6968922806b073c03889c7002a004c008915f120a081c4d08999004a1a1c16b89b7020a011c63d8fcf1ee6099c13580db08660b44592402f80220054009804d12be04544d58951220223fc03889c7123217dc4e780350d82274c01790f91386073c2ea91250c0d00be00a8013002200bc1d5812512012ed64b98be1217517de0088015002604544d585f6806b004400a8013022a26ac4a8803507564472092c0110026005408a89ab22c100d603889c7139e18a40088015002601344af81151356254488088ff006a366c0114035923222b40088015002601344af81151356254488088ff00e2271c02589cb0f9226844cc8025005e457c87c89051386081c0e78e1912d217544db82d30b12181c0238f570c8e16344978cb7181e3dc4410402f931622b40088015002601344af8115063e012c4e5809d0f9200d4018802f00660e24123868905060bdc20881cf1386049429e475b8eb618824d5c31f0096272c04e89ab176a262c5894bb5813a012c4e5831f13561f2400a80130022302c86a8071138e00540098011214126ae03889c7002a004c00886bf0da61b244e989250e6226ac4ddc689187526ae398806f002a0e243438ead0cf2093c3fbc30d1b9117de3d08950809b037c03889c70f9200540098011009a2c7c60c89750bee24144dd8b3b1245013606f8071138e1f244d08025009a081c4d588ed11e22cbc44c8333066e1dec1df87f700e219244e349ab8f92037c02689bb1356149a59dc435176a42e24ddc071138e081c3be8333112a2cbc81589b6935701c486f89c6922701c44e389a1004a2eac60c8333066e1df41df85270fef10dc890404d8f9226ac2fb897512fa303c02645f7802a004c008809d06fa459c4a3404d81be01c44e38015002600445d58c190bee0ccc100909f1756304c03889c7002a004c00885271ab61de4868404b813a1f2403889c7002a004c008804b04a60df41bd8375128e244c48f878312ea25f45d58c19181e1fdc4dd80df163e17dc1998011002a004c04e804b06ea247c1be894706f6244c3fb89bb00e2271c3e482530f0625d45d5897d181e306406f8b1f0bee3b1c59d8c130c4e26844cc802504023bb40268d5b0c89013603889c71342009421b843516461ffc408890f009a04ac0e790ff0b5517de06f8071138e2684012877d0a4e10dc21a842f0bee203c65b804d039204aa58fc3bd04120cda4a6c45b109714442ea85488fef01c44e380150026004404e804b06fa251c3c1897317c225ec59b897518320dd448f837b1226094c31387c91342266401289b708b636f433282df07ce23fc8808951078241148a6823910ca21a466b851320921fdc65281a501110f9e28885e51949049600a8013002216142df8d0a809700540098011120a01c44e383e71096012c4a3878312ea25ec6098c17024a45bc489404b87ce012c4e1801500260044482809d0f920de41bf891f1dae244a1f3c04b1386)) (q (ReplayFast.packedGroup 6 0x10d42a485230a4e114422980cf02f63d3409f8a17023211e4251867d045e091c50d803304cd151e1a98a3b100e040449f878712e62f842a38d2b0fa61c446c58a2b0a1237ac2a44d8b9e7e023c67ec4650ced151e6c58a4b144e0d4c51d8807020224fc3c3897517962eac4ee80af015a027c4cf85850f661edc35f82b70a8e1f5c3e981a30e220b843b88a430e3a354436c8b0d1456439c59145479b16292c1a98a3b100e040449f878712e625d45e585850f661afc1ca8be10bb6151c51985af145633f421286569b170234045808f1b161bc437b8a3f1486348c2f285db1a5628bc2d98a329b170d4c51d8807020224fc3c3897b17ba25d460c8bab011a022c04786570cb210940fd8e4d1efa36bc5158dcd019e0ccc1898d8a9b5f02ac05485090a4e033c06f8dae9c9b19640fd8657084a040449f8a27015602a4035907d0436286c7268a2b088e1424293841d019e04fc50b804704ce08bc33e4e4d8886229c0788dcd8a7237341ca493f815602a449f48079c9a28ac40383530f061424046808b011e25d44b98bab17962f842a590bb1e1234ac5178a330b0a20542d9852314962fbe2128bef0f6539364038a27015e02b47268585072a16bc2dc8d511466292c52185db0f0625d43e98bcb0e221ecc35f87709c9b201c1a98a3b1a563f2c6c9ce770a9d201e51383531476364c3408a43100e39345158d510a6939361a98a3b1b261a0452186851436289c4ee809f011a022c4cf808f0a121e0c4ba897b12e62eac5e58d9f17c2152c85d854d1e523c242f78d2b145e28cc2c285b31a6a292c21884690f6e1ecc15b90e7164639345864807884a3ebc8258a2b1a6a1e0c2c289731a56201a825cfaf1b260d4c51d86811486289c6a88d2b0a963f2e45a897d0f0535462c283950b5e35445194faf811a022c04785090a2228ac5178faf0bb634ac2d78a329f5f0d4c51d8d93011602340478511145e1a045218d2312b9364e1a98a3b011a022c04788151a561e0c3e9897317c2153c2a590bb1d9a1de428a8a2f1456364c50d8689148637de38a895c9b270d4c3c188151a561f5c4ba8c131b2614d2448c3691121364e5138a3713ba027c4cf84250c9207fc7d78b089a770d7c1b98d3a9a5702bc05585d30bb618745194cfd8a120d4c51d80af015602a42a4854d0ba6176c0808a330c3a16142918bab12ea1e1c49fc35f028a24fc50b43539a561e0c4bd8973166e0d4c5138c5d97c2277405780ad013e267c22d8ca50a9e356c3bc85150a261c4438b87210e561f5c3348a43147e068c3748e8f1b261dc21a9ca371f960d4c2c28c5d146633f45254d2b8f0625cc5ad85db1466022c046808f0bca28bc05585d3015e18742d78a2b0a1216cc52585850bda17bc4ee809f133e1e0c69a897517562f2c69585250f661edc0bc84a9056e2c8c586872d1bee19aa7e5ca3706a628cc2ed8a3706a628cc3c1897317c225ec59b89751832023c0458627015602a40468fcb142e412c29c80cf01ee3df484f8101028a0d7c0189062a13f1e0c4b98be11a56153a831cd2b17c2277404f899f0a92153c3348d5b0a2a144c16f872b17d21fd40d1882486a70d4c69f4fcb946e1e0c4b98be11466412c7e5878312fa24744ba8c131816189c4ee809f011a022c4cf808f0c8a192415a9063145e1e8c52587ed20a22e6436e8f2517d21cb40328b2311ca2c340d1914f1ba2422e27d860aa0c71e0c4b98be112ea189c4ee809f133e14445fe90bb16aa22ec2a482e1020a040c0f39084a09728ac2848d2b0a9141063d18a2e99fb176c4ee809f133e1e0c4ba897d18162f2c48e8b990f661fb47928be90dbe1b743968f3716491a5e67e8a170a7216141ca85af0d2e28ca67ec0ab015233f2815c0f70a7132f6324877b06650d4e3c1835312ea2eac2c283950b5e28ac2848cbd0a450d4e4b98f252056287c5f0897b166e189c4ee80af0156027c4cf861d0ba61f5c1f283ed07d6206c41d8a2708b637443348f5d1b7604041178353143540ae4bd8b372056292c3f18a431a56313a815c975179602bc055808b011e0f0464b8ce30b0a28fc30e87a70bf5235610388d512d5404e349900186fa1e627fcc6c10d613f461ac89e706ad3f3e0c68c811f7f007c07e4ed7868a0d040c58ed69f2b0d0478fc3cd079e01e2776c3450682196432d818b097a3b5e165807897f70b4c5fd4ec58d162ea26e3c7b30f6e1b641dd8cb69b772d6c5f08d5b0a92153c39587790a2614548514d5b96b62f847fc41e9856a0ca40328cb71176252c31f81e90dc218d458e4519884e148419b8331056a079c18b8b1a897f12fc0c780788a2f145c28c4d598b061eac0d5818102c534b645c856f1e761f5c266819f016a05b4170881b104a2c3442787f51e16054c18c88ba9a3f15dc2b7819f02e23562685c7cf0a7a19541a34cf19976224c8358648848b1a24122867899d71b746754cc79d12181430384eb02ea2c925f6cc9d0f6e18063008c0897471f54603914f05aa2c325bdc02d005619325a8c9a5142a2072594c06512961b82505c63f20d5277e3c28b3d19b9275e0e6859d0c0d274e0dc8112939f1c4c54643d986062c92008c01107b1272e00890408e07004438146f580221bd24e3c01120c5270e0088bec936f004476249b38022282a049c011012526be00889de8123004404840418022) (ReplayFast.packedGroup 6 0x146431085270fce03643a181e9065e0c547f287d518123bbc7d04fe593ba027c4cf83eb2082209466b883902124122716c50906be1e1c4b98b8317c225d460c8bcb175604544ee809f011a022c4cf808f0fae0fac1bb88251efa20e41e08c9716263f942d285a30a32149a3a5c11b015e02ac045808f04ba156430e8e2d07d21d2c51150a187da373a716c0ab0236156412e80af1bef2d9c30e43d99b1e292c2fe809f133e215465b81d10786103217ec2fd07b136de34187989a7f45ac5aec45b1b762322584c3e5072d046e08d8d3f0a36157c08d80af015609744aec6210ba636dc047808b0e971eac2fd411b8e96291c3f28a4316ba28ec63f8a1b060a363c5258a172142022c046808f023616445178b0912ba28dc3698df71bb525766c78a4b0d06289c023895d1bb61ed4388898b0cf221bc7164b5d9b1e292c50b874b148e1f9452190a101160234047811b0b2228bc38b9051146e2d7450d83052146376c584c3b11611428e4ae8a4a96bb285c6c78a4b015a02a4046808b011e0df43488289050e07ec110822f144e3df422d80df078219ac5ae8336a14302b4054835f06da0d8c50d8a1f18fe28ec8288a3704421a44144509f87861b6c707506381be0cda3a5c7810a361d2a825c6db0f6a0abc3a74f2789a63c9a5c1cbe1170541064ee809f07d60fb45864dab84360d1a08dc51b0236290c3f290409aab277404f8f25161a34ae1f58c368237289c08d808b011a023c6d58a2f0a12285c6c78a4b0f0623345238a371a5625743d9898b11d621bc2918caf084a287c32d822103f6286c621c04706da310a4aec6c312b934ae12e878f0d0634ac6aa411b8a12285c6c78a4b0a3625d44bd897317562f2c5ee8c1717c214942918caf0f66109450f86bf0da628dc32e865703f6088450d8a270236116c51d86832083291c3a5c55f020d046e023854d08ee046c3a54dab8156158c1ca80af011e022c2fd861d0bca146c6d5855e9f5f325c7c9cb9f22793e264668a268a6f14dc4ba4e7787621ed2726c3c30811383626284d30e99363e6c7808d0116023c2f290409bd71c7c5864b058d0a2c126e6c305082136de6a28a229b5f18b41054d8b90aa07426a8c7d70fa632dc1f583ed222534ee3608b06991f0d1406389a6838b07143034c45856210225f5c35d04ee0d5a59ec783167a19225cbcbab18892c5e3648646927f2e5c3c34891815602a41af810d0279214e36e87b2908316543d9481598322f2c1e48e0d066d201e47184fa8a8f1b4c64745458d86210229bcbcb06a716443d942fb8a1236a2035c0af015a01a40358d57162d08ee6df859b12b22f2c6c2423188b62eca0cbcbe11949046605680a9048e0dec143410786a628ec51388070202151c08c8685143615143c6897d116a041c29b8f38820f151c403810106a628ec08c8685143615143c6897b182e2f743408a43144e277405580a9013e0234045899f011e041c06780b3027e285c08280470a6e08ec0cb839105f61fd47be823101b6037c4108e7d14560c046a8853f196e10942798eba832f289c1a98a3b0a8e04643408a43100e04043428a1b0a8a1e340838537047602a405580cf027e285c0238105016625ec5ee89dd013e209411881968a6f151c1a98a3b02321a04046808b011e1e042f285db1a5628bc5198d3f0b661f9a083c547100e04041a98a3b02321a1450d85450f1a25cc4ba8bab0d02290c51385370a8e201c0808353147604643428a1b0a8a1e344bd8bdd12ea30643408a430c76289c4ee808d0116267c0478d23020e0bec7be86970fea214c28a80bd11050bee1c8810113ba267c40a8a170206011c3fa8231060a39f2083ca2706a628ec2a381190d02290c11d880702021a1450d85450f1a25ec5ee89751832277404f8107032e1a5c50f8815142e0414023882504630bec1188268902b02ac054837702891a5e18a8f88820f277404f8107104a1c7c1f587da832f201c08083531476151c08c8685143615144ee899f19ae20dc0cb4545815602a469d4197944e0d4c51d854702321a04521823b0d0a286c40389dd013e1e344bd897f17ba202c0cb8105008e209438f82fb0fb60b7413441978212068c0cb8db68a6f34ac2c28d51163228aa08cc807127e151428985150efa1de41a98a3b0a8e28dc3c18973102a34ac4ba8c13144e2eac4bd8bdd182e2f8408c8a2b0fae1f4c17081a318320234045808f0d2e3df45f584c70e3a11bc52184250d1214dc50d80cf11212fae4ee809f133e2c344128cd7107208047ae864906d6109401880cf0a6d24fe1a98a3b146e1e0c4b988151a5625d4513880717c21f5c3e982e10e22068c60c89dd013e0234045899f011e44a42a4882508a2114c34b867f1efa091c82a8a1b0fea0da410380b3062e0cca34bc353147628dc3c18973102a34ac4ba8a27100e2eac4bd8bdd182e2f8408c8a2b0fae0f944be8c0f02020d741ab822f048e0d7c1bb8a1b142e1a5c0238269019e100c0954119820202ac0548509086a44a42918527019e05ec09f8a170236041408c84790946277404f899f0fae1f4c1f282e106ba2c34117824716463e4c50d431d8ff20c722a3ca2706a628ec4038101127e1e1c4b98be112f6305c5ee89751756023c2a38a37102a34ac6c58a2b0fa61c4433b8beb08c9362e08089dd015602a404f899f0a12))))) (q (q (q (ReplayFast.packedGroup 6 0x332208cc3b70f69041e6b5806b146e1a1405680a911620ec470740fb823635ac0358a370d0a396c07d8a47020e04642b040fb80d628dc047825d01f614f422188a708ca2d2a07dc06b146e019c5d485570a6223bc07d4ba980d628dc342806722922ea41c380faa2ab31fc5234e5b803e046c519806b146e023c23285db19c2326c72d8a46a1af155c859c3870f39338608d8a33011a022c047858b21652ffe08d8a33011e155c2ed90d7049a2ffc2328ce097ff01ac51b811b1466022c00f8bfea1af155c0358a370116023c33e8465003e0084221811316da3a1a7b0c2b3055e098a6b5cd6b148e3d84511878312ea2f2c73b4f61823628cc046808b011e1eac517858b193535ae0358a3714363d8451d86831ad6114433b8d838e22435a6b5ca1b1ec228ec0358a37144e360c50b804722aa290c4948a3f1ad611d4212915e865b08bc196515f9b06285c08d8a3310e2457a8b0cb131ef9457e1b6811b1466073c0358a370d06196c0fd8a27008e097433c822f04ce14f443980cf181e04aa6b5c11b1466176c4ee809f133e232c4648bcb17c21fb45f4854f05c20f940d18101102e35aa8aaca1b1ec228ec0358a370d06046c5198a271b06285c023808b011e13dc23b8d9112b61d343888e5708ca007c0108bff8886044c5ff8e869ec3289c6c18a1704ba046c519836d039e116c02389dd013e267c2ed8f60a2a71a343ce51498d061e726c1c06b146e155c6c18a430d1a43226c1c08f011a022c6c18f7d144e046c51984f711e61ae44ac514583ea089a8a1c0cf069144b61e090792105035e5d58c1301ad448611f8354a23f304c60c906ca0b3102c20882d3060d37e600e81f3134d355e21a859b0a8d34fe31681e30c8d34ee3148d3a98b3046c2ed8a32979f1cb43ea82dd21b51fbe123835889270ee482c4395979e1e0a06bcdf90a4501ae86b80d70e22046c51980af015a176c1ca8a17144e1fbc50d806b1f1228ac5218c5914761a1c6ab86770ee2292c22886bf0925316608d8a330bb6277404f899f1a7d1fbe51380d721ae1c4405780ad015231fc1be8a3b0e2e189c22d8a430d261fbc3b8828703f61afc1178c590c8d01ae06b8a27023628cc1ca8a17039e176c86b825d0e2218ec4ee809f133e286c1b680471f12290c0358a3b08b63d866dd883d119204ac7b0847480d7097405780ad011a022c04786870eea01ac33b8465083a007c3d481130a6a0fdc3c983569f13011c1b681cf060a13dc3058919123621bc6c88d9f04d63aec32187f09b2f044c7e84395a1ae035c388811b14660dfc1ca8a3b223e290c38a8a3f224228ac2848d971496166c7c44d97a1ae1c4406b839514760dfc88f8a430e2a365a892c8650479448608d8e430f421faa88fc11b146602bc05686871aae1dc433b8a4b0d7e11442498a2b0b9b155c7fb44938bb614242cd85cd0a910e5606b837f023628cc2ed90d70e2e0e545218a4b223e28ac2cd8492a23f02ac054808d0116023c2ab8d830f3a051c0a28f7d144e1a4c06781010782116c50d854f06c2081c47a8c19066d447621b8d34a2030ac415b8410a1ff12ac252860ca1f30abc18350e586ee0d0286fc5e11dbb0fb43eb40d7948e041c08d8a270ac2045408d8a330bb635145f48a230f520fac1f68107023628cc2ed878312fa24744b98be112ea304c86b89dd013e267c51f80d70c521c9c59e8647104a1b3441c8e4b1eba073476e50db8c4e199a775c3631dd5435e08d87ed14654356364862919c6191c85cc3a903f60d0264ac1f3044d287e1b7878492bb1b5c65b43958e2e290c3ef8c9482370e545238a1f1b1e292c4ae8a230762046c51585fd013e267c1f490b8a1a3174c6a24df782ee102a1cac95d14460fa40558395015e046c51585531bed42e608385551812383c3c38a17039225d44bf8bcb10162f7c5fe840909560ac47b44a1f823628ac05580a906be0dc41b28a17143e15546b9495d92ba0234045808f0fa61794859c7ab145d410663c830692bb257408d8a2b1b1e292c04f808d0116267c04787110f561ea45178a3f0e2a1c843938a4314761f9452390ad020e17942aa8a1706e21e1c7078975078a0f0c5e587b30fae16545919040a15b02bc05686bf0d921dc43408a36a14705ec7b44fe58b2e16545914de18d7e37824aec0af015625741cac11b145616bc1ca4e2d8bde1f5c6aac1a30a9517362e688f48e97142469a411b9b1e292c51385091c5a25d45e583d91756146408d43d9878a07a62d287b6823738b44bf880b023614246c78a4b0e96291c4b98b83214204542fe89dd013e267c0f483d90ffe2c8c4108859208235540e887d514761c7c16a8a43081e0dbc50d8689023138b63a5875687b30f0c4ee809f12ea25cc5e58b830f6a208436f86d10db60fac51b8a3f14861f54494872d147507a60f4811b144e1d2c52390a11b1e292c08a85fd013e267c407885511c232dc0e883c31c5a0dbc50d80491fca28ec3c18dd50232302c1f2868914860c0c45683d89fcb116c3c1897512f62f2c60b87b508ee1b6c2154e2d87861e1c707897f0562202c20845198b4610c429141e99b1e292c08d90a10e96291c5138e2d0ba614241af878712e62e0c5f0897b17ba25d460c8bcb175604542fe89dd015e02ac04f808d0116267c047837b06ee286c7be83c1192e2c4c2c285a50b46) (q (ReplayFast.packedGroup 6 0x5e03380168037019c00d49ab80ce26aa383c0670e0d170e03385c28ddf019c377438f80ce0e3a4d0c0671341013e033804e9687019c5a1407980ce01e28b9c5090e1145c61048b57056e0cba8b7cbfd15ad459e5028a0913fe1ba435e45b780ce16ec2db8078a2c3062484750ad86ee03dc8564b178c522c5a8afc36320893d7e033801b1ebd455627084e51a6543ce66b8b23062a288a867c067044241f432d84bd1dad188e30f8623096e141278fc0671e3d42b6847834521330b1c842c18f07c141de16582c90691413641888569ff3166c496475b8eb21d6a617c06706b219f4617867889d7116427584769fbb019c2de85c100f13f1600e8b6d06f2031c4b6490180ce006400b801b12013df615b8b229a4b34942a74f7b89ba10842474f55803e044a648c1b319213cc63138caa9df7061c0ed4ea58d862a3274bc6810cf13a3e1e18303081139fe279843308dd39d62ba856f03424432739c6290e11389e35f84e90ed937ae28488cc9b4b3f5453f4d8fa0a22a3a6c1c2f306a935c60dd81bd06ad0aee15d830c975b011c5d6424184820a126b5c4351765346e12786789a2f1c8454641ef83de0a5267dc5ef0fae068c2a84cf588b633863908bb299a322cc3eb87d30ade0b842668c8893df18a44f74ca9a1321eca651ca9d040e29a264dcaa30da62a72648c0cb02c531fe0338017139531763138644939f2a3c4e78a8a98b337cc55e85911595314612183549867142422d843509ee3f146524c2f83722d0a602c2f1013f019c04f43b384a60eca5ffc6c120ed292e18f8c0493e71a844f9473d8d9a346a39dc73b01361cf2523c0a71fb9290e2858f30947f10647134a3b8c4e3242019c02b00650276015809c946f00f484243b5863e0ed2519c03b1d1d28be1b490ce9457272474b4a278c523fe2511c3611cfd286e37c8f7a848b1cd412247c9814e1f224dbc03d209924a61558f5492170ba477d429983ea0a623e5c0670032005c00d890a8237019c00b801b0032260a07dc1bb06b902be53d824715e502b60338c2e813f00644db408f9e122b22046c84711e101ae1d480cf0685019e0338a2680d3007410d89a680cf01a4523806701f602b4057806b146e1a346c187708117384c22340699b1e1e043e54067823628cc0338d171495019e0348a47013e28ec5218717023628cc046808b011e019c51f87a70f5228bc51185d70fb101a608d8a3300d2290a04fc06b146e027c4948443023602340478a2b0fd61e8439f8a1a945701ac51b89290d061e5c3cc837d17fd286e2328e569253046c5198a4309ee027c5158425023628cc046808b011e286c4948a4a9437046c519808d0116023c3d18a2f0bae142c2c38e7493bb071c66840678d86019a494c0670b361b0c51f87a7145e142c739899e8f971f2c521811b1466292c4948a3f13ba1fb250bcff31c91277603387110e4242b451d4929948e01ac51b87cb148624a451d878312e625ec59b8c5918b9267e2eb858b0c091f2e523811b146601a627b878318161f2c52580670db21b6c2ed80688f971e8408d87cb1465255e5d58d18914f0cbc19b831701c91d5e023836d04d5027e08d8a3300d628dc3ab865701f6290c04f87cb9a0628fa3abc06b146e1d5c523868d0d221a0c5218a1b1476116c08d8a3309ee176c38b8d5b12ae41ea3abc11b146601ac51b87570d02290c3e58a3f18e636923e5c11b1a0628ca04fc06b146e1afc378809e8eaf046c5198a3b00d628dc3c1897b12e62cdc2ed8c5c81f701ac51b86bf0dee027a055c71b1d4902a64d38c8f003a3f4204fc067149501a608d8a3317a624644ee809f133e2e6430587d31646453c6f54067815230cc4c58c0b1ae230cc4c588f711d6046c51987cb01f628ac2cd87af00d2019c1bc85090a4a033c1a180ab07c1097659187c88157046c51983a518a22f8a054c11b14661f2c07d8a2b0b361ecc4c58c0b0eae262c47b88eb06be046c51980ab0152097450d836d142e2c640678c9a8f9703ec515811b1466166c05580a9011a022c0478f7d114e0d7c6518361024a0d8c50d898b142e31fc47588f70a122c6451d8a27019e116c3e54ca3811e02340458f7d06ca291a619c0fb1456046c67d48a7914e03ec515811b1466166c65148a781f628ac08d8a330b3630cc4538a47011e02340458f7d01f628ac08d8a330b3623dc6578b19142e033c515811b146602ac054837f1937314409e48a781f628ac08d8a331123166c6b74107876e264a07dc11b1466041c5238a271ad6023c046808b04ba3df407d8a3b08b6176c1be88a70202153c44888f498e31a4486b48a7823631c4519489197961ecc08c8ce1144509760358a370d2202b4054825c842b174c2a14107820e285c047808d0116326c7be86b91951041e0838d6b00d628dc67a8215114e03ac44890f299eb041c6b580ad015233d407588a706f608fc13f4cf599ea0d7c879cc9d011e02340458c9b22c133d607d8a3b023628cc6b5806b146e02b405482890d1e289c3c18a4308b625d44bd84f71796305c23790f319e9396e07b8cc987020d1264dc06b146e35ac110878312ea2f2c3da8ba9875222c61ba8340820f01ac51b84430f02046c08385350a7a22c45a5c0f70ac122c6046808b011e3df43c186b98d7225d2083c585193503ee6b580fb1446041c8aa425d8442) (ReplayFast.packedGroup 6 0x345c93389b113da28847c88aa6a4cf0c4c1d5839ca4c70fdc04d8c410b0648b417782f30ca610940498d5902c6107422081850cfe0d1c931868d244e1414858526387ee026c1f291ff24d21a3c9318a13154e2bec5648af515260c4c93352698fce14143109234a4c70fdc17582f30c760f943a1868f24c5499e3179172a4cb04fc1a681468477488493283b5152e2a8454a8a9f154608ec54d5265951e2a2c5408a87151a08ec54152638f06284c4ba897b1816306460b8b371e961f5468b91671f222e065c089b0a2cf00f48b38ba114010f7e3d583dea4c31fa43b9869487bf1e8c1ef51f18d1647c292fcca314fd497665d89370c8a482291ed23d0b05345e68b8a8aa4b72bac57c8b01156e2bcc67ac6c919e949663648e0ea4af0df43cd523da45a14e21efd1fb07ee08541ef51fb813248f21efc3df0136025c17982ef1882160c916853923f6494434a92558cfe494e20e8464a4a3155c3ca8359249b032c0895243931a39da869cfd515422a745538aa514d229fc36490d2a3f70f7c04b922d0a720b9417782f30136483c1f28425249a154c2aa924324a2007c20e811323f5494604d809308ca032c8fdc67f06b247fc1af91fb0f05493e57d872115e9490e04b922d0a7215542a99243003e1074089867f17761a6a921c097245a024c4b4815d00ee48fc921524da41a1dcc3c787e8a4972a8454e8aa513be2a8a906c4b50a050f7e3d583df036a26221efc3df241948b6064922ca39f2b1c5808509239d49268ee91e720a247a2923c9bf0f692626028844f003e2622922c4b5089d490e0b18c9101922eec1138346a483356430e523f80ea01dc1f0520f8f56483a915c3c11511483e915923d00320bac056920f0ca607e291ec1bd036a160c3d38c40a41f1e9c9158c41012e008400e920f089148de4df923715d948ee65d8b16a4732ffc57f523795f61b0457f52358fae1f548f3871723d148ce53d8aa507662a42918c1bd036a160a917ca9d153e4144551522d8306058a915c0990f5648a604d83f6a44f1a343488fd5244b2a7c54d8bf11545488e5458a8717e22a3a910cfd5154d487e7ea8a9f205a2a828aac09b013200743d3824d03f2455414e807302c6160c26e84df1a654876576921d15fd2fe61898bf8a43b337457d521b95162a346678a80805f00bc3c152198c5e199a90bc50915894856561862f1581484e2848a96a4230084223917d03f201dc14e520f80ea058c906c3e516ce160a8ead1d5157d482e65d89372412322c902520995ce2b94557920788b62e82902c64913e62a341038a76a3f725d46058c1323f6480e57d902d15e947ee3ea91fb23f200ac4f98a3d140a48067c88a8ca3ff2be48168af2a3fb47e43ea51fb99161f548fc8b3d1eb33d6457c51f995ce1c8457251f794261e328facaf91b122bca8f9c30d0fd21dca8f8d02923cb479457f5029a05233828f7c383068133864df8af115ee2ba48f18ce0a3db176c57151eba3d241448eb51e98bb62b6a8f3c5db15bd47965718bf115e942565788af723c61c8484a51e395e2116c55a51e195ce36245724c8b99162b9c3178ae4a3bf2bec6c48af4a39f473c57e51dd95fe2bec6818ae2a39f2be456391cf15c1476e2ed8ae0a3b3414456d51d78bb62b628eac59b15b1474e3148b3ca3a32bfc6918afaa39f166c2a251cd896a111a8e5c04100860d741f28093012a024465a871102361f2c816892522771e9c89d51c98f661d348e3c4a31ed1471677d861ca3872bd42c88ace911b116c284846f0ff622328e0c20706c2099a49fc93f21b506960d28128a37f08d4392c7250ccd266e4cd853c8483084c12051bd8d1e433a8ddc31b110546e634286789c7b053471e4e8186de3a028dbc10d071146d636190eea0eb20343609074a3670edc08c903b073946c61db8df4a35f222482c51ad8a7a04c429a51ab821e0d6a8d4c3c10815469e1bd803f027d3c5e17287728e73072478b47378e721cdc63f47758eea1db4162830ca34b2f7460b826908ee0bdc2748774a347218440c51a187522e428cfc3751ba9376e1828ddaa33b06240ed519b86ea1fba261c475098611e2187c287050a0b04187519980f2111429a49a7934e03f40398226a32f0dcc0238b7089af135c23251958aaa3f7429c519384360d128c8cbcd17bd463e1118ed70cb9186601f8143027a18642ad518d8a1225da889c729222540568759014a20f142488387829b1b176c2cd8d8d0f6e46343c3897d123a35866b08be8a31b0fe45f44d8d8b36176c4c5898f181624746c6518b8b2215d23b4c7690ec60b327c8c3c1115a262c895840b1626325c1588ba302ee3e428c4c40918460cba8c3c3751dad46161b88a5ea0d31894834861aa07f0afc14e4bdb92d6189c5ed4fe592ea2f2c80e8fe5207e460e38e8f66a07f0fc47f6903f1042371a7f2d01d12ea2f2c7f687d7180e17ac4108b0d1fca371a8c0c77b07352d965b28cb8a2ff18bc3844a078136281c852517d849a08fc34e517b8ece187a8bcc85903a10f561ea83d300f145de3528d1ea2eb19e472e867c991317946d44c458faa301c64444bf856e3112156c2b30559019e03384be9daf019c76b4f9580ce3e52776c0671dd9004603380109397019c4e5470380ce1c0a37ac0670de9271e03389c69387019c4e149b380ce26ca00cc0670031))) (q (q (ReplayFast.packedGroup 6 0x4b1c2c152118132310404b8653242202440b085830ba617cc4d78d451a462a8a964c711139f349c4e752c783561882962c0f523294b0e1f485db153545f629c86251df604d4075812d06b645f402152c18736067c0aa4dcd9b9a29d295fc3a1073a0b6414a52bd81be00ba95dce351461082e8d1820aa57300bc0bd8d34a56b031c02052b3957e4ad456442778f4e09da941cac9152633045324ee7a5463b9a925c1610121272e3698118853f272c121835506ba0dec9264277853e024c95992830d2a10946ea827706be174c6a2924aa56f142483252b5958a414456051d995b2476456f52b3853e1a7a958c4df1881260e6998982a55f48fc1a3429f8f4e0a7a956c3b7074146de1ae8355236e0102955d22d068d4aa657a8ca51571495654f91e91a8926be56e929917d10bd61ab83550082092463f429f8f464aa44d78093089201dc2f885f324aa1a6c2e98beb18fe0c24121835506f6276c00e829f18ea0bd292ad2551397005c4e5809f06b9495639a824f24a926be9548093084a112424b89af0d12174c869d25b19161e0c4ba897b1816304c60b8f4b0fae1f4c8fc8b3d0c8a00ac15a924f13e628145508aef15ba3c945cc8e48935f1a6c02889af0a621584869837725020d540f9896c935f15e429c90d3205603c44ed8dd3135d4aa6941809304ed4a9e57c8a7b16022a4431486c911a94a962c1861d035648f2951c3e9153909de7ef84490b0601d425a8c9106ba0d5c13b869b1ba619cc338824f0086139c0b08016a543160c6488beaa53f0fa4553529d8e42349a94dcaa523ff0fa48ff529987d22a8294bc2071525119e2d784669dcf2a745758a8924ce3b9c3c15295965e25ec921878315494a4e81987b7125a3672948d2910e2e1c54577529195e21c8457b40938f56024a947c5f109cd4a2e34684488a8b2b1c57c8afd0a8a2c0293fca7715663aec52f52758bb62b7290fd02d0d9e1ca4515521ba05a47a2901c1b918fd024e3d380929b7f14b464049cf8fda2a6a2bdcaa9157a353456242ef8a122b22049c2ef0ca6024c2c283e5084a15ec00f84430f4636fc4e786830d22480c10a8efd1a32239c4758b5b1316486c93a9273154115162848544a40716141f2818d06f237641a283a9019e42b685687b7240542b64c588eb12a21424294495192a22b0a4e7c7a30ca616141f28425215a487c8ff8c99250e273c93acd3d151e3614546521f8d0a10942c291b1a4664a1c1da874b150542b62c2818d1bb249f469b898b11d6302c93f4dd9868e0d041bb80fc9b7f15ec04987a305de110c21286810d1a16141f291ff19324a1c5ef89cf8e962b224a8d02d158106360c6818f068d15ee17780930b0a4a2c2d7852d0b7242b42bd89e7128f1a443418fd515422a9c54d8a9f15462a546df8d848af716e42d785330ca616141f2857b0d3a12644e78dd88af71a142d785330ca60f9493a85b7068a15ec1a3834b069a033415f81f912a2251a856c09325160bbc329868f0d021a342d7853307ca47fc90f89518b7216bc2c283e5215a0d1c1d489509bb32be45808ae1156e2bcc57e91b11b7f37646df521ba4362a3a946cafb15722bd46678afea517320404952899faa4a1e54b92131a693bf654b83b51505273e77e878312ea1f545e589cf1a7a498a5e1cbc31a314a1653d8afd236a2a42940c37706890bbe3d382eea4c306e40da80cd012140ce5ef8a9c9e2f0bcc78b49e78fd63092177d26105de024c25d9033250214b42dc85af0b0a1094224802113ce0fdc3f580990f361cfc1a5837d0cfe1a624f3c6930d0e279c1f283f703722db493dcfd515422a7455386c924f5498604984bb20664a042dc85af05de16dc2999261241a02641fb526187ca0fdc3f4809924c21a5434f873f24cb091c33f5261872e1dcc16082c306160d1c86942ef812612ec81992810b7614b42dc85330b5e026c04b82f305de0b949069285003e008433f926103ba499434c87eb24ad49963498773007e1e449328d96a50b024c941c4bb089125463c1897517961edc571895114c94a0604984bb089d49fe3c18d19158d49ee645927aa4fb2b243a58b00a4f71ecc4c58cbb0c8a47f293ccf1f068d24ce41086d9196d024e3d387ab01251c4e18287130d8624ca93bc553244d46c65528af916022bf48d88a90a4eb3f545508e1515452d8e57c8ab715e629ec531862f0e42116c0238b6285d72acc53b8aef05d6297a939d02d153e0c4c1db8ed10231046e39f811aa3671a04342926b0b06052410a91b30faa1e0c4ba889d1e322fe45508715154549ae258841f088d46ce5528af915fa2a4418986c32365498e54f8717154549463c19232a41f03c407783dd059a01e210acaa7076a2a4a049c21501250f7e07680cc85d7116c7d14093a4d60fdc04d8c41241e0b9417582ef05e60f7c32983e5084a158c2c187a3245a498c29c851b088611149288093019605741ac807906be0a8c16683dd06ee494c2b0867f0bfa47fc901927187521e34707897512f625f44bf8bcb182e303c4058d371e9612ac9378df71ed149be7a989a4a4db2a843618aa2a4d702646209230a4c70f7c329920f07ca0fdc04d82f305de31042c18149245a498c00f80cb06b2494c33f926b1fa62db491387950f2212d430d526b86be194c9348347247e111a934d1ff0f0a25d4605889d0faa) (ReplayFast.packedGroup 6 0x14c43ca83429b7f30943c883411903325482b4947823604bc212873b8f4e119e8f28ce123d640a2188d0511539046e04a8051025e024c233855306221a1c7ef844900ea12d43d392a50be217cc26a811a8afb0ed454444d5a5b2112e1278354862302540288553206204bc233831125161f9403a84b50c4a1e6c09a9068862302540288553025e119c2128fdf089212d495285d30f4e1f5c951929f259a41446704051825e014217acc95247e0d02097c7a3025d07de4758526825f02543468c81025e36fc0fb85af0d1a16143d3894683ef16bc4f3412f9d7e320404a812f0d0649da097c0950d1a1a446408ebf0ca611143d383dd012614e4097868d0d061cec913844b05e904be07a80eb06fe04bc03c80431f3607dc18842f58a7211143468f9709aa4b5c2c1928f0be63bec312879106ae031c17a44d5988215f404c84d523893afe64080950ca6024c75f52d78a0a026426c923c9d7f2f8c1bc834501ee03c475f8fd3a422044a75fc7a71d7e3102640c0950ca6024c7e98c8124d601d425a87a725ae1a34348868325ba1e5496d52dd8d1a1a0c348922725b24b6e1ab8c910b06174c3eb857f1b124b3296cc79106fe41a296bc653247e202296acae514ea25ac54552d3908a1912188c31105994b461828d74a58f2bfc2cd8ade84ef0d1c1a0838501f9025604a82770b72320213bc09504ee194c64085330b5e4b1c967caa518e62b82963c5850b5e1e0c4ba8bcb1cca4b1c9444e659cca2a9a963cd37068d326664c87b6a55f2a9c57a92a19ffa2bfa8c8d1910f054a263db83b1192e29fa6cccaf515fe2b8c6cc8ab8a4ff0ec41e08a7ea4e3043c63f524d8f6e1ecc6ce86c317be2a8a04ac7a3012949067ea85810afe340c54d520d9cfa011c0e8515195422a5454f824992f61c8407fc62f166e226a04ac277012a1a0407f87a70126454412489af139e1c8492a42498d024a6c21286810d1e158c92085fd0a361a3c34084250ac60f7490686530aaa14e407a80eb1366472c097824903ee027c3b484ff0be2186a097c355025e0d72920c5fd0a364a6c8e7920d8f0625d44bd897f1796305c59b880b1e960bac9068ba1205a116c907c3e9152948364e48a9f14ea4b3452e836f15ea47ce1d88e7717be102c25f86cf03923da28e7c555205547260bb8410a2fb2bec56e91651585454613b8095088e49ac340868f01fe1e9c3298093084a45f4223807524d64a6c509878512f62cdc8a885d3236f1f4c3eb9155a2aa4a628a8c583029232449349299259a1c8431791510ccd45f6957922d0b06174c91f929b06821e0c1bb897b0fa6305c17587d722ab1c849664a078f062e2c75d4a03953e046454549838d861d3a339cefb0c3d0a7e94887d2812b03fc3d3827701260254342829f0ce51d9e53086c314bd0a7e94884250fce4a6c5f5829f139e17c43b3923d0b0615549264767a52211ec26a917d0c4215540ed878302d225d44bd8823182e2cdc7a5928d0fa61f5494c92cd0c5e27ec5d086b105ba26dc36786c30da22744591429f98820a7c8f94673a4d6111c03a92910fa6174c950458195460ed4547457f95420ed454645078ba6160a04ac2770126194c3d380ff1306111434e91b70a0e15fc2c09155012a4ad40868a028b0331042fc811b0b06093c50380cb819601022bfcdd30ece0c4408d82a1012a0d7490786730ce203342c0857f09cd46de3f382770126194c3d380ff1306111428d869d084a158c2fe91cf241a17c48aa8095256a032c08685832562137426a867f0c420d3c0ed834502d208549198a1323ee25d44bd897d236e2f2c6cf8c0f014e49bc9208aa1154629fc88587150d864722920ca1307620ed47078ea59d4a2a3a906c7e713061a74620925302361414127917d0cfe1554388924d23e72f442c151cf84ee024c32987a701fe260c222869d084a374c3b3831102360a842f8809506ae0d74907835f0ce619c429c80cd0aaa160427384e9236e1e3457c8ab714f62c0457e8a630d863aec47989618ff625828dbc97b1b3e305c93f91b70e2a1f543a686c3253d46de55a8a791d7629824c1c447084a1f9c91f898322cf473c3c1897525962eac57f8ac522ca2b7a4c1c447096a01d4935869d130632442c185f124a6046c127867f05da07e495a8347236d260e3b3811b0be2186c31083570276157a3b3c24f06b903fe3d382770ca6260c340868f0ece03fa641cfd516c72a8454d8939153d1d9e04b86810d1e0264620921101260d74128801d06ae0d7c0fb822f0e821d0c0c986530c7610943b3920d23e60a8c94d878d12f6302c60b8b371e96459c4d789cf13f6444c4e48af515622b6c8f48fee8ecf146c340868f0ac617f42f98c831ab226cc15192410ed61d9c1668b630c3d490615185f30bfa146c2b192c724821da45b1c55516c61e344bd8c17166e0bac4fd8af5259a49c207fc0991882111c25a80fe8c334a2414ecaa71536166c54b40ff812e01dc14e807501321d04908923f23e617cc9638583029205840d580911bb218740fc80ff0abe08bc30c835f24d24a6496689fb166e25ec3c183e915494b361f48a9e93071e9c04c8c412422024c5f58982a42306ec966498384ee1e9c908869d0132111404b873f0ca60c4404c8465012e34cc4c182a102c2044490780cca59b06cc2c152cb935e1c544e752c78be6)) (q (ReplayFast.packedGroup 6 0x44c04c81ad0c45064e0c9825093131e8c3d384670f5604d421285851311349657a8afb253e40b239dc73b24f9320e6938aa4931349f494d873ba3224a1a2bccc971519119e09a85af0b7210942bc84670e7515e62bc81350b5e16e429984bb0b0a10943468693251600843d387ab13120de44b64989a4f645544e747bd8c4e226a2bcc1350b5e16e42c2842508ce1e9c3d5925b04921e0c4ba897b17962cdc3d992090dba1b2493a90d288cf110c8e2441f8d06113a150c68d089d0976468845b1a49064e17492ec827315e409ac093238a007c010841f02721e9c3d181350b061eac0c9825d08ce0a844c492110f7a1a2c640c29f2492475a3decbe324810a8620f801f0ca608ec150921117c5119e6ac90b1096a1414922809b0d061a44128835d06aa0dfc7e9425d8326107c3d5801f1ab21094221843f04ba119c640416382c648b449180730f793206640921117c63e6a640c583245a248c91e87951d6909762a992d70c39064e20f80210f56160c34686930d0e064c640898883271a1c349841f00421eac00f8d590326320412e4b678aae40aa12ec6870d261a342c18163245a248c03987bd1905064e2a9917a826b1eac0c991c50f4e04e40498dd90136025c09a85f884771a0c348823a826b04d46ec85d325ca49142278b6704b91356645925c84bb1a6403a84d50f2a112a09acdd9012e026c2fc8dd9013610fc2828443012e174c00f85530a7204d43c88b670d32154c26a80f504b904d62a981350c4937662e98e651dce2d9c8148021003e10948ee9237089e490403a8077044e37641d487b5131632ec475917d1a4627ac574502980421a44341825120ae489a773ce650ba6007c212844323e21fac72189db17c63e5a75ac3431f2d39962f885f30035312e8148adc88cf1a2c233476b8ed627ac5464b678d160a7a3b5c9eb1d6629da012cab314ee2a34561802514bd064e3d381390f56064a09ac5390f36061c09a81da8327174c0c9425d93b60d5a0c9c687236d04e68e2809316ce04e43d181930f4e1eac212825d1d6a4b2c8f3425d83261e8c3d387ab084a110c8b34193883e160c3d5801f03261a7c8e8869f245a262429c85551fa62faa0c9c41f0f461e9c3d58583003e356422184410326097404c85050fce188212ec65302c60a840b487a30d0a085421291b124a246cc77e897512f625cc28485a317562f2c6cf8c1717c2402c5f992f10b0215fc7a587d10d8637d43a7874d17f60abc12e41938f46356434e92910fce4a6c30f855f0f061f541bd897b25324b341aa8b371da904e68e28b67012604e43d187a70f5610940c98769a59e1e0c7328975182626bc97987d713de475a30cc3750685064e20f87a300421eac2c1801f0ca6110c340868f03263204150c9232555064e2128fd50c322a9209ccb67238a007c20f8d5922f61e8c3b58583029200843d387ab012610942b19103012e064c0ac9211054249a433086890ed2113c2af8077247e089c09c8ee706ae0d7c62592a71549312e3c1897512f6302c6098c1725ba3d2c50289cd2532480457d4769a2f617f43a18021084a146c21f85310aaa01e43b483a907ba25b41af835d045e47cc5808af915d61b243148c4aa3e71e0c94a897512f625fc0158c131796227460b880b1e96490c97987d523e618a43228ce30d4e0e7c55352f3a54627bc94f5243940a4a6462287d505aa10223b4c5fd0ed207ec1ae8357045e0d7c94a8aa516022be457586c9162e2cbc92152958f0625d44bd897d12fe2f2c60b8c0f10163d2c937929525e6474c8f9ca9d15da47cc52d52f3956629dc8cb8a5ea52b4a8c8e99298a2f745ec30e52698d3647469088beaa207160c3d58923245a058c4c48073232a3f4c8818689044e0d1c1c48356a2072fac34d476b8126471400f8021083e2d9c3d387ab0ca61a0434787a30b0632048814769859a1da43b551038292248c9168347253647dc509897b24d22cdc907929922aa2344966476b8ed61882640c0972422440a5b3c7a30f56471404987a716ce320421285d31d6b474491b8eb499031e9c212844322ce1e9c2e9841f003e17c42f9801b252a1a14978824f06ba32041aa52958f4e0a7a5b3c7ab0f4e4bcc2128b6725464a7c94c86290d924a5432252f589561ed2979c5d30d0246da75aceb50f0625d46098bcb0f6a1f5c6ce89eb25454bc62c08d230afd4bbe541820714d94bb617182cc9d6b3ad457c52eb8a123292974c4d909ca1dca973cae917e22b6296dd2db15dd4b962e98683053d4b7e5f092dea5c70c343b952e194ea1c8453b52df994a1de433452dda3a627ac3649296a5b72bdc5f88adca52f4a5c53e528f8e2a2bfa93bd2c7158947f641186b2a3d70f046fa51c58f5601425aeca3d140a2acc57789cd14be29dc5ae82ea82730d1c09c834084932c0457a8afb157209243c150298b362b0a6d9c59b1b652c8659089f299030ddc7e9494795f2287c53b411b979e2c92028c7a300a1025695191fc80a304bc04a809300a2046c4a386870d1632047cdc7a71f2f3f542bf8581153a29a453f871520e932067ef8449097601dc3458f970a621e546404f978a7203c48158fd317c53afe38a8aa09b7f385457d494782360254028812f0126251c3498dbf19071e9c64149e38136278a6dfd28b0d2636fa640cc81068936fe03b923f1b7e) (ReplayFast.packedGroup 6 0x27ec5d0902d05ba133c4db8455034e209446b8391199607ac11c40ff81fe1e9c09c92490f06322c2e9897518262f2c04982cd0d7e42343d9858514061c3425985830f56324429e922d036a2faa501c97517961afc609864703f62ea494387ab14052eee54683b715412ea603b9186859b25d460980931796158c3d582cd17522eec3648a03940625d460986c916f62f2c67188230e42474481686b3071a28825ddc97517962a8424991fe975316dc4ba8bcb1826188c03c8bbb162e338c0fd8ba8977714f407b897f101625d45e58aa109262eec17b9299230a36742044bbba322174c94e821304e62494245858319222eea166c97518261eac4118bcb1816158c151830b254e47fc3648b1719c607ec1d482cd05161acc68b87d124e547fe4bd8b3712ea2f2c51e8a05139a2bbc5598a8d221e2f3c8ff9244a54f0a8c4ba8bcb043a4a745d48ce2a53b25ec59b8975179628f450289cd15de2a848878bcf253a4aac2ef85e11fe62c9294ecab315de25ec59b8ec1009e116c623822f253947fe4e68a3d12ea2f2c28d91fea53b0dd413f5287854625ec59b8975179628f450289cd15de2acc546910f179e4a1c922d2ab0bbe17849225287951a273451e82a30a36158c8ffc5fd250d3cc610e88b081ff1e9c09c8f3115ca47e45578ae701fe1e0a798c7a70272322c3c1897512f647fc6098b3713b228445248af515f62ae45648f3113f62e848168c63086a33bc366929ca3ff47fc95352ab95b62b744e08a3123a147fe4ba8c1323fe1b245bd8cab144a474455851ff92ea304c8f8897b166e2f2c5d58a3d140a27345778ab3179e318c65582b523fd4a9e5608ac3145226e48e8529d85ba078c82989b71dfe4ae294dc81111c601242615295a0b632da8a1c1fb22854a2e0248478a4032f7c54f51ffa3fe48046034f3195ea2ae47988ac8a50f189c5898365192e1b743c28f6912f6487c59b87d1113549f64c58f9124f70fac8b6526991263e4292ec72b08be19922a2c3f507e6151267cc6dd23e2211467c525b9efe21140265251982622747bf881d164621fc58681a1073e07bc1ce524982721a6a922ce091649490e05180a5081d3fc67ea8a9c9ddf238427d42d38b4a3fc2131ceef0faa0b4c16e8262a483177c2f08b0d164616841e287b6a1b708d439690daa47b12ac322521f92fe202c4ba8bcb078a37dc3db510f9796304c36e910f18b9484601e803b0cd148063138975182647c44bd8b37179e30445e58bab0fa2436c332803b099e47fa726c2ff1c99354e25487b283d30f240f448538b3e214a049c4251aa6024a8a2c2bd228945b61ec916ca3ff17bc5868b2323e7169487387b6a3e310dc36e8644a3bb132c87a51d192ea25ec6098bcb166e2c5c4f9892d19c62e845e7902d0566129c0be905283b7304c5e590d4830306ac0c081daa38b081c58b51b38e42262c49b905f243104e63d58139154a1e9c8ff518f8f4e1eac94d502989163f4a283c22f232d064e03b918e82731e8c3d58e65032604e434e82210cba0cf68c3923f116109de1b78371149904e60c98e650d1e09dc32e86fb0e0e188c09c42778446086c3d587a7027216dc311853d00f20cf47e88c91256a122c28391b6827340a43d187ab0f4e1e0c8d8915512ea25ec4bf8bab1796305c4058951180e09dc57a8a7515de0ec473b83d906de1b4409c840aa3632a7c3908aa0a053349c3d587a7153e2a845348a9506de1e2407fc0ff12f5064e3d587a703261a3c8148d59a522349a0c9c7a30f561e9c0c98d59253d4646078853ca2fb349c54b51679a4e29fa8a8c5a50b4632da75acbcb10463ad46fa4ddb8762376a4e3c221138e1972086c10d0081194632886f31dad440e0798348a1a718c433250b19c1a133c4ad893717412cce60c8bcb02322d7c35f8b32a15b11645d05029952a2a7c55189991541188e07c86229ebf20044728f5ea02b0edc189839a834b453c0d24f9b86d20dcc5274e53846a394a7afc47508ee128427e4ee783922c92760c5af239d3ad61dc83bb071a3b047244eaf94ea3a8e53b920714d5399632780929ab3356453f8dd99a2e349a6acc7830ac625d46058bcb183222748a88fd51a7a04642fe84ab1ab2376494e8a769bb30edc18983e91d460da481687d50fae301c5bf8dff147a28147574d77966e2a5454f92071541356657783e924e52d2e1d48e4693cf208c35849899be2325a3b4c45b15711cee3eb91e9205a49d2311c5b70a7917462c28c988a8b005c7af452d8a12200a233c3c71fcd113e29a8b4b0a79107e396866487c72cdc4fd42a18e42369a13bc7d7180e1f54816872d147a28144e68afb156629dc1ec845b0bde0dbc80a8821196e0f0c25f8e0e84772e0c515419394261e1460587d51a2e06348168a39140227247c88af4831b28f450289cd1f222bea09cd14f243d04d616383e280a304d425d809300a21a1c345841f0a5a16e42d787ab0f4e279c92040518f46024c09a84bb084a1e9c3d580510272113c2d7876882731614212868108861cec2a2409388ce04d425d8093089d04be1e08a9081271e8c4c48691026a12ec23382a10f5604bc010801f0ca604e404984250f4e064c2da818d0475064e2c280790ba2064c13b83a920ae0de41178345019e42b4948929f259a4a649268d772431064e1ee819306ba0d543c8879506fe)))) (q (q (q (ReplayFast.packedGroup 6 0x49f27fecffd14fd25864b084769f733cac44d40ab81fe02ac1248fb915fe2bb455c862708b6313c49a8bf118262b8c0498cb49f730924188869901fe02ac311837d0f4e1c1491b8051196a4b6c91191b302313cd621a8ab49ad748dc9488d6b15ce2ba479a8aae9ad741449538ab523c635aa76ac9d914922bfc5768ab905d63b3e38b8afe9d6b1c5c5744e41a53e3b3a619d30d14c926d63f68adc8c4726d407f8379186639943488623032616dc03c91910a6a155c1f0834104363f448148040986703fc4da824918653666128905698671e9c3828051196a30cc8f24cb58b5e154c29a4c339c824b9a4dac7a701fe09244da8ac915722bec946850908b624ec45a854d020236624dac7a701fe09249488cb5186626d44f88a25152a2acc31787d51e4a0f9475a9057126a3b52619d29106f2116c6938aa1242630ca79ac62f199e24d45e588231bea40943594cb5a5220de457b921723c630ce3178cb5186536668578be299c34ad44b640ab815633845648aed04922bfc52489d90bfa158c38b8ab905d7142421a87bd046224d436b86d505d5338612487a719160c4467089c513fe2ba451a8ae723f2482449a90e31d6a1f52670c7a7049241449538ab5086a338226ac71709a930ce5f1810126510e4e12486988157092479a8aed15922b8c284862715fe292450889d9157210d422d84f7186636641c985d90bba232c4648c1316b62d6432287bd056a02aa673c1fb19cd3cd61248f3486230c445514f359e6a2abc5748abf15b247548eb8d789e6b4a9c82892c7156a479c5954e4186f241449058af684931e9c1244c1d8ab239025b3c9b9145227d45368a8312d60d841f4926896bb2eac81349f3840e220c4938b5891ab10d41a18341019e07ec60e478f83e6010a3b2cf2507d20ec431389351276304c5e588b519d60f643ea8ca50e5a49423b1ca97152a2a6c14e89f2849303fc349868d191609243c787630fca01443b28a9f14ea2b9456d8aef15622bd436483b111aa39dc5908a8b132210d44058ac11e6a2c0c52e4765849203fc3f28665a64626ba124c66524aa1d9433280ff0d1a1a4c1248aa715f627645088a4915722bb453e8ae3249e47b422d8e431ab60974532888f1192040402387dd08ea3dcc1f28f8508662f8c7dc8a92849303fc34686930cca1d948ab824926562a844e68a05147a2b742ed8c5b235e3f545b385db08b629dc51e8a05139a297c5ae8dbb086626141668be8a6571994991c721139d482e0ed893513f640b411783e520ad455e57391d71b111d9633280ff0d1a1d945728adb15de2b045588af50d9210d47fccff9108a27aa3b2c66501fe1a34645876515922ae467ad24f23da0bea3b2c0ff0d1a19943b28cf504934c9c12487d299eb322c67a91f923ae0bea67ac43519ea2b7497f89f38bb62caa3b2cabd264a1fb2332c0ff0cca16bc2a9861b0a6a1d94028466581fe1a343328a9f15ca2bbc5608ab115ea10d41d88b208ccb03fc34686930ac602562fe8c8b265a025457d89d914922ae4576850908b6493c21a8bb30cca1b2c366893505d72eac9918d18812b4cac175809489ab4a8c3ea42eba65a322c21a89f3139a281451e8a771b3a4a6492d87d51e4a135436e920b06f230942ac80a905d607ec8ab88caa417482c68b836124f9135626a908293e710d44f9892716b6481a996ca97264a349a995ca95264e349a994d089045e0d52991d3230a4d4c9e3908ab2a64b1c84561532382f604e2978c0e125e14c86551880514d14c7e26f8490a63b2b740e78a5ea6372a7c5518a95199e2a8298cc22109314c5e163818500f148f6253923c93ef18bc4fb531587622a72989c1af03720512988c7b30f6e0ec464d530f9cee2a8a986cac9195e2a4a985c59b15814c261b48978a60f28e4982cba914494c0e3668964a60314f44b68345042e16da97fcc4b15f54bf657292eb157d4bee5548a810a124a2a97cca9f152a484c6525293a5260a748ea8c4b0d9239da97bcaf525d62b22311c0730c454bce5ef8a9aa5e3036404e52ed8efa3b1a972c2c7058609fa96ec365151541de83b85b6a5970ca4324413980ca24442d540ff81fe04e434a52ab86ca293a0c3c18703120d0a953cac520a22b2294ec50f01c546ee74f91bb16394a2e18988829d43304c60c8ea111754a1e4bd9273966e4822924c811251547fe194802e81ff1e8c07f51f587560d942044c1195360c4c54342498bb62ab207fc0ff0f4e47d409c8743249203fc3d3824923c2322c6088a39140227245588aef0f0625d46098bcb19d647fc4968ce302fa3542608cc8b04a648b462d845b1ba21e0c080803912ea25ec4b9897f18262f2c8878c17166e356c4058c1123fe2ea45e78ba1188e1f5c11783e503460d6c0448b0d06be0dd44448b231a2e15e41e0924582ee4162916cd89156547fe36f8b0723a30acc3da51af8b0a16dc151845b0c4e316c3e987d71c061cb48d7881b11ea245c41d8e890c0e3d740e58e48a35f304c5e58ceb0599463e1f2835aa11b351453f4beb834637425d4c0a70142116c23b4a1799d61de428c4a03811205dc8d7470d8652149a166c493142d03fe8c781392492094c2b187a7191603fc51a89ff15ca47e455782cd15cd03fe3d3813919164924129856301fe28445248af515f62ae492782cd8f0625d44bd8823166e) (ReplayFast.packedGroup 6 0xa744f18dc117c60404784918d9a6e23d2868c8f71e1134de5d58bcb1a6e22ea7a3c82f01c53b565f48ae29203434404a42cf9e8e0b3c8688a9f0c5e46ba167cf470ba60b3c428cd45153d1d8e3498ed4859f3d1c3b185f10be6174c8d3921312022a5c2b187a3059e28844d889ed154e2a5422d92eb231a3c9447a8315062e2eac28c87d71b120fb44008b0d11ba335c243842710a146fe6498a5aa35f1e9c55047639e8e1d8c8d387a3154d469e8688f46a3230eac1898c9312d62932746c2f71d191d8e3d7831f21a21d8a8c5cc9314b13d1e04a8af31e8e1e8c04a8b010f4e02545638aa506261424441898515e6283452289d515f20edc3da81e9205a3c9436886cf1c913d1e3178f468b3b03842ce8524a2db03842924d2d8a1634b240bc729102d371e7f68dc68f2b1e5496c516b8bfa292a8abc50b23153e0e71a8f829a5b00a46964cc79c6a331a725c7271c95291e5bd8a46974702945d14dd796f6375a1d9c31f0765448e31791be8283469c0a041078626041a87ac31325591a5e1b48696a1b716e429a449b89364772859c4e108c93f3e24d90f4859714cc7e740678596019a857c0a3014a104281ac6f10cb117762ee81c70c0d40a638d914b0ccd1c6638c8b0c97930fac5e45025816a4afa808c3790aba1e7204ac7a301293c5678a87769bcf4a2c4474d379a6e2cd2672c2211161199628a8ce48327086c77640958156199404a8aa715ea064c6ac92a0832702549578095154e2a4c1d583131592142457a866501561f948098dd914fa29947e187a7111e2bec317888281fb156476a40958cca025405580fd20220de45b38dd90f3a032430a858324d61e9c0c98de70cad40460558d598fca2d9a07ec665012a02ac07e8dd91ab229444d88a21153e2a5c4f68a7f15460d8c1e08ffd13163e4464b910b1e4a0fac2d1916c9ffb037c4758893198239ac19b4f2b87820cc44c9888f11261b6436d8b8324f9356607e87a71ab137662ac90c89b4f156485940fd8cca17f404a80ab0e861f9471790130f320d7c3d380fd153e27245008a3915822a2c4b88a5c81fb03f451089ed24262a545508a5114d246c422d80470c5e3c945d08da7127617bc3ea87fb07d63d7a07ec3b11e5614241d880fd1bb20c4c649888f1126220c3179299031903f6527831307d203f2795c9b9145227d45548a8314aa29b41f48f9108b6011c4498d9108ea39ac5d74ed5870e1e7a4b8c3e912e103f652789a513c2285452f80fd1f21389e0fd83488ccb199492a4d6b8fd62d9a440c7eb20011d8e54d829d2512176c4c588f725f1135643a8962854f086c5a740fd8c5e222a04ac09515922bd455387630bfa02ac2b18ed515da2bd43f28ab901fa0c4c5b38a9281fb142431380fc812b02541538ae509aa2ba2153c095245e220404a8d6b15e22ac436983b1086a37ac73b85a50b46262c4c28cbb170a3b6c322877b21c64b3480e8d45073617bc1538a2a9ad702543d38d6a96cf0de43cc497187620c4c7134881a56602567958b6706f20df41bf8095153a484c53f8a6914a23f5c54a40959e560dfc1be837916ce02543b2cae507ff2a2c53a8a5d0a123f5c55840959e560de41d88b67012a27144ff8a3512e22a2418992a31c4d0256795837d0ec60de41d8837f16ce0d7c3f287810156158c28483ff012a26b44f48a1d149e2a0453386a108b60fa4792916b0eca220446588c921b616942d192511b752d9e54b8abf06f20df45b34fd786ce008a795c76301561f943cc40fd9e5603f21ffc31307620ffc31383131fae037c1988895111e2cdc07e92fa9faf0c4c4f08a1514a60fa47eb4921926e410c62381fb12413f5e7c8893701f93ee68ec8ae29aaf355c3bc88cc9d9f47b476787d29c4f0d8c06f888d9fae3e423b1c76315b619963d38664910314243138bdf1a4e35144c5872b0e5a17bc475888b104a148c18c831b22451d8e3b192cd17d103260648343068a48fc98b476398e61d8a07ec5090c4e220459784350f7a223432287111c4d0326064818301f92cd63be8b3506853bae9448b9f973e3baa77ec627086a233a3b1c76315392c8654e8a6914fe41d455040ab8f4602aa467d0350a451b1621a88ce8c472b0c7848adc8727385456e40ab872603fc05586231cca32d456d82490f4e4a443f64393849202ac57a862315e22a7c07f8ae50da61b1456d8393151604644c68ab11b3e13dc3a687a725211b162d78553196a3f7c02884bd25ae4a921c9c0ab15ea09245788ae50da603fc1c983830f4e2ac4577929109ee076c808462381562b043118a8b049202ac54f80ff0d8a409c57246c581562bd454f824915e228e450089c90da604644c58cbb11d62ac421a8edb0c8a08242848deb0a32149c2d280d92169188e12480ab15ea2a7c57880ff0f4e2bbc94886c30c461a446ed8a748c4703fc0558a9f04922bc457a87a715de4a443618ac1147228044e48ae519160e4c1c18ab103b610d44ac8b210a8e1b143a6817d077213b472487d4815703fc0558e650c463bf465a92269dfb03fc05586910c46092410a82490c4603fc0558e650d223bf42c085091ffa409481389b1144227b45348a950e2e438c1b083c11f7243bc35f86db0db2197493e81fb112641aa813c691076940963bd8313136228844f68a69152a1c5c871836121de226c36d86d9126e)) (q (ReplayFast.packedGroup 6 0xbfc06d8b2288b3115422c8b0e839716340e54d5198b22b5c57185871591343658e83bf196d321e86286350dc1223682a83150dc218dc45d4837878222322a1c68b0f3113262c385d515e22cac55a419d86fe17542fe8d5115fe162c0ce8ab504fa2b145958af108d71a2c9dd427d86fe03dc2ab8e5b0f3a09cc13e83551a1a051a0cecd510c7617f40ce846b0fd6390a235c021003a2bfc2c5837f0baa2b1423580cf068a1e3c2a1835488d72c645f488e707ca2f84643419d8c76354457f858b08d60dfc08a85110baa2744504896d019e03dc0748ac511fe2c6420988e7116615bc2b88b1911da2cbc4738be118a63b347a084c9033a042441b88d71e1647c42424c8786fe2f8c82b81011e122b1407b8c869aa311ac72c4ca18d164db2235c37f0a2217543508ca1175611ac6a88a79224e42526a8cca1182618a47d2864719422f2c1bf8c1321aa2bfc45c8ee703f608141a08d51092e0042989c13120ae321e643896c994323d428885d519421f5a773c5110baa3b9a7d2c63b0d4248dc36586cd0a22175445c8d511dcf3e943d28aa29aa317544e88a0914823542686d31326bd11ae2ab8ab508d62b12673cce70a4d124626e8490918f102420582f91dcd118640088c70a123b342a48d0d001611829e2c4f50c0d4f0e3138b06a783414456953bf8a12149462c858715ad4ef6109823f05094eee6ea8247185d4ee61b5831701a60cca9dbcc13162e080439e8bcb0c5224b4671923d064a0f2445d88190a2e3da29dac0b702f22c6a8b0c0f9070a155c8b0814689734abc04d82e709721db2957c4db255d44be1e08305225e10229d9c31f25114ec6552810715214ebe9cd8ac69f4339dc6ed898b14ee29cc5358cbb20350656342907c82d706540b58fa0a75b1b3c3688818924b006c00b8019124943de36c90f6a757074420753a9876229fa9d3c01b26e14e963458d10a7471bec3b851518d0219da6e3cfed22a2371a875c15507410af615e829a8bb308841c0834088bf117c2ec46c786061b1c3a7474d9f922fcc3a7874d21d60bf28dcc24723714e0e0879382a2b700f401c915a8bb317647de53a1807a00e4883539f839e294a9cec435005d4e6e55b843515d52c4655e8b1115b14e664d0821f00f14e5e1d68b22a72b18a44bb53438d064d0a9c9c0391a1949665638ac3157e49645644eb787563ada9c8cac51552333c560538f95b62af49758aaca71b287480c8a1899a72a6c6698a50a7172bb46268af4968f2d1c5a444a1894e1284302538995f618a45764c499572312457653878f7a2b629c2c665117515ae7f6856b1d1d4e0e1bb8356a70300fc09e537f95da2a4c5178a7c8967137462086570e1612ca9becaff100a29f29bdc64f00a14de657c8aeb0d922c027b1c3c11ec54dde0e78a5aa637108433b4fbb848e0c3a048cfbb01214bee1b08a4ca59f24dc98d4c05a5f6301496750778aae40ac07b838520ee155c1c28b0300a21e729bac557217d4dce96a8a9ea6e311949a1536f969e3a1c1128077088d4db6123837d26d730bc6ea53698fc21e5a9b3c7151bd62aca8dacaa314d22a8455391b514fd4d9626e84212685269e4d3896ca6c71e64308879ca6c31afc32b92369f132ae45718f8914c94d7e0c381dca6bb092c00c4c6598ca35329adc6bf1d71138627084e50ced4d663d987b70da648aa176c2e905da19e283ad07515d94d5e5748a6114f23f5c55a5355886a081c53553539976192c194888aa6a3184c3cb534b962e4d2a9a7cab50e2a2aca70bc0751c2d2d0e9a180ad168619e29a4c46526914d3602180450cf94d2e76d8ab2a69319f433b82f10e7d4d1e562871515854d161be8dd4a68719f4602867689bb137c26e867689c719e4271867ca64f4c9c55840fd8fca1a4c07e4c5186fa31429a0d33714c94cfe31786b29b7f36fc57f4025804a2b9a99ecac915da2ae45498a7d14ca14247eb533b8fca404a99cc0211d0d02563d58094a6672a7454f8aa320a22a9a259d3330cae12cc03c533794ba29848288a5aa66b453c20553338cb60b2432b5331870e386a997d32515814cb64e68a05147a2c92995c9c513fe28d459253298612090c1434f0f95ea3c3c57653238eee1db4173830c973f166c5cf53178d922a325cfcb9f192d2116422864aa61b4c345b65139952a44e4534530d815a2f8a97dc09f061d4b9e61a8ac09bc70df46f1507595f62a4c57f907514f94b6e56e8af71566297c7c48a7698a30fcc62852d98d82201296bc37d1c354b3e1738286a58f189c46a4eb59d6a1fb2957c4b90eed47be11091eea55b362457d52a795b24a968fc87ec87270e4c56f47dba5221f6a950c3f502222f8a629c50918a5042e074810b01991c2e03a80730e154a360398223134149a61c28f94a4ab1a441c190ce9f2b3c7c7ca8343044603cc03c52518cba014432c4e358bb6166c2848c972152262c4c788eb11ee2474796900b1e12177471a8d0c9cf70f0473d50d388ba434a917c68d1f6104965e581248397072c3035227807a00e401d90889b1f2a2c5448d8f152541e683c8a74a447117421c4f299e521182167c7810f560b3a868d0d11231477678d87d2a3b31a345b34095812a174c8d3c7a7236d24062cd8bab17962fbc8b242cfa59e4954167862f120246ba167c095059e240453f8379152e2a6c90987a3154e) (ReplayFast.packedGroup 6 0x206414686389acf2b4c5478a6115be2bfc2ea81cf0b16359a918c0f900f1405e80b9068a2af1bdc5df513b81ee42ce2aa900c9c7308040048031065e05e471c508386fa1a449dd4ffb8fa60b843eb4ba5840e16fc8068535019e10945d24ff78bca0bea150c5e5054138465ee8c171a3a384423a4ee586fa29da755c7470821319e18f83ab065e319c8c892ee98ff3fec5374c67a37e2afa3aec7e10eba4d42492cabb12462b123e5c3790685027e6a6804598ce342200dc6d31bd100663ab8ee51d75005e49287cb0032006c00b804518fe027c48f8eaa9fa7168c36787b299b343dc591492598fe027c66c89248943128429149258036006400b902d2276249279bc0471ebd133e62d872b099e19aa025c77b062a0c5c3fa8a330096209276acd8710053a56342867c9b9724242558cb70b4e0ad48314d938a22179468f854908321212696c3651f2133f638886bc99db3f2c1f340c5862614440a8810301a64114062889697b70c4c5ed4ce18d0e3ab2643c5130c6a22ea4f7c9ef0f352d1e1c1810a93df1e7434987ea911b34b43e94723875244fa2fbcabb15962b5c6a88d56823f0fa408f8e03203a0bf44108cb7075a1b5c2fb840c8c7b11fc39186b080172f2c5d5850b227e1ecc29182b702f212a465b87ff00ca20d4461894b13de002c0718327111a321c45d400b801602dc31e843a93df2eac2858523095222e421a84270dc2223407180b7016a22ec3549156911b2eac29184a91e5a223458e49a7801602d48ab8f3b12af132c24249238bca30d247fd37b19691e3e83790828ddf154c81845f986f2042a098c3af272d042e2fc8ced1ab204c40b080430216176c57192f3131623ac55e93cd0ef21df476545f982623564230c7ab09e9058e2eb8ad682630584676810b0d0e010c0988ac915da0bbc9a18d1911ce23b45f088b3165e35147de8aa708a21eac7568ad727122bec3e9856f0d4a1912098c1611ab2010c7fb810b0262058c5f483e517c6375498944219e6e3ef48b2915b1d2a118217ac95711e9058e4e089fd14622b6455e93cb1622351468c8a9b11ce23ac3d588b31706262c56587d70ade1ecc849849f24f504c60858ff71ab21572085c2f51fee1a1c6768d5902c2042c27a813115b22b8c5658d451536058c47a81db0f522b720b1c51112de42ec2a4810108a22f8c69783f511fe25b49b28531084504c634381611ab2010c67685cd021613d40988607039e296c5328a5314ae14440b1898b0f6e0ff43eb41638c0e32ec47b854908a23a5475689ef263904c648c8db911ee1f5c1f2905717c60934080896d2176033c5a3410b9fee17343438d5902c2042c0b187330e6a04c4010801b12de25b429789a6826325bc098934c82c725bc0b186790cee1e3c8598465068202641a287ab124614bc2c14163804219dc20e8463084217e44b793010a5e1eac0b18582884325bc4d3852f2601042e343810b07ef4c6c26e8cfc8217356438887ab139d010e6ac81610d0e16141bc810b0b9a0bd44b783f70dde1eac4d392c90cf219dc12684210085269e7e9923117c51bbe1bc816102160bd44b783f70d0e17346768d5909ea269c61783f5049a010c4b680f90f5a3ab439886ef08421af48a2890b057e0d024d3c37920ae2f8c126810112da033c4d3883d17c2364a4d3cb4719c2162c53289a714f9338653889a714b12d1e52b8a6f134f0db46e543f786f2058408582f512de1a1c2e68113261a0d64399824d0086118c33b42f58d0e4db2085c37919da1a1c6ac816105ea4db40854131849a45d2085cd510f560de463089a702620d645f1810b049e06d41fb49a786f20d147a0896c821735443d583790b0a0d645f1824f049a0f946e083f70b06042c3d3847b0086108433b87111daa4bfc8ea8b4725250bd66ac837919da35443d5868702c24eec67086871ab216141bc8ced1aa21eac06493bb02c2160c3d384dd26ba0d6412689a7003e124403b82f4a6bb0de40b08687018e4d7412681b920ad031e4b680c7134d33861bc89e31b82415c5f1824d19c2007c4ed53cd957a2c4429153cb8a122af26acc6871ab1135e2f28fbc8977119426b809b09754f2654e8aa719c62a829e3cacd15ae1b2456853a7a27a149c9a1cab9086a2bb2950c5012645421621a8d1889771ccc3ba416182c21a1c1bc819282c31a1c0b090850fca4a84630837926da12ec72b8e97083a118c127855d007e195c9d381d30e0d12ee84287e502c21d6425d4ddd8a123772950d08502c21a1c9468a1b088601e432b89a301f21e4c033c53d00ce0d0a842c68716cd0f7e2f287dc82c31a1c5b38687269a42140b0811107bd058684280990fbe1a1c9a6928d0e0e01e432b84b108ca3ab495081610f5942163439255251a498484287070cae494c6e492b181360c32930d1510e664d0a842c687269a0de407680750fbe4954343928d06863c7c0c2908508ca42cc04d84dd0b060c343d686e91b910f7e0ab83de89771cc4343865725621cd4399907d251a110400d803f00f231841bc81870976043c93041d3821e074c930c0f3027919be2989260897719bc2ae4161822205845f180cd246203b425d8078835706240d581dc92bb1b544ae41df835a077a9afc55326d13e963ef84b91e2a1e64160827906193d060108e5e9dcf07ec19b4e59840e1b4c837458d98f6))) (q (q (ReplayFast.packedGroup 6 0x4fd4633899717d22b2a3b2c7650a36065c12b8c678a3613ac00786870d2609e41bc80a90f42322c46a83d7192a3f144e949978fbe21462ac89968ecb003c34387df0a36095c3d284eb0f46307427a876515b6189c22d82a11c551d9628d85871a12239c5f08d1525f1095e13c87a3001e1a1c7a492fd11f21e84939419789d61e8c00786870d2609e43ef8257159a29bc5678a85086a3f5c1038a57171a307449384f5032d095e3d2800f0d0e13ac34982790fbe17943b28c1d1fe2095c42847658eca146c65288f51832095c5448a9d14b60c4c1b18c6684af329447c8b37182e23d4609845b086a189c87e8c4708ea2d6412b940689d71e8c2758ddc98472a5c68a8abc974b40b456849f3959a142c55f44eb8fbe1e943d1800f0d0e13ac61287a10aa613d48db44eb8fbe390c3d287a3001e1a1c349827913e6154c28885130a2a2b345558a6f137a2a1452b8a2d15322b3c565836112d6011c0e78895112e2f7460b8c0f09d527ce3ef8e430efa1de43d1800f0d0e1a4c13c879b06be14442898515159a2aac53789bd150a295c5168acf040e011c5d28e93159620fc43688cb039e13ae09491c109d61d760828a3287ff2abc5408a9514d62f6c558400f8fbe404c3ef879906f21f7c3cb800f0aae154c3cc835f07fd16362c68b0c87ff1e843d287a309ea0ffc7ea851115310ffe7ea8a6914a22a5402391b70fa61c448d2400f8fbe1e641bf800e804725ac6118fa8801f1f7c80994090f4637743ef879906be1e843d28279004a003c5278a5514b62934529875d0c5227ca007c2790f4a1f7c3cc835f0f463774a0480230f4200940078aaf15022aa43148de6801f09e43d287df0f320d7c3d18ddd2812008c1ff89c513fe28d45448abf25462b347a4831301be0eac6338ef7210203144478427170a2f84007888287ff09e43d287df0f320d7c3d18ddd2812008c1ff8a67280e0eac87d43ff8fbe1e641af940904f21e8401286290f4a1e8c6ee802307fe38a454143ff84f21e943ef879906be1e8c6ee940900460fa402387a1004a18a47eb8fdb07fe0e648d2c6790cee08bc2288549234a23e21ffc3ff1a2e0bea011ca7f152e2a745348023152950263ef8b66a3233c743148a4b1541379e6f39190a80f29a41898a66a1f7293453690fb14cd4fd61f48a98a55f2ff454240cd819a472a78ecf1d15111d761898a971fae2942020c1110081184e2f28ace84f31a343ef87970eba184c34686f70cb21f7c3cc827909711d76309868d0dee196416086570fbe154c9fa879904f2089499180212399184e37b868d0fbe1ddc3b78613012e0bcc17886570f2e4abc2a98559239a007c089835c8c271bdc3ef868d09b61dbc3bb87a127ea1e5c3a092af0aa6184c3ae44b9a55e12e432c48db89960a4c43f88db011217ac24d4ccd999a256aa02cbcb11721edc2b883a902920e9aa01ca770d9229caa00c4430cb94ffe441892711ce2d64195c32b0a4d4ff631988bb03da19a2686c031163e343419b500fa01e3f424e9d05713a62db21c9ca9b07d20e4a9fdcaa300da2b4a9fcca7914d234a453b5103956a2acc9078e1499ef16fc67b48a1874622842ba4fdb8bca3f6a74ac4511d29430602782c49af317546bc42c5870608840ca8289058a088486042a780420a9a7d2c44100f13a563888e568f9b08840ca87030f9a440a6e1cdb902551d763ef868d0f321bdc32b86590f4a1f3c6e18fa5088e1d7420e826f1d2912e625c93f785820c329fad1570dee1f7c346928d27de4fce95784b906194fc63d09324a7db03cc9f653ef8fc6170c99187cf0a0200429f6c37706851d7634386f70cb2195c3ef8d59267209349b78225083a0b1c16091510f9e1d743bb4e55870a15648a44bf786da0c141d883e917ee310a45bc6e91ca9228645b88a0a6d7091c344936aa3570dec8d553eb804245d2073c129025602cc073533989c619f48ba925326714fa658f833300620cdc18b83bf21354f9e3f08c1ca7cb06bc0d6835ca07b40f43d94cd9915a262c74783d919b110b666b842d1645418e1e09062a45302649144019860a23cc35f80189a93351455147db8d16154c04a855907064f9464782730fb635229f2c68b0d22154c04a85fd0d261ebc5f183e50f424a443ee85e5252226f45168abb15a64f9455547db8d1602542fe86930d221ebc82b83e50f421f6c2f29291137a28b455d8ad327cb2b3c1758acc9a931a2c34987a5156a2ac455585e5241e3522035c919122e23ac5e593a700d644fa9f1cab515722abc8288ab08bef2b4c2fb8acc813f2bc4558809f15c94f861f28dd4a7bf13d414f53dd8e2224129edc8f712994f6655e85d715754f5e27b85caa7ab154c8cc85391e7e03be07791caa7a71f949e8c7a9053d085e940834312da085c1f04d9786f2064c1108d991b2d4f3e7c983529b330de47e88097037236628a3c50b227a148c28c80dd01aa451a9cbc72d07de1f529bdc58b207a37a29aec7a71ef61af2602c30f012e30128cccfdd23314d4632c86570446111403c534d8e2a297a989c685219d2dee5bd89c4a603241456a52c98e2a2bf2376cacd15a234ec56944af8e6201dc3768771095e1ea435e890b20054a4e1238689200538c62ac8c268e6b2b1c2c88ad48c731cd4399801683e3128c479400f894e0e741cd817103e238c400787f5194a) (ReplayFast.packedGroup 6 0x399477b44c9833a076404a8ad3158a3ffc596902f25ae1324574502f9ffe0dfc0ce81d9012a2b4c59685d7158a161c55a8af1007e116c1f38c5311ee033c48c9097028d3ffe0ce81d9012a2b4c55a8af11ffe403e47a83e69fff2eac0ce81d9012a2b4c5628aff0b22142c08a8a411412274400585249fe3116c7edc511054318bc15041d9833a07642ab8e431fb632d456985e5033a4f4c9fd4fdb8fd6479c86d8ad30a2239963d0909483b3155c1bf879d03b2194c1188a8f033a399456985110d2217941da8aa30f524252118c0f7250107660ce837f1c862ad45788ae903b2189c3f08b2d23ce3ffc578851117d241744ed41d995d206742128ab515e2076491b9291046107660ce855706fe1e743d48d490ba617940ec4faf8aae1e7279ad09d066d1efe2b8856f02da105c58d41d981562b4a0ced00f03b223ac4c588ed165e239c0ce8661022a290450485fd0ab21f8457f87bf158a485c5c18f35070a39547628ae914f23ebc3d58ad321aa17942c88bfd07da33427d7c8eb13162ba402683d911e2202c5208a0913a22a8c98883e9076235142d185ef196e2c8c410885705f207442064f35958a262c5478b13078244fc5698fdb0f4e26fa3dfc19d0fc22bfc2ac87bf151e3cd47d78ae88f7f38ac0ec88e717c20e1483b80f7007e2b4c30bcff1028507660ce87bf151e0e148078559224e00fc0ec82179ae6185c81541d98f7e2a3c1c2900f0ab2449c01f8e5515d206743f08aff156a2b1490b84351a32149c2c880cf15a6051c3d581d9042d403e0ce91e70fd61e946a44ff1820242ea6f3c085010e1cba3dfc31f033a379c57486831f5e3f6c6ec8ad3158a2ba43418adf0fd6161c68c84250f7e195a7edc19d0f5616041c38e1b0ab21e8c3f54faf8aae0dfc8a44de7863e379c5628e2b0b023cd43d28afe9e6b38ac53c8361040e0c7c2c083c10c761e3c3d489be9bcf3cd4284819d0a46379c57f87e115be479c2c38ad30f5635226f3c31f033a1ebc2c887eb15a615643d58de70b0106761bf8e431b6e2b145748ab5086a3ebc57f819d151e3f1460e8ade9f8b166c8b28f8391d644620cecfaf15fe0dfc6db8ae9156a390c562843514122744612855915be49dc8f39165033a2eac4758ad3122e262c5cc87ab1f062a8a7d7c37f1b6e2ba45968faf033a3ffa7d7cbdb0f4a16027d4c6831c5d3d6e2ab879a9def2b145698aff15be162c5208a0913a22eac00593be98af315c1974e059f220f047024b43837a2d0a75fc1fb208d3a363ce87ab0156174c346829e9b43025447f89d30fca1a62684c0f72155274e1208553002a3202088cd09264e1e8c8fc924f19161c84395872d02223bdc68b41119a124c9c22d872d0e561c843d191f9249e32043498c8b0482094c1c19077009e3a3402693291d7e19a411789d316da415c0888da09d7f176c49b8b991d7d3bde22d82531d1a382482d8ebf939a28f450285db17d23afc7f783ed10413afe65d88f719d6153c0d1932c9d1b176c4c588f7126e153c3348be902023b94117918e9903342412087a30e0a3a3402887a3196a3202746c37d0f463a346848c809d1b09042a9879c9a1309043d1868b19e6154c7468b471a113a4e7ad864c9d1b090472cce2b09bd137634584dc86170a1c14293eb061608aa715c5571bcf0e1c8934dc3870e15648934241812a09041c3846a8483090404a84df8d16013c26ec37d048e411c64293eb058208aa245ca97268e349a120c09509ba09042ae8ec484830e0c04a8ec50d1634445a387ab0f46184430a804f0482472c24580c90b05122e24584de89bb0e0c04a8ec50d1634445a387ab0f46007c6e186110c2a03242c184dd2691370e3d18095168e1a2c684c7eb1a2133ce1be91268e7f091c33d44df89be4c6c24844df89be1cfc98f809726c9319e0c582c7067e0f6a5edc3870a852cb600793e715bd2c8675f8b2092df0d8458a83c11cb2262a3efcc591f5d1dfe54b8a51152a29a47eb8a9c818b299456480c515711bae54793a914ce4b4454444eb8e72164c596883e87ff1b6c1e190b684f3065c97d8a4e832f0d8c1b68a66818b2a4c53e8fd715d9003e3d2819709d61e8c00786870d2609e43ef83ff018a2a745348a99153e2a5c3138e4314a21dfc92f804708b626c44f68a210bca0a846d48dbb15421c4443588c90dd61d5c74684768eff1f7c0cb8a97001e1a1c54f8279153a189c27587a3184a154c3d084f5236236a2062c3ff032e13ac3d1800f0d0e09e40628abf15762b0431393f1191103161ff84eb0f46003c343869304f225bc0628acd14de2b3c5ed8a84818b0ffc4b787df1c8613ac00786870d2609e463389c915ca280453a8a5d25aa2a2c023820706ce225444c83ab06262f743bf80c523821d5c3168f0b05f24492633c279001e1a4c34384eb07fe25bc22d87df0bca3f542a987a10f36322c6d482a123f2345c5ed8ee492df1f7c72184eb0f46003c343869304f20de4612896f0aa61e844e984f5191608bc80781f310120d141d480cf13b629d452e8adb008e0db467981cf1b8622b24edc45b210e32921ffc19709d61e8c00786870d2609e43ef8ab115520ffc61285530f4213d49164997a05e29323b2c35706aa276c00e825084af04cc1ad4197801e065c3d18aab0d0e1e9490787a1264e0f7a0cbc51b0f46065c3d282570eca)) (q (ReplayFast.packedGroup 6 0x438c4a487d311ce444c66084350dc12de623391ae96d729fc12488930a0a194e75f81668c9f4da455385a31bb24da45538a7f136228844f68a5106c61e743cb837d0fca1414551898b1f22438c885927a8a0b29fc47588931982059c21281fb0cb6497a124c2490c9e2a8a124c505012a2a6454b8249001e1a3455385910ca62a6c3f28dd916ce29446da8a7e8ca7141404a8a99152e003c553859116d6175c9178bab11d6245c4c587d70ca6181a5b5ca950a0a2a5c04a8a99001e2a9c2c88a9f25124f6c4c5465387fa44fa327ca9f0a0a02545b54505849214142a9896315462a7c6388a690c9e436c54a845b1afa194c9288b6a8ca710940fd86531bb229440238b79188535f62828249153e154c4b18aa3196a2dae4918a98964b04042a8464f953e0924282855312c62a8c32787170fc22a9c6388a69060a2a844c192cf12b5193e28282490aa61e5c47f8a99153e193c4b1c68d16d514161248505244a1a346308557164914166388a691afa2a8c1828a7f06c22a7c54d82490e2e141489c8aa70fd6258c93f8e431016334a6beca951536003c5538dc10aae35f26e0c00f154e09243468a9515361e741bf8d7d94a2073c54f89210bb6469c54c4c7184924b5c6388b2594a2154c54d85db153e2a546c48aa10f422a9c3d38a99039e248258dc363162646a488083eb164924862c5875d8baa35f44a642fb8c4e304c6758ef9182630647bf90cd208a2c6a05fc8f7126e15242a78c47017e1d72124c311001e2a9c54f82fb153a26c451089ed0492154c2ab8a9b14a22a5402785db08b61fb462d872d1abe23dc49b85490a9e3ce462380bf020204141178a3316da29a453f869306fa24826afc98b009a278e2ed8fef21422082124c311001e0bec54f92e70fca4b541888a9f05f64b9c3f28a9b0bb6003c5538a9d24b6092454c8511225e0de454a876597d2417487d424984a60c4454f82fb25ce1f9454d800f154e357c83b837918c209244f18dc10ec9357e54e925b04a626c451089ed14fe497c93f912d06c21b7497d889319e2357c19b52fb8bb6262c7048f2521423fec59252e7801e2a9c54e89b1144227b46128e43202629fc92f8a5104f229a4896925b152a1b7436490431542262c7c88c971e4a42841f58b0d1646165c3d38a98a5ab29a44f7c37d13dd44be1298aa71536162c54e8a2113da29fc92f927f251244b41b08c571316261436e877d062e0c544498cf111661efc19b4311953e0c44553912f25a31e8c54c512f8c9e2a7a17dca9f012a2a5c54c8a9d152a17943138b2b05f6164438b912f154d40365aa8a988f2b1a4432c4673a7ce2a9a327c923154514163d192d115361f842df8c1d0aa61e6c3cb8535201a193c22287cf03161e5426cc5050132136433952d19532175c817528184023a8482a5277925e2ee468c511da47a4472269c4d305aa2082939c6d7040a3b6a917c50b0b0e148c21285f9153e2a5421a8a9d245e362455052698a1615c42b789a702a6021c2424d538f0e25d45e585a31aa62f0a931c3d91fa632dc93d91130fa9280e501811ba21e046a916d1dd21422c92836c6d7077a082483651dd8e3e0fac3ea51cb86ca470e3c28bcd1629469664d87b2a31f006c55141c58bc20712005cbab001644f28b2c31701b20cca750c7790efa3a82897c00f154510b678586470c8a080421646f58dea4d42892c65926a2088c07c85390b9216dc3d6503b823240ec80a51198082055c06650fd8aaa14e479f80eaa1f7189c4ed509798864f5c53847bf80521efa463c36d118d30163d78c0489d70374275506380524ed231ec361225d059e1b1906282cb18bc31e40f181e2472a0adc15b2395055e0ab91ca82bf057c8e540eb81d6472a074c0e9239502c605891ca803f007c0b2401d803a059a089c01d0225420653a8a5d1562310c5784f9394fa465c55c4e6994d60db485e4e6395fe29f46218ab8924b295452b913f14c923a67c9913e8863142c2c784311a6903b63d386f10dd21afc076908121b623a47ff86911bb21a444928e631dee29744918a569cc7398c54283c116260d8c7fe898a9cc717949e780df23b924964928ac09af32b5c2ea8ae291d335444748ef7212e35e456448e989ea354473187b311d24b9c56248e989ea262c4748e68a1b7420486d90e18aa64b5a86dc7a70de21ba435f8fff212f425c5788ad3156a2b7c1f38df11bd1425e27a9097212a162c6f4898f123a181427b8c35156142de2ea84f721c2182c2c586f2a12f2b2c4918adaa12b2b4c843cbf1159d420637487a70f5203b481785e5208f2a141da8a98a05f1f4c6a292629def07645304e69931e24743038e689af32bd456b8ae31af22ae26cbc0cf0202050a379cae3039e2992328c21b03f103b637a86f31b2e3c7c9348379101219440764d978de21e9c37a86f30dd21afc1bc86511dee3b5a076c34301da365a77bcef71fff2bfc57a892315ad3bde92a83790f321fac3ce855903f6064c6cb8fd101da04041a183a90f6a262c47b90bb17ef2b4c5378a5715322fdc5554e65a3862b02602ce770539138e2718c04972f26e45cb8bf29b9f39246e7882082bb05748e54b2d8a122e0a264c5a3078225fc40589751832302c93e8821220221546e581d083b304540ce8af1156a0764562809515a6142c264855915be116c42585d511ea) (ReplayFast.packedGroup 6 0x17e47758a7e831f138c534852f14a2063c53f83630492077c2358a9b001e2a9c93f8071276626444058cd305f238644c7891d131636e40e789b1144227b41f68a950b963d5c278858c88d7154c61341df89c629a4551824908d61a0c2ea8a9b26be14bc528818f14fe2a9c0388c9703be26322eacaa30a5e138c534824908d61a0c5288071152a16de9eb8b6b1235138e124846b0d0614bc2db800f048e46e41be804f09c516de2978a51031e29fc0388aa70b6e2a6c0e793b3131e24747a845b78492151e2a98cf288d7151c1be854708d609222a3c18f24be14bc5348a7f153a29444d88a2113da17542a38aa70b6e262c8218a948bab063c5348a7f153a24c44c885b7001e2a8c40687a1154116de0c78a7f00e2325c553454790ea14bc528800f1546310c54a452f831e0924715855706fe390c2e6914914fe2a745518a690a5e1f843d08f968a5f25bc55342bf860a0afc4368bdd179622bc3d991dd180e12fc8388932857f011c68e822f072e368a0eec98f123a33520c7c07104920de40858aa3031e1094297853101f23b146129149153a3f7c0ee880907521f0c5538c9b0a8e1ee4314898d1542367c91f83e126423b5c15f8cfc83bb09241bc818f0a5e14c48a48c2502163b145348c61028629442128aa300e207ec0ee82c900a22a642db8a95154601c43f08aa7188621b45e591a483bb063c297853104920de47629149028607722dbca51152a2a6c27b85d718ca3aea297c24906f2050c0278a51031e042c0388343068a0b1c29785530b6e1a2c8cf90cb190916de54a8aa3153613dc0fd842514d23aec4698c1710ea246c84b452f86f20d141a182c71d8a45240eec091044d050e1bc8e2b0aae390c07b8231212200fc0a182c722c235cc087807903ba1f8491f418f831e155c581418f84920de454a810b154601c452887c10aa62a6c0c780910a7a033c0788793048e29a46008be30202011c2ed8d4d123236e41b6812681230de4048418f84920de454a810b1546154c54d84f700e214bc1a183450752063c16385b713562a6455385d50c0a245c5e587b90d86326c55086830de91f0612483790a761f040788091849a02423e0c24906f2452461285350f822a9c038810b19361ecc4c5886f14a22a547628a69008e2a8c3c9822f108b0db468e479386f20d545b681b91ea902461aa8b6d011b06e408940718122023454b85530f2630943f08aa7049231843418a9d184e2a8c3698cf314d216144d88a2113da14d4815842514a22ffc55087a7153214442cb859521c62d740388b2f075219340fd88088f2709240468a970122154c6798a690f2609240468a970122154c6798c2715461f845ba87a116411e4e0468a9701222a9c1248553184e29fc55189b1144227b4129896f153a4774850879315321e9c550871523691e4e2c285970b2a2414388871d1b462c341268b2305464f520efcb6b152902460468a971ad22a8c12486871536003c553859f0b42010c53f8585136228844f6936d14d2024429e8535019e155c5288a95039e31ec41f8db9179622b448c90a11eae2c6a048c2491ad22a8c343808d152e16140218a9b001e2a9c2c58a9926da1e9c1ee8425108a4ce41268d7d0886155c298809102ba06440ef80cc8123110c222868726da1c1c4d0807909720b043c98dc924c247ec0484d7d8492023454b8d6915461a1c2c28a9b001e2a9c021936d2672093454a8a7f14d20d8493f85390f3a033c1bf8a51039e3cfc63d80ef107e268460c8ee6908b2a84553927f153a46449e4925f0d9221126b4cd69154e2a6c3d187a115421c548064d699536162c54c8d03235d2dce0f98224811b146c04685fd0b0e4b4414e464f9ad224c2046c2491536193c6ac808d1d8a1a2c9d285590fc24304553859115321e9c640408d952a146c90982491536193c6ac8aa314d20c1404686831caa2944023836d16d623b45b98527019e35f4621826903f608bc5a78e130cb535f61248d59154629a43418e5514a22dac4c688af06da011c18289b1144227b4439886f0ff6256c75d847509da13cc2288e570e220de45b383430fc20ea44028aa7081231c636d927a96e709243278a9b1ab22a8c53486831caa29445b5884306da011c4d88a2113da1094290865b0cae049c0fd86bf02020414621886f16ce2f8c4ad87e107ca4c845538b730e3e33645864b6b86da011c5ee8e111cd6310a046ca6904922a6c3278d59154626c451089ed153a02343f08aa70b4a168c64d90e316ba2cbc6cf927326422c8c38f90a116192d764c6804d2459023654e843504922a6c3278d59154629a4182851b24262144528804706da0234080837916da08bc126826912da2d74436408d8c9e31c428d9213086a092454d885114a2011c1b686731ab22a8c4d88a2113da02340bd8b6b11f235f4621886d182649cc85a86489afb28844f69049006531c62d1858f25a22a9a5b5c04717ba305c6218ce91d7613cc019467382060354046c527011a049a038c3051aea3a4c3da871f040a262c59188f700e22c32327ca9b0a36092453f864f0d0e1a0c3458aa3153a29a4909877f12de19ca327ca9b0c9e15645b58b79954e003c55187a10f462a846cd8a9896d7294453f8363009e2a5428489b1144227b42c885a50b462a645b5898b1f222c4c8508b7924f6207465b85ed1706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4444c493c6927b069499d89be85f706944df8b212025069625d89bf0e861ebca0187c3034a00ec11a8233127a1f0417d8ae7146a2dd422d8ba1205a24ec1f687fb1e4a3cda5bac08725492c860438b21137d0bee02383c10976116c0438c8b17ca1dbc4df86bf0d921b7c1038a3d20860bec43688cb126a09ac23b889b05ee13a438887730fca4bec501493da80612ec0d282350076021c3d787c307822f944df8b750d92081c51e893d1c861f945f58a0318b6357c44988f7065e1df4652493d810e500c64587af13e602546ee90a70b224f1a0d2c087063e12ec22d8c8b0cd224d46098b8f17d606943e08e4316ea27cc21a9204834b021c3d787c3280612ec22d8c8b0cd224f443a901f063e4e3449d87fb181e24d45e5876f137e1d0c0238bc72382069413484c515ce0be458c8e091e6d2fae4df87e516052e3e04387af0f86500c25d845b191619a449e8875203e0c7c9c6893b116a24d460c8bcb07822f943b789db1e721df428a832f06623d0c0bd8c96964f2fac3eb487d8da23624816905317411dfe2cb8e068977021c63241df8b0a32c20c6c5110e11051628584352185021e3d7891b0ede1dfca0187c3028a4de43c4808712f625fc2fe8bdd101642840c6887103be01f417c83eb081e487c3ea8e4d05be1ca413489cd008e2c9a0efc0870f1225cc4bd8c17097642843b781df16360f1465844bb97c21ebc22b84bb19e91dbe36e86cf15cd077e3c48973214225f4607897b182e25d45e580870f5e12ac0ef93c709762c6c1ec817702f627cc7608c790f8112ee22b8b2d17ae11dc4f980471d821f020c6c78912e642845f0897b182e2f744ba8c191796021c2fe8c97203212ac0c683eb03be12ec596912910fa1df47b18a23214512ee3c489751796325c255897b17ba406480f83c112fe202c60b89bf0e86208458d88bd11c201641ec881502ee10ac103841104be382a0efc4ab0a22165c5c18b1a831b25d45e58c970956302c3d7921f031a301c3ea8729163505163d7877f0f86500c5c7891b137e1afc2fc868710e20f0425d8d1b002e31c40ef83e91faa0c4c3f2846b0ede27cc17b8509225646240a288ad040e222c3518ae698e326fc3438b8f0cee11442fc88710f5e1eac9e385e51312280c2358dd913e61f0406f859118a512ee4df8687171e19dc4df85f910e21a1c3bf87af08a2118c25d87e514062c0c7ea898900e21eac9e3477f971e26ec4df473f8d121cfa0a2c03f0efe043c2ac837f03ae05125c7c7af0e2231c436487d5120a4f1c3d592988f17011c73e477f93e6500c3e08fd70f161dfc3d58b8e99eb37f49e34cd382be0e9a4c4c5110b1626242a44c718faa1f4c7a487ab2545136e3b784db0e81319657286c915dd309e5d5914696eb0dfc5ba809523f22e3e7a487d296f31a942b74b75937e17347ad8b218fca47e43f68a028f17500c3d787c30a122b9c36786d1146a27144ff83b706263f0c3c5888f112616945918b831f0a3b42043cb0314061e1c4be8c0b123a2e6474480871dc62c82501ca0315b1021e5818787095625f448e92bb12e61f4c5f0897b182e168459080870e4e2e0c6108457139a2b9c28a854f0dbe20647b98839023a0422590cffb21422c6e58c8ae70dbe4cb258cc6d10d924caa581c5db23ae280e3648adc8543116c15049f395861b2455f491b95661b2455747c38f860d7c91b891b27122bb453e836f06c24de4549810b15ea00fc55c89dd159202544f687e519e927b65648851126735e46a88b2a92371f0c1af92372806246c1b7836126f221c40858c8b15ca00fc55789dd012a2afc9e389f30b2224cc4288e33231a3292499d2370fca4a9a48dd4030f860d7c91b86c906de0d849bc8871021600fc559891b07ca24cc56189dd81ee155c72191610fca42aa499c51b012a2ff49e3491b95de322c82b822f08b619a449a8c131756246c0fd8c95058e2d648478ac292370d1411880cf012a2b0c6ee8ef48f871f0ca01836d0f8121c698b8a888f8729f41b68a648f83297c3648a5a8f77262c60587870fae2b542eb8ae08ca7181430384a513b917ae65b895d041219322eac97b166e2f3c4bf880b140625d22e5cc2f06a910b603184ab094610b475992488b1b10d43bc8b3d1956081c10482011d3e203c65b84ab094a14ac23c80df009114be34280fe8a0b1e0c5e681e889e31cac5c744e38bd63b7215fc3c1227d092632090d8831f2c642918f2d213901c654a81df1546063c54b807104920afc54d85db1a9a246447588f71a323ef421a8451153a21c472b42bf831e2a5c54a921303be2a8c0388249136228844f684e30fc2438c55388cd153a1a0c6ec936d214229445348b6b06da23b44c682bf0a3231c43d944e3983a29445bc818f152e2a5490981df154601c412488cd153a1a0c6f18b670a0a262c94444219202245a0efc1df14a2108412486872191077e2108249184e077a210c00f154e09240c78a9700e2198451084e3022a156454d921309e2262c4c2898f11d623dc48e8be91706176c1f5842089e3003c5538071049217e494444e3801e2a9c0c78a9700e20924528804f09c6356453f9213195e23c444c84f10ca61dfa278c24909c6356453f807114a2063c54b8caf11d6262c4788899001e2a9c93f81670f7607ec9ad44e394a2077e54d800f154e063c54b80710492) (q (ReplayFast.packedGroup 6 0x1c541378019268e4d342428afb147a2734502871d0e3e1984182836d269e011c8508089057221a41f287d11cfa2f8c435810117c23b3215cc30501122c344348cd910de39f2137c019268e1c549a6848515f61c7438f8f1904de164456887ab00e22eec18980df06c6324c0838c1911562dda137cf1900324d1c9a68715090a36d457d40198e2a006456e80510aa61e74772871d0e3e1c545028a3d090a2bec9a6805100322b742a9879d06be0ae478c826f0af226444058c711036213c1e0898b112641144c288b3060a18f4730907125321f440a987ab08d214442b842b980a21c5400c8add0aa63182137c0510e2a006456e85530f3a0de4137429787863faa137c0510e2a006456e85530f3a0d7c9a6848515f628f44e68a050e3a1c7c78c83c104de262c4c88893101641145bb87c108d216546388597265a0bf40448b0d1d1e21fc1f48ee521e6080c0068297057131c61f681c323511f0637780cf020e1f025bbc7470db21b6c755907103864cb2137c715090a2bec1e0929100a21c4458992470d7e1d1472b8b8f08a2368c32c934f084a09bc0fd8a771886011c5bb4019a69a17f424280510fd600645b38f1880331c546388a77090a2bec4b78e7b1db222b4457886f1b22367c9a78e79003131c624285fd0fd61c5402882531dca1e62632c37f1f5d312e2288dfc890b1c5424287e10f4a26ba242c71500a21e6424282531dc912161bc8484984f3cf485d405180a21fc63d184690bca1e942bfcd4500e112163d2857e88d32b4c38a8ad08353304c5d58ce70c91034608281a880a3014438a80d108d21eac551446980a21c5477b8ab525221a2c53c804701a21a0c76c928f246e1c14234811123ce3512166c92f165e24744c68be91d120b32234c715148228243149347242e10d465389eb20ca24bc597831917721fec4c6851919d21ed4249906280a34a4434180d11db248dc382868b15ee2bec5598a770e3e1c740288add02224d1c3d5843500e24d9c2d185a51b3a351474985ef040a4cb20f7c4351bd614242d185a508d2262c65d81ef24e632da234cdc71fda373a028c0d125221a0c76c8afb0d161c1402892370bfa39e40bf8585189614d42ed855725b507764c6898f1b3e24743f883011f6d05fe0ee87b281a34a44341868b08d24a3c94886831db21a2c2348629246e121450489d114823bdc55a8a7915a61ca43938c271316263c65d8b1713d633ac2718b0303fe08142148825196e1fd41e285970392052c068817e984f29044e88a090f6601342cb8595160632da242d2910d061a2c38a84699db248dc57b8afb14ee2b4438e871f08d21ecc02685970b2a4284996446995ee2acc4c5898d130a32ec47b8d9f116623cc27984690c8a193410284850b2e138c99644858c561de451e89cd140a138c9968801161a23747858485029615d2234cab308d237f25f5c3850aae45846844be58aa604443ce4bc786f2482a5d3c43513d52e3e341865696eb033c59fc3a90f95289e38a8a2696430f1c7f4906a96370fac7544b0389c620848898f6694072bdc57486291606280c57f4b038aa616fc3f0879b0f4a0df429a807114f210944b58207174d280e57b8ae90c523bdc2a98363010e338c4c58cbb11261914212853b019e0cdc1038a7906fa33cc8d98af093e701c41be83b493870d1411189c30685278e072800920490aee17682bb0ee126fe743865b0cae07cc3ac8da28b9326ac1eb89ab04460d1c4d582230b921c0c299865c936b3f543e0498995a63bdc7338a8e927b2bfc88a8afa8e37165c40c47138e26333a38cc71b0e310bce17992029243238c27e491b8da639da438d2530cb51bae2c88bde8afb4e44561440d94ae037c55d416b8b0201c410a857d0da63f540b58e7683df32ec47586450a4e0354862416b8bfa01c42c083b514ce28744f4898513222e14405901d24fe1bac1f4830521421c74204840d10422c340cb816b1a52215443c839d073e074402f81ee90531a2c61d430b8bf20df4123830a902724e453b47c38fca154c3cf45cd8aae0dfc72185cd0f3a1f94349803f13ba1f0c68b8f128f87021c589898b126e4824589898b126e44b475747c18f5601c23b7c591001512ee20882f70ee5021e043891a85f70c5410640bf8f62148a043c7af05f6021c05f93790976322c5f2876f0f06116c913897512f625cc7288f25182e2cdc5f08ba927fa107c9048ba12142200c6fe8b0d017a235c66b8487085220a22eac3ed26690bee04387af017e4de425d8c8b17ca26fc3a1878308b6144c28a897512f6302c5e58c17166e2ea4908889b0cd20b7c8fc84f121421b7c6af8a33023620947af83c510261edc02483710ba909f60e4817b18f106961bb908e8223014465a40bf8976116c0438c8b137e1ebc0d2887106f20bec50180bf278e1444425858b124223d40e78d370f8227cc4ee827d007d02fe17d8a030bb6069443884bb08b6021c5f2809520ee1f046c48a05147a2b9c36f87ed18b61cb408889e32806364405f804719d10bee0d2887106f212ec22d808719161dbc4df87af0fca21448098c250f82500c3e18553008e27cc04a8ddd01524f1c0fd84eb05f6178c2f38b1b046a2cfa17dc591010e322c25d922717ca2cac97589db15ce28d447a82330da2309a0d2c1a50976116c3d782fb0d9224f450189b51606) (ReplayFast.packedGroup 6 0x22745e5831316260fa464b86bf202a2fe414586eb0f2a18ec0438925095e280c56080950c4e2ccc55d4a0397962c4c3ca863b010e1e9c5e58c9716261afc44e83e9202a0a2c37587950c76021c2578bf9140618ec60c8313063e0e2c63f8b9326e5280e37586931c3e25ae3f28b6e895f1a1c39890031d5a4d7403b84af05c64a4c186492598322f2c1db83130a3644d4649913f0f4e30645e583b70f5e31fc56580fd12491e5637587431796325c44e83e917f205c458984ab0d7e0c4c7c3819d18321ebc3ca8b7f16be20740fd89490dc21a840438eb912d6146c04a902d1cc925ae5e58b130dd61d0c189889d07d23e1c64b84ab033a2fe40b88c190f2a2dfc40e89490dc22d7c80a86ab10c60794106825300ca24443eccbcb192e22741f48bf902e22c4c2558313149622ec2fe85690b4d1e563758bcb16261afc64b831f06be0d843ca87d914da09e4539855722a51f665e58c9716261afc375879506c60d7c3a1889d07d22fe40b884ab202a0c4c7c3819d076e1ebc349896b01fa3ebc55f87d91aa125ae5a889e1134a252465b86e105223b44355866511151e561b18c1917960edc3d783130a3644d43ca896b237e29643f28de292d703f46a88ad90fb3025458291b9171e107472e479586c20c7c13c8a7314e215644b146eb9796325c44e83e917f205c458984ab202a0c4c7c3819d18320edc3ca8029016a207440c8cb710c621fc419884912d6280c58a87d9175e0d8c07286eb0a3a0554042892911751f660f287d90419280e5628c931ded1f6664b8171063e0e2c129858123d63b84042871f02aa159c3ec496b97962c4c64b84ab113a0fa45fc817106263e1c0ce83b7183240543ca8029103220cc40e8863196e02d428d80e506c62d7c0f283b3041a2e243698a0927091e56198833506c20d8c01581e51dee207458a8a02833b30645e583b7062606745148a39148a2c4c1f4896b0d7e290458a8a3519aa033c198833506c207ec3ca8a1892d706745148a39148a30645e583b70f5e0c4c58983e90d7e25ac50c869319aa033c198835f06c61f0c50a855713dd33565f48bfd14621bbc516496b87d201fc03e807b00ae014c02a896b06c228d45af81fb116e3ae4996902d14552e4e3138b338ad222ea51ccc1900ae014c03e807f00aa01ec599932b2612286405280a70626335451685111176189c3148a39147a4a4c52086d3172533565998bcb0232333e3d38086998b033c19a81fb24a12e2e5c5930696670d945998ca7884a1e14646c97b182e3d2a5b0c923145506765e58d3d0a3630642cd8591146228b45b08a45012a323406f8a150ab2067451a896326620ed20cecc19179606744b58a18833b03f448d819c991b146c04a807f00fa01ec02b805300aa0edc1898331066a0d7c6538a150ab2452499582071919329e28d809506ce32366508a1896c314245b08a1906260edc2c88bcb02321afc3c08a2d18322eac45d8c8d01b20cd40fd863f146a14bc753865e991b0c4c45d8bcb023201f403d8053113a3234426887b02aa24a487a4c8d862622ec02a8c1910c232e45c4c63f17112d865e58591023201f403d8053113a30641db831306d20fa4198901517f2036428e81551176213c5b0892899030d9c1db9045198a3d14683803d12f6305c7b64c158b2e32c25ddc3b119612316159820b196e0dcc01988c502063ca48844b938f062dde5c987548e071f3c68580f90e052dd63168b3f8632220a501c8630419112e225927106ad05d60ba8179025521f6367887c93e70b1c0c58078938708bc83348e98dba32348f847f1a0a22b5a309cf490c2617949e08ad68f833ee471987c10bae058c8288ace8f832b4c2eb8ade8e17081c1b083c1192e44b462b898b0dbe0c5c18a88931e6a33c231ec21900f1184607b89c28af344fc5ba913c890b073c1b6812885fb140417e4421982a2e3217ec5bd20d10bd61c18e1a857304140818b0e84df026c92940cb85ea3ef200cc01900a21fc457f405184de4d1c00c8ef700a23c6406f8a4113a228244b883c115461eac474846880a3014494887110cee00640ec9291012209bc90b80cb0f5e48dc15c8af71db218a40288379268e4d3c0278465086a026c7dd896d019e329a15cc01915ee3b643148379268e4a4438880211052485c9a7896d019e32fa065c05106f209bc3d7801903b24a443888e571dda088c22880cb083a4d8432b870b1f7e1f2c1d483e10f6a1eac4c5846911ee37f2065c01904de01443d78379242e31845b387eb0c2a184494887111cae11440c984b3268e119415c8be3256a2cfc06542b987ca48a43d582fc81970404065854d0b0623d42348bcb227d09be1378f1900a20ae463042fd97fa11a215cc26f1e321ebc02885531ad509be3d7801903b2014418f826f0aa6359c3f587ab13e61e62137c0510f3a0df400c805125221e744f987ab08d20e2c3d787970fd63bdc1b183c1063e2bdc39387291482274450487111406395c6d18451049a3a1c20e80b10a2217946fe88f511ee2f2c45c8f9122ee2c4a00cc051090a006413793470aae1e5c15c87ea84df0144137879d06fe006215cc01900a23762137c51b00321c542428afb00a215649a78f0125fe13dc6ab8cd508423b6200cc715090a2bec948805100324d1c13782b914ee430476c8c8126ce164423442b9a522))) (q (q (ReplayFast.packedGroup 6 0x29c3438a410da61d544ac8bcb07410fbe1b08a1c874339dc19ac7a9144105c61d08a450d0e290402a805700f601f403f805305224cac1298171271a21bc4ad83ef0f4229220b8c3a1148a1a1c520805500ae01ec03e807f00a60a4499580a50142029c0b8822f04d221bc4ad87a11e4229220b8c3a1148a28943438a410142029c0b8887310de1fec4ad847708a20cd20b8c3a1148a289477981fb02e10fbe05280a71e4105c605280a10146029c404905706f22db41d483e5037205c4228847711a6202c20343a18522094c05280a10f021e144bd8bdd182e09a4117869f0142029c3988f8d0cfd0cd648f8fc885231a0c51286810522290452280a50142029c3c4897b1b3e2f7460b8ef308f207ec2128c5f0cb90a4634181e586de29120b8c67f0e6e0d6208cd24f2715030e3f0879881731c1c37d92c4800f02e40b88bcb076e1edc60c831f22d6284c5258291000d02e60b88bcb076e1edc60c825301720d946ff40b9979604641db87b7095602e4015819d0626280c45d83e917960edc3db80b9113a40545fc81e50ad2030a0b8cbcb095e04641db87b7095602e415a802b0766067444e8313141a0fa480a8bf903ca05c440e87ff196e25244878335117615a474f80c304a61f6219ac2b50c7e1aac37040c381722f2c08c82b5076e1edc255819d0056207443f881910c21ffc427889d0626083467192bf01860554042819f16dd001e6ff8313033a02e40158bcb076e1edc08c84ab140622ec15a881d10fe17f444e8c19066214747b483350ad2001c4fa899b257d0a4605c8bcb02320ad41db87b7095600ac1d9819d113a3064189930907d20da45fc83311bfe2ca439a851d05210cd605c8bcb02320ad41db87b7095600ac0ce8a390e350a462b48f688173306418983b7066a00a45d783b3033a22745e581190f6e12ac0bd83ef0c7602e431887ff1652213c41a829106d622ec355839b0742067c05a879502a90a462578a0d033a0ecc5e583b70f6e04642558c1906260cd401483ef0c7605ec3188b29196e14bc5d7889d07d20d8480a8bf9205a29ec14880b515e602bc3478b1d082645d239acbcb0232227418988bb07d21aac80a4631862622745e583e91f0d02e660c8313076e0cd45e587b702f6161408c84ab019e2ebc257819d113a147405c863105563e1c1d0819f0ad2055442688491066242407285a7022a0dac2fe85611e9d18c605c851d02f612ac01487ff106a3cba1f7cc1906260edc19a8bcb0f6e05ec08c84ab0a5e00a45d784af033a227404383ef0a3a02e431880e506d60d9c5068aeb14f6416c9498af30e6a0e74724872b0ff2158c98047f997aa3da239ac569207118c65e583b70f6e0464255819d113a0c4c417883510921ffc1558f8707420fc42b4815487df306418983b7066a2f2c3db817b023212ac0148baf095e067445d83ef06d6034c5068aeb218a4a521f7c31311762f2c08c80870d4230641db83350f6e05ec255852f00522ebc1d984af033a227418f873515d627fc59482ab1f0e284c94983a115ca02d431986310ff21ff4427883510fe0fbc3cad13f01c91cd65e583b70f6e05ec08c84ab0052067444e831320b641543ff881d109e20d443f89e3257e16443ca452f876630642578cb915f90ece257819d113a30645e583b7062604643db8df5221612ac39a851b0a5e165c1d98baf066a00a459187ff103a20d443f89e306d628348718f8517f90ece297889d17960edc3a18df522161edc08c84ab033a165c015881d10fe2d442b48863062622ec1d98b888a5f1cd428d8bcb076e1edc08c84ab2216067460c831f0a5e2ccc015887704a60da47ea8dff0bfa3da243bc52f16662f2c08c86d3076e1edc8858df5113a21ea297c38b063e2f2c257874302321afc36983b70f6e161439a851b0956442c6fa819d113a306418989d515aa2bac919852f0cb233140fd8f4f066a05ec3ff881d1ed220d443f85fd1f32278a39acbcb033a12bc5c989d50e862b1c6e38877109207a439a83b70f6e046444e8c1906260ecc5bf892906692e4e39a8bcb0e860464369910b076e37d43db889d16660ecc43dcb7f02e243d45a881e5226221ea5bfc02b1796046436983b70f6e12ac8858df5033a227418987ff103a280c427886310fe22ec1068b51018607949604795979607a41db87b702322274189851d01b222ec0aa819f0f292cce5e583b70f6e0464255910b1bea067444e8c1906262ebc19a836b005205ec3ff881d109e20d443f89e31253147406c88bb0f2a0fbe1f783f1125243aa3cad01517f21e54494473597960edc25787430f6e0464255910b1bea067444e8c190626158c89f85970e6a26e44fa87ff103a206441a887f076628e45d7833506d6278a51ccbcb076e1edc2cb81190956067444e8313166628e25b7cee120292d461db8313073a43d416c8ee09473280c45d499b9796046428d86d1076e338c3db8585095617f40ce8c1906262dfc5af83311bfe266c7b480cf275a1094748853910c2155451c8007006e2784640820c947312ac0ce889d076e0c4c51c8b33117528e631b86d114712d0e55f859115992c3e50689d5161d28e644e8e910d5628e2599c5690a2e079487a4a399c7a0e82501c2b523462e224bcc4e1168524962a989628f2b02140aa46eb876e0c4c1988b5f063e25e474e92ee895f) (ReplayFast.packedGroup 6 0xcb652082e780f601f402a807f00a6015c1348b6085234cac8288a4084d3029450c8171148a1a2c1be8cf3048e150c14885590fca013c6878269061d0a460b88a45014a28645188be907ca4d12134c2e7105109865e8875a845b172429e844500220d1a0b8c22d143a09a43c3897f101642bc1d58a2102e21e94524422d814a28641ba822d04c20a42116ca1504d2029450c80a1014608b48cd8101183604a2134c269052328c405180a70bb630ac305426984d20dc450a426986be09841b28a1c84c3029450c810b04c228d486780a514321a141164261945228943c184351919042e07b8e5b043a4652052c10b148a0294116cb8b0f05042e0858a49001e08b2085c10b045b290403d807d00aa01fc0298057014a28ac51281e517e228c20f2c07b00fa015403f805300ae28ac22d80a1014e1c5c7e4890512b628b46c88095196a10942394171878242ba035c50b00d5042e03d807d00aa01fc0298057014a28ac129810b143a05c41af836d142a289401f89dd1452025451681e5227e262c6c88ba883cb0fe45fe417182162874052825302e242bc92183a907620f94510818390121f2c82b8be303e609446cc92b505d20e9c3d58183003d05c60b888ac833b0de477641719b2201ec03e805500fe014c02b80a5260a28aa085c253063e0d841e090af115a21bc9c6810b147a0f041b090af115a21bc45b81fb1de5042e1e08361215e22b46c8886f00f601f403f805300ae0cd435f8b191de607ec0f28cfe814b02941488a44814b05c402a805700f601f403f8053033a4cac08581fb045a015403f805700fa014c03d932d014a029c779886d10de304c4ad8b171492003c52080190d821d42116c05500fe015c03e805300f605c4996819d265618a408581fb014a029c1168687148200643608ccd0ea108b602a805700f601f403f8053033a4cac08581fb02e24cb41348a31045a21b44398c13123a4aec58b8a490f46175c516422d821607ec05280a104ca08bc02a805700f601f403f8053033a4cac08581fb02e24cb405080a70cfa19e422887111f16029405388cb1b22304c4ad8b170ea629240078a40833b042c0fd8171014a02840538a2505222914341819d148200641168265045e19f422889611f9106761488a450d06003c0b08a49143a0cb40ce8e3108d6285451483c11ffa22b4857419d85222914196810b03f60674130432d82c20fba130c1610d06094c05280a104c208bc99c419d90e624740ce4291821607ec1b7832c845b13547e4422982020332085c05500fe015c03e805300f605c4996810b143a08b4522829114920d241148a3486930da410391c518723bca114c05500fe015c03e805300f605c4996822d148a042c50e8369052229241148a410d02196c1168a45021628741b48ca68453029405386c304510a460858a1d045a29141b4805500fe015c03e805300f605c499680a5014e0d2452082910f0a25ec6cf8c171e96109432e86bf0e2a1d421a4c36900aa01fc02b807d00a601ec7d6932b040e0cb2148c07f00fa01ec02b805300aa4cac80c8c39101908b61168a49001e29040b8810b143a015403f805700fa014c03d932d0522256c65d8d91101a28d434181e50cb508b60858a1d00aa01fc02b807d00a601ec0b8932d045a0cd61e083610f8e42ba116c07f00fa01ec02b80530d7e3f8c58c410b82e208b4522810b068a0d1c1af83a9215e22bc6cf8334821708b4522817102160cd614885f914810a463a180191f91042e0858a15019e0284051895b1b720db4095410b82e208b4522805500fe015c03e805300f64cb405280a7070a03dc0858a251452290400c875312b632ec80d8a350d063bb2116c36f045a033c05080a30f0625f44bf8c0f101604ac50a90e5075242ba116c291142a0dcc1a383a904590a461b7878712fe202c85783a906ee0d22116cc0d215d07962128f4a833b28c42ed92ba82e305c40ce8a4506de079451a822d14821ba475c81fb065908b605280a7065a1e140fd897b0cb2367c62f41e5833a29143d08a49014a029c50f897b1b3e07947908a4083cb06741488a44833b1e840ce8a49014a01fc03e807b00ae014c0538055045a28c42fc8a4103ca4cac369875512b22f2c48d801b14421eac51641e5845a1e84524819d02e217e45208a3104a6289401f833514522fac50a81e50b6d0cd60b887a1149206741168a250bf22904518859b0b6e28543f58866845b05c4116826986be0db43ce8559142908b60ce8d5914821e845248269215e0ec419a422996ee1e120cec19d096228720cec229033a3af451a419d943a1e84524822d045e0e84436819d06690e8610380a501420992116c171200508a650e817104a601fc03e807b00ae014c02a81fb12ce14bc9958229045a07cc03b82c907422904398935d0cf50e863d08a4902e2029405386d30742291433c87110ea22564257833488f31ba423c8fb08a5f287412989670a5e07ec0b883a1148a2e3c74286bb0cf114be32a817108f212c612987a9076a288223cc7310f4e1af42588f7b1d590e861b4832d8f0a2df4779426982e2029405088ad115e21bc6cf8269065a3f22148c36f02e20294050878512f62f74134822f200505c63d0817083cb162c1d04171949205c414881e487431e9c516429180aa015c03d807d00fe014c148932b014a)) (q (ReplayFast.packedGroup 6 0x1aee01b8ba2806700dc0298032813b00dc029809c8d3f00dc3e4463180a626da2dbc0531fe915a601b8053148515460298a368a9f00dc77f452f806e3a7a277c053006e392a26ac0371e1512c601b80531dd111ce02980371c9111c60298f6887f300dc27743ef806e335a1d0c0370fe90d2601b8b1c866b00dc0298b0c865b00dc0298824863b014c01b882085cf00dc0298800858b00dc029881a811300dc02980888523014c3ff426980a62072032c05300c90996029881883cb014c591419d80a632da0c8c053146505c60298037102d055e346812d8e0e4d42076c45b18a5029660287b2814700dc18e4093962e2bb4564938926861922046c359011a0d52041cfdd246225a2040cb6d20ae3074046403d95a61644562403b8a16161c64f403981de055c0c840378102283407689e506de00dc4fe8d87014900de0408a0d01da27941b78083006e00e401e803b025a1e144f0897b12fa028c60b8c0f0a22049c4fc80cf0b5e14f42128f6c807705c44f089f1012628040408a0d06de00ec01b803d0f12465c4bd81fb17ba305c68e847514121094340865a82e3020c0498a01010228341b7803b006e00f42aa89f10f1205c44bd81fb17ba305c68e84751412109434089a3134105c60408a0d007600dc5b8412d81060204506803b006e1e144bd8bdd203e099c4f481fb046103b64f88093140204b44f0837b01da1fba096c03d13e20204506878312e62f846fe89f9010602944fe85af007200dc4bd8c1708ea10944be8c0f06e23b2409340ed810602045068037007200f43c1897b12e6305c5f0847508ee02942a78dfd084a13a44fe85d313f215542d7861d025a14fa041c9f501024e84506408193e2020401c803d010627f42ed8fc08107024c500808313c203b40b7c6831bb103b60b78a110102020c4f080ed0126280471589e50e8627fc4b789e920ee27e40a189050f5200620b7c08327ce2782041c0810e8603b40498a01006e00e401e80830bca176c4fc89fd196a1bbc2a98425019e11d44698847024e0d7c5f291490f4603fe3d387048107020401c803d0a9e23e45ee8c17010627a407f8e3713f903fe04080ed0126280401d80370aa63b1442289e4810700f401c854f11f22f7404080ed0126280401d8037010627f42a98cf306c634744f24083807a00e42a788f9182e38dc040c05301da024c5008a0908d627f40078a110106020401c8995007a176c2a788f511ee2f2c48c8e890fda03fc4ff85f9173227a482d8b230782253c671872e81ff2f2c0078a11012628040b089e9095e01c41e087b70f56162c4fc40ed806e00f44fa80ff01da27fa07fc16f13d203fc4f089f50126280404180811f5205c4504800f0fca284471a89fc82e3024c50080ff13c21a0c0b88dd913f905c63a18093140203fc4f08fa913ea00dc01e85fd09ee05c42388425171e1fac68186f1140905c601c8edf119105be0498a0101fe278472a89fd02c22824341803b006e05bc4f283051c6e067446981fb10ea09920b7c3850d06219c72a81610f9a1faa07fc09314020454027816f06be03fc34191491b6e15743f2836d06c6279416289e881ff03fc4ff416f822a013c4fa85090126280407f89ff0d0605bc4f48161058a28244f28b6b11f2402a0b7c509006e00e406f8127107a2f8480540ff93ea00dc01e80ed886a11d44648be122b5029e11082308127029c4fc85110126198401d80370072265401e80ff141a05c450885e50aa223d447c8bcb1172305c59b8c470cd219ac4ff862f0e2228140768657084a1c5c504816f13fa1f943b684e908e627c20b7c0530b1637a43db856f0ae20adc24f816f165105c607f8a0d001e2824053892313f1029e0538a0d01ff27c401d8039007a1e0c4bd8973166e2f8433487791005029e0498661007600dc01e8095014e32d421280ff14121c5c335893b0ff63db207fc96b0129029e01d803d014e23e459b866d0f4e2812053c9fd014b176c01c8f788127198401d8039007a029450680ff13fe189c62389351276304c45a915b13ea029c4fc8093196a27f42ed854e814f00f401d80ff13fe311c49d88b50072029a07fc0a5141a00ec01e868d141203fc4fe8e3711922d6c5f086690ef2402a07fc0a5141a1a34504803b007200f438b866b127622d48ad89f511fe27e4053c5111b610296330878101fe27e42888fcb2015028e3c48c7d20150286123919f06ea30ba03fcad3001e2b5203ed359162a2d0a03dc65b083a2d3a02bc0531bfa23d45d58bcb227e0d4c87b90e71ef901562d18e2080a728941488a2d02e22914134809505ce32d421286ef019e154c0f2807b00fa015403f805300ae28ac0528a190142028c053845b08e2232c4698c13108e04ac1af92d70f3a4cac313809285cf09a451885db257624646c8930685230cd4524807b00fa015403f805300ae09a451580a305ce28c42c5829085cf05c452280a514320b9c99d8a4083cb09a40b88a45014a286450a81e5012a28b41a48a3101fa0cb21a4c171148a09a450a81e5012a28b451483351492164403d807d00aa01fc02980571456028c148c75d144907960b88a450aae029450c8387066a292403d807d00aa01fc029805704d228ac0f2879f0ec61a4414841e584d205c452280a51432155c19a89ef0fca28940f28a40866b40240b88a45001e) (ReplayFast.packedGroup 6 0x1e446bd90ee845312e43cc81290fca2b4c1148abb15ae1a0c1878a6f14ae2aac5b5898d21ee011c1b688430e7223e44de840d0d7e1ed41e1819d1bba428489491dd0639103625c879902521f94569822915762b5c341830f14de295c5558b6b131a43dc4de8b8f0cb210940fd8c4310e621bc3fd895b1f463aec22884ed1cae1c443ea8fcd0ff108a634184b902521f94569830f0f322b5c206865903f62fdc11487a90d862b42206c6bf045304a42a99149061e29bc25c87e515a60c143cc8ad706f22a14589898d1322367c4058e6100e22b4c3d48ad10032260a094c30f14de295c1b6879915ae12e456587eb039e1a34206880902c22a144df8aab0886011c40b86bf0dd21c1c3ac8b130f5a19e44c5824d1b7203bc0ad82290251205e34681611d72259c51e87ad1482058475c8967044a0b1c160881707ea334a40bc68d1b924982404ca57159e2b2c404830f1faa01c43d48b02901312e43cc87eb0d1a2b2c0e7830f14de0db45678a6f137a0de40c98fd1155613d4080804708b604a4378883c881b295c56584b90f321fac55d8ad7173e2a143469010861f0c3c92a8a8485c708843488383050a0a24171895f10110c3e58c8abb0f322b5c18793310ab237745658d5109ea325c4c28b831ff638d2187cb1915762aac348879915ae12e44de8a57009e10341b18b9f15961f941be8ad31bba205c401877b00e231447dd830f159e08bc38b845b211231bc3ea4b1986fa4b5c2a98acb09ea2fa41f293f50f522b446ea8d89159d1e6600787990f4200623ccc4b90fc2431a25ccde309722b5c0078799159e1a0c5b387a5208d1e663c084b915ae01fc38b8799161f349c038479989721c4e3d28ad68973378c53784b915a62aac3cc8379184a36dc56790950e262b2c56888510aa602a40fd87a917ed1e666f184b9155629bc5698a85208e1e6445bd1eb16191e6685091dd131624dc449886f150a0f041b08305137a438c04488690f32390c52b8047208a347473e81910e2e434a3ccd0a123ba438c18e89911016262c43788eb06c20c144de8abb1bba38d428c8acb183a295c62190710406067225ccde314de26f434687991c5e2d9c1af8a57150a0f0425c8acb124a2aac55d8ddd008e42844018071161e262c4758db91126330428c8739208a059c21388b6961f2aec54289bd16260f645868b1b140229242f6831c961b1ea45684a4994021d8c3e944b98d1a1e641af8a6f137a17f455584f514922c4c35f84b8960724e45684a498782073c6b285a10b3e262c4c7889311ee24748228f391ff6437c7ab87350669291627a8c3515a5290e19683910471290672f8658947b1a0423c477589a606720d7ce4f0ee906b677d81af035a0d5a51cc5d30b0613d251bc7a71b4128d67318a649467154c3f28c24946303c46cc8f54929300fc5f5444d889a0672372c26912921b920cfc19f0ae128b607885389453026c04b9370944b0cfc29e4a2191ae0cd2281d3231e2a4ac4281465f888a197a50ec71123710d3e1a780cc943301cc9d182c1134107860f080f093ff1a3c4fbc375219d0b2611f92e4855334545344259859200841134005800a1c5c85887d2800b348c0028c29128500164ff8b9d034e0cb41c882e711ba0cd438b89f7267e00144c5898d126e302c6cf89fb0f0a1d3c0f58259047100163da87b302fa0aa424e856503ca001424149ff8c5e1c5c70a8bfb05b227fc4c14a058032281232fc6f90cbd28564e48721139928462538a0d82fa11c2504c0870f6528169648af894072c046718aea94031b44367819c93ff47f44ac49fd809a0f640ce49f98aae29724fac3a1065927c65678ca5155527be2888a8493d337b456049e59bd62b924f1c34903390bae4de82eb159927863098c3493bb0c740ce49b7950a268e1f38a8091fb23f485d47c38d260e0c3e1499b91ea42ea4caca7914de248c53a405380a62c3a4b8c053140523160298b28806f00dc02988c48b1b00dc029858c885b00dc029842c92d7014c8e3476f806e014c3b742b9806e014c15c487d80a621f22f5c0530bd50b3602980370599194e01b80530ca507be029803703dd258601b805316051c2e02980370e15063e0298037031d077601b805303b91c6601b80530e31132602980370991257601b805316b9134e029803709a5253e02980371abd046e029803702351efe01b80530f7d24ee02980371c09002e01b8053001524a601b805324c5236e01b805311b504c60298130923f014c4ae48d380a638e2463c053006e343245bc053006e3d0a22cc03700a6116245ac053006e4fa2446c03700a62232025c053006e012a43dc053006e34b208fc053006e047a43bc053006e364a433c03700a6426a41bc03700a620da423c0531b95211601b8053118d20960298037276d208601b80531e6d082e029820a8e9b00dc3a6481d80a6371a40dc0532725199601b86649033014c74d4817806e014c7954803806e014c4b842eb80a60baa400c03723751ffe029803725e104e602981388ffb00dc029927c8ff300dc029927a8feb014c01b92408fb3014c01b8f5e8f9b014c01b8c448f9300dc0298e3c8f8f014c01b8f908f2b00dc8624763806e014c889475180a600dc7f24737806e014c668473580a600dc879471b806e014c68f4517806e145a378c053006e36ea377c037198d)))) (q (q (ReplayFast.packedGroup 6 0x10d406e8071013a29bc4de90e303de2b5c3d08bff15a107761d480dd013a04a416683dd03ee077482b82c719290b3606e93f501862b2c04e8a6f02522b343c0807f001e4f9c1828a5706da10244578d9f0f422b4400c92d883ef037491483a900e2030c565809d02520f7491f837903ba451463382c712da32540108b6d091e0bcc0fb87e5010107de0948acd15ae02745378ad30e1e1b4c35e80191bb507761bc8ad701ba4fd40618acb013a29bc0948acd068a033c0e28ad302fe0db452b80f702dd07161bc87e51ab228cc42880a882ff1b4c1828e8281bb1ea406e416f957604a45668ad701862b2c42887e515a61b4c5558ddd0f6a10d40fb898a81bb03745428129159a2b443d293c715ae030c565809d14de05bc5678d5915a60064402895906f2076a06ec7a502524f1c5688ad7013a29bc56691c5165e263458940c38bfa02740bf80711faa030c55d85fd013a03744a48a5681bb04a4566878101ba01fc56b8ad30bf22b3c04e8a6f0c4e05fc03885fd137a2aac27a845b18b61bc416689851efe33ac7f984730fad05fe3c080dd00fe2b5c0948acd013a29bc0bf8a850f524f1c896417f8f02037403f8ad715a617e45678b0d02df04a45e38acc81bb02743a182e302de1ea4555809d02522b3406e8ad720a22b3c36980c3157617f453789bd00e213d43f6901d0e3a050c52b81dd0b6e380c18e411f8e3a0cd206ec7a102dd030e2fe878109ea2aac061807f1a46389206bc8f320e63aca061c129159a10d428d85fd15ae35445958fc50bee2b3c2fc8a84813b32843c0809d00fe1ebc06e8abb02522b3c06b85fd01862aaa06bcacb0f020274843807e81871c5c175409d95ae04a4566817f15a61b4c06e80c31aa2047c5678abb0b4a168c4de809d150a035c555804f21c625745978ebf1db5027606e80c31aa2047c567868b1b4e05fc5698129159a2b5c06e80c3162a262c44988eb07822aec2d28a5722be059c04e8cc082ff047c567868b01ba030c6a8812901fa013c185411f9556037455d85090186354456b8129159a414456980fd14ae1f943498d11150a037c31385a3137a10d465f8cc11e4a1b7c47583630ff903760948acd01ba295c9ba8e2b21ae2b3c3498ad3023e2b2c3f087f0823f037452b90d70d262b4c715908681bb04540bf8a850706013c06e8b470d16467c64282e51f75037606e817f150a2aac061858502522b34567862708b6047c24c81fb0a7a10943248927125e2d6c5f087fb188e11bc11785ff1afe2db208fcacf01ba05fc5428115009e0e0c55581c515ae116c0948acd0bfa26f41878693277a13d407887ed18b61e4c396811e861f425406e41c58f02071403f417f822a04a418f817f09be2b3a0bfc17f15a607165f880dc82ff04a456680dd0bfa26f40078ad709ea2fa41be83e507d62aac1aa845b18b6047e117894f126e311a06ec129159a2b2c2a9817f0fca1f845698ad720a233cc56740c381862aec06e811f159605fe2a99256823f07143458acf02fe047a0e2c0dd200105fe80980dd81ba2a140618abb02fe003c34987e515ae2b2c64b898f123a435c52b81cf278905fe569817f15ae1f845658bf119422b3a0bfc0c3157605fc56781c50a8e2b2a0e2c30f131e247456985fd155613d46a6417f95a604a48288acc81bb030c55d8aab070604a456680dd001e1a4c3e18b4715ae3ebc56584f5159e295c0e7845b1a8a181c6b2807112320ea449b87cb1386311a06ec1c50706030c55d8129159a2b4c0bf85530fc203720bfc17f15ae1e9470f807082ff2b4c5558acb09ee04a456686d302fd07160618abb0706150c3cd8d4b159e154c522411f97e22b4a061caab023e2b5c0e28ad301862b3c5a38a85192e262c4758129210a2b32061c0c302522b3455584f51655071608f8ad701862b2c0948acd1aae2aaa08fc0c3159604a4566878100fe2aac21a8d1909ea2672061c0c314ae156408f87e1217d047e0618a5701fa2b4c2ac838702522b3406ecad720a2449c56740d781fa2b4c2ac8129159a214476287e10fe22b3a061c40d150a0e0c0e28ad701ae2b2c3f080c30fb61e6a06bc1c515ae1e94038878100fe04a456689bd1556073c21a84f727ae30b448b80dd01ae1b5408f41c5955610345428129159a26f425c8ad31a962d1c3f28acf1596189c51d8cf90dbe071448c8917126e2f2c92e89fd0ff2437c3ea872d0639071651d86df0c4e33e40e78435038a353c7ab85cf0a5603740ce87399a560c722e7c8eb13161fd43fc8c36897304a46f58acc881b037c0948acd0f022aac2e788ed165e3e0c56b807f20363892187c129159a1f1456942e3a08e1ea40b7cd0315a104de11082f505c6013c09b8cc8825312e43cc8ad7025205bc569868d0fca2b2c5f483e506fe319455d835702023c2448088f482df05bc25c87990e861fac09487170e7105be25c87990e861fac094830f126e05bc567837f1556116c82f866a82df05bc094430f8f320c3c537830515ae256c4c1840d15a11ce60b78ace881b349c114c7a900e104a61878a6f0f322b5c25c89bd14ae0db409487e515a60c141148acf0e2e47743ea87d3081a2f7443788af12b641c440287531f9a1b640f2869e881b295c1878a6f097204a41148aab008e1f945698acf0e2e1e643ea83e506da2b5c6218d1d03f608bc82b8355150a) (q (ReplayFast.packedGroup 6 0x1eac038821715260c4c11592970f4e0bbc0ee422b8f4e090210bc023012a17e43d5929f0f4e36fa022c04515fd07765768afb271240840494045808a2b220b1c39703a101166a8804502c5065e0118ac900862bb457a80950c4e01fc28590368047010c576802315ea189c1878743042e29944ec819715c61f94519901315264a5c55c8a7d008e1da42108425085210cc65a807f1c76144437889771b52232418a83170e5611dc1f78920832f008c57a804315da2ae42ed8c5b0ed2085c027830f14ca27640cb8a7d0d260774117830a83bb0df404681dd050a08ac60090568617008c57a804315da2ae42ed862723be276c2888382832f073c2ed836d008e1bc448a886b107a23247cf830b025633a408181051e06064401982668047065c0118a7c832f0c3c10b8043168e137a06dcbd7063a3bba011c21714ca0c3c2358ae323da17e4549804315da008c5538253032e1bcc4ec8ab90a8e040c2fb85b70efa0c5406d892717c22e0c7fd8f390571036e10b8a65008e0c3c2fc8a9300862bb42358ae300462a9c1299297032e1bcc4ec8ef90c920e8421987a915f61cf413280db1862231a2dbc30f0bf22a4c0218aed042e29942358ae300462a9c3798253032e4a5c8f68ab90a8e04144ec85cf0b6d17de02187a92711173e023892f1262303c3fd891d10ea226463d8f731f3e3c0c3ab8a2303ca0be419a45b7842e2994187846b15c61bcc02185f904a6065c57692971526008c55391ed1572151c08289d90f522bec39e85b718f6036c27787d28b6f20fc4218c1917ba0cbc3ab83fb17d1151e0238c270f562b5a1cbc2c510b10c3e57f80430a8e29f41cb821714ca2bb44ec878106da0c3c048837912da033c0788ab90f26011c1178d1d10e621bc8718c0f12b642848ee812702560c7408081c9123e0d5c9be83e5140a1e9c8b745478a8e154c67983968a8f0e5c2a38a7d0aff1a2c4404547a3da2bfc10b80431f122bb21cbcfff00862bb457a8eb1072e3ee465a8769084a2ecc3d39236872f2bd42fe8ece842f085c7158af521ae1a4c76782171c564dd486b8693146e3ffa10bce43072e151c3d582168a8f08543f29220842f085c721837f18ca01fc57a804315da38ec2888ab90d321f943b28ae2872f0dfc021907701ee08c44b681f320ae0e1e1f2916e842f390c1bf8c650aae1a1c01f87eb042e0c3e021816b0f520c3a1c1c7a715ad010e02183830d0637641c18043070e154c4928aff0d062ae4532839714fa2dac4578c611526398455384f58f5613263d4848f80fe121600c8904872f0e0c02183870aa60df48a44387870e0e5c24287a700321f52242d16f072f0e1c57f8ab915920e0c341804307ca4a7c9a287ab1bb229f403f8e3b14ca2dac47c840d1f790e1e1c18683008635641c383e5253e4d143d5933900fe0934742848f26dd0e1e02183831ab21f943418de326720934742936f083a0e5c72b438380860e1c1c189250f4e3ffa1c1c383253e118604a8bfd00fd0e1e69283838f5638ec57a87a92559010e02191ed05431eac2bf4043890a1bcc55c8ae323da01fc021875d0c0e118457a404380fe12143798a6515720e1c2c282a113ee35ac1bc8193008629f47e8836d008e040461342a180fe0e0c24286f314ca2ae4571838715260d8c68a8aa705421324230936d267242dc53e824d1d0a2bfc02385310886309c40b81010e0e056c06644c980fe2b8c68a8aa715ea24e425cc7a915f50a8603f8ae31a2a2a9c288838315720e1c3cb87eb09722bd43d482a115f512e679f92d72672205c29c824d01de1c1a1c1c48514ca0e1c8f68ae3159215746308382890b0e1c7178c650fd612142fc936d137e3f5499c8aa7049a1eac9b7807f091f10749ee8e56890b0bbc5648ab915c647b457a809525ee2fa4792807f1aa223d447b83e907da0fac07688b912320cd42b88c031e064432230c91911ee37f4206ce9512090f76059881a870f1a3434191e482c72b8c6a881631a990e165d6852687072a4c8548d510f563904038425183e60942187c01920e90c2e023848485d721e419a42cf859e13d2172c0d901c2278a167c2cf0f4e49d2167c7ab00e20fa490d82cf0f5601c417287af0fd617e46b142cf85d6328416742eb85ca1ebc3f587ab00e20fa43d3869321ae013c93a921b06fa1a4c642876110510b961728b6705d626d427a42eba0260bac350801908c22c3a175d2750f4e13d2172c5db08c2174c03884f501561a1c8f38d291e650b8e556938715b50b3678d890483df0da40f742c186f604341ac428784d222220fbc839065907be1038bbc83bb0a14160828682df1e1c4ba8bcb07b232cc2648b1281bb0f0c8808e0e813b01fc3c18ad480ff0374038809d14de04a45668781137a05bc03f8ad727ea0774542820706260d8449d41dd81862b2c0b78ad303ba28cc55d41dd82de2b4c0618acb1ab22b3c55581dd02522b3428d83791bba4b1a0b7c1f703de05ba0fbc129159a1b4c3608e2515ad07be0f78a5701ba01c404e8a6f02522b349fa836d1c2a2b443d081f683df1d0c06e809d02522b349fa8e1515a21e8456b9051208e050c567416f8e86077406e807101862b2c04e8129159a2aec8238aab086a07bc52b8851070a1f8456b83b11d26450c0b741ef81ba01c480e81ee83ef2b5c1d8817e83df04a45668abb1556) (ReplayFast.packedGroup 6 0x248c9b68a8a81db0c3c03f85910a1609e41c18a8114ce293c02385e5214213ac6a280ed01aa0e14473898517de34621c2c5e511662e0c06285711806054a076c5e501da314c2068a8a870701fc19fc5910a160afc4c588eb11ee138c65685910a16294c5fe912921763cb41f5881a864b01b403f430f8a3602543d5868300e20c3c99c824d1d0a4dbc20e8e570e22349a187c51b210602520c1ca8f03b236d45304123805a00a4294409191663cea035c0330c8d01163e480a2801701ac005812300fe175c6a28071008a060c18f85d70b361f5c7fd84e3061e245c3038ee307fa0cb489f883301210c3e2cd830b97960a863d48a08830717e418f859b0bae351403887d71ff6138c1f28183075244fc4c78091123a20bc771831c830747bc0c140918a16262c4c2898f11d622cc48e85250ae2353c4eb80b501c50116005859b024601fc2eb8d450a16146c02280910bae351403882418fa6027e3d48d16808b002c091807f0bae35143eb84e307ca027c12086610016166c091807f0bae142c0358743151201146a78917122a2f2c4968736808b175c285898106ae04040228f08848301ac343800b024601fc2eb936d18ea01ac343851b22a23a5c1268e85083a4dba091c06b0a3602543d585f900e23f546938a1d0455027e2eb850b0b36146c048cc97130a1f4c4598ffb09c615bc2b884cd066a300c0b087de80d7002c167806b0122166c14f87d31e36027c89a8228813f146c04a898b131e23ac48e89891a9a1c5c558409180d602443d7809f0d0605ac3d5807f090a027c3d7806b01221a0c3d4816a813f146c3d787eb125502463d7857e80d7027c035868b014101ae28d87af013e0de4167800b01221f5c3e983e50e2201445f19057089609343d3810d00fe17d4246846309ce395c274806b133d02461bc87d7012215741f29149018e2f8a04fc379059e002c28d859b012a01fc04f923504820f9455a89d115e2076477b8a7923c6415c3ae80ed0152011c378822f024607ec6364241a46a1f4c1f2871717c62ac408090d11a99027e1bc809f0d22433a04fc51b012a01fc167800b0b361ebc9f1809f16563ad210bca8101be294a0b0c0b502da054a00cc0190fa505560aa8c030669015e47a8fbc801727040058a8702c2296459c82170f56015a10bc51b0fbe01fa0b0c1150016085c543851b059e4f2c15089c10a3601fc3ef8bfd0ede1f4c06c83ed07d623d4793881b2175015e401807080171ebc120800b02c21a0c6b5400b8482146c04a807f00ae2b7c346800b0a3640420cfc4591041002e28d809518b201fc4e08115033e002c47a42418a36090404a8adb00fe316456c862711d2142c28d89c1279a23ac4c5902309c61ce44fe42418bf22b7c02b807f0f5601c41678d44842f1d0c28d87af150e0f0410b8ad9162225bc58a86d314e2262c65d88930c8a1fac7dc877b17b6462a10bca870e861ebc10b805702521eac3f580711b6e0ecc4558e6106fa29c210bc51b012a015c03f419f859e4e3a02bc5910a162ab402b88cd15b1015e2c8850b13820b3c49190e315b624145fe8ffb0e22395c22884d700ae23d419a88b9033d065e01180bb032d077680b84b509b1065e3d0800f00322c3a07ec99714d5032e4918ac081771e9401140b192462b92049cb4511061ac43598319090211f414689e2808b23d45d58d190a4a10bc4464043886e163c68c402380462b240218aed13b22ae49a181dd00fe02c408a837f01fa29f401f809315fe01142ac8e3b21c6065c93980bb0b1e164c0f280c589c63fec19a40bb8a1634644738be11166138c7fd90bb0ae202ec40d4093812602c40ee8ab900462b240218aed0bf22bd44f687e51265024e04980cb042e4a4c0628af4842f032c0ee804315fe32844f08af481972a4c0218aed007e4a5c10b809303ba010c0118ac926862ae45768e3b0482354459580cb15ea114467042419572008c56480b106fe077403f8043268615643f281970f3e1a1c787421780862bb455c8a7d007e02c41bf80231592077403f850b2686276457f80450ab2065c80286491df249cc31682e506c22cea0cbc50b124e0c2c49740fd83ba01fc55c80231592010c5768ca115ea189c0628eb11fed031605881dd1572008c564804315da03f449940b180462b240ee807f0a16010c9a18ab915da2764532804f01622a4c0628fd701be149c47388ed11e22d6c597880b19422bd40cb8f0f0c4e0c5418b81fb04120c941908217045e30f4623866708aa1cb41f78459110e070c1f68307080d085e1be835504fe0f9417b8408816309040fd8093042e328453e80430cc20de455c80231592299435081dd00fe142c9a18aed13b238ec048896d044e1ea4067833f054601cc0388527070a23547df88e711da114c31680b111662cbc1d0856911b228fa120c02303ba0de4647838717c5085e1bc8ab900462b240ee807f0a16010c9a18aed15ea189c0d4900e8127008c56480432712077403f8ab9042e09040118ac903ba01fc2858043061e024c062430f848229f457d804300462b249a18aed0bf248e2049cab900462b241bf804315da090453e803f27122bec0ee807f0a164d0c5499297214e024c6a88927125e1564185cbe1177242ec6cb852684833284021938903ba01fc55c80231592085e57a924f1fed0776011804315da))) (q (q (ReplayFast.packedGroup 6 0xa5e1b7878512f6367c0f8830517ba009c1f6829683e31b640f84027804e00ac135429785c20dbc3c2897517961c7418e8297033909461b7878512f62f744ba8bcb060a074412882df01ad09463a284c70f6a092618e83c30339035e1b98ec2801f035c0078af281af094c18f80d7183225d48fb40d784a60924572831f26e6094425583610f0a25d460c8c13040e27241e086df065e41ac19b8315062e19240bd8265074210a4558400f81ae08a40078adb15ea162c03f829f1126262c6678b12853f035c0078af504522b6c2c5807f04a60c7c3d593728493035c572820706c2094c18f824920de262c1668c1912ea1ed48fb829e859b081c1b0906b145e44b414fcaf3001e2bd2124c3c107562bd43d28a9e81af2b941b08253063e2bc406b824915e61e144b7897515ea30643d2937284932bc41148adb0bfe09243a287d2849313dc30184a3060a081c1b08253139209240be83bd00ca230c14f88ad12b6103c40282e107da0fe214fc20706c232ec4498dd71d66148445a42499b9a41bc45640d795e22b9406b8895165e367c40688f315de1b4c3d08af481af2bc41828ae504a6081c1b0831f0b0a27249b9829f0eaa035c4ad8425094e32ec605906f0c8e1e140be83bd0ef618b4315824915e6099419983a11582033c06989f90a7d0a7e36982518f4a2bd2115c7a915dd08a600c8196833f11f42c7856e818725f448e85dc812b1f5c3e9915500323c1404a858b018502563e980191e0a351404a819f00fd025600c829f045202542e6855706fe3a32114c7d31e0a0f04114872114ba073c6b242298fa63c141e0931d1ac9067e3e983c1001628540cf81d9042f07346b241d9818a20c464b898f123a262c44983c10306002418a83311a9e03920cfcbd50e4e2bba0c1cc97130a22cc3eb83ed1ff60f04062832d1806145c2b8816122360c5c0a94129a0b60672061c7ab018503269668bfc8033006401ec7a7064a08a200cc081007a154c3d78019002b00544e98613053d006600c8081010e2c4c4c58937197648246ae8ea2803302040438b1313162b9483c80812676274c00c807e810300f42a992d7007a24941da80710f5604a43d4801880d30f044c58c970f6a01f42cb8a00807b002c04a8ac100d2020400580c91576060c346803c8307002c5368abb0bfa376452a892312822aa48508f2507ce116c02388f9182e2f243ec40c980162aec99d803d924600f2040c00b1582025455f808104a6189c5548ddd12824284792845b21f636a44bb82df03da290a040c00b157e025455d80690b2a165c56089b914da34ac92d819d00fb138c811831c80d3325c4c588f70016025455d805195820f9c554402586060ffa00cc0511209002e005807d0a3614240128ae9156a428421a806900fe00f468c85e511ce006459586a10e6d01a63d580710f4e0fa40344025804a0de404083e506ae04040c180c900fd060e85d821711e90326005807d0a361eac11580710f4e021c0288fa081032ff403f87a700d301f40c1400b804a146c03e800b00d2395404a807f0bca35149e8807080d300941bc80810f5e146c03e800b00d21a0c8a493630c2a03240cf807e81931a0c1bc87ab0f4e03242598582833f00941bc82170bca23d406ac7d7015331bc85d4069804a0de428d806900fa04dc00585fd012a02a47e8807f03f604040ec8a7914c22ad44e88af106da011c10b883f10da232c093875704ce408c27180d505f208cc0cf41d98a36025403f8217004a146c1bc807d026e02a40fd886d126a420438b87d51a4e0f940389057045e07644fd87a914bd0766012851b06f202a40fd8e690a3600941bc806903b1085e0128bab179615e20ecc0250a360de405481fb012a01fc7e88d9900fa26547aa8c43256a21b43e58bcb0e450206012851b00fa04dc005885101021a0c04a807f06f201a46cc8fd11eaa040495a87cb075244fc0e2c98b018f23dc85d408196ce009203ec02500161f948ec807d001600943f288511a96356428d81c506f209445b68081018d03b603b92a080fb025c04d800b004a1f944288d4b0a360de49868113018d00963d780ed03b2009403f850b0b22085c03e8a5b01be3e0c9d3407d842e009403f85910a1601f400587e52026076407682cd131632ec47580fd061e32bc529430f840e3bc2166c07f0b220b345044217804a01fc2c8850b00fa002c3f290130e86076407685fd135a2a245408a4f14ce10d4023852311da23ac60b898b1d7628241a9913f094a1b7c26188e303ca0eec114402580fa002c3f2901303b203b428d80950f563914038835f0f4e49fc04380251cee262c65d8893042e2a245d38a80842f146c18986eb237d01f607687af061e01f43d5816a80fb03b40ec807f00fa2ad410b8aaf0da64f3a03ec07f0b22142c18781d901da01f42c8850b15122334547407d8a364d5c03e88cd1316296c4758cac861f076402780ed0a361ebc11584dd00fe4cdc6c7850b0b22037c9e793a7010e23ac4c582cd9a7a08a20ecc0ed0f5e146c0058559183a1f940ec82cd045633cc03f93e30b22248c4f242cd801630743f280ed0f5e13d40b5418380a21f52076c30f00fe03b4341868d059a03b4346830f00fe164481382bf1316261447584e30a16149479680e1070903b60058dd9061e01fc076833f0b22002c6f187e50306) (ReplayFast.packedGroup 6 0x70454280bf157617f44de82550f6e1ecc1d483c3034a295c023845904ca019446088e50856382a22cc4a50952281a12ac07f15aa2aac3c2897517962aec2fe89bd04aa1ed41d483c3141a06944b584a7140e295a12ac78512fe202c4bd8bdd0f6212ac27c84710b4e0fb488082ff056a09520e0c07f15aa2aac05f8acd0bfa26f40d08785153225d44bd897f18161e945e58bdd10162b5c64b8b130f8e1afc25583eb07da070423885a70406440417f82559222283c42d81d083830f0403f8ad50f0a25fc405897b166e25d460c89bd053e05ec7b183370d2e1dec18b81fb04aa3ae456784590cd102fe05f8a99038218ec3d484f4875b0c1475982071a4223ca0e0c0bf0e262a6205fcaab00fe2b5455d85fd137a068454284770f0a25d44bd897f1826367c40581c1017e0ea41d883ad15ae4284244885d033a10cc2468ad3123e13cc322864d11e636ba246ccf70f421afc4f58ad08913349c3b18e24817f0fa43c28c071a8a349c4bf880b12ea2274609840b0812066c35d82d5063a235c46f8855110a074405f8489033a0ab425f82a52302191a244c2d50f0a25ec60b89751796018c219830713be246c3a487471cfe16a42568453091102fe3c28c0712f6305c5ee897518260c1405f82ff0f9a07943148d00838306845428abb08ee0fa41d7840b0382072452b855506ee042c24644f992ea25fc27c8bcb101612fc3da44f992ea487c5e592f508e113d61c2807f15aa2b342fe878512ea304c5e5804d159a26f456880871412338c50889ea89d703ac078838889cf0e1403f8ad5137a14241ec837e89bb4534521435b955601fc56a8f39137a2b3c4f88dd108b6316c3bc8515020219a4117819106b60dd453744d988ee2a1226bc7a51531131e03f8ad506be0e141b7836515ae29bc54283d1068207ec11087a10dd9127628a88ba889b38b43b183350fa61f5416c86b30d6a18d424e84cb089a120a262c007178112ce70a8e2488d31ea42344397955602fe023845b10421cb472987d4806f0e1403f8ad5137a0e5c0ff80bf006e18ac59844a38dba07921ffcb2d1c5a11d21cac17708e10e161ff8395070a11dc55d448d807e35ca23ccbd9145911de03f8ad506de0dc4537810b14ad11d680e831d10391036716831c870b146c1ff835f00fe2b542068385159a08841a280cf1bba2aac867868f0d0a00bc5698acf084a26644e38ad0870b01fc56a8477022a0e5420682530a3617f403f8ad5137a37741c28aab086a1e0c3a592b912ea25ec2d18bcb182e01340f2929a881b01fc2068ad4872b01fc56a8395081b0dbc537439587fe11d4566822100fe2b5420687af1aa20e54458447580fe103455d8ad50f0625d45e58bab18261ebc6a883ff06be1edc1d48d430a4614ac0678e270a3d103603f8ad5081a2b4c3c18975179611d423bc37114ad11d61ff835f014e423c6ef8acc881b0d7c1ff807f15aa27fc566878312ea076c568840d08431ea454c440d87fe01fc565835f15aa26f43c1897512f62f2c0ed8b371fe6124c5688e0325262b3c203c62724ba046a1ffc07f15aa0d9454243b385ba290a0d0c38b076601fc6358ad482ab0eac18988ad1156224c44e83310736499c16d81a1016a05b40aa43b387f20eca1fec885060d0fe603f8ad506ca2a6418983ab12ea3064198897f101622749fa85ef0812102c93381730d7602d47b743b39a8a2a621cbc07f15aa383c15a89bd052220d40f288e30f0e25ec60b8975175617f428483b3072e18fc2938e5103ce02dc105838300de2aaa1d9c2b504d2218c462820f03ce18dc8b9439780fe2b544de8e0f056a190c13488c510c6083c0f386371ca10e1e03f878715a904962d1836517861e1c254812512e902fe32180be870b01fc56a878312ea2f2c5d583850a1201544de8387033a01fc56a878312e647748508b2d06390e1e03f8ad50f0625d45e5804c870b169487391168707149c95c80e286ff1e1c4b98b831aa627721a8cac919662b1a19fc29b074d0bb631c8e9685370bb414d432586a230ba116c22d0a621972187c627188e107c521430396d622ba009cc9718aa004a0c1cd450fa61c9c0c140138782315c00983370efa0c542b8856f0fa605b42668182859b0c5418b889319e222cc3df833684231bdc7d6868104464fba013c07f15aa009c5378abb0b4a168c4de87af0d7e1ec436d86d304220c0c0f28acd1cca21943c2897512fe2eac40582cd061e2a14110865d084a4c640678ddd0a4d0c3e3c2897f101625ec59b897518320cbc8358315205208e4333430384222aec2d289bd0b461b6c0f288110da62b3435f807f15aa009c537868520fa2a143c2897512f6306460b8b0502ce0cdc2288aab0092148423a4211957616944de85a30db6099443086d300fe2b54013821112e2083418a8f630a3a1c22166c7470e320aee204819908210a5e23c87310575094672682ff07860fac0b1841083e325fc405897517961fe40ce81e50faa134c42b93aa804f0dbc6f98785060a25ec4bf8d9f17ba202c01381f1053e0a5c2048e8f081e1ec40f2880511e6215c47184c709f2453c128429786de0c143c2897f10160a7c4bd8d9f03e22f740138df3052e3f3483d880503ca1ec442b84110332074416688e30d3e131416e80d709f10b361b783050f0a25fc405829f052e1f4a14fc3c52391)) (q (ReplayFast.packedGroup 6 0x1f4c9b687a9265d02063488de306fa37643f28081009e3eea216c02900560cda210c7af032d0fe60388aa48797120423e89e286b70d9486e41f1840e28bc0f7832f02f2247a0efc3591bf23f4203fc1e5100d009e01381f115a1009e0ef8a8507f22b5c03f8ad5004e2b2c4de817187820d9465987871c1e16842cf8c0b0da21f1c0f290df07d605c20f8c1f108410abe2a88317093907ae3788f5c801b08e40f5800d1995077e0138acb03be295c0e7807f15aa0dc44de90df055e0fac1fc8ad70f0e25d44be897f18162f2c48e880b1842037418e835b070b2e647cf819c855f009c56590df03be295c0f887d70faa301c1c282af15ad0e160138acb039e01fc56a8371137a1e1c5f687bb12fa25fc1e1891d1016103c16a835b8fea43fc6f742af804e2b2c0e7807f15aa0dc418f87af0f0e25f44bf8c0f123a202c207840b05aa134c1578885114a23841e5806102f205f43068749208213ea0efc1f1153201fc56a837706b629bc1b783851f2a0fe456b842d034a03dc22283a903be14f2216c07f15aa0fe456b80271596363455d438583e22a643d2835b14de01fc56a8acd143e25d45e58c1306ee07c454c8ad721aa2c321adc37700fe2b540138acb07f22b5c1c2878712f625cc59b8be121be176c3eb83e51baa0d6a1fcc1f109ad0a961f486bb080a300c0f282a51f010ee61f486011a890e5e1d88bed0fad0e1e3bc8641005d0e0e132886710660e0a174c2b512ea30644b98ec7033a1b9431382010a5e220a12ac317074105c60b885df066909462f08de70fa505c64ba8bcb02e21f4a106c6d10772383a0f8c02718e62b2a0e0c493023506861b2878512fe202c4ba8c1900be0efc76380e11a261df418a8317005e327c21a842702ee0d24208885d060a0832059c4350b1a4af40178d3501b210b409c4037844223bc3428659097a461a013c0b315ae009c2598036816700dc013838500fe2b54059878712fe202c7478975179642848ee84e6817f068c0d38ecc804f00dc3a18027098e4fd204ed2b901c2190c45a4027804e068456b4027816601fc56a80370f0e25d45e5851b137a02741e183b107f62a6405f80270b46070438e87f8838325ec6cf874f006d02fe03f8ad5006e1e1c4ba8bcb1b0a2c3204ec07f15aa1e1c4ba8bcb0f6e00dc059851b004e1ed201bc03715a202fc05989bd013a25d44b98bcb165a42840b7c92907863f9a01bc0bf070a01fc56a8c9d15a600dc56681c1159e1ba435080bf070a01fc05985fd15aa26f41ec81f1177e2a1464b8b130b46231458982b107821e144ba897b12fe306459b880b164234ac15d925d02dd07c656980bf00fe02cc1ec8037159a0704567838515aa17f44de8a6f0f0a25ec4b9897f17ba305c4058d2b0a122cb4850837f072e09420e0c6e90e623a5c51e82e90f520a6475c403795a602fc1c2807f15aa02cc2fe89bd0f0e25d44bd897317562f2c5ee8b3707b2142402a804d13fa2cb485087f90382139c49487d70faa2b3c16f8ad109a607c49498a6f01ae00da0e0d0a1023500de03f8ad514de02fc1c280b30f0e25d45d5850900aa2f2c1ec897317c225ec5ee8c13038217f44de86612142013459684e71ff6098c01b81f0838302fc1e0838500fe2b5405989bd0f0e32cc70789750b4a168c36f8c131832067450592810a5e394418b886703534b2c01740bf95ae02fc03f8ad315aa02cc1af836f06ca29bc5429157159a1e84555850915a210d43c18629035225d205fc0bf03431e949fa40bf8faa02fc3948e24817f02cc03f8ad515a61e1c4ba8bab12fe202c8748c1312f642843ea8711180e26f418e80bf0f4a1e8454c8ad10e422b3c4dd8a6f04222b3440f8cef033902fe03f8ad50f0e1f5c54287a507f102ce55d80bf0165066e78f8445144a197205fc07f15aa0d9426c40b3870e25ec5ee80b30cc207040d0830515561d0c2fe897f101647740cd93f508d217f455581c103420c14059866117ba25fc40591dd03364fd41f68d9f017e2b3455d907b09da0cb41c88e7d008e295c21582551509066e87687d7180e103c0cd831d065a21541c8920c816707045678717070e25ec3e98b370faa07045678717034201fc56a8aab1fc20fac3a182530d3a2aec05f8acd137a367c60b907b100a13cc34f86bf117e226c22d90d30f1a1de43bd83ef087a25d432c8ed501663e8c60c81fb14ae0ccc2158a8483432aac03f8ad5038202fc5668a6f03422a144fb8685159e1e345ce897b07d60fb459b848c8343068454c825584aa1c4a246c71721c6116c44d84898cd618cc521425580fe2b540e0878512ea2f2c0d088b71531070656980bf159a070453789ff150a068454c87a515ae2aac2fe89bd04aa295c1bd809d214225ec6058c170f8e0f941f58dd5159e11de792845988b609f618e90610fb1095656980bf159a070453789ff150a01fc56a81a115321e9456b83c1155617f44de87871966383c4ba897b12fe13e42558c19182e202c1f583ed04aa211c23885a7063a440415a890d17ae0cdc46081211c1509561e0805f039243347009059062a221c42f820c83832b4c05f8acd00fe2b545558abb04a60704542842b14ae1e344ba897d1796303c22c8ad704aa0f1413e87b688b31e9410887a127ea2e94567442b8aaa0ddc308425580fe2b54555878512f6305c4ba8bcb15a6) (ReplayFast.packedGroup 6 0x2c531424180162bca114c00b0d29085e0058aea83fb002c34d41f5953e36f454e417f8016476c0bf41cba1be3fec18e41978a12166c3db8d65131626140e781c711d623dc5c185250a963d347fd881a82ff35143d483f882d700b43a589b882af0f1410b41518dba04d49bd89171ee9052e0058b01154e2bb475b8a7c828739dc6f48a9a822f05340ce411199161e144ba88230d6629dc5738a2f151903fe005928515f1034e17389548183002c58091ed1f961522022c0c1090211f402240c7801627545528af902a205341e5407194fe2a9c65983f88047172438140138f4e05aa005c00b002601c41f487d7059e3e9c01140ab8f46009a01ec8ad21da103c60384e302c500663d1816a802b053c1cf400b832e002c00980710f0200641f48015150611842fc8d270fae28143d38940802b00540cb800b003208a401e8dc314a900f60cb801300e212bc455868b07620fa408a836308120bdc0278d0e802b004c0388197001600645368015150608a425788ab1cc22b1401e8e3114a900f60cb800b0032004c0388a6d002a2a0c25788ab15520fa41d8836108120be420588f5062626e46388c07127620dc19681fd01a6045c82483a0802b00640cb800b14da004c038803d06da295460e87e5158a34a4561819700160064009807107d21e9c00a403d832e002c00c8a6d002601c41d883e9007a295405585f9158a05fc1828aa9157e1024341830281570064009807107d2118201ec1970016004c03883b107d230743f28ac502fe34a455f8ac31caa1e9c5608923004d006601e8a330aa600f43f28797032e11ac00c801300e22a2c1f480c71cee1f5c4c585d311ee02ac4db40c7802601c40cb803d08d600641f487e50aa61e5c35f8111255d00f601e8553018e0bd407f87a713a503fe009814300e1031e01e80ff1cb2031a07fd0e1007b004c03883b501fe1604694803d151903fe009807107d203fc2a98c6111fe05aa07fc01300e203fc0a1c06d004d03fe0098071032e050c07f83b10aa61ebc81880cf0f4e021c3828107022231840a540ff832e1ebc009858106f2055c01380ff17c9055e009806d00e1050e0a1815682d72ff40134143802601c43c083e902861f5c69390070f4e28120a1c01300e2065c1d883e90aa60d7c3ce86990f5e1e041b6830502d6050c52d8d750fae28142f281838f4e009a0abcef706da29e20a5ca6715120fa40bf40c7832e1ebc00c8d8e817707d415e409585d60a4a040c6050c0e13dc9cf401592821f5a009c7ab0176004c00a87af004e020404a80c70f823ee43f5858b1c864cdc0e786071232245c47b8bcb2176325c91a810118d2363a063c095002a004c040838b0f5217340634135979637a2063c2cf010e009c28d87d30fae3c141f2858b0f6604d44c58101018d04d6167808717c60d5c1be81df131626144c78893123a1f4c0a58f04812b1ea400a801327be0054009809515ba2b6c1678d88812b009c2eb858b002a004c09a89ff04820f046b2873b0802025209ac0810d1a3194009813506f2064c7e88a3106860f3c0ab41358026009c2eb80810d1a319413c80950481004e00a87af004e0204009868326da1ea424785f9267209347428443102e1afc37d870701de056c09a834f019a162c0808325067e0ea40e287b8826b2a1c09a87111cae11446fe8df1162504d616787d280271ea4013801503b204d40ef898f123a2614459898b112632ec04084c90d0e319426f82790a360e2c16787d302962a1c4e08ad914e2296456e83c1040e41142888bfd0e4e18a439480130c964334062871b0b2a105c39a414b916609e42c5814b1a9e293a0a5c58b078210b4009818314e62b9c288814a8307162c103820114ee29340e5818283bf37a43da83c1150d04d62fc84c8802b009c0408781002a11ac48281058f522812058c967026a0e9a00ac0150102154c4b184c8802b020400c8015004e2a2451980b115d1005604085530f5e009c31d87a903be005431d87a90102009c0ef8c8b003204145198a8b1a2e2a044f78c88820b02043d481df003218ec2a987af0209077e235848483b31ea404341059b1e1a6463040818f520e2c3d580810f4a0764011800b12822b0c0828a8303be39ba082c38b0f56009c04087a500463774005894103b2097456181050333366c56241058f56009c3d280230b2e02040058a6d13721f9460e8aa914aa011c1b38105184e2ff485d819911ea2f2c5248b12820b1eac01380230b2e1654040800b14da26e4081810514922c4c4c58985112623dc5c18f390e6a031212ec00b158629b44dc8e710fca30745548a5506da077c5418b1b192e262c4c288f711662e0c79c854b002607f415c41df8fca30745548ac31ab20de40ef8ac1265e040412e41d98046002c4a08ddd158629b44dc80271aa22af4738814b150617e46f28ac08297325c1b089850fa622cc39381d90ae215bc00980c50296120409bc1fd07dd035656d8f0915810206210837d026e4dac011800b026e4cec55e87ab1aa2020455f89b9004e0df456093d901aa214c3db9093078a079421ed023018903564c588f701a904de0408023001631441be813725661a2c7dd8dd9009d04de011800b01020df43f58543256502066288023001602043d593d9087902066f1802300161f940408137150510f6011800b0d22))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c1d48379216603dc07a8c6704f20f6c7d683130546085c24e86cb01f7222c0a7408b8116142c055408b802a1afc2ef87e30f9e198404583d3058e0f5c16183f91f5a09e410b849d1c520ed4057868905020a0c1bd804e8117146c35f80150bbe1f8c3e780c706ce0ea43d780fb0a020bdc03c83d5002205a40c2818903160fe413c83e9062604ec09f83b506c2351c10b86811f5a36545b9808a827f09e43a1813f1baa0bcc4dd413f86260bdc1bc835f037904ee13c831307d2140403c816905ee1ebc3a18379027604fc1ac835f036206f61bd825d01be324c827888f112e12ac5c28bb90736149c15584350bcd06c61af827905ee0ed46a382170d024ce209fc2790cc202bc123834b16e64e047d6825d1fae085a09dc35d06ae093c1238389002e00fc09f860f037d03ee35f80150bbe1f8c09d87730eee18e433893e50c4206f407d413b8a361afc2ef87e3002a1f3c063813b048e0c2400b8257036206f431291ab05d5095e310861b03ae0baa09dc6bf0bbe1f8c00a87cf018e0c3404b8f17049e3414310861b233a04ec12b40c7813613fc39987730eda0b0c344830c802b177c35f8585002a13fc1d785bf0ac2170c15e82a30a1617142b9849d090a17944678d1911ce22cc79d856f0f4a031a2e2c5df075e158400585e50c210ebe2ef801509fe1afc23483af0ae7026c399868123721dc450c830c875f177c1b380150482002c1d745298bca4baa260c3771f290ebe31783030d9e1b442608379075e0af4294893711360bda294c98b0bed0ebe482855c851f0d9c15e81170605034659f8800802b183400a80d106060af42c285df06ce045c2af828f17be088a147c3670606045c28489850ab60fe424786a300164a2c340928d04f1088e2ad83f8822f14241bc85e5022e0f14500819f9ff6258208bc5e5120a1edc2e7898481a318ec15e85090b0a1d0c2ef836706f21ebc2b085c30b8a1e9415183f90bca0fa4068827907560c4c1478613033e1aac48388a30735034615e850906ce455c11182111342002c30040158c1a0af428485850bbe0d9c1bc8469042e12742b086cb0d9a179430987a507f20fa4189831b06321f7435387290e4e15cc481890711d6228c068839f002a045a068c509075e04c41328517066a20cc29480d101c5184e44589030ade1a94308c7dd0b6f0fa42db460d8bbe1afc2ae85bf08d22414388800b0ad3365492991508abf157c2b480788c0b155c92982c7160a0892272c4ff09ca1db2300c681048218bc3004603848218bc28885e50c0336a417b439d82b2131a147c50b0bce164c0a6828f113e240c1d186ad0ae90a3e2858ed3111618dc35586a90f9222820a7c89f073a0e6c0a7814d0d4e0a3c0ce87dd0bd20c722ffca190ee209b45b945fb80820d7211bc68f1a81003631789fb24ba08dc006409585b202522fcc4430cad17de3fc902c8beb162c2ad45df8bbe0c0c25785f39a8a16da2f8cb830395179e032894b0dcd177e257837d06ce0de40ab8a0106ce1fb439381ca8bbb111451289b28b9f22cc5bc40918122239a1f9c33511ae18a45a08ccb08322e82122c24507e6093c1c483548b9b1d8c3ea45cb87d216ee5f4837c8b730f440d241c7839a071c4ee45b78f4a0fe22dac27906c226ec1da45738e4e1ca43528573029e05344ee40158d4e00543b140c787f20c6406345478a8e29922d9c3670d860d3a2d8c0871ced16be317914b0e4914de1e181e485db14dc3c140ad815a0bb22d4c24d0b9512963a784a50ea50d362f78b26801319a420f8a430012206a001c3150005055e2d08156852f1a0414b41c38a164e9a068c1c301a10c961a68324800b1b0c00241d386ee074a2b1c5630bf5163e2b187ac803b158c00e401f8ac6007a24ac5630929009e925802682bb057401345838b76009a0acc159004d16062dc80268aff17cc01345798be2009a2b4c5b5004d15862d980268abf16c4013455d8b5e009a2adc7ab004d15662c8926882a3167c0a842cb885a211a001c00311a50a5e374829683bb0b2c0ee4557804229022a9c02d116907d62c889a6834307d41fc405980b20682068c5e701a10bf603a82fc8a97143c33945479f260c0a2a2c36520d9150e3648ff88a4b4dfc181416b82d60de228fc68f2731067e285819e85cb0dcc63c42b980520b92000c0010571145e0168866841700ac10544fb8f060c0a27cc02b12e113de5cb837889eb4b7412044eda30a0d9a275c41d2399139e50983b489bf040466144d98c7226ea16bc36505ad135e3d091b6898f160c01342d79502131c543835f1e220b5c54584c994260d7c9f087d685af374408082d6898f3c44509822f048e4b74540845b0f0625ec4b98b3725bd07de3c1845b12e62f846ad8f5d0e561cb40fb44bd95260d94181400b80163d62259c00b09d50d460058350895f002c8ed44ad8016280a029c00b00a512760058faa891f002c641448d80164ec2242c00b275d11f6005939a88d7002c92c446980164de2230c00b0a8904be005812e889f002c22744218016251a200c00b246502be00580ae879f002c2ad438980160e221e5c00b0fcd0ed60058a7a86fb002c5704379801627521b3c00b15f10d3e0058afc867f002c3f4430380162c0217bc00b156d0bd6005856085d7002c2af42cf8016387215ec00b158d09e60058a9084bb) (q (ReplayFast.packedGroup 6 0x20c05587a5003a08741b28031015616fc2aa8535084a08fa018c2130f4a1e8401886f719ee03ec05582438bca46da0a7ca8d15023fc454540318f4a053c00e821900621094055823f803a084c3d287a1043a17943eb87d325464a64388862923a6081c0c689bb09ad0636a03818c843b17948464031803a1e942df853d019e02ac10c878712e62f844ba8c190a2208745fe85e521762e0c90792a31e723fec8468031000108661b892aa84271e843d281bd0155025604a8b4c80e70c6c1f7401d80e606cc00e821304321e1c4b98be106ee0f440558bfd07ca08a471f916284530fa454d4219a276084e10c801d0022171c24b83d1036601cc17a847901561e1c11486a112e62f844ba88b917fa08744828213045b13446fe422992e62f845fe83e5120a01143e884df1ba5086600e801107ae0f440d9807304321e843f180ab0dfa14043c3897317c242ec6fe85e5120a040422891b70e22466c7ce92e284330074008849707a206cc0398019015606f4350820b043a1e344ba88b912e6460c10c421d80da294210ccbe104270fb41f583e9066a235c85d810310ed082e1f48aa283fb115c2f18dfa83c32e543264045a36e4b0c5fe40238efa15d200ec7a1034a00742e485810b7e16140d980730f1a25f448e8045084a14cc1a381fb004645a4011931d23a64dda022c01d0b7e011417a853a808b00742df85c913563cc415185810b0a033c03981b30f1a25f4607926f123a25cc5f0897511720c7c3d281fd0bae181c288884b263a4ddc2b7857108a239cc23d8045084607820fecaad03fa2ff200ec7a10039008e56e91d315b1007605587a5034a06cc039802305ea14e407c81bd071e06940de82f50a7203e4067844f084a082c79f8445224a03c424a8681003a28e48db420b935e2ff4951920f0f0e474c4be81fb181e22c40fec3e9153629a452881cf05c9008e05587a5004606f62f28bfd1a8a4a646cd8aa283574a44482414f8156020e03683f880471f8c67b80230dfe0e3c37e80f901060d1c30c8258827f353c12e40c786e2294a039c35f036604fc13b8073018e171c17a81b508f104fe06385c700e60d7c11880f7034a04fc109853d087e043406681ab027a09c4160413f836601cc2dc807586de29c46398a6880e744ec0d9807306e2053a039c0c700ea01dc1af81b304ee013c09f807322b206f4380822d233106f60278229037a0a14121895e829f06cc0398a6104ee07ec1108a5b1a761e84276413f80e606cc1af81a506821e840fd84ed04ee08841b88a611a76296a063c1b306be00440d28343068203e403c821d04ed01ce2df835f0fc601cc00883430f9e03e41c740738b7e473c3d080ab0fc60d7c03a80770a021bf43e785dd027e053c0638072827f1f8c3e7813f00e606fc3a082f11b0506fe3b6877304f607f20dec04f04520a220dac23f011906ce05585b717f906c600587bd048106b60d38d54830f0a44487415f802a0d9c17b8217057a121493b8ba682b3061c383411f8e3e047a0a6ce090b421822099c6450c9a18b4159820a822f304c5d580ed86563b6a05dc6d903c902c6582868524a6195a00ac0150b6602c418140918b26053404885228163281448280aa802b00541b382410016349c1fc82f708b63f6c2ad409b87f2025e482855a81171e941fc800b01560fa41ef40738fc61f3c3d28011245201cc0fe80ec80e713fc04d837506aa0d5c04584db25d209cc039408b86ea13fc13a826d09ca01ce24c86210c3604cc0d640398016180c1b34015811611a40df80390432087c340928d00e61afc2ef81f901320c0c00a8d951882025c15e80b1037a15fa058c6bf0bbe005404584690d0206fc0fc803900e64a3410f8219060602646ca8c41012e0ed413c836103f60d9c08b83f90b1e0fa45af84c7111e05245c29266812f02642fc8041012e009c06684c70966163c2308356804f009c0af858e812f15fc0db89790162163a01cc1bf0d7e177c04584690d0207e404b80bb036200541278d9502b2286c03c81b303aa34bc01c41598d7e177c04584690d0206fc0fc8099060606c404b80bb049e3654620801506ce06cc69781170b1e15fc26381591f4a009a08bc2bd0ab6164408b41b38132310433a81b507ea06cc1d341b58b1e15fc2638159192206d41ae40398bf200e2127c68103f202642b441f98c7226ec68d801709fe4fdc3b841bf81164d6c23441b383660d720d8c08b08d21afc75c86bf0bbe022c2348015036106f62c8828e8363365416386810276026462081b10882107403c8b050cfa06145b98f1f0b1e15fc26341b1858e365409d80fb0d0202647a08447008248fc70b846106720d5a09dc6810c7226ec8a88d1b24a6118c3fb40fb8d02286c2fc8eb9058e27cc03c8f4122ea28a488c8247061a005c31c84ff0ee1022e00a85df0d7e1f8c3e780c701160af43d280ab027603ec00883d70a020bf450d813f029e0cec29e843f24a606f41ba81b101d906f600b86391f3906c63448097207e0c343b9867103f219bc2fd414f868a06b43108d710ac504fe1eb8339027e1a2464a808d044d04fe9dd93ee81f7177c35f80ab002a1f8c3e780c70f4a14441fc83e9075203ec3408fad0c0a365207dc27906260d9c1bc8217093a1b2c36680fa8277177c35f808b057a02ac00a87e30f9e1e9428883f907d2) (ReplayFast.packedGroup 6 0x121495b41ed953a2a5c6558a9483673e6c27340d797f60b7406b40d581aa149a0d4ca4f14ce457454040d58bd603643ca40ab8a122a0a048c28512e901163c3897517560c34609804320aa394418b85170351010e3bd878712ea30645d5804306b64154315803185720e1c199401d8c9e191a008c7a1002206ca00cc599094100463d280ab0426004437b8031003a308c00c85870f06142c4ba8bab0a463f1c022401980621e9411480188023024400885f28123004401884ae80231e0c048801123c200c44b98011012200741098743191639b408480d515de2f244be891d17c225d45d586230a12117c9758e2301b7437c45d80db017a182c0e7881a81ab25f448e897312ea1f4c3938d891392437c7fd89d717c22eac60980d50a12090a084ce8b15b9024600880911a8a1e9454e40918f0607b411f801112e61984109874301221f4c7fd90df165a034a048c975175600c44be891d13ae25cc6a28be11826084c00e87d70fa63fec86f83e50e221c9c3b182c51076024416b82050c5204547849173017a0422102c97317c23c247de810108a20d5c39f8388812318a45f9919f0f4a29a49098e23012206741028646848722ec71180bd0122206c65581cf01b6182a11fc011003a35143d28a9683db00440188d450f4a2a6a008c0311fb2176c0188add15b218a400e93cb0bda17bc0088adb1e0a1e0c3578e5112ea25ec6098823166e48648168d271a5607b431883f3148621e49818292802300c456c8629003a2af43d2801105ae30448b9401180621e941148a9b15b21f5401885ef0bda007455e82130e221ca43b1832d047e0b3c008897512fe2eac40590e8847f0dbc4dd8a70802324240188629003a2af44e087af059e45cc4bf831b0632202c1d0823f085e00445e184970b5508fe9e58abd1382242431487831ca225d46098bab19de06742d586cd166a09ec3234211a5da1672014c02d005200ac65e89ac8333208c6098cdd1f9e289a068c393135e340c8f38d488127304c60c85451756477486f8bd325020cd4258854f0b3902462ed86cd011717c40ce40318f4208fc045823f0f4a0fe41b380ab012208fc00e82bd0a160fa410985e50062085c37b8fad0732093a018c31307d2090c9ca87dd00620ed2048c23f042609e41088217093a007415e87a50156142c1fc8367002a0de42f282f708fa2d4c5d38cbf01220c6418d8927125e024c5f081990e4e1ca485d80d100023d1a121c6291c5108fe3d08213047e02ac19587a504850cae37b80ab1f5a4f74127423f8f4a02ac11f8242861b142c2c9916c8613142c3c484e312ea2eac02181318f1225cc5ba8c070faa25fc4058975182618a439487631ca20cb419a831b074204c42178409257227ac158819c847f084c18480ab0f4a19843a1830d0656284c5fe92a307d208fc53f432b848e0cac5fe83e50bca15b4080835c86570d9410e430d803a01b2184c21301561e9418492a317f90c26055801d0f4a0c24036850b0e8617f400c929907d20fb41f58a690bca0dbc3c28e730ada1f4c4ba897b017a1c9c3b18c13182e206c4708cef241e10d4037406d80da2a5a184c68901410bf61528408847f0fac1f6850b047e10842f289731706034c3e9423f8c5208fc1038785145e25d436686cb182630649408649085e0ae42a9423f8c520fac28589a922e617943c3831712ea25cc596823f0189043e1af821914261fbc08784d885eb4f744dd4211a2ae0842029c48100a50bc6196825522fd0ba60e8910085a3103c87c840a85833b1c5d890e8855b12a42558d1885571e1c4bd8b3721a625cc1688d9f12ea30645d58509165a477419a832d04aa394476386330e9a0fbc8b28f2d09560ba2136c1ed047107c63c289751832304c18e81f1148634fc136914c84af150412b42a3885e27d2147c31514850a2631582b88273067409c819f8bca067a05fc42f062e095428b832d017e43a2142cc13175622ec3868b5884f70d7c156427582920e7a069c0d30e5d09ce21a8c0723ba142485092b9005e022419a831d123e21fc76d8cab1dc21dec7da84d48333109c24084531059027604e8138812b348c70a87151c1a069c04a418d83322b0a018c71108a21cfa00ec01d0f4a0fe41f480310b7500763d2827504e609ec055801d00620b5c5b4801d006206341428be11a2a2a7c4a68a94850b0b5c6088a9b0756292c3c2868f12ea3064197804503f640d212ac31504a90a0e3c2897317c20f9a140c78d12e62f844a6427b803a00c416b818d04e61bdc50d8fad03f609d43d280ab16ca1a0454d85d70fa61c4433c86771c9e17fa13ac01d00622a1c3d28a7f07d22f14055427380621e843d2827307d22fa41c9427395362a84551871516aa02aa138c201167909b61df891e84b31c6c39386b0847f22e482a823f0e35095e82a82ae847f12041f7418d8f4202ac3d28031003a020c16b821d0f0e25d44be8c13183224745c085e5120a2ff44d78ffb0e4e483c951873d031a16141148589038e181a0c6c7a500620074055808305ae1e1c4d7821d12ea304c5fe92a30e7a18a448287270e2217947fd8c19170225f448e8243042608fc06789bb1faa063454d8ca3145e34c486f865302fa13ba11fc53d084a192410389bb031903ee1bd91208063084c3d287a1015600c437b8cf701f6090a018c7a50156))) (q (q (ReplayFast.packedGroup 6 0x30645d589d905de011404e818e824b00440488a93151e1b4c092836f15021e0c0558435122625d495c85a318262f2c099412580222a4c0488a8f0da62c2c3c2859112ea2f2c73b855b14fd045e008878312ea2ae49a18aff05de045c9ce828520aa1b5436b8288817f00441be8303095e065a048c091017e0af4242801106fa0c0c7e28278817f024416b8011017e2a0c564878312ea001c54b87a9024902fe04882d70022024405f8aed23aa2b6454487871ada25d41858a9c817f02440c8803100221e1c4bd8c1712ea30645d58c1313b22ae49a18ae304224a042c6939d1c460a143bd862b06b60ae2018c78712ea2eac60c8bcb20b600c46098029017d00c63bd80308323004454989ad150e2a042cd8787112210d4489897512f625f406180870dbe1b7465887790a1e14345d58b37123a318c2958ee302f2046c0198a8b2526299a05fc23f0f0d00c63bc862d0c5601540184091817e085c04882410c4e0af413c82f7090a0c840c8850927fd064612080110e8617f41bc83030a12189c1428efd055a220c8329037119624d42d189270dbe03642788b5904020642190c627057a0c9c3be832106462eda193c0110c4e0af43be8285126a13c4465830306f21d0c1938cbf0a4e1b7c36e88eb0ff90c9e0088317062a1df431382bd06060de42fe80e106520c9c3628cf10b46262c82d81908633168c474430d87921694070911a859f0f1c104878e855b0f242d280e1209d0a4e5d089fb205a0b742a840bf812202fc55f89e900221d0c2fe89b915062b24560804915510646032819d11ca0d2427e842908aa11ba024c78312f62cdc5e7925d12ea2f2c82d8c1708b604a42898515188e1df41a6811b063a1f640c88263101e0dac0244271a0aa2f3c5e5905b221e001c45c85e50efe2ff40ce811b0e360d2420c8cfa8487144c28a824284c70f247b28cb0848701940ce88c3069210e413841298f0625ec59b8973179e49744ba8bcb20b62f8460c8e5120aa38b418b855102361534187881b040e0da486640bf812202fc094801115da2abc3c1897317c225ec59b897518322f2c5d58c0b15ca2714284845b1e4a38b428c93fd0486098c1b28b210ff9098e20f820484871e0c4ba8bab0a1214644b98be10a5a116c4bd8b3718322f2c282836b257a040c213834900020674590841e840b14247288317062a1e0c4ba82af1036441a094c091017e090c09486270f0625d46098c1f040a142482a412993922ac428484350f061414489939d12ea168c06c8bcb050a1e54094424380220bbc55c934315ea189c142897509f508fe4ba9281040b1e0c4ba8bcb20b6304c28291f1033a14bc72883170a2e47fc59e40bf81222a2405f8a8a827304e43c141a99ee21f5a05fc011152626b405587831e4a25d44bd897317562f2c59b8be123e638b408d86df23a24f0a048c091057a09e410b80bf25260ed4008830306f21c2c2c88182817f024415e850904f2085c00a849d017e0bdc1218204817f024413c80bf03520ed40d9c24709b226ec58491aa8353004417b849d002a0af428482170606081c59d8205064e1e3a048c09115060d9455f80bf024a2a0c1b2878712ea4a4c4b98be112f62f7408a8aa900222b245418bcb20b6306460989b914da4bbc888881504c6000c0ce86652252103206fc78712e62f84716837e812306a40d98365012202fc3c4897517562fcc08a874301bd06ce00881a906ca0244177801115da27643508743252629f494b878912ea304c5d58c1915722cec5ac8edb01c2282c15682b7103106a604880bf0f0606a44ba413382661ed20d4c01115261d0c4d6811501bf1dbc0c1409181be0d9404841398ede25d2048c091010e037c05f81150e8604e44e28ae70a12354c3c38e0f12ea25cc1e383c91796208c3b78be1165a07940ce844d141104e6048808701be02fc09c824709b2383c8d583f524fd04e6043878912ea304c9a593550ed5024600880df27120bbc00884bd00222bb49a18ab901221e2206fc78312ea304c06f4125802204e206fca8100222a2454980871e3a32aa05fc0110bfa02fc1bc8303042e09e415e825d10060fe406f80fd8f52005206fc0df06c60f04589899313160c5418b88eb112632bc6608b1f0b4a145a05fc01104321e1c4ba897d18262f2c60c8c0f24de02fc94981a901fa2afc52a8ac925de0f040268b13219a4ee419786dd15520c541328ef9074103f605f81a904321e1c4ba8bcb1756306494981b303d21a844be8c0f24de1d0c07e8a7314b62c4c0b38125040623120d9c011047e2bb20d4c731252606a205fc011043206cc05f813995920f0423540bf84321e1c4ba8bcb049e004410c878712ea2f2c13d897d181e49bc4bf880b12e62f8460c8bab15f64e2453282ef18664a0c59688bb01be415458f8437017e04e41f590e884f70044576824f810e2c4a11fc01114ca4a5c94180df0aa506ce00882190f0e25f4607926f12e625d45e58a9315122a34541804d21422cb449440fd80224cf428281b30f0625f4607926f12e62f844bd8bdd12ea2f2c5d5823f01fa416c02a8207033a38b45c18263063906a6008878312f6305c4ba8bcb1756304c99e81b315122a0c5278a8114ce06a450b804723e610d422884530a9619fc019850684870c8c65f423f9f1e081c75042138d0a4eea102c217057a) (ReplayFast.packedGroup 6 0x189c0248243025105b65e5905b2142325c08d831d07fa0a7a007ca75001e325a083c6270a2222ec18b82708097012c083811082c301f40ce8133878a3052088c7a914fd041e1c5802300062a2c533878512ea304c7bf897f1016443c5e589ad0bfa00c428d928924fe08741f48df708e102d63be831b1c5a154417383351bfa23741f784870835012e01180030bfa00c428d804b010e322c3c28a2f12ea26a44128a768097021c0018a8b151a299c68b8785127e1f4c0888975046a08cc6098bcb104631744b287b516921f541c688da804700440018af50c4e4a5c53e8a9313b200c43c2852512ea25ec4bf8c1318322f7459b880b171a2f3c92e8023016a2bfc7588c4d173a30f43e98415034e012c0f840b580221a8457a8a7d252e2e34254862724ba2f3c54985fd0a361d0c85082e712961b8c1de82ff22022c7c05a812104d5008e0088af50c4e2f3c4ec924f02321f4c3ea8fe1034e0aba001c045000604cc08380450046472c099c023000603b63c289751826208c0c1801115da1d0c57d921d127a289c6918e1505b2132c24d81a7144103560088ab88007000c01180452396008c00180e5008a1e144ba8bcb22161dfc4b985110bca3fec06a40e58db216546b740038f0a25cc0018be10a22179448285490e221144932400380222ae457680230e861e144bd8bdd1b3e25d460c8c132306011433080310a3629f494b8a35022a15148ee84e3075a42f419686d50722000c11e40bb8bca25d45e5877f22161ed487180bb0189008e072801115fe01141e080230f0a25d45e58183248d0396076802301ca04ca0a5ca9b170205c494989ae81cb156c93f929301c904ce076825300460114092c55b00c700444ec8aa7253e0c4c1d58d271a8a301c0aa91f50baa102c16a84d3110a0c1c02f8063226e3dac152411795da041e02a801100522bb2076c023008a03b4014805481db0044022855b029503565f08e2d17064caa014c183010d008e022802300520352072c0871c1d0356574878712ea2f2c949827a80531e1c0148023008a25d44b98c0b17962f8406a905b0efe274458987c709c61b741f581e5066a17a411687d281ab2f2c949824e81a7010c55a40b397c214442f28905170638b47fd80d28053008c3c2801115fe25cc5f085110bca24145fe871107ca091c39f835d08a22c92011c045004600a405940b580be080c17f8a23066e104418b81d1209a0392059c01115da271433087851ade25d44b985950b2e2f2c3da83c7155e0674030cbe10a2202cc0d68bfc80531e144b9801115da021c350866100862aba011c045004600a402ac6b90f0900a60088023008a1984018851b13b229f494b85250f0a07843bd862912ea25cc0f78c131832447c0bc802906b6099446080431bad00a600884331571008e02280230dba1b7c3c2897512fe302c6098bcb183222e4003880b0efe00a413481e5033a222442b884907821f1c64b84e307d6162c19a85e90fa6133402a905903a241140a988a880ab081c698832f02c21df42bb402380220114018851b13b229f494b8785029625d44be838b1826306445c891d00c2015404e8023039a03548b4406180c212a4255849f0c9232f43bc862d0c5639d42ba884d016a0e8202ac0110d9a12e2011c0110f0a138c4bf880b12ea22e460c8c1313b2015404e83bf141634c41978649016e05b40b9877d062a008c2058571082e0fac2f489f4813b004427189d9103202740ce40558022276402a80d582f605f419b4055830e16b2022c01115122a4c02286d316161e144ba8bcb0f6a05f402a855b24fd0156008897b1b3e25d45e589ad1526165402691dd09c6079402a401b96161b4c3c2897517961ed40be91830036165406a819d23ba138c18e40d58f0a25ec5ee8d9f12ea304c15983010c9a1d54135846d148d0116008878512ea2f2c4b98a89152601146b787b524fe156c008817d152601344d686610b2a138c0ce8a810167010c04ec763120901160088a9315121e140228972812305f4323923d056611c2022c661010e1b24540818300872f842888bfd120a38b489482e101a500c602180110062085c1818091069e1b4c15e8279008a262c65d88eb013a1de42428644813b0af410b82f7090a03b2022c01106061b4c1a98044812747742ea8054808700c410b82bd0122010c1a74055866a047c5eb8f228087004418182790da6010c1bc8045131623ac449855b07f212345af80550ffe346202ac5a50b46224c4758cbb0da62d7c08387ff0a3a03549a9404580220c0c4e582228087142c2c88353279e262c65d88eb00aa148c21787ff20de191c1e3862d057100c6008809100622a0c55f8045159100c6008804300622bb48ea8cb3151100c602182d70126024402180310139024e0488043013a045c0088091008613ec4ba8ae315fe2764049809d80222a4c5438db3151d010e008804315922afc5418091008b472c5624043802202440218aed151248ac1b2804480b31fe40f2925d17ae133c432863320f608e2022cae900222bb44e28cb10f0a168c4ba8c0b17961f1c88590e30ff1010e092804306ca00c2021c125002202441b28aff0f0a25d46098c190a8a25ec60b8bab13b217f40228ab900b232ac2c6804301650116008809106ca1e144ba8c1315fe30642a285fd0daa00443c289752502)) (q (ReplayFast.packedGroup 6 0x204c5ea8d2b058a20ec49c8be1139a2acc22d85db03d504164e48a8b02e22bba04fc05514d2287c4ba8bcb0209014e3c389751796014c5438093013e1fb2029c78712e62f84129874300a6045c094826d012a212c3d4806280a71e1c4bf880b12f62cdc4ba8c191796001c08282530f52014c2fa8c96820b49fc54d8b631722060a04ac129046636240d14093950e063c53f927f07724a22029cadb1e0a042456e8aad0faa48640d390ad078216bc26e400f801e000c0c88279069e085c36982cf025e1e3c1008b151322202c4c68d9f012621e402983f9128a025407ec7a906cd014e8ee83e92076385414a400f80060de40c8821704f204bc3a1814d07f2003c1da80fd2259003e0018031020a0de40c8821704f204bc3a1814d07f2003c2fe851b252600541b3849d16261e3c412898b131a261410088ab1126251445985d5036609748af855b0bca14445fe89051ff61c9c0298258801f000c1bc8191042e09e40978743029a09041fc855b0bca14440e583b5040e44b492d86dd0412165c007843c8397094c00183790322085c13c812f0e8605341fc855b0a2217941208627039508263db8c5713160b344c241cb9e4a0bdc850845b1b52276c4bb872d051d071e129855b0a221794120827905ee116c62d8da92142276c4bb8bfd05c20a3a0a6c313000e0fa445587d722561f5449d85d509a60b54103820907f90416001814d095e35143e9810507f105360cb8003032204bc1be8279042e0de4257814d048212bc1be81910fda2fa46a2871107ca0fe407e912d16260ed4057898b0e7e0d7447b8d80829b189c3a18bd521be3fec0a681cb065a44b4589878f110a262c4c8820904020c1c49b880b061e104422e8551038e095428a859f1951053636e86df0d7e437c5ea8bc90fa6072c0e383350e22067414e814d132213a440584ba853b416c4298e0903c9009e3d4893906cd00460088026851300442a342878022163a142c011097901c6008807084f700441a84271802212b2136c0110ed109a6008909884af0044947425180223ac2127c0112681090e0088e62838700440e1423f80224d0a11ec01105dd08ee008938884730044959423580220cf2119c01123d908b6008924e8457004427d421d80224aa210ac01105390846008923683e3004494f41ef802248fa0f0c0110429023e008808e839b00444ec41ad80220f2a0d1c01115f5065e008833e83230044181418f80222a4a0c3c01114c905ce0088ac882db004457f412980222bd208bc01115c5030600883e080ff0044576405f802229f202ac011154d003e36f84a2801b2f2c64b8b130956001c45c8c1912e625fc6058be1101621ec79290a11a560cd418e88d711be23ec42a86e100be440415a85a703a24ee443b4003801a003c0018ae50f0a25cc5f083e7155d01263c287d31ade25d42b289e6801f00345448011022d00360088003001e363c0068af523862bc2006c011001a000c00780310a36363c76780110f0a25ec59b862712ea304c60f8bcb1f72443c82d8e09080e04a41a68242801f003c02a80c10f0a25d43138c13179604640018c1f12f62cdc018910f24ba012470484070bc2453c3eb81a312fa24743a1860b1ba201fa024c51b009103060078055001a1e144ba8c130006307c4be891d12f62cdc60587430c4e49748878a8718262f2c08c8f111732101c032914f069a23948454055801e00c428d8003001a1d0c54589c915b647a43c3897512e6302c5e58b9910a6416c7fd80c10efa1e1c4ba8c1918162e645e5905b10a606743328201065e1de413489531ff625f448e8c130486015458b82510f621bba060cbe11c5a08ea007c011001a000c5498af500221e144bd8b3712e62f3c5f0897515c624e457d800f0a22060a007c6271176415418b801113b203047168550801b00440018031001a003c6c7816d0a361e144ba85fd1826307c024c6270092098c3be8128809341443c28975221e2f2c82d804882db004428d85fd0f0a25d46098c1f104a001c1159332820f1e144bd8b37179e25d4887862718262f2c08c897f1016041c8a783ed243e0a1c16841078c4e49745e7840701120f1444492451961008e3c380b312e5003e011800f001a000c3c289751826307c0c186270f0a25d44b9897b166e49745f08107029f1e144b98be11345046636f87b50566191a025cbcb0926189c92e910f023611cc8824023801e060c001800f0d421d0c3c2897300862ac2007c00d010e000c64585fd0062146c0078d6f0f0a25d44bd897318262f2c59b8be1183e2d5c91e87b50566283492e8107029d003e00680030062146c4e48a8b15de1e144ba85fd1049003600880031526003c008825315ea189c3c2897b166e2f3c006897513b2008c57f8eb1189e2e743e981a704ad008e00886a115ea189c3c2897b166e49745e789751832304c129874318922ae41a682e7065a252c1c88a4304da080469f8649095245c4371400d80222bd43c2897b166e25d44ec924f15f604643e987d5034e18c446b925d065a0e444118905001a0aba007c0310006008c025878512ea003c0b6905114f2081c88790511796416c6098c1f0bfa146c0b9416da3962bc2007c0030f0a25d45e58c13183e25fc405897b166e00c4007910f0c4e49745e787431796416c2fe851b02da081c0b9c8150093) (ReplayFast.packedGroup 6 0x7c45fe4017801e01a434080190156014c00b83f501620e242d483571d0e110c02040b18132286c340851f1876091c05885c103aa0d740dd875a802f003c03480190156014c12286810f52286c01d8639002e19e48dc915109fe09342318a191d0e0a6c03c813b02b603bc35f80cd02020c941d383a9017206440e287b481732ed48fb4053801e01a400c8681143600ec029851f1876170438887330c7202c40ea826080a7014c14340ab8d02155405c85f91d72155c08681f901d6075c0a0400b84820de40c88367002a002c3178b13131a251499f81650d62138c6c4902d05b212042b2832d04aa31da034c03b00d202ac17b82411fe203f203ec62f12ea2f2c41187b30d6215946c44069807600642fe800f0c761d0c09b814b00fa1e1c65989750b2201a40a7407d8e860f0403e89c915621e1c6598e0f12e6165c0598061140101f628d85fd0c761d0c034c78712fa302c03e8c0f1ea634ac034807080fb0f044ba897f17963064405877f192e2c4c21684e31a5601f42ca885505d206720aac4a9078623120a9cd2b02c1053e4e4809f158102ae05583f9007609e417b8191000e23d41f382408297053c54540ab807602ac5458ced150102ae055813782520a0c06a40ab898a018e54f8ced152900ee2ad803b00c6064413c83f90156003c04c831306f21a041f48d2712761c440fd88710ced02ae031819104f20fe400388ab076e0c4c1bc80190bfa02ac2ae82bd091e0c341f485d52256351440191a909a6362a055c03b0c72003c34080191a36005c007868109fe15e433c91b907ee19dc12684c708c6057450c82251341018e2ad80190bfa003c31d874300c626b40c78a7f24fe0fa4055851b0f0e383c4ba897f243e2f2c4059289097e03d6255847081570fa40c789ad1506354c3c38e0f12ea25cc4bf921f17562f2c40580ab097e2312055cbe1031e08344d68a830156354c59691f31c5a0dfc2398ea880c700ec3308019001e1d0c0a581cd00aa07c403183ab1a8a349c8508313180e05548fa840b05f2134c35d87cd10aa03d40c3878712ea30646438baf208a04da07ac5fd022a03d40e882c102e5052e00c803b0bfa003c93f814b0f0e383c4ba897318161afc5e58c19000e2f849448b81152a294443d8eb921420fac0fd8815065e0b2c3be91290639052e07a878712ea001c0c1814a81eb286c2ae8555017214e475c90fd01ea18f20a5c9b1152e052c550414d965a1ff201dc55b0075052e6a987871c1e25d44b98c0b0da22f2c59687f910f503661e0897512f62f2c60c8b371626325c23390a1095611c40bd8331062a0c5c1494071801a25d201dc03b003217f4038827904820af41fc8191000e22ac1db831306f20c3440183e91a4e17542058c070e5a058a038c03b003217f43a1878712ea25ec4bf8c19182e202c03880d9031d01c63c3897f101625d45e58bab24fe383c03889ad15062a2c53f80ab23e634ac1f4814a80e3001c038414b897e037a038d27f153e26c454b8d530f0e01c479281259c1e25d44bf8c0b0b4a1ff415a82b11832202c06e8167057634ac0b14109943e29a201dc03b0ab603861fc8d270306002a01dc55b0075030e09480d5045a23440d1403b8032003c28d85fd0c761d0c3c3897512fe2f2c44e880b007626b40c78a7f24fe4a243da90a107d23024255921f05f900ee4bf880b12f6305c4ba8c1901b200ec35080c281b304a406a805503e2018c1369397214247d47928cb904be1f62061c97518322e04003800d153d02fe05c823721f902560c18366811f060c0d1403b92ea25ec0038d76803300ec0c8809500760df404785d7001e00643408a1b032e042204ac12f012702fc15e408f80760df463982228077023c01d8117150e0f044e08019001e024c029878915ba32c44ba8b1b0b2e2f2c4b08a0103bd024e0078019011e2874482408f807600640478fd50129023e049811680771d0c04781250bae052c0c781730f0e00ec2c3897512fa030c07080d91172247479d8d151dc6054c60180c48297175c2c58787196625d469c89ad0ede2a0a092c00f0032286c04781970d02175c084c7d30e2246e468d81af22a1023e084808f001e006408480530ab63f546d289b102e22a82084c2530e860424092818e82130064049c55b0f0e25d460c8bcb0126001c0a5410588ce018406dca011082067204ac55b1535023e7ea855b00a9014e51e89671d7900660138053012a003c31d8743011e006456d8a87022e270453883c1143e32c44ba897b12fe168c2d28bcb18322cdc4058b131a56175443e88c504062c840b3925d0409023e0828abc80a7014c01340198e86003c04a863b020a042409487430f0e25d44b98be112fa24746958bd5175608cc11e808f1f7a4bac3e980190cc6036a084c78712fa24744ba8bcb1756003c31d87430b36224441580c30f6e3b8c15b810915160f646958929063a231441784a921fe148c29581cf253904264ba8bcb226504163c3897f101625d460c8bcb150605cc4dc8ac104f62c4c7048bd5078205c469590df0b3e0c74462882f01ba0ad40e788a6813f2eac2c88caf0edd025604a802784820df4639802707f102560298fd50a36003c31d8743013e1e1c4ba897b12e62cdc04a8adb150e045c4e08a711a564284006862f0e422e847f082ae812b1ea404a90df020a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c31d80ff236e3c94390862f13f640b42f7917d21a60b741738fd323e6237443e84830d6103fe94c8aa1139a01c207ac003017615748e7800b0a361d0c4ff878712fa303c937897f101625d45e585fd001618ec07d8a9f259a29d49008e77013e393407a40fb8f0e25f4607926f12f6305c07d80fd87d201c207dc5fd14d2294454a90a11a56011c22d80eb9e4a1f6205dc0bb01b32a7c966839715b502ee4e78721030626ba05ac12d0005002e00580551a4e00640c1822c8017002c5728a9d138a4a8c038cb9d0f0a2eec4ba897f013e2f2c4058e77205a12fc25588c48017002c4e48a9f259a0ec43c28bbb00e225d404f83b91796124c73b8bfd0dba11c2005c6270f0a25d44bd8c1317962cdc60f8119179e002c05a9213152e0f6406f400b8f0a189c4bd8b3712ea304c5e58119183e002c05ac027080e027e1f4921e8017000c28d87850c4e25ec59b925d179e25d46098bcb0232307c4bf880b12fa303c887800b21420cb420388c1078a32c42c285a102f60a7c0bb8a9b239e294409582e504be096c32492230341026e5ba8627166e497418d8e2d223a4e5c14982a3016901c61d88785177625d44bf921f0b462f2c40584931a8a349c2ea8775081101660528a9b042a1fd43294045a3aa40ca007cadb26164802006cc13183e2f2c54f8a9b153a29445e7910f009a2f5486f81cf0fea0c741c2400b86222a7c4d88a9d0e86041a003c31f0007002c006800304f2001c1af8361076a37541f287d70bca1f540c18a04800f000c0078045000e002c0754045800600343428c3b0e22349c04d4007800606440058a0501fd000e006800b0006063c547804514261e0c4ba8bcb21c613248ee90a1000e17941738a8911ba246c0cc8a7f0f522a32022c0030f0a25ec4bf8d9f1016011453380590f52000c0058a8f031e42348b3927f0fa23a0202cc00b00062a3c0c78ea51e322012022c003001a0114003c003001a46e438889050ab6459a001c365000e000c005816d00b2156c6cd809e80b30034005805503c228746934007800e01640038365001a198400589d1156a1e1c659897512e6165c5e58105016501661e083650f0a32c44ba897f0b2e2f2c60c880b221610b42ea8031a3ba02aa003c3650ab60f04005878512ea302c60c8007130e10b455186c30f8e060c94c400d81fa002c0068031039a0a140c7812902da09440b98c6b173a1f4c4bd81a707d62cdc11e8f250556434c1784031801a002c01884f506ca26b45478f1b150601643c14031801a1e1c05d80fb021e17f44ba897318162f2c885803113922b0487b814c806325d45e5910b12fe202c4bd8b371b3e30646058717173a1f4c1e08c97162634ac21684ab01b20f6401887fd0d3e01c207dc10f0bfa002c57889d1158a0f0479287871aa6049465940bb801626b45458a8f1e362a0c3c28059804a2e741f5897512f62f2c6cf8b3721ee0f6402c4071a4ba41ec27c906a801b002c006812902da09445ce87d303e217942ad400d801600345478a8b000a2a345ce83e90221003628d810f0bfa0d9400683c100e21e144ba897b12fe2f2c60c8b371016442c64b8b13085a12ac06c8dcd01760e5206cc3c10baa477438b8161026e11c4182829e80e30d94001863b00162bc44e8878500e21c843e985e501b100361b280030c76146c08785fd0016094c3c2897512f625fc6058bcb18322cdc40583c1192e2c4c2ea842d0b0a12ac3e383e507d603ec006910b023e04dc87183351456217c13182fb102904de0b0847104c61dec18a866724ba290a08fc717023e3aac52e81c903c900364ba8c19078210b44bd8b3715e200349038ab481f703ec87e410f801648d409b8adb0452043c56f413780161fb42ed92910f5240ba097c463021903f607e800b069e0904087c9230ab503f6005834f04821c5c13c819108020fe4129800705ee24d422d889b004e4074871848881d71ea420040d787e2441205fc78712fa303c4bd8bdd12ea2f2c0758047017e05d43db817702f60b9205fd0e3008e02fc07e81e512f62f7408f833501ae1f5207ec78712fa303c2f781a881df1ea40c640eb8db60c043da82b3141d02fe36c84f31ade129c50340b992ae1562057cde906a62af2055d18301ca277204fc7a9034500c688590f703d20792013c5ef1d31005e54e918f1535002e00b800b0cc2009c13c85b506c20d8c3888639076a02bc12e91ab07ea123a013c017021e002e00b80ab04f202e4055824104f20644013801706c204bc1da803105ee116c00582bd0a123c9404f8367002a18bc589898b11ee24dc7658cfb0cda0c541d9902c813f0af404f82f6801703ac005855d017d03ae34786e90bf208dc32c80eb043e4652018c0ab04f20de40c880270bfa00c410b851b05ee03bc1b381b1104a24d2077c0ab0482005c13c8361076a085c3138013038e0fe2009c3e90025027e04f88f50a52060a04fc37903221d0c003809f044502ae00b821901de2a2c01385fd002e1d0c08a836f1502116c3c1834d015625ec2f68c171a5609f2077c365002d02e61b1825c804f009c16b8016816308cc09480d501570d340fb406987764502029cbcb1fe6380c203403b8b162af200bc01700d200ec17a800f00a6064413c82bd057e24144c5871111ee312c8a84053801e47dc4b98be10083241466f8dfc8033) (ReplayFast.packedGroup 6 0x35402a800b0cc200dc02f807b03e21e14182901d180e035c5e2808910d225ec6058bdd0f1600f203dc01700e205b40f88e15011d006600b8019002e01c4076816c80e301c400b801880e3000c0058071011a005c34080e500aa00dc0f880730fae174c69387110cf24544117807b03f60a2411980110abe044438383f7030a131a039c003011a1a040728a1b00f203e42c1853d088603341268dab049640fc32840718e86005c02a81cd0016198403f81f101aa1e144ba897b12fe304c44e8bdd1016349c6a2871100e205cc11f80730862035c285830912264ae43e6856705be0b5416d89bb08120e8c02f8f610ef602746554073802e01540f8807f00e205cc3c289751826073411e90a10306068c677813080e3005c02a8f070032005c03f80d5030608ec00180170aba473c0c380550f0a25cc69381a30e5217f40f88c071a8a25ec60b8743039a002c85083350046017c023882119d215045ba80731ca101be0ce84730b99005e001800b002e0204037878712ea2f2c05080fd0b221ecc35f819500e21b6492686a1227e0adc5d5850b024622e405580c8814301bc3c3897b1b3e25d45e580a1261e1ed40c18d9d0e2a38541fd89828143000c0058017010201bc3c3897f101625d444e8bcb0d7e06540c1924d014249b43d8848b05a60fa49fc84090baa102c74089d1054901be0058017011a0a1c00b80810016023406c810d1c1e0ea407d806f0223000c00893ed0e0d01be707878712ea2f2c3d9897d181e25ec60b8bdd0016005c08685fd24de39dc0be86810e862a5454b8a6914a20f0c2d1806511ca01bc21285210cb60b940fd84050ead00460018681054e36549358010821b327405240d98006005c040800b0d020a9c04680e50d7e06546ca926b017e004634080e50abe3ae46ca81f90afe036426380790882004205fc19727e5020605f8111010206f207dc0370005020600180bf002e1a8404087851ade25d42c28bcb02861ed41d480fb01ee36ac87e40fb8d420204088800b002e04343c2897517964c3c05f897d181e49bc07d410d80061a1411086f501f243c2055c78512fe202c3a88a6923ba0c1483884e3015502060018111002e002c35f81950f0a25f46078081085649bc4b980bf0cc2034c07dc75101f502060018111002e002c35f81950f0a25f448e8975179602fc086811907521ec40d2807125e6175c040411992fe202c4ba8bcb17222b7c1148e80822302fc00b800b011a0a1a068c1970a0502fe64e8003017e060c088851b249a4c3c3da83a902fa367438a878712f625f46cf8c0f22061fcc0d2907f209649bc4b540bf8306044406880030016005c08881830d7e06543c28975179649342c287b124da3514881897f101625f460791cf0ece49bc01385ed02321b0c05f8a768233028457b8a790da2082c42241118006002c00b868101ca023450d807901f2160c29e84430f0e25d45e580cd043636ac6f08eb8819b05740668491098e13840dd937081ff142406f40fb8f0a25f4607926f15462a5453480bf14a1028636c86cf15ed023634080e50e6228f475e8fb112160a64137867a802f005c0468bc10123021c6098bcb0f6a36741d88a9d0c5207b2046c08d002e021c3c28d6f12ea165c6098bcb16f61ed46ce819f0786036a046c017010e1e1c70789751b3a304c5e58a0916f64c5400185850a3618a44f58091084a17f422740238d12028200bc0230306002c3c2897517964c442c88c1312e61a8433080d3020e1d4400b80ff14d1005e001800b00461e144ba8bcb18261984350818312e6005c98885850b2203f4069810701f61ed41d48247233e0dd48cd80bb011a06e47aa92b50c3103f64dc80fc821f2a5454b8145153904361548a708213162c6e2410797362dea07fc9b100362a72021c0431551008e005874303061a8433080228077164401d40fd952e1d4456240fb8ea2326a072d28d000501b62c8806c81b3157c2bf839c815f2f3405740a18142000a064c007227e16443d982b70a160f6464f829100ca20d446e81f501c502ee8e78002813f000c1ba81b4810b1e145e6924680e32eec551406393a204e45624017a622005c2c58adf12362b6202dc53d08860432012d1bd0005002e012800b0031009600581f1025240b4047400b80b601c400589c9153e018c578400b80b601c4005863b004a0fa45ce89d101f900964d88aa3173a039401283eb02c1018e3a8878480bb0bfc15a826a80b701c4064800300b601c400589ff00ba1e141f4897512fe027c5e5880b1cee2f7c811902d01ae4e5c25f84ab2659017603889b123622a840848a6912f601f459b86d10d9e448c0b0405b80161a843a180710c761e144ba8bcb2046138c69582e71296018c07e8e7700b601743704071817601c44e48a9f259a2bc406c856b01f62b043c3850912ea25cc90f8b8301be2f2c042847481f717f42b583b10a361e145dd8e0f243e1b6423840718176002c31d818301f62e7455189d100e103ee94c8005041503d67bb917c817703d405d89c9153e4b3456083b10f0e354c604897512fe027c44e880b004e0bf205dc003017603d43a1800b0c761e144ba897312fe2eac5e58be1101630fc07f8bf501f6045407e85fd25f2484c54b90a11a560f642f6837f020b0b148bc80dc81ff1e144bd8b3712ea208c5e58bab01ea)) (q (ReplayFast.packedGroup 6 0x4a340048045009702fc37c84c0807f0064006800300121d0c08a84c10df2012c0d283a90ba2066a00bc0170f0625d45d58c3f12fe202c4b98be1179617f408a80090f5200fc3ea895125c20f641b78e4d00ce018603085091c59019e39680fe807f1e0c4ba8bab187e25ec59b8bcb12e60fb40308ea306de00fa030cac115de14245c1816e807f0fb41f5878312ea2eac61f897f101625ec59b8bcb12e601541ec803e80ab2aa49929215113501160018381004900fe596810501fd0036022800d00a21e144ba8973175600fc0b98be1022a006427181c3165a2ff42f290bb07d63d3440d404383ce099a01fc003001a0114028878512e62f8407b803f0086155400b800306ee185a021c00d008a000c08b80f706ee08c44b681f31b5a2fa200bc0030aba473a006c00d008a1d0c00c8067022a015403086610f06005c4ba8973157e2f2c496804280c3019c030405580ce16442cb859500aa26e455f80750cc21e144ba8973179601340ce819f0085019e00180f704620694163919480c3045402a816b02721e0c64c8bfd157e2b044ba897b07860fb41e28b37080d01562c88595137229b455f80751582496c0a9400d8012006402981d90019014e0018009034a0ea43d480871c8d013e1fa9382808b0064022804f0f0625cc5f08003021605cc28581b30bca0872027c003008a00641c08115022e2f141f28dd50161011600c80450006042c3a181150366012a022c19700321d0c08a81b3009e00ec00b8044809f000c00481b3046206941d48f1f1c8e014c3c18c990d7e25ec2c581bf166e1c4417140178a16005a022c78312ea304c60f897b166e2f2c55f8aa9157a27a4560804d10a613c486f8bcf02361fd40ab4037820e2742014c7a9001100662ad8008802f34d40168138801b02bc3c1400b8006391c85c8b068013002c004800d00a2005c00c8075005214243c184f712ea25cc5e58be107fd00a6006800b06de29a200cc36f14f1005e001800b001a09dc1af80f70462069416382690182062400b9193007e011200bc0030016005c006c00300160d7c00680290032088498c8ce5006e07bc0c5805b01823efc161804f088e09fc3c189c7045e25ec1f184ec8053000c005800d06be0064110931919ca08d4a0080f9009e03c416480c08033000c005800d00120064123919f233648a417981b91eaa429200cc371049d0036001800900160d7c0069313048e467c8cd83e524520bcc33f925300321e0c4ba8c131756227461f802900aa01fc0b980d502da1f5412b82728053000c004800b06be4c4c3c1897517960244988806d030500660018231034a09a48d6400d80060024006801904424c6411a80cf0cba109407a8509005d006600c800d80060454053810b01620034014403d94da0dcc52a40198012006418840278216000a00cc2390f0625d44bd897318262f8460f8509004e04a403f86270031009e3c1897b166e25d45e58bab12e647cc6098c1f17962cb4013847515e200f45744053800612dc25a844e8013000c004800b06be4dac13b805300c21a040728193007e019c22580ad064a075c0e993810e0e01e407484411b29019e001868103261ccc9149151025e0d5a030c00b06be00249b5805304ee0164028811500c21e0c4ba81830121014e001800900160d7c9b5827700a61a040728eed007e02fc38381590caa03cc0a38067079d014e001800b06be00249b5805104ee014c07b81a5046225b40f7826900421124227405386de014a030c0090cc21d0c087878312ea25cc5d58bcb187e01a43b78aa9157e010c030849301b5003e02f8373030d00260078009001609dc03d81150e861e0c4bd8c171e4a0dbc695808114d501ee1b78a7480eb0dbc536405980060694118826901750026001800f00160d7c129805902520dc40c3810b004a05cc06a826d00fe1e0c792834d220e189c4bd8b3700110166005805900f6016c005835f0f0625d44bd8b37004a002c1b88bab187e2f2c5288a5b14aa124c03a407b80b2094c007874300160d7c08a802500f6001c3c18975175630fc4b9889d1796304c54f8ae515622b0496683b11a4e124c50b8509165a47cc8508a2b16ea0e0c16d8f0c80f71e0c4ba897312f62cdc60b8d2b00f62afc5578b2d010101ee695862724ba01ec040c5fd2142116203dcbcb009a2eac61f8aa900eb47cc850840680e30dc452d40598006002c007810b00b6000c005810b04a60164063405b86e2297202cc78312f6305c2fe874300160dc46958a51004e11da028c36f00bd003e007805080a729c46c68a6c80a301d4005404580b604f200bc277034a08c413481ef01ee0d7c4b6802112d1003e007811703e22fa2007c00f000601144ff800d80061e0c4ba897b12fa302c6098bcb166e247460f800d002e46840d2404580a2003e001878312ea2f2c00789cf00a61c840228bf5135d014e3c18975179602945d58c3f12fa24744b98be112f62cdc60986270dbe1b745e7925d00b2014c55e93cb0033026c728400d80160dc4006801914b10146001800b13fe00a41b88a5118e62962014c003034a0ea43c18975179600a2025c78312ea25cc5d58be1187e04e4028401797962b6454d8069002d00f62498406805300a43da40199c062f2c7f98a5d134a296c5ea81c0802f012c56d400b8006006400b807102da) (ReplayFast.packedGroup 6 0x18ec00480fb0ab600a402f800f0346011c3c6897b1b3e2f7458d896110ba00640b6825704861b1c68e81e300d9006600180050052068c006800b01f6003c3c680090ab62c6c4b0882f12fa303c4bd8bdd01aa061c02f80470a361a0450d80e5013601e40b4808d018e01a40fd826b08062ff2002c009000600340c387a919b625ec59b80c28007002c006802706be00ac001802706be003402d8277003200940d680050016039c1d480bf001a02b417581dd00763262012c00b06be00340128276800b13b4002837114c1000e013835f00160034001802b842609da001c019000600a40d54003804e002c0068009000609da013c029003200b40138019005200343c2897d181e002c937897517962eac31d8743026600c40158ac2804f0064014800d0f0a25f4607800b004e49bc4ba8bcb12e600d4016c133001a1e144be8c0f24de25d45e5802d00622bda01ac68101ca286c03c81690e8619840598031833e036c5008034805b00343c2897d181e49bc099802c805f03ec3408731052e3ec42758676805b427c018402b8b2244fc1a981551f65009e013802900124a4404b40278052009c3c2897517562fcc28d897317c22f2c01680610f0a2c6c4ba8bcb07b225ec59b862f205a49741f6802a805b1e144ba8bcb07b200345d58bf30a3625fc405897317c225ec5ee800b0c76297c5778d2b1e4a14246a98e2d01be0c741e180dd117a391c25f83e5005a29dc01f805d02420474017910708ba10ea016c00d00960114048835680570c7419a8a011ade383c2d18536804f1e144bd8b370052009c02a8ac0804f0024005800300521d0c3c2897d181e25cc5f0897b166e003400c80270bfa00b4937813309c600ac53a8aef15622c6c0fe8047007900ae4bd8b371a563a8c01b87210055009e0068905004e0424782403d801a1e144be8c0f24de25ec5ee897517960224162831d10d220d473e803d243e031c50084051c1d00f61fd84030f6e04ac0bd80c6806f25ec60b8ab3008e116c1a680ea805b297452f920714a5000e025868f0006197c383808d014900ae4bd8b371a5621f403e402794ba297c6f28a58802f0724873841080170034005818706e2006400b8029034601fc004838b0f0a25cc5f0801b00be14442f28bfd198639cc5c180c507ca040405e835d011e08bc0ff8288803700ac5fe401780520064005822d1209002e0068027005a1e0c4ba8c13179600dc0058017141200642c8801a802f002c013800d005a1e0c4ba8c13006e1a8400c8017003700f455f801b1589002e00580270f0625d45e5800d0012028404e809f07ea3d5495a8029248e0ea4058402d805a00640148087004e002c330800d04ee1e146b7808512ea25cc2cb8595182600dc1e1819d0062067c069402d8052021c005800d00120114050809d013e0fd47aa80cd1696019a015c3e50139009e01480870e86002c330800d004e09dc3c28d6f12ea25cc6098bcb16f61ed40be80190b2a0f0c0ce819f0165009e011800b803200a464580870016003413b80270f1235bc7078b0712ea25ec2ca8597078600ac59b819d005a067c577403f85620ad43ab402d89c6101a00bc50b0b2200241c58783193234d44ba83c5078600b45d58bcb117244f43d984a900ca0a4446e884f1cea105c05c400b8052322c00b80450f06002c94340279916003457391f900e2012200bc029010d003601f800d003208ac2f289730fae2f84054400d8012014c00b8019001a0bb4077401b803629b200bc01900a614440048017007e009c361811501e2084c3d48ac314ee17942c8836f193e1f5c2b6918307da0fac1ee40278032014c031401780a6005c065801700f60bb200bc0af004e005a029c0af014e014a013c02700f603b2013c0a3015e009c006823909ee1e0c4ba8bcb21ee01ec7238bab21ce25cc5f08509165a38b48ee8248814701ec00689d115e21e0c723897512f60ea41e183c5166e0364850840715d101ee05580a301e20024071849701e6018c36186db00c603a4491807a81d3032c2c885110f0e32c44ba8bab117230fc07440cb8196018e006811500c503ce0518017015d02ae07880a7015d028e07886bf001a0024051804b0156197406784250f0625d44bd87a917562cdc5f3857c81e30034014821081db2d2c06c403189c600c2057c0af003200ec006803f0f0632644ba897d07522eac48e806717fa241406787d1227a15ea057c00901ae0ea404d8053088a174405740e9822a327c0bc806504ca237441981f500a1000e5df800281cf339400140e38982000a06cc5d90005029e21580028147029c0014007800e028a06bc1a5000503360788002819308c400140c7800e039a060c2a7000502fe98c80028177076c00140b18c32000a057c44f000502b64e380028157332400140a5a4f2000a050d19b000502768cf800281373c7c0014091991e000a047c007104d023607c8002810303dc00140758676000a036c007041d01a61a3800280cf0d0c0014051800e038a027c3cd0005012e1108002808b0dd4001403f86ee000a006c009001a012c027803f00120034022805f143e25ec59b87a90185012e001803f0012003402280510032019c094868101ca012a033c1170502035201fc009001a00fc033804f80061a041bb84c11dda1be402781f880cf000c006803f0d02))) (q (q (ReplayFast.packedGroup 5 0x1fec4c684c3009a006447140098006002c0068001057a0bdc2428509022a085c0c18367002a12740af8ba720ca0c6465f85a5165e02dc028898d106a013414840078016000c15e837d0b3612bc6b08092800b002c0018001090a0df410b82bd0a860252000c0070002009434080e500123f7450d8079000a14f42219175049a446409d86e90caa029414340098016000c1be8001004a1a040728a1b01f6034435f86e9000e162c2eb8287026a038c48b813e800f0094000855b00e500060138029004a00040108b871ba6044c48280990e22119469940018006002c10b82f7004a009c014801b076a0974023836d0a22179400b800f0f520d9c00a849d000e16147ee87d30f6640f402787270e52262c2408cbb0012191c0ff8000800f000c005800f004a1ea424e801506ce085c17b80270052006c1da825d008e0db401580070a7a109421f80a503f6007474983fb17f9001e0018217001e009c17b80250052006c1da87a906ce005c00a802b170e104c12e804706da144485085e50bfa1d0c067808d005a23f40808103000e05240c0801f036e00c401a8531083a18748bd861f0ebe19da018c0030016005481e85950061001e001800d0826127400a8367042e14442f2838b06ba0e9c117828b006600d421289eb20ca24c40038875008500ce001800b093a00541b38217207a1adc2cb8595128600cc91d40358bca11ec23f842308a237ec5fe88f907d6305c3ec40318006002c24e8015042e15dc81e89030b2e32ec035402d801601d41d28357017604044cd402b819a000c10b853d12d2109403b89eb044e2cbc034898d075209c2013c55b001d00260058cbb1b722c5c09381fb0011005e001800b001a0df4007802904ba085c0e784af02ae156c2c58511004e35940a889150786022a007c00307f2008c1da802904ba0bdc00980030016003410b83e907620d9c00a849d0b62349c6a2800f131a264439385ef0866207c00b402380460092014c003042e00a401580030016155404080d701920ea404d81fb0b7a1ea429f8015084a3a4a015c0590053000c005837d0056162c0148217019207ec15087a9131648ec1b3402b8ab600a600185cb07f1009e00184af027e0df2012c003004a00e43d48003010600962ad800301c10066005800d0b4616940f2401790162112007c00b25a639da006c00306f1002e00181908013033c0344005811a02d2001c005001a000c0c3801902e6073400580fb00be003c3c4897512f625cc4bf8bab1b3e2f84405800902da477418280290346095c70a8d2320f61b1c252869f002e0792004c0090082156a00cc0030016001406a800d030e) (ReplayFast.packedGroup 3 0x16442f28d4507f203043eb890507ca1c44017829b22a250142288056800f000c005800d00020af417b8005004a1a0407280070abe1424017855b00220d9c00a83f90e0e0ec41f48e771a8a349c0b4898b130a174c2f785ed0e2223ac5c283f70a3201bc263828d04e9001e0058003000205fc00a82bd06fa166c3d9898f123a001a002c00b0006002400082bd000a16443d9898b11d6002c0018001057a00142c884851f65002600580030002009424282170d920af400285910cc21d0c68c80b311cd0016001800b0002002412e80050bfa085c15e874300460ed40c18367002a0bdc242815f008e2e9c2d1892f165e)) (q (ReplayFast.packedGroup 1 0x366c2ad8007000600041fc8a051a4d0026003800306cd001e3d4800300260fe2002c00100060d3a000c00300160014012868101ca000415e8509000e) (ReplayFast.packedGroup 0 0x50012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472094 : (runProg 6 (evenMask 217) (s2472094,get4 s2472094 0) p2472094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h43 h44 h52 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3967,Z854,Z854⟩,(R u32 Z1593 32),Z2439⟩,⟨⟨(R u7 Z293 7),Z3531,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,(R Z4051 u100 100),Z999,Z999⟩,Z1869,Z2674⟩,⟨⟨Z474,Z3735,Z474,Z474⟩,⟨Z1176,Z4165,Z1176,Z1176⟩,Z2051,Z2796⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u125 Z2322 125),Z3052⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3987,Z886,Z886⟩,(R u65 Z1679 65),Z2485⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3595,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z4085,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1918 6),Z2700⟩,⟨⟨Z538,Z3764,Z538,Z538⟩,Z1271,Z2135,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2345,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3434,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z4007,Z928,Z928⟩,Z1725,Z2551⟩,⟨⟨(R u1 Z385 1),Z3635,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z4117,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1958,Z2754⟩,⟨⟨Z576,Z3803,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R u43 Z2181 43),(R Z2858 u127 127)⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,(R u32 Z1494 32),Z2368,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z4028,Z972,Z972⟩,Z1769,Z2594⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2002 71),Z2776⟩,⟨⟨Z619,Z3831,Z619,Z619⟩,(R u32 Z1386 32),(R (R Z2274 u100 100) u107 107),Z2894⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,(R Z1531 u96 96),(R u63 Z2392 63),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3971,Z863,Z863⟩,(R (R u32 Z1609 32) u64 64),(R Z2459 u64 64)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,(R Z1878 u5 5),Z2680⟩,⟨⟨(R Z495 u27 27),Z3742,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1196,(R u57 (R u43 Z2067 43) 57),Z2802⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1427 u96 96),Z2331,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3993,Z895,Z895⟩,Z1696,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4102 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1924 6),Z2706⟩,⟨⟨(R Z552 u44 44),Z3776,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1277,(R Z2142 u58 58),(R u63 Z2821 63)⟩,⟨⟨Z709,Z3905,Z709,Z709⟩,Z1481,Z2352,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨Z162,Z3441,Z162,Z162⟩,⟨(R u91 Z935 91),Z4011,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1742 u100 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3652,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4121,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1971 7),Z2758⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,(R Z1321 u122 122),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2869⟩,⟨⟨(R u32 Z751 32),Z3927,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,Z2374,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3505,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u52 52),Z4034,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1800,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2011,Z2780⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,Z1390,Z2283,Z2903⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 (R u32 Z1538 32) 63),(R u63 Z2396 63),(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z3975,Z871,Z871⟩,(R (R u32 Z1613 32) u64 64),Z2467⟩,⟨⟨(R u71 Z308 71),Z3564,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z4060,Z1022,Z1022⟩,(R Z1901 u69 69),Z2688⟩,⟨⟨(R u91 Z512 91),Z3749,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1214 u96 96),(R u57 (R u43 Z2076 43) 57),Z2806⟩,⟨⟨Z682,Z3879,Z682,Z682⟩,Z1436,Z2335,Z3096⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3413,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,Z3999,Z899,Z899⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨Z368,Z3619,Z368,Z368⟩,⟨(R u6 Z1073 6),(R Z4107 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨Z557,Z3783,Z557,Z557⟩,(R Z1292 u58 58),Z2158,Z2833⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),Z2357,Z3178⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3456,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z947,Z4018,Z947,Z947⟩,Z1746,Z2580⟩,⟨⟨Z422,Z3658,Z422,Z422⟩,⟨(R u7 Z1116 7),Z4135,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1977 7),Z2762⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R u91 Z1365 91),(R (R u43 Z2196 43) u59 59),(R Z2882 u52 52)⟩,⟨⟨Z761,Z3931,Z761,Z761⟩,Z1514,Z2381,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3512,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z4040,Z980,Z980⟩,(R Z1821 u44 44),Z2627⟩,⟨⟨Z457,Z3715,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4154,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2022,Z2784⟩,⟨⟨(R u6 Z642 6),Z3854,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1394 32),(R Z2299 u61 61),Z2908⟩,⟨⟨(R u1 Z811 1),(R Z3955 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1550 63),Z2410,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3981,Z878,Z878⟩,(R u1 Z1653 1),Z2480⟩,⟨⟨(R u71 Z312 71),Z3570,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1909 6),(R Z2696 u100 100)⟩,⟨⟨Z529,Z3760,Z529,Z529⟩,(R u57 Z1234 57),(R u57 Z2083 57),Z2812⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1445,Z2340,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z919 u27 27),Z4003,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1715,Z2511⟩,⟨⟨(R u1 Z377 1),Z3627,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,(R Z4111 u100 100),Z1079,Z1079⟩,(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨Z569,Z3789,Z569,Z569⟩,Z1306,(R (R Z2166 u105 105) u122 122),Z2845⟩,⟨⟨(R u71 Z729 71),Z3917,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2361,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3472,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z956,Z4024,Z956,Z956⟩,Z1752,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z431,Z3665,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4140,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2268,Z2887⟩,⟨⟨Z778,Z3935,Z778,Z778⟩,Z1526,(R u43 Z2387 43),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3519,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z4044,Z988,Z988⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z466,Z3721,Z466,Z466⟩,⟨(R u32 Z1168 32),Z4159,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z2033,Z2791⟩,⟨⟨(R u6 Z650 6),Z3861,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1405 91),(R u125 Z2305 125),(R u57 Z2926 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3961,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1588 32),(R (R Z2433 u107 107) u127 127),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3968,Z856,Z856⟩,(R u32 Z1595 32),Z2450⟩,⟨⟨(R u7 Z294 7),Z3534,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,(R Z1874 u5 5),Z2675⟩,⟨⟨(R u43 Z478 43),Z3737,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u32 Z1178 32),(R Z2059 u100 100),Z2797⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R Z2324 u105 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3988,Z889,Z889⟩,(R (R Z1687 u105 105) u113 113),Z2486⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3596,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,(R u6 Z1920 6),Z2701⟩,⟨⟨Z539,Z3769,Z539,Z539⟩,Z1272,(R (R Z2138 u44 44) u58 58),Z2818⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),Z2346,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3436,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z929 91),Z4008,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1727,Z2560⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4118,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1965 7),Z2755⟩,⟨⟨Z577,Z3805,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R u43 Z2183 43),Z2859⟩,⟨⟨(R u32 Z745 32),Z3924,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),Z2369,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3495,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1784,Z2606⟩,⟨⟨Z442,Z3690,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4145,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z2003 71),Z2777⟩,⟨⟨(R Z627 u69 69),Z3832,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1387 32),Z2276,Z2896⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1533 u96 96),(R u43 Z2393 43),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3972,Z866,Z866⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z301 71),Z3555,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1883,Z2682⟩,⟨⟨Z501,Z3743,Z501,Z501⟩,Z1202,(R u57 Z2070 57),Z2803⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2332,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3994,Z896,Z896⟩,Z1698,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4104 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1925 6),Z2707⟩,⟨⟨(R Z553 u44 44),Z3778,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1283,(R (R Z2143 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2353,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z163,Z3443,Z163,Z163⟩,⟨Z937,Z4012,Z937,Z937⟩,(R Z1743 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3653,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4132,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1973 7),Z2759⟩,⟨⟨Z587,Z3817,Z587,Z587⟩,(R u91 Z1353 91),(R (R (R u43 Z2193 43) u44 44) u59 59),Z2875⟩,⟨⟨Z752,Z3928,Z752,Z752⟩,Z1506,Z2377,Z3198⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3508,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u52 52),(R Z4036 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1803,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2016,Z2781⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,Z2287,Z2904⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 (R u32 Z1543 32) 63),(R u63 Z2398 63),(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1640,Z2472⟩,⟨⟨(R u71 Z309 71),Z3566,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1902 u69 69),Z2691⟩,⟨⟨(R Z522 u107 107),Z3756,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1223 57),(R u57 (R u43 Z2078 43) 57),Z2807⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1439,Z2336,Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3415,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z4000,Z902,Z902⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),(R Z4108 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨Z560,Z3784,Z560,Z560⟩,(R Z1293 u58 58),Z2161,Z2838⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2358,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3467,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,(R Z4020 u100 100),Z951,Z951⟩,(R u43 Z1748 43),Z2583⟩,⟨⟨Z424,Z3660,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4136,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 (R Z1369 u89 89) 91),Z2261,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z766,Z3932,Z766,Z766⟩,Z1516,Z2382,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3514,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4041,Z981,Z981⟩,(R Z1822 u52 52),Z2630⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2023,Z2785⟩,⟨⟨(R u6 Z644 6),Z3858,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R Z2300 u61 61),Z2909⟩,⟨⟨(R u65 Z821 65),(R Z3956 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1571 91),Z2412,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3982,Z880,Z880⟩,Z1661,Z2482⟩,⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1912 6),(R Z2697 u100 100)⟩,⟨⟨Z530,Z3761,Z530,Z530⟩,(R u57 Z1235 57),Z2117,Z2813⟩,⟨⟨(R u7 Z695 7),Z3898,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2341,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z922 u27 27),Z4004,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1716,Z2541⟩,⟨⟨(R u1 Z379 1),Z3629,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1949 70),(R u125 Z2728 125)⟩,⟨⟨Z572,Z3791,Z572,Z572⟩,Z1307,(R (R Z2167 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3918,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2362,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3475,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z4025,Z957,Z957⟩,(R u43 Z1754 43),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z433,Z3668,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨Z612,Z3828,Z612,Z612⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2270 u100 100) u107 107),Z2888⟩,⟨⟨(R Z786 u96 96),Z3936,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1528 u96 96),(R u63 (R u43 Z2388 43) 63),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3521,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z4045,Z990,Z990⟩,Z1852,(R Z2643 u113 113)⟩,⟨⟨Z468,Z3722,Z468,Z468⟩,⟨Z1170,Z4160,Z1170,Z1170⟩,Z2034,Z2792⟩,⟨⟨(R u6 Z651 6),Z3862,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1409 91),(R u125 Z2312 125),(R u57 Z2927 57)⟩,⟨⟨Z845,Z3962,Z845,Z845⟩,(R u32 Z1589 32),(R (R Z2434 u107 107) u127 127),Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3969,Z858,Z858⟩,(R u32 Z1601 32),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4054,Z1001,Z1001⟩,(R Z1875 u5 5),Z2677⟩,⟨⟨(R u43 Z481 43),Z3739,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u32 Z1181 32),(R Z2060 u100 100),Z2800⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2329,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z892,(R Z3991 u100 100),Z892,Z892⟩,Z1693,Z2487⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1921 6),Z2703⟩,⟨⟨(R Z550 u44 44),Z3774,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1274,(R (R Z2140 u44 44) u58 58),Z2819⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u125 Z1458 125),Z2348,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4009,Z931,Z931⟩,Z1736,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z391,Z3642,Z391,Z391⟩,⟨(R u70 Z1099 70),Z4119,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1967 7),Z2756⟩,⟨⟨Z578,Z3806,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u43 Z2185 43),Z2862⟩,⟨⟨Z746,Z3925,Z746,Z746⟩,(R u32 Z1497 32),Z2371,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3500,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z974 u52 52),Z4030,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1794 u100 100) u107 107),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z443,Z3696,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z2004 71),Z2778⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1388 32),Z2278,Z2897⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u63 (R u43 Z2394 43) 63),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3973,Z868,Z868⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z302 71),Z3559,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,Z1890,Z2684⟩,⟨⟨(R u91 Z503 91),Z3745,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1210 u96 96),(R u57 Z2072 57),Z2804⟩,⟨⟨(R u70 Z677 70),Z3877,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2333,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3408,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3997,Z897,Z897⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4105 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1926,Z2710⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,Z1290,Z2154,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z717 71),Z3907,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),Z2355,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨Z164,Z3445,Z164,Z164⟩,⟨(R u91 Z939 91),Z4015,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1744,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3654,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z4133,Z1105,Z1105⟩,(R u7 Z1974 7),Z2760⟩,⟨⟨Z590,Z3818,Z590,Z590⟩,(R u91 Z1354 91),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u32 Z755 32),Z3929,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1512,Z2379,Z3199⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3509,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z4037,Z978,Z978⟩,Z1812,(R Z2620 u59 59)⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2017,Z2782⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1392 32),Z2289,Z2906⟩,⟨⟨(R u1 Z806 1),Z3951,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 (R u32 Z1544 32) 63),(R u63 (R u43 Z2399 43) 63),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3979,Z875,Z875⟩,(R u1 Z1644 1),Z2473⟩,⟨⟨(R u71 Z310 71),Z3568,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),(R Z4078 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1903 u69 69),(R Z2694 u100 100)⟩,⟨⟨Z527,Z3758,Z527,Z527⟩,(R u57 Z1225 57),(R u57 (R u43 Z2080 43) 57),(R u63 Z2808 63)⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,Z2337,Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3417,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4001,Z905,Z905⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z373 1),Z3621,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),(R Z4109 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,(R Z1294 u58 58),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨(R u71 Z726 71),(R Z3915 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2359,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3469,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4021,Z952,Z952⟩,Z1749,Z2586⟩,⟨⟨Z425,Z3661,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2262,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z769,Z3933,Z769,Z769⟩,Z1517,(R u43 Z2383 43),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3515,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z4042,Z984,Z984⟩,(R (R Z1823 u44 44) u52 52),Z2639⟩,⟨⟨Z460,Z3718,Z460,Z460⟩,⟨Z1158,Z4156,Z1158,Z1158⟩,Z2025,Z2786⟩,⟨⟨(R u6 Z647 6),Z3859,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1403 91),(R Z2301 u61 61),Z2910⟩,⟨⟨(R u65 Z824 65),Z3957,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1572 91),(R (R Z2429 u107 107) u127 127),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3983,Z882,Z882⟩,(R u65 Z1670 65),Z2483⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3591,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1914 6),(R Z2698 u100 100)⟩,⟨⟨Z532,Z3762,Z532,Z532⟩,(R Z1237 u27 27),Z2124,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z697 7),Z3899,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),Z2342,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z924 u27 27),Z4005,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1718,Z2547⟩,⟨⟨(R u1 Z382 1),Z3632,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4115,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1950 70),(R Z2749 u113 113)⟩,⟨⟨Z574,Z3792,Z574,Z574⟩,Z1309,(R (R Z2168 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2366,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3488,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z962,Z4026,Z962,Z962⟩,(R u43 Z1760 43),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z434,Z3670,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2271 u100 100) u107 107),Z2891⟩,⟨⟨(R Z789 u96 96),Z3940,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1529 u96 96),(R u43 Z2389 43),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3522,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z993,Z4046,Z993,Z993⟩,Z1860,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z469,Z3724,Z469,Z469⟩,⟨(R u32 Z1172 32),Z4162,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2035,Z2793⟩,⟨⟨(R u6 Z653 6),Z3863,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1410 91),(R u125 Z2316 125),(R u57 Z2928 57)⟩,⟨⟨Z847,Z3963,Z847,Z847⟩,(R u32 Z1590 32),Z2435,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3970,Z860,Z860⟩,(R u32 Z1608 32),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z296 7),Z3546,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4055,Z1002,Z1002⟩,(R Z1876 u5 5),Z2678⟩,⟨⟨(R u43 Z487 43),Z3741,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1186,(R Z2063 u100 100),Z2801⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2330,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,(R Z3992 u100 100),Z894,Z894⟩,Z1695,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1923 6),Z2704⟩,⟨⟨(R Z551 u44 44),Z3775,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1275,(R (R Z2141 u44 44) u58 58),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1475 u89 89),Z2351,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨Z161,Z3439,Z161,Z161⟩,⟨(R u91 Z933 91),Z4010,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1741 u100 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1968 7),Z2757⟩,⟨⟨Z579,Z3811,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),(R u43 Z2188 43),Z2863⟩,⟨⟨(R u32 Z749 32),Z3926,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1499,Z2372,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3501,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u52 52),Z4032,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1796 u100 100) u107 107),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z446,Z3707,Z446,Z446⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2005,Z2779⟩,⟨⟨(R Z631 u69 69),Z3835,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,Z2280,Z2902⟩,⟨⟨(R u1 Z800 1),Z3946,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1537 32),(R u43 Z2395 43),(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3974,Z870,Z870⟩,(R (R u32 Z1612 32) u64 64),Z2466⟩,⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z4059,Z1019,Z1019⟩,(R Z1900 u69 69),Z2686⟩,⟨⟨(R u91 Z506 91),Z3746,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1213 u96 96),(R u57 Z2074 57),Z2805⟩,⟨⟨(R u70 Z679 70),Z3878,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,Z2334,Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3412,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3998,Z898,Z898⟩,Z1701,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3617,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4106 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1935 70),Z2712⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,(R Z1291 u58 58),Z2156,Z2829⟩,⟨⟨(R u71 Z720 71),Z3908,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2356,Z3158⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3446,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z942 91),Z4016,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1745 u100 100),Z2579⟩,⟨⟨Z421,Z3656,Z421,Z421⟩,⟨Z1110,Z4134,Z1110,Z1110⟩,(R u7 Z1976 7),Z2761⟩,⟨⟨Z596,Z3820,Z596,Z596⟩,(R u91 Z1356 91),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u32 Z758 32),Z3930,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1513,Z2380,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3510,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4039,Z979,Z979⟩,(R (R Z1820 u44 44) u52 52),Z2626⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2019,Z2783⟩,⟨⟨(R u6 Z641 6),Z3841,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1393 32),(R Z2297 u61 61),Z2907⟩,⟨⟨(R u1 Z809 1),Z3952,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1549 63),(R u63 (R u43 Z2401 43) 63),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3980,Z876,Z876⟩,(R u1 Z1647 1),Z2477⟩,⟨⟨(R u71 Z311 71),Z3569,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1030 u5 5),Z4079,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1905,Z2695⟩,⟨⟨Z528,Z3759,Z528,Z528⟩,(R u57 Z1226 57),(R u57 Z2081 57),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1442,Z2339,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4002,Z911,Z911⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z376 1),Z3623,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),(R Z4110 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1946 70),(R Z2725 u61 61)⟩,⟨⟨Z568,Z3787,Z568,Z568⟩,(R Z1295 u58 58),(R Z2165 u105 105),Z2844⟩,⟨⟨(R u71 Z727 71),(R Z3916 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2360,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3470,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z4023,Z954,Z954⟩,(R u43 Z1751 43),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z428,Z3663,Z428,Z428⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1991 71),Z2766⟩,⟨⟨Z607,Z3826,Z607,Z607⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2265,Z2886⟩,⟨⟨Z772,Z3934,Z772,Z772⟩,Z1525,(R u63 Z2385 63),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4043,Z986,Z986⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,⟨Z1163,Z4158,Z1163,Z1163⟩,Z2028,Z2790⟩,⟨⟨(R u6 Z648 6),Z3860,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1404 91),(R Z2302 u61 61),Z2911⟩,⟨⟨(R u65 Z830 65),Z3958,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1584 u96 96) u127 127),(R (R Z2431 u107 107) u127 127),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3984,Z884,Z884⟩,(R u65 Z1673 65),Z2484⟩,⟨⟨Z315,Z3593,Z315,Z315⟩,⟨(R Z1055 u69 69),Z4084,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1915 6),(R Z2699 u100 100)⟩,⟨⟨Z533,Z3763,Z533,Z533⟩,Z1269,Z2126,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),Z2343,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3433,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z926 91),Z4006,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1724,Z2548⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4116,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨Z575,Z3801,Z575,Z575⟩,Z1312,(R Z2169 u122 122),(R Z2856 u127 127)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R u32 Z1493 32),Z2367,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3489,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z4027,Z963,Z963⟩,(R u43 Z1763 43),(R Z2593 u122 122)⟩,⟨⟨Z437,Z3675,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2000 71),Z2771⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,Z1375,(R (R Z2273 u100 100) u107 107),Z2893⟩,⟨⟨(R Z790 u96 96),Z3942,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1530 u96 96),(R u63 Z2390 63),Z3301⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4049,Z998,Z998⟩,Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,⟨(R u32 Z1174 32),Z4163,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2045,Z2794⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,(R u91 Z1411 91),(R u125 Z2318 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z849,Z3965,Z849,Z849⟩,(R u32 Z1592 32),Z2437,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472094 ok2472094)
