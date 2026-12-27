import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2466112 : Store4 := (node (node (node (node (node (lf 548883) (lf 15906349229) (lf 1531270608053633044) (lf 140203706269886)) (node (lf 47832447000599) (lf 1499191) (lf 995415378645057692) (lf 3391797)) (node (lf 2214846487) (lf 8523341855) (lf 131407277777063) (lf 3506535)) (node (lf 1026919682631049378) (lf 14698520779) (lf 7449976881) (lf 117659824472116))) (node (node (lf 148439304618014) (lf 11745452199) (lf 990910679573102740) (lf 3449251)) (node (lf 963870386017198226) (lf 101717107974313) (lf 69825364418639) (lf 3375425)) (node (lf 14966841503) (lf 4765294659) (lf 136904835916005) (lf 3408249)) (node (lf 127005338443943) (lf 15906611405) (lf 2039929) (lf 1736788))) (node (node (lf 12013707411) (lf 3691421747) (lf 999917328870719638) (lf 3490067)) (node (lf 7969822190145161576596) (lf 11585104751533025017898) (lf 193520355377184) (lf 3342667)) (node (lf 2886000675) (lf 46734412128323) (lf 15973564586) (lf 3383707)) (node (lf 128104447402121) (lf 8781650092566125297862) (lf 1024123) (lf 125358687682646))) (node (node (lf 117108257235091) (lf 29140480991253) (lf 122610245066955) (lf 3408159)) (node (lf 1946378261) (lf 8389107765) (lf 130307766132901) (lf 3318163)) (node (lf 55528894308389) (lf 56630687948871) (lf 1957999) (lf 138548666662936)) (node (lf 1417261) (lf 6107586579) (lf 139104060407996) (lf 139654620758136)))) (node (node (node (lf 1597603) (lf 3288719399) (lf 119311307530389) (lf 17249042680)) (node (lf 10256632915856673923090) (lf 1396146124410372118) (lf 1826911) (lf 3522869)) (node (lf 6375596059) (lf 140200551833775) (lf 130857454854310) (lf 3408241)) (node (lf 30239724216359) (lf 14698504387) (lf 1657385143260479536) (lf 136351522422836))) (node (node (lf 13825851550) (lf 16040452263) (lf 1540278906820018198) (lf 3383707)) (node (lf 1261025489527685140) (lf 136901614297257) (lf 140202699612367) (lf 3547567)) (node (lf 270367) (lf 5033746499) (lf 136355080093924) (lf 3506553)) (node (lf 127005875298467) (lf 6376005711) (lf 25233924200) (lf 1884262))) (node (node (lf 14161207443) (lf 450611) (lf 136903762026649) (lf 3277077)) (node (lf 1269787) (lf 1548349) (lf 6778806307) (lf 3424597)) (node (lf 11476967587) (lf 117111747289283) (lf 7315693613) (lf 3506559)) (node (lf 6789194545579406164104) (lf 663629) (lf 2072701) (lf 139652339056726))) (node (node (lf 99516339658901) (lf 11363464594523139899412) (lf 999920078253867162) (lf 3162407)) (node (lf 10537361557) (lf 103915929829532) (lf 129757943210148) (lf 3490145)) (node (lf 99517145063587) (lf 127007486173379) (lf 8523735119) (lf 1376296)) (node (lf 4094009381) (lf 14295916739) (lf 1720444884832075870) (lf 4094009381)))) (node (node (node (lf 1245321) (lf 4228243495) (lf 121510599237829) (lf 3219847)) (node (lf 100615985504407) (lf 105015642841239) (lf 6376087583) (lf 3473719)) (node (lf 10805829783) (lf 139650796011678) (lf 7047274597) (lf 3359091)) (node (lf 56628003266595) (lf 5436448837) (lf 1007699) (lf 116560447045686))) (node (node (lf 3422724115) (lf 3288719401) (lf 122610110881943) (lf 3244301)) (node (lf 119307280507017) (lf 136901614280857) (lf 1144036915530088654) (lf 3342661)) (node (lf 10805821596) (lf 13356277955) (lf 16040960203) (lf 3375485)) (node (lf 1035927981531652258) (lf 7449731143) (lf 141303956054201) (lf 117661971955796))) (node (node (lf 29138736029715) (lf 417811) (lf 136354006204568) (lf 3277079)) (node (lf 10404368998033204142098) (lf 1024061) (lf 1876069) (lf 3359063)) (node (lf 12013887651) (lf 125358017388738) (lf 16980484325) (lf 100065759117336)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 208915598884924) (lf 126459138850916))) (node (node (lf 810733705035423890) (lf 99517816152213) (lf 121510733455565) (lf 3457321)) (node (lf 12684894365) (lf 1564735) (lf 1892455) (lf 3391845)) (node (lf 125906229436579) (lf 126457663250626) (lf 16040911055) (lf 125355600674856)) (node (lf 11611234469) (lf 14430134419) (lf 1720444884026638398) (lf 11611234469)))) (node (node (node (lf 1417373) (lf 11879702699) (lf 990910679573217476) (lf 3293443)) (node (lf 118209782145171) (lf 855785096552530070) (lf 8523604047) (lf 3391803)) (node (lf 12819095707) (lf 175926021685280) (lf 7047274537) (lf 3506547)) (node (lf 10847144907794660253730) (lf 14832738507) (lf 679987) (lf 126456051843126))) (node (node (lf 5570256915) (lf 97318524526761) (lf 999917878962176198) (lf 3244303)) (node (lf 119307817394313) (lf 1116994424628740248) (lf 1144036915261587614) (lf 3342663)) (node (lf 2617548835) (lf 14161600707) (lf 15973843146) (lf 3473789)) (node (lf 101716168335525) (lf 16040714443) (lf 140754200232120) (lf 136353669906516))) (node (node (lf 46732801187861) (lf 12282388643) (lf 12765570287405265141786) (lf 3162395)) (node (lf 86871888846994) (lf 8389107757) (lf 13134568226422340206660) (lf 3490135)) (node (lf 55528088969251) (lf 1630279) (lf 16980484269) (lf 119856968712216)) (node (lf 11745468587) (lf 6107619411) (lf 141304224522429) (lf 136354877866086))) (node (node (lf 1237015) (lf 846777897163571348) (lf 139103053766813) (lf 3260715)) (node (lf 14832607389) (lf 1040447) (lf 13208364209916567371814) (lf 3359079)) (node (lf 125906229502117) (lf 50033081294923) (lf 140203773452495) (lf 139649252048936)) (node (lf 12685025453) (lf 1744981) (lf 140203773386943) (lf 12685025453))))) (node (node (node (node (lf 141841429446674) (lf 8707709976289488486564) (lf 1531270608053633044) (lf 141304359002361)) (node (lf 30238650327059) (lf 30239992635415) (lf 1135028616763703452) (lf 3424565)) (node (lf 4228128799) (lf 8523341879) (lf 128108608413863) (lf 3342701)) (node (lf 1368103) (lf 120410416439491) (lf 7449747505) (lf 119858847760436))) (node (node (lf 1433759) (lf 12819226795) (lf 1761367) (lf 3482023)) (node (lf 963870386419851410) (lf 101717107974297) (lf 122610245099727) (lf 3408193)) (node (lf 8191210140627843104918) (lf 5033730115) (lf 128108608659625) (lf 3424633)) (node (lf 127005875314855) (lf 8707854109071898132676) (lf 25233924200) (lf 1753174))) (node (node (lf 14161191059) (lf 434227) (lf 136903762043093) (lf 3178773)) (node (lf 7969822186296669536392) (lf 11585104751533025017882) (lf 23622975520) (lf 3342675)) (node (lf 3422871587) (lf 55531042021443) (lf 1941613) (lf 3408255)) (node (lf 128105521160357) (lf 1712209) (lf 8523833435) (lf 126458199326806))) (node (node (lf 99516339626131) (lf 1387141674136125476) (lf 122610245001371) (lf 3178789)) (node (lf 2214830101) (lf 8389107757) (lf 128108474179749) (lf 3375457)) (node (lf 55528894341157) (lf 1468220762757849154) (lf 8523735143) (lf 139648178307096)) (node (lf 3288703019) (lf 102157552558725185994768402) (lf 2089087) (lf 139654889193596)))) (node (node (node (lf 13020446866) (lf 4228259887) (lf 121510330785989) (lf 3162371)) (node (lf 10256777031044749778962) (lf 105015777091763) (lf 6376087639) (lf 3359031)) (node (lf 6375858207) (lf 140200551833759) (lf 127558852591782) (lf 3441009)) (node (lf 56628003282983) (lf 981897982156300482) (lf 1657385142991847472) (lf 138550545711156))) (node (node (lf 1204243) (lf 16040583343) (lf 122610110882003) (lf 3211529)) (node (lf 1261025489527685128) (lf 136901614297241) (lf 140202699612319) (lf 3424579)) (node (lf 2214830105) (lf 6644359235) (lf 128108541542568) (lf 3539321)) (node (lf 127005875364007) (lf 5302214727) (lf 25233924200) (lf 2031736))) (node (node (lf 12013756563) (lf 3691405347) (lf 136354006221012) (lf 3326229)) (node (lf 6107144219) (lf 499765) (lf 6913024067) (lf 3473749)) (node (lf 12013838499) (lf 125908377182403) (lf 8389501005) (lf 3539327)) (node (lf 8560118009301034123428) (lf 1712334) (lf 68727732019261) (lf 136354072559706))) (node (node (lf 117108525703317) (lf 101716973740197) (lf 999920078253801626) (lf 3211559)) (node (lf 12684861595) (lf 138551150149804) (lf 127558718357668) (lf 3514795)) (node (lf 125905424130211) (lf 127008023044291) (lf 8523735087) (lf 116559507521576)) (node (lf 7315234853) (lf 14295916691) (lf 1720444884832075838) (lf 7315234853)))) (node (node (node (lf 1376393) (lf 7449468967) (lf 121510599237781) (lf 3227907)) (node (lf 118208171548823) (lf 100617327796375) (lf 6376054863) (lf 3506487)) (node (lf 12819112095) (lf 139650795946142) (lf 66527500755045) (lf 3391859)) (node (lf 56628540137507) (lf 7315529805) (lf 1007667) (lf 117659958689846))) (node (node (lf 5570207763) (lf 401455) (lf 122609976631495) (lf 3260685)) (node (lf 119307817394325) (lf 136901614182553) (lf 1004422578034032798) (lf 3162439)) (node (lf 10805821592) (lf 13624713411) (lf 16040960171) (lf 3391869)) (node (lf 1384489) (lf 7449862223) (lf 136904835801273) (lf 119860995244116))) (node (node (lf 46732801122323) (lf 12282405043) (lf 1794139) (lf 3326231)) (node (lf 120407194837147) (lf 4094074925) (lf 57731139264549) (lf 3408215)) (node (lf 801734203301724323) (lf 125358554259650) (lf 15906676941) (lf 1245208)) (node (lf 8560118009301034107016) (lf 6107603027) (lf 208915598770236) (lf 136354743648356))) (node (node (lf 954848893111279762) (lf 101716973625493) (lf 139103053766869) (lf 3162411)) (node (lf 14832378013) (lf 516151) (lf 56631493189671) (lf 3424613)) (node (lf 99517413531813) (lf 126458200121538) (lf 16040911023) (lf 126455112319016)) (node (lf 12684992683) (lf 14698569923) (lf 141304358887647) (lf 12684992683)))) (node (node (node (lf 1679517) (lf 11879702695) (lf 990910679573217428) (lf 3326211)) (node (lf 118209782210711) (lf 828762948696850582) (lf 8523603999) (lf 3440955)) (node (lf 14966579355) (lf 175926021586976) (lf 8121032805) (lf 3539315)) (node (lf 100616656707747) (lf 15906480331) (lf 1666398938913718322) (lf 136351656640566))) (node (node (lf 82814444134824463330082835) (lf 11879694508) (lf 999917878962176150) (lf 3260687)) (node (lf 119309428007049) (lf 1116994424628641944) (lf 6376005665) (lf 3162443)) (node (lf 2885984291) (lf 14161633475) (lf 15973843114) (lf 3506557)) (node (lf 92919941079177) (lf 14966972615) (lf 136904768684216) (lf 138552693194836))) (node (node (lf 10182836931263069331474) (lf 12282388627) (lf 12765696389844703002650) (lf 3195163)) (node (lf 119857237680274) (lf 8389107741) (lf 13134568226422340206628) (lf 3539287)) (node (lf 55528894275619) (lf 47834057990211) (lf 139104127590605) (lf 125354526933016)) (node (lf 11611234467) (lf 5839151171) (lf 140754468831452) (lf 138553901154406))) (node (node (lf 30238247673875) (lf 828761849185206420) (lf 139103053717709) (lf 3309867)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 13208337187768711561254) (lf 3408231)) (node (lf 810742502202319010) (lf 1486230763086635074) (lf 140203773452463) (lf 100067638165556)) (node (lf 15906250925) (lf 46734814781461) (lf 140754603065566) (lf 15906250925))))) (node (node (node (node (lf 1335443) (lf 1433647) (lf 186922681532436) (lf 17249059068)) (node (lf 47832446984211) (lf 1396149973036711974) (lf 1135028616763637916) (lf 3473717)) (node (lf 2080595991) (lf 8523341871) (lf 131407143297191) (lf 3285391)) (node (lf 30239321546787) (lf 13893198019) (lf 7315529777) (lf 125356405981236))) (node (node (lf 1695903) (lf 16040452267) (lf 1540282755446358086) (lf 3514795)) (node (lf 1253401) (lf 136901614297269) (lf 140202699612375) (lf 3440961)) (node (lf 1318945) (lf 5570601027) (lf 136904835915945) (lf 3449251)) (node (lf 100617059360931) (lf 1695823) (lf 25233924200) (lf 1785946))) (node (node (lf 10403111059) (lf 3557187619) (lf 119311441764505) (lf 3195157)) (node (lf 7969822190145161576584) (lf 11585104750432842235930) (lf 6913040483) (lf 3375445)) (node (lf 6644097059) (lf 55531042086981) (lf 8389501029) (lf 3441023)) (node (lf 128104447385737) (lf 5436465229) (lf 1040507) (lf 136353804124246))) (node (node (lf 117108525670547) (lf 1387141674136125460) (lf 120410684874907) (lf 3227941)) (node (lf 4093911069) (lf 139100905971885) (lf 130307497435301) (lf 3408225)) (node (lf 10773132750418941878306) (lf 1468229558850871362) (lf 7449927759) (lf 98967321215016)) (node (lf 3020251173) (lf 14430150867) (lf 69827243663455) (lf 3020251173)))) (node (node (node (lf 1122313) (lf 3154468903) (lf 121510330785941) (lf 3187075)) (node (lf 100615582834835) (lf 101717107957911) (lf 6376087631) (lf 3408183)) (node (lf 86441664369572614550798358) (lf 105015575691422) (lf 130857387475110) (lf 3457393)) (node (lf 56628540153895) (lf 5436448843) (lf 1657384043480219696) (lf 139650057355316))) (node (node (lf 1543675923) (lf 8781505959783715651750) (lf 119311441748167) (lf 3178765)) (node (lf 101715094462613) (lf 101716973658265) (lf 140202699579599) (lf 3490115)) (node (lf 270365) (lf 6644392003) (lf 136355080093864) (lf 3187075)) (node (lf 819750800968704162) (lf 7449731147) (lf 141303956185305) (lf 2064508))) (node (node (lf 7748434236364146507923) (lf 3691405331) (lf 119311374647448) (lf 3162391)) (node (lf 6107160603) (lf 499757) (lf 6913024035) (lf 3490133)) (node (lf 11476983971) (lf 125908377247941) (lf 8389500973) (lf 92369177608216)) (node (lf 8560081976655523119240) (lf 1712332) (lf 208915598884972) (lf 138553095848026))) (node (node (lf 117110136316053) (lf 101716973740181) (lf 990912328639266970) (lf 3309863)) (node (lf 14832345243) (lf 138551150149788) (lf 129757741613220) (lf 3539297)) (node (lf 99517413499043) (lf 127008023109831) (lf 69826438291535) (lf 117659019165736)) (node (lf 7315365933) (lf 14698602707) (lf 1720444884831944766) (lf 7315365933)))) (node (node (node (lf 630829) (lf 7449600047) (lf 119311307415701) (lf 3260675)) (node (lf 118209782161559) (lf 105015642742935) (lf 8523604055) (lf 3522871)) (node (lf 14966595743) (lf 4228358193) (lf 57731273498665) (lf 3424627)) (node (lf 56628540203047) (lf 7315497029) (lf 811091) (lf 119858981978166))) (node (node (lf 1812127763) (lf 401453) (lf 122609976631447) (lf 3162383)) (node (lf 119307280490633) (lf 833265998702641304) (lf 1144036915530088606) (lf 3211591)) (node (lf 10805805208) (lf 14161584323) (lf 15906463915) (lf 3416479)) (node (lf 10920940892388331929636) (lf 13893198023) (lf 140754200363224) (lf 125358553464916))) (node (node (lf 46731190542357) (lf 12148170915) (lf 52232909905947) (lf 3375385)) (node (lf 120407060603027) (lf 4094074909) (lf 55531981545509) (lf 3424599)) (node (lf 1351717) (lf 1026937276964839618) (lf 15906676909) (lf 116558433779736)) (node (lf 1400875) (lf 5704933443) (lf 141304224653533) (lf 138553766936676))) (node (node (lf 954862087250813074) (lf 103915996881045) (lf 121510733455517) (lf 3195179)) (node (lf 12684861589) (lf 516143) (lf 61029808136231) (lf 3457381)) (node (lf 125905692598437) (lf 126458200178887) (lf 17114718415) (lf 136350717116456)) (node (lf 15906218155) (lf 14698569875) (lf 141304358887615) (lf 15906218155)))) (node (node (node (lf 1679533) (lf 12819243183) (lf 972894631594852500) (lf 3350935)) (node (lf 819742003801809042) (lf 855785096552431766) (lf 69825364451415) (lf 3522875)) (node (lf 12819095703) (lf 175925887369248) (lf 7047258153) (lf 3252619)) (node (lf 127004935774371) (lf 14832738501) (lf 1728691) (lf 138550679928886))) (node (node (lf 10134659219) (lf 11879694504) (lf 972895731106496662) (lf 3293455)) (node (lf 6789122479188201341064) (lf 4228358171) (lf 23623090256) (lf 3195211)) (node (lf 3422855203) (lf 945866985711370435) (lf 130857723052202) (lf 3539325)) (node (lf 128104447402149) (lf 16040714439) (lf 8523849851) (lf 139652204838996))) (node (node (lf 10182981046451145187346) (lf 819754100241744018) (lf 122610379350219) (lf 3244315)) (node (lf 119857371898002) (lf 4094074925) (lf 13134550210374361710628) (lf 3359067)) (node (lf 29140078370853) (lf 56630151012419) (lf 139104127590573) (lf 126454038577176)) (node (lf 11745452195) (lf 5839151123) (lf 140754468831420) (lf 139653412798566))) (node (node (lf 47830433718291) (lf 846776247694688404) (lf 139103053717661) (lf 3522863)) (node (lf 1302559) (lf 4228309023) (lf 13208364209916567142438) (lf 3424615)) (node (lf 1026915284316102818) (lf 1486237360290627659) (lf 1144045712428351662) (lf 1474612)) (node (lf 12684992677) (lf 186922681647172) (lf 140754603065534) (lf 12684992677))))) (node (node (node (node (lf 1597587) (lf 3288719403) (lf 119311307530437) (lf 17249059064)) (node (lf 47832447049751) (lf 1396149973036711958) (lf 1135028616360984732) (lf 3506485)) (node (lf 4228112411) (lf 69823216672815) (lf 130857454854342) (lf 3375473)) (node (lf 56627600613411) (lf 14698537163) (lf 1657385143260479568) (lf 126455917625396))) (node (node (lf 1695919) (lf 12819226791) (lf 1540282755446358038) (lf 3547567)) (node (lf 18143619768341) (lf 101717107875993) (lf 122610245099679) (lf 3522881)) (node (lf 2214846489) (lf 6644342851) (lf 136904835899561) (lf 3473785)) (node (lf 127005338427555) (lf 5436465223) (lf 3080313) (lf 1867876))) (node (node (lf 12013723795) (lf 3557187603) (lf 136903762043033) (lf 3227925)) (node (lf 7969822190145161560200) (lf 11585104751532353863706) (lf 6778806339) (lf 3391829)) (node (lf 11208532131) (lf 1459221259950268482) (lf 7315693645) (lf 3473791)) (node (lf 128105521160329) (lf 663631) (lf 1007707) (lf 138552827412566))) (node (node (lf 117110136283283) (lf 1387137825643986964) (lf 999920078253867210) (lf 3309861)) (node (lf 4093878293) (lf 139100905971869) (lf 129757943210180) (lf 3440993)) (node (lf 10773348923201055662114) (lf 118211393151171) (lf 7449927727) (lf 100066832859176)) (node (lf 3288703013) (lf 14698586323) (lf 69827243663423) (lf 3288703013)))) (node (node (node (lf 17716936713) (lf 4228243499) (lf 117112149942421) (lf 3195139)) (node (lf 118207768879251) (lf 105015777091751) (lf 8523604059) (lf 3424567)) (node (lf 10805829787) (lf 139650796011694) (lf 1908841) (lf 3482023)) (node (lf 30239724199971) (lf 5167996997) (lf 1007715) (lf 1490998))) (node (node (lf 1812111379) (lf 1450033) (lf 122610110881991) (lf 3195149)) (node (lf 119307280507029) (lf 136901614280873) (lf 140202699579551) (lf 3178821)) (node (lf 270361) (lf 97322144410151951708749891) (lf 136355080077480) (lf 3219847)) (node (lf 1035923583082487970) (lf 6375989319) (lf 141303956185273) (lf 2080894))) (node (node (lf 1220629) (lf 417827) (lf 136354006220952) (lf 3211543)) (node (lf 6107127827) (lf 499741) (lf 13060754226330580041762) (lf 3539285)) (node (lf 12013854883) (lf 116561924366530) (lf 13429788191944442740780) (lf 98966247473176)) (node (lf 8560118005452542083208) (lf 1728595) (lf 1711436586065690684) (lf 139652607492186))) (node (node (lf 117110136348821) (lf 103915996995733) (lf 999919527894007962) (lf 3424553)) (node (lf 10805813397) (lf 138551150084252) (lf 1062977070777794724) (lf 3309923)) (node (lf 125905692565667) (lf 117661570228418) (lf 17114718439) (lf 119858042454056)) (node (lf 11879686315) (lf 14430134467) (lf 14093884496544365527102) (lf 11879686315)))) (node (node (node (lf 147339658756124) (lf 91277957943850287122169894) (lf 121510330671253) (lf 3285391)) (node (lf 100615985488019) (lf 855785096552530086) (lf 6376054815) (lf 3359035)) (node (lf 10671579287) (lf 175926021685296) (lf 8121032807) (lf 3473779)) (node (lf 10846928735012546469922) (lf 13758980293) (lf 811059) (lf 125356540198966))) (node (node (lf 3422773267) (lf 401449) (lf 122609976533143) (lf 3211535)) (node (lf 119309428007061) (lf 1116994424628740264) (lf 1144036915530023070) (lf 3227975)) (node (lf 1335331) (lf 13624729795) (lf 16040681643) (lf 3441021)) (node (lf 10920940892388331929608) (lf 14966972619) (lf 140754200363192) (lf 126458065109076))) (node (node (lf 46732801155093) (lf 12148170899) (lf 12765696389844703002698) (lf 3490073)) (node (lf 120407194820755) (lf 8389107765) (lf 59930162274341) (lf 3473751)) (node (lf 29139809902627) (lf 125358554316997) (lf 16980484301) (lf 117657945423896)) (node (lf 1342097980676988962) (lf 5704933395) (lf 141304224653501) (lf 139653278580836))) (node (node (lf 954862087519248530) (lf 846777897163571364) (lf 139103053766861) (lf 3244331)) (node (lf 14832345237) (lf 516127) (lf 13208364209916567371846) (lf 3506533)) (node (lf 125906229469349) (lf 1663051) (lf 17114718383) (lf 138549740404776)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 141304358756543) (lf 11879686309)))) (node (node (node (lf 13691617436) (lf 16040468655) (lf 990909030104334484) (lf 3416479)) (node (lf 963857191877664914) (lf 855784546461073558) (lf 52232909938719) (lf 3350935)) (node (lf 14966579351) (lf 1597507) (lf 8121032745) (lf 3375481)) (node (lf 100617059377319) (lf 15906480325) (lf 1720498) (lf 139650191573046))) (node (node (lf 10403094675) (lf 1466419) (lf 999917878962077846) (lf 3326223)) (node (lf 7969714099905612644488) (lf 11584834534455200006170) (lf 23623090208) (lf 3244363)) (node (lf 6644080675) (lf 1613893) (lf 15839346858) (lf 3359103)) (node (lf 128105521160359) (lf 16040845519) (lf 8389615707) (lf 119861129461846))) (node (node (lf 99516071190675) (lf 1482805) (lf 121510733439179) (lf 3277083)) (node (lf 1286173) (lf 4094074909) (lf 130307766132933) (lf 3391835)) (node (lf 55528357437477) (lf 56630687883331) (lf 1135037413527748780) (lf 136349643374616)) (node (lf 95669055742114) (lf 6107586627) (lf 140754468700348) (lf 138555109113976))) (node (node (lf 47830836387863) (lf 846777897163456660) (lf 1135028616763703500) (lf 3375413)) (node (lf 2214846491) (lf 8523341879) (lf 131407277777095) (lf 3457383)) (node (lf 1026919682362613922) (lf 13893214411) (lf 7449976913) (lf 116560312827956)) (node (lf 15906218149) (lf 186922681647124) (lf 140754602934462) (lf 15906218149))))))
set_option maxRecDepth 524288 in
private def p2466112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269622f859e934723241fe46c98e4a1b2230fc5bd0c3d268630189808de71c94379499f87da252a34ac6a90d29267602580d893370364237499987da167a4cbc2e104c91b5e21284f70dfe1b5a4cac12f046e0c74353c6a70d521bb425f49938a22231c4a985ec932314940ce8508931f1c844c6c7350e662382391c7250e46169a47dc97d11f61cda36ac7250daa1092387c33f0c491c36387870c9317095c2cf498987ca10e2439c1770a4613aa366c6cd10e609924c3c2f90bd5189631283fc930b1444462494f8102250c17f894f050d0fde002800907ed260e1438837050918e631c802090cb21942d146bb8e5a1aec1bd49818ade17ea4bfc12f098522d645a84be8dd31bac374497d8b8219c24bdc5c111c121f643e87328c3f187c39985cc8fff1fcc2a287fe8e7f1cfc383c7410e0d25e603680c6915b158c456497791fa17a24bac6050b7125ce25f85d112e32244372496f855603124b6c2590b3d25ae120826292d30bc42c485610bf9259e04a888a92cb0adc03682ba92c705844264961888e23ba4afc5430a7125762a184d892b7015c133495985fe237c4abc28512ab1d14347c7250d1d254e3a286fd8e4a1bf2440c88107fd100e027840292a3077c2a0494f8db21bac349494d8da61cd4389494b84a6167a310c12f0b4e12fc3108722836f063411b81b68c53020409784270da218a437184be929301042cf4947825e12fa4a2c56f0bf9250e0408426928308dc2c4493f87a20ff249ec3f501b124ee2b085fa92730abc2db483b87a20ffa3fdc83b09b516a62cd87fb0b5124de0d4850c926b0be4499c12f0631189e31386a692630a941298276925f0204496c2f3050d1a2e1ea83d7102d195634587410ca924ae001866b0c1f1cbc3074929825e0c72317c62f0041249e0f481e7063924961208286924704a417e831a92430abc0e9491f85960c6248ec2430596098a316c62d002d1ffe3ff872292370f4440dc05707fd1836306881a9233015c132489787da225a2f7c2f90bdd245e39686ba85db0ccc1cb835485d70bb400c82ea922b0f9c2344913808e0272488c1a303a1243e0d3850a921b20f41c5490b873a0d3a484c39d06a9241e3b4851d0f4d24163e085110f85240e3e484430f79208623c88209117111444549018b86237a363c6c70c3e1b9425f48ff83360a6a47ec74511f7229c2d148f98a86139a47bc1a9053523d624584be91e721c439046258d9a1694312872891e307f400f48ef856216e2476c2b10b6d23ae2e688e990ce1cc2473c4470b75239627385d50831238e24a88de91c30b842e848df85fe17b246ec8390849236e39286d491b31d0436846c58d8a17a231fc3e70b3d1876010861d0c7d235e18d85830981235616b82c291a70f64245845a91a31b1c39a86e4919f0cc41b848cd854a16ea2b6c56d0bd119be392866e919717443fec7fd0d0523263fe86c8918f158c462c4c509ed230e26285631183144427c48bf8346142245ec4950bd922ee25688b98af217ea45bc1a310ed22d643386e29167089c01446218c421b9a362c6c50e7d22c615285b8915f1a8c340c7350d0122b645285e88de31cd437846578dd6195a435c7ed0ac621aa455c68b11531d0435048a78c421c8a452c8690fd91966396865891471c8c39286a4914317b41d985ea8cb71cbc32d489f8a8a1444426489d8aea17ea44dc34d003d226612982a5053119c616885d08c47188c338489789460e1c237489586921062449c55d003d224639a8732911f110c2dd488d888616e2445c3e50879222614288130cfd221e244843a910b129c220488390fe098a344c6270d11220643e86c690ff1a0443ec61f10f71c842d3487990d2169a43bc25305420a6a37ac6250d991b2e37a870f0d9521d636688738dd61a1a438c7350d8d21be15785ba90db20bc342486b8bd621a638f88678e821cfa432c4f710a21c7a41dc83b0b51218e39187250e15218625284408c2f185c06846978c521a5a42fc5210b6921762a885dc90b70d8421283b309ed20e636a87250e891ade38e86b68cf320e434046178cbe185c33c81d690b3094c152829a90af090c42ac2d704c5214e33f88518e821be2427c39d003d213626284da907b0e6441e484b87ca110c21d484984821cfc3a286290c4219fc350868f04ca0c640538286908f13ac274839f069d21161de883e908715ec1de802890830674292850a907f08ac014483d8736176a41dc6f110731cd43904837810e021440246ff8e1e1bfa41ac26302aa13b2419c0470b3d20c61f5859e905f188c37a482d81020a1a415c18d050920a630f868104c9209e02983fe8d8b18a4362482589da139c293817a904719fc31486d10849205600181631029208623b801e903f14ec2a08201103b0e6c00f46378c0617fa317c6370c23005c308862e9037182c0014819871214fa40bc003102b005c305872d0c59204e3a0868a9023146c26d480f8ab2155c00f480d870e12a4233480b860617aa404c54505c2173a403c383067920160c981951007000c010860f0e5e18da400c63700411ffe2e687fd8c421cda3fdc7110e821c7a3fcc3330a711fde04a843c8feb068c28547f38a3616923f8c16904f51fbe036841c8fdb145c2d147eb8a2e1e1a3f4c5170f6d1f9e3f387d30a221f623f3c51b0a2e1f423f2c0e9003d) (q (ReplayFast.packedGroup 6 0x18b41a28404958b18d431c862d0682184c561c3d700a622021a0c3d506820ff2560c5510bb52afe02b8933115e099255ec1db0a752aee1e8842695730b2c0948318956f02043a64ab5825a12fa559c24305aa01641324a9389d6139c0a38a928ceb196c33a81d7058a00bc0684ab18aaa13b24dbc5470792161a454c4730bb6154423985df0bb608041f388a9136e03d400f883d08da00fc50b49b784020f9c239841f073e0d4400f8333136d2abe34e874a955b15442764aab80ae2aaa0aec24302b90fee133859507f61372555c81b0d9e1a2454d4aa987aa0f5c3064aa7891201e44254aa587c2184a551c47d101d2a8622185b4953f0f942228a9d812a10ea0c5c3df0d59061e0c5818710052a6e16582649533111420c4a9782aa247254ac4eb09ce2a4e0ff817a85a7025414c415d85a605741314a91846e24a2486c551121a27242ed4a8f87c20f7c0668802921b15742ee81fd03e613b429d853f06960ee44864a5787a21d143a486c911b6295c3204a8d8dd212f2545c33f02aa13aa544c5510bb61774273839d150f03e42404a858012051c4234a83917a24cc540c6270e9529fe46f8303031a25545174a7d8a421ea253dc2f914f30b2c52d4a7786060a1a53ac7430bd129ce1de836e94e314842834a6f87d20d2c19e4a6d90fe1bba535c0a7097d29a602e86150c91299e1248a44871b0e341bd4a658c2619dc0eb4a638892298615585b894bf033c40b4a4b8d5a292a52ec6ef05961a043518a5b846e0c5a52cc2f30f3d295e37484250d6612f2361c2370d8529561a380030d611abe1a386bb0d5d1ace19583a707fe0ff402983910d65275626289d494a7090c3564a518c261972527c2ab0b6d290626284c9148129362e285c70f9d1ace1a386af0d661834266836494971d0c50c4a4984b206ba523c8df148b1ab43a14a438486166c34486ee94830eac1b280030d7128fe1a283fc8d7f0dec30986be947b2004322805a94771af41bd4a398b4e1c7c51bc86714311bbe16586ee946b171450c4a31946228ce24784950f7d28c63e4848b0f9d28be1248284945b076429e4a2b883a0cc421e4a29895a289e2578028944b0f241e3862e94470bcc1614a21869a13b250fc2250452054a0d3c1a70a19287601383b7143715040fa81de94330be42f64a17823603623f2c7150fc9285625883bf096e008c08f857d09fe10f2509c3bf0afa12d601184b8896312d401284b094230fa42cf4a0f823e027a504c2550b3d231e13c827f04aa05f23f2c3e706960e2420f853903ea11b42a987e490db00240a8838b0a8120c62e085cc8e831cd424284188e6b107407b84188e5f095c418471588e21c52396c09905311c9619983490e351c4e00282570e251c762e0897b0b9a15143c2471985ae17042a287190ffa173a38dc53903ea157a36cc1490db11c660b088568e2f14443b9471588ba11d40fa801e8e27019c388c27b04f207f40be470587ce0e241c0845d06a21062377c24302c2098a375c2f3062d1b8612c825b00151b7e1f3834b0dbb0e2419e41f58a7207d42a046d983e205ea361c24905e6063414288ab062d145628a886c8d3f1444463421984322822001c69f0005194e34f86528c971a7c32540218dc2008230cc6e10c3118c638286308c371c1430d46158e0a1852309c71d0c25199638e86648c8f1c7432346bd8e5e1af233ac72f0ce9191639786448ce71cb433946698e5a19a2326c72d0c9919063928640865f1c9419746ad8e6a1c4a355c7350dbd1a6639a86988c7b1d0431e46a98e821b7210bc6a9042d1a76354869c8c671bac319403b8dd600ea33ec6eb0db1166e38d859a8cc31c642cd46418e2a166a31ec7110b3518ee38b859a899f1bbc26743e38d860f8a197c6ab065d18ce356832e842f19f410b410d8cc2043201dc6410075008631e80208c6318ec01040178c62005a30dc633002d000e30d80028c33186400146158c2a000a309c613000517be2e285ee941b171447149cd84b227324b1c51512c5202e2e2880a9417149c2dd460b898a132c266800302ce182c3968662941307bc11d4a07870e119a502c3870a7d280e1b6850c94030e1c29c49ff870e15c429c49fd870e0f024fdc3ed08711cce39985a68d071c9434149f982ea13a24fbc5530a720e5c27347338e661c824fac80f0bb918d631a802093e7126c2f649f191221b4a4ebc9d70b0d27be2de85ce93db13143da460f8c1e000a4f5c599128527a62df85cc93cf02043aa47338e6a1ccc2e749e58ade18024f1c5610a0d27860c984cd09f1277e252860093bb149c2db47078a8a276237cc7070df1276e1ec87b293b316244ebc5cf11221c22359c72d0d6527562b787b693a7068c14b49d18a3a25024e7c24906060b0a4e6c1a9053d22a61f384730bbe2454233820101d620f400f4311823a0484425430f8622008c18746d1825e250c18c88a90da1272e33c8262939311f423d801e938f006c00e82e8938b048418949c384f609dc07a8072938309244dfc2f305091c4e389859a937b0f94221841a93770c2c25785fe90db058443689629373047422049b781d611b231ac72d0c6921b64368262929b166c4a68424936b15bc4d9c6090bf526c643e85cc8ca30084044863b0e0a19424d7c24304c526b630185fa935716f42e649a9846e16324d3c51109b1) (ReplayFast.packedGroup 6 0x16455a88d1107530c60248a0e985f09041424c2d87922052615c59d052e0a6c08e809e98532d1c1428287031a02043ae4c278eca1e1c361877a968f2d1c3e14c258b8e1ab2611c5b3039125c611a862e86430c844b84b99973220ea610c39f06a1307e2e1849d0bd130761cb838a983707cc0ef4c1983f208ea60bc0eb01b130560f9853e982707c40ef49cb8482272c2d24815892a12f21d7c345068620520afc429075e109a0acc15f02b2205a054c081015123ce47984008d131a2442b4c11822e027a607c3d90916109228ac2cb04861452606c09b053d30261ec8c08981708bc18b4c09893a109a603cb310b32206a602c5c3093a17b2601c3d90916109a5b2c52516c930062338bff877e14e25fec575095218025fdc56f0a192f760d7822917b92fe611381ae97ef04bc02b80a897eb08dc17089d897e70c5c5f8c5cf17db2244351421184222fb25f7c1430272098a5f6c209062d2fae0408aba97d316fc2e84be787a60ffa5f2c35b125724ac0cc4be385ba098c5f0c1e7062d2bde2228af697bf16fc470498d931a1a8a5eec2210a752f6e170831697b3090417e8087050d228e4518318923f0bcc48f4bd78222028a5eac5250b752f4e1a1861296630b8459846cd80ae1b3448d4bd18b7216d429382b4979f15142e94bcd8ffa173a5e5c1ad0a192f262398bc787ce107a5b7c3d316dd2f16043842697870dc422042d98b820b625b7c05716dd2f0631e871e95730bdc55c40e58636039418b40e7872224fa071c0e70632038c41d40e781ce20ea5dfc569093217a25dec129097d1cce16b87329777014c1324bb982c60b74131498f931e169a5dbc2ff0509261e2e28986976b04bc391c3190e461a925d9c0c70186024c0984bb1898e13243064baf839e074c10d823a975b111c5d5c2b30b712dee2a28b7a9753244c0128370974f1c244488ba585c2174a5d1c2370dd52e862838b9f8a1615cc0d64b9d818e030c5cdc11102612e661eb816302b601645cbc3450686205a5cac63d0e612e4e09284be972315c450d4b8f82320c325c6c2f1171715dc2fe4b89822a04c25c3c5550aa6007a5c2c06d04f1200e1af836110052e0e17282e7003d213e2ee85db05ca0b9c4274b818bba176c27480f911e12dfe34a859a96fb0f4c40d4829850e20a43464b7b85c214525bcc2d10d85218e2c388630b492dde0bb84e88a3f08dc28f858a96eb1bcc34184db16e7165c131473f8bde1cfc4e84b4d969a13625b8c5550aa609dc13d80f5003d20560ad8814862b132412286ac821716f42a284c50a22158c5b885eb021613dc37d86fd11221c2c2e783150b11082e1528296821716f42b18b710bd20ebc2f5820b0216144426285450c3a1ae437c83af064212541b14b718b7a151447546f989b220bc39c85cc8417158c28885450422082c46186f90b112dbe16b8b6d84ca21d643a83fe96d712b42bc860096d3045c04e4b67850e08441444b6583460aa40e74b6380a2091c132489b8836107407c889a96c310f41dd88ce96bf0ef44674b5d87a6116a43fc05710fd2d6e33c826496b31cc435484568d3b1a7439e4b57819e032c02e4b5584660c5a5a9c3d10ed52d461988350969f0cdc1da836e88070cfc2014b4d905e18ea449c5c5060b0c142b585ea8ab7156c4494b4b85f2171457f85ec85b713dc2ca842485b30b6416d862d0a96173216dc2db0ba12c3612c8b0c85b30b642a685ce814f236c3648abb014e20ea59ecb3d0ef92d26097831a968f06345174b23964614ea5a2c41916870ccc5a0c39706a12cfe585841e967b03843d74b3b825e01721cac3c9072a161a59cc04f10fd2cde016808a966b111420d4b3387ce11cc20d4b318d122462572cae50f651ff63fe8264965f0f941f38a3092e30f6c21248a192f625c425e46758a4216ea0aec0c3018a03bc09840e181c21da20abc3d1084903862e2824305f20b2c11b83170d4a1a8c35086830d32219c13289af02ba0b0c2f685eb114203840ab8109091e15ac33a496f812a111c4b74ad58a422b52596c539165717542334b298d521b8a593c9bd16162452588cb1108cd191e323805c964b13b436c853e96471b642744b2180b220ea58fc3c909792c761fa825b0b3d2c6e3a5862716330be458bc2cb12652c56065845a96272c2c2364b11823611b2587c1ab0a192c360d28296961703a401f807096131a643514b078aa21782582c2cb05852a6e2d380570e421a0454d4b0385f22afe1218abe960325f439e8627160129de1248a7696030be457e4aff95f21d0a57ec2d112652bee2d3872115f322444be4af787ca107257ac5630f6d1a26344873d12f52bce082803501a1083e10781d690ff21fc1324af1889216e2577c447110d2bb6448897a95d704ec0f281d695d300b41ee842695cf05545584ae58f221d542b687b08ceb19d44004ae387ba00d42134827869610622b6c3ed088e2a721ebc3d7104d128625088dd0ad92b862b1878695bf1ba425f4add8bbe17742ae882095b704bc3a74ad98992131c3074ad7892a2aea1eac3d507ae183a56aca7106d6211a1a0c6350c72184c1a0862c95a705340ef48878d1a1d0c14385ed00f2221a568c34f09d92afe1658abe959f15442744acd87a21f22565c6cd107529862238a609593075429d4ac58b4e1c844388ac4958f0c9c35644058c6a))) (q (ReplayFast.packedGroup 6 0x6b26b5c5051ab312bc2568d590bee17cc01484af095a362c0d58d6d04b235aa6b6c1ab053e35b421b81a69b17096c01481ab19d5356628284ad095e15bc66d85fc8a0b14146c78d8a8a0b3584282830906163562282cd6104b618042828cea9b1f363c3008ce51a8e27346b786690015363e184830b0bea280c6ac800b1af2363614a850c9b1722ec66e85fe9b130b5c5d28d878d3a0b0a6c2c2590015360e18580289b03107439a80709aff025454f82a71afb28a46bdc19f053935e601483670cd135de55f875c9aeb0c2c04b829e9ae70c2c6b8c091053935be1b5800a9a8f026c6a34d6d981a33ac6a38d6b9aca002a606c30b181935a617083189acf0a9c00980be9acb0dac2864d5f823e357a6b1c3bf024220fa6b0c09907e211026afc5730ae200a26aec665002d356e1c48cfa9ab30db40144a03835200a42bc8a029aaf12b46a84d558c1217fa697c2d115fa34bc3514d5383a2073c0fb823a9aa315d43004d4f938601cc00c817c9a9b22444f44d4b82e209ea6a4c1ab06120a5a6a3c5790af600a26a2c013018919a651483ef0881083609c820d03ca19a26a1c14f029607326a0c255001519a60cc866902cd34fe34786410996260a69ec54103ea2b4a69dc3f5001534e629588ec9a6f0c5c45782629a6b110c4c44d338542094c6224d318bba176c23d8b828dd70c2467242178b8a08dc37582cf059a202c3a3874b0e1a189c10b858b1247248c5124d2f91222fa25a4c237169129ce2848a730a1534b60b884ec9a5725f43e341dd83ba00a2694c4b30c01349e1b78bfa9a4b16740b682e504f9348e1b7850c9a4315ec2fe4d1f8352066c2964a219a3e0b941738a209a3f167413e8d1d081a156c2f04d1d8b3a01bc13e4a21803e156c5104d1b8a8a27a24b2c27712ca09f25f0c3e50f4507a60f48be09a33203c2f0486990d2261a0f6c51302c621340f682629a2f131428984d888e311d4238801e9a2b01b407880f3170a167420d4bc184862f043f64d138952344625580289a1f05dc5bb84eb073e3112686c0f905dd342e10081ff04fd34265f688309a0f203c29d4caf8536142c65785089a0b0ee4681c3ed08de21842338d0181da32f267fc03d0139039611b851d031a1314491831701ca28bc16686910e1a1bfc27d84f90762159c51288010b1a151c308494f88e211b23e7c5930b2212544a747cd8f9a1f8c2df87ce8f9b16f42e187cc99fb163c28d87fa99f714fc29c822503bd33e6179898299ef19143274cf58446077a679cc3b0f4a33c623b8479170627d261dcc3b0bb533be1da8337071533b6292850899d7026414f4ce982d6287a673c007013d33962bd8600997b045c65e4ce38456088c29d4ce1824204642344cdf878e161a334c6690cc533761858cdb861200a2171c2e3046a0c5a66cc1d50405335e1db853899ab261c474883099a720c44748a3499a30e241b74ccf84921dea666c48b0979332e262854519930f44663cb950b9933161688c26998704741864cc188de119c07680d8997f00642434cbd808a036265dc5ff195e17ea65cc77b0e9e32de1798afc934f13144d34cb5877a14e2363c12f0d8e206a5c5c30917152276256889c99672afc3b04cb1843a0742657c11d108932b60aa889e96f71f045bd876c995708a40144c5b96621d5a359c5950d651cb61f28c5a8907096c396447f88fe006c2414b6f8bc62cf258ac24316dd28ae1f48a2a9483171c58a432d865a290250ec3bf143932a62e288de939f17144e74ad384422b4a630c3b518c1306e0a88c1a982705246094b69808a2da2608c0451821329e1818a2e994b00140b889c299470cd41f2834e99430f942cf4c9f891e12f264ec33b0715326e129809505460a6a399c5c10e6532662e082d71799325e1688ba2992b149c6464c9380da3246156827a991f01b4227492182ee2482646c44919170acc2dd4c89829e06b2643c14f0b3d3216168883119072fb45d14c81866e286a63fc14902f90d761ae84f690c30fb44304c7d83360a5a63dc52b0b6d0a26120828889b7132409c84da98f300241b74c77809e0b2413c4c75848220b2639c5b1053131c61a2862498df0e4c2614c6d898a13e2635c48f0bd131a6129820a98cf15144d54c65828e05f2631c5490c59187e2d3861f0e412406247890098c30cdc1b8472586961c924b8c23312e115362a682350b11292614c8a490539317e29085b698bb0fcc2cf48f98e8a1d0c364889111f20ff262dc59d07e201cc13e43a987520ecc2c34c5982aa213262bc2ff105931561c4846698a7148c3fa496992d20c5a628c2491259313e027883a989b150c2c085e105920c5a522c243132d1be62a286f890672fb418c430787b229146024231809220ca0c2c24b030a2eda10bc3070ad608c40c482169897031c062803d014523e619f88f90b993126036841a97f3148c2af4b418ff22d02584c29b17f20a62375c2f304921bac58482c0988b09ec13b80f51889311e12a827b04ee13a427580f5073e3116100801e9887149443742db90a2236416d4c3f87ca30fa620c3f5094e035c2344c3f8886106261ec3f507e6002a552c3a101f2007a1d6c3df1549085635585c308ae2d742f683ad020e00bc10a86391002184c56c824f0d5930ee40782e70bbd30e60d08508986f047c04e4c3584aa30ce12b800a91a3) (q (ReplayFast.packedGroup 6 0x19661758dcb1bfa0d3a1aac3ed004a383c2538468820f392c1768e3b0bc20b242ed84e3038e143c229880d0cce122425584a50be637442cf8e130a7214ec1aa823f072e075410c81f318362e0c00f8ad3040a002c06f802b04b60d3c29683f90572029433985910f5616ac083805d16b61df2083c7210d32190c32c82c50582041c06846738f561e3c33987a294472ae440046738b561c7c46c877d084e10945ad808700ba190c31a83610f51199e725880d05da38ec2f082c909a2071c287846913ca119c06480eb072e32f400f8b8303c238840f980291a0e03f406b85610016167c09b823f0dc214b41b881b310c21eac33385ab0e421a642c88a230f1d199e2d587a30e421c9c38f86810d321bfc46c878f0efa098c0b386630cce19cc107858f0f5213e442d819500410ae600882b9039139363e189430eb938fe0148e3f0015392e1f383cf067e143c3d58e498c4a1e82723c75515221daa107c2c5041e0b0a70cc5c11c3138ee71d84ab038e3552722c02901aa388400f4e43838e1824720c5ff0bfa15dc6894b478f260bcc5a34e3b838e38ec5fe80290aee384c61e4e3f8b3a38f60d2829e9c77182440681c71c7317f471bc577005138d66ee8d5d9c5600a20b2cd5d02c938ce17987909c6308dc3b84e2f8052069c0054e1b832a02144014b5b96b6169215dc2bb0e210bb670d82ec9c5b03640ee83bf08d538ae29c82250a7d0bb6176852892ef17144bb4a2d8aee28b2714ce130015389e4338a0c9c1f008c2be8e0e9c4b008c2be4e238b821742710c57703b214ea4a7c0d700150bb64ff82ed16860d446f68539129e15cc08d802886ab27944ff8945095617cc5fd853b044200a2176c9ff12120d54176801d0a7e2c440ee8cfa9c3f15ec0d0850c9c3b05cc13b4e1b87ce0d4a70cc2d70589385e21e8e15807a002a709c1dd0a7538460ed853e9c1f034c06b8abd957a007a706c11701ae0a7c0a6800a9c17119c701846c957b2af40054e099b8609f2667c243199d381e2ce829f052e0a8c6184e05852e002c0d280289c07046c6e14dff86be10926fdc4a3094e120c0148b0d00152f5e181879c8e27031c3898bd7018537b65a18351073a119a6e9cdd31a6937a623780ed090d27f6254857513f92d0629d853f070e15f2503c607109d071e5038ce3038e00246f48d62838f281c0e383e71215281622e8539077e15f20e3c1c7140e242c20b830f19c637b418941c79682338c2718a07073a28146b181c70a42149c56883e708e611c42cf823f0dc2366c17882eb047a080c0ea8bb51b5637225daccc50f15281622e85f90a710ade13b827f04ae01ca0e3ca071ac628146718dfb07ce105c20884731bfe380415b82f10a1e0c346618bb5022602fc0e380c0856f338c178850f00262ed415b8cc301853806370859e9bff281c6b18dfb1bfb0f9c6cd4d6387e6358a6fdc90b140d30ce5048c32940b338c50383ed0b3e358c485841108e210ec08e8047140a002a6b1c0070712358a6fcc0f701f209f26fbc2a11bad37d611585fa9bc30a8c6eb4b41940e2d04090845d1bc237d43fc83bf005137d65038df3873a0d426f8c5c10df12d065a08a069bdf1f1c3ce8a0d0fc528160ed8a05005137b64b6811d0232002c12d804c8fff17043ff4de58f1637261658de49b570b5c4bd85c10d3a0b025dacdab0fbe1e2c3b082cb176936ae2e082d10ba237244488dab0f112d061ce835716860d441f3847508de001c5a04deb8c0a22c26f3c1a30a1937963ce87db0d861dda6e4c5a30e4222442e88bb50ec1358e6b1846e8def1bdc41786f50e4e168c3dc893f0f89358e0768b4182320362503cde51b922d046718d630696379c6718a07001537966718d631bca37a60908de7943a00a26f2cd6318aa3712503c3f5140e00a26e2cddd1bc60d3a5a0cde51ac637146e483131ac637146f385f9168214e26f3c3e71686119a6f2c22b168237826e2c2ed1b8a37840148c3d143a119a6f1c01d19f5378611585389b13090c6c44ddf888210e42238b689bbb0e5c199834e90d71f8c3ed886b0fbd2d1e3c98b470ed9376e3c48243058532ce659878a960b090c58248fd91fa371a54dc24315353766013830c9baf094c13d4dd59b86106a6e9c4a300513746198836e9b9f0ab413c4bcb8a4a2f2a6e1c03f1b8537363648c069b97006c00e82ee9b770b843c24d639ac636ec6e48ce3005110be217836e9b93048408c89149b77358c6dd4dc78bda17ac2b18db09b7700241a9834f09c6006c1cb8dbb1b8b048408c846a9b77001401488b301b2088c236859d02a5358e6dd83e7070e14e46b184669b8703a406c4bff876e2ffa46ac24311a93706643850c9b770e1c6dd4dbf8ee629e43c348f391e6168a03bc0c3018a03bc03b4dbd8f0e2c5c3ae4dbb804a009c1898025001200146dc80d900360d3a6dcc4a908d536de3f086250f7936d63f184950f8d36ce24a87c09b6312543e14daf892a1f126d6c6070bb536ae34687210b461e6c3af8c750f8936a640282849b4f11d44de4da5818e282c0094c5587e631526d1cc3504f92ce659c841e9b4311cc5604d9f927e0ff41e987be9b3b094431e4d9b986a167a6ccc5231b2f05ac4234d9597c211146244d93888a363c036841b073a27245c18d9182e609fa6c7c06d15ed362e291850894bf032c52f4d6d844e) (ReplayFast.packedGroup 6 0x4161248b05125a041401a88049abb11bc0768b86811b02340054b7189c22dc25e7c4cb09ed1fbe1f387ee87c7000c1f14b4197ba2f3c0d28b40967f229c2388b3e8b970f9c2e54cbf987a262c00545cb80de172a647c0d508d12f3e0a68bdc940f0b5c12182c092ef137c02248eb8bda17a42b18e52914f11c448a466787e60e2419e8539077a38ea31bc8eb0bd5172e238841e86af318422042c78832323c20f41c7803a32fa08ac4ed07e605c4005410f808a35740e389e5008a043c08a839d1ba60f9c2908b431aba11bc1a8859f047e03245a88d3508e620640ea8e631b6a0b44733410f808a35740e389e5022a043c239839d06ae043c0228523140d043e2878d610ff2158433389870e8a229c2d187aa808b043c0228115073a0d5a022cd5d038e0b1c02286370b950116022833307e6043c6ae8115073a37a234ec977035d172e08a8d5d008a0fcc199800708de03b473442c7808a0ccc1f9810f1aba0cfc287846f0192167c11f881903aa1a744a587ab0b461c8434c878f05e6172c163469d8f56168c39086990efa0b2c16285cb8b22392211ec2f914b102de5c180b6821f357408a81c7067e143c1f3841108ea105c23884731cca39ac2ff86010b5e158472f823d000e0ccc237859f0a56032465e80d9047e043c0608819002207540f981ef03e209fc0e481830f5a39bc2e5878705c21a745e745cb898a31b437d86f11122136471185cb0ce139be3c2897d0d3b1a7470c4e6d82e609ea735cd5d022a11d41f38d61000e0ccc2378e6981b2009471d4e678b82388c39886970589399672f85289ba714841ab4d5d9ba6357425184a5090e045422e839d06ae148471d4dd3822a121c6ae845d073a397c5a88e2b1ba5397e1a58d609abb045472f84ab095211746ae4e5f822a0e7473284731cbe0d5a732c4891cc71ebc730cb4b0f59397e243811508ba148450985389caf1da43d4818d0f1d2ffe11282210a1925de1108e56890f3584004811508ba0e7440c8bff1c5600a4255897719f600640f984871cbe0d5a503ca071679397e303885c92ef358408a845d1c562ffc01484ab0ff21584244850f08e6397c3ef89770fc5397e2e0897d0e6e1cc445388670b4617a43f04e5d88923122704c4a3094e00a26e9c4a71ba5305e60b8e08822b358419981149cb71dfc0b0876a9cb3387c2974e578436080a08ac3f3162204546ae4e558afa14845a14e5385fe1e6205bc27d016e09da71dc5391c5615f26b0c0451ac238ea728cad30a7535865a18d6106a1393e10b809e896b009c25a4e4b87ce382c20d4e2d9c5a1f8a721c1ab052d38ee02283529c6b1f743bc86c30f3d19ce2938b3c808b19cc0228527047a2cf2339cdfd0ce538b63ee877916f21e7a6e2ca09001524261f3894a8ce70114290823d121619ca11ec045121208f42908b4306a20d4c6b0c01b073a0f9c176859e9213011430188a90bb617741ce8909104207f4568423d838e01146b0823d07ce2d0c1a88ded073a12ac2548e0b0052106c2bb85ad0bf936de3e887730dde1e1a6a0c77116f21e5a11ec0451ac20f9c2cf852709c6071c6a082eb1b6e11c411e86e11c220974025846f095612a47108028847b117430085770a6e08f41014db7808a35841f385270b3e071c6a08dc51b6d383e17987989b6f0f9c20d80411b6e1e2c00582591b9136de1688041009e08fc6db877300161e1c12c82650f321a043518ba29b8b16b47204db785a21b846d6c7690d861e3a6a0c72f1a8135866b083529b0b1dac3bf85450a29358619f890b1bba138c568801b05da167c1e78d6107fa1e826b0c6c9133b1cdc44242ed8b3a11b4588899c808b0114176847312150bb66c282ed1ac2011448585231bfa2cf26c2cd61008a242c0e389e50ade1c526b0ce4312ca30063ec87e10ac61f7c566c97d11d2261a4b2c50f111523f63ed88fb8ac6261a445c5a30e422244442c97d0f5906360c689c090d3024401441079502261a022c1071b5a01123bac3bb06e1199e3f088fb0fc519661f68884842f047c10b43559b5e1f8210bc11708d5046e56687bc808b041c17684e30a1e1964022811b0a4627fc1aa82168c7f03ec00f4355967a30d44b24217867e377471a85390a7e15840ea8b11079e36dc10b82b990d2169210bc775042e1e6a08dc107008a196417684e30a1e14b433983e7069a04541aa8371023612e431f8c350572010402380291c5a222c09942b987ce09740148151029e384c10f82030572007c222806b0835046e1b8835507ce24546e1841b023611145b4844086ab0d5408dc6670f5504561c38c00808b01140e3811507ce380208ac9ff1bba371471a853f04b22734706811f08d5011632c810705da138c0e3850f0a5a19cc6f783e7069a23f420a8045022a2ffc25c8029088a04cc7164115804a008c3708115023e046c2be804d01f62af2022c67307ce2454233838718c2383c6b0844f054e00a40cf829d008a002c12c8a1f1c2535866b08a459b0a167a47ec3e70836013c705838718c238ec48a848911fa10f46fd828d0b3d23f63d585a30e3e219c47e8a350fc523f62e085a30e421a0452282f911f92916522878c9c77383c6e14e2d9c56118c07d801f03b208e41014def84a60a8413b46739bba0d3c6e285390a7e38ac00d80051c5a00942be46678b561c7c43388fb1bdd)))) (q (q (ReplayFast.packedGroup 6 0x299a04bc7d71b661e5c2e28a7e80cf33c4129894b07ea0fcc5a0800b0aae203c2eb8c4504f2051c0348c2a80731ea430b80670072149c7458de50c2e00e40eb8e8b00ce25dc04b83e70a4e167c6628ed10b5a2b9c2ff4ed187ce106420e847100822ac40b7825c95cf2b9c6e14e8b807225dc04b85cb87ce172a573c47115ce1a2204bc0670c2e00e429380971bca185c01c809700ce149c6628a6592f627f639b88198d1e395a04bc7ad0c2e00e429387690c2e019c01c852703ae20fc3be85c112ee143c74489fd0b5e20642b085770bea15d4524802906ea3aa404b86dd1856002c0a384ed0a862fd24fec6170a4e0aac40c85770bea15d44348a48903318044fe8cdc8ce715d401445cb903238020ebc0670c2e19cc01cc6171d163b2c3d687a71d16172c1fc80670a1e114c262854503ae333c53287810f26170416b85cf0e6e1bcc3208d87113e1364192803907c7056c1f14a658b82333c2a284c50a1e20c439b87390e621a3c37e864104121a5c1ed83dd14ca13dc27c878f0efa0d84082c2f30209299639b86f3113e1cc434b85610c020bc43be8a0702b6058c53241d78a56019c3d182810a1e065e2a284c50366170441887370e721cc437986fd04121a5c44f877d0486056c0b1864107b60f74309860f0cee19ac0cb84fb09f20ec40eb863905ee281a745c5cb107e3a2a4b1cd41176a333c2a288310e6e1bcc3478963125a1d9a745c7ad00ce39b25bdc78104862dea0acc6fd098a236c1e8864104a2090c12787650c1e216c0ac8e8b100139b63d38545098a20c42e08e710e61377e1f6846908ce31846ef4e258ac61f8a06cc46f03ea012c06c8dc5804a3892685c7bb0fc61d84581878a959b0e842af45cb8f5a3b443d740678c2e2b341f3806712ee172c685806712ee2b3423881791561172e566806712ee172c4bb8b870ccd342e20c8dc30b5a17fa033c52b159a185c15783e700ce2d0c6f6810f08ce0d242af84171a15019e30b8ecb055e0f9c2e583831b8a358412b80671cda11c21c1c6dd07060dd276ac06700153a262ff85fb171615d46c14acd8f5a2b3474486170a4e2de63b48b790f1d3a2630b81151599329612a8ca499ab158c66a466789da199c0b88cbe822b25dc152825312962dc41fa8114959b1eb476a883f1dba1f5c2b1883f159a1f5a41fc3ed0c2e3b0c2d685ff0bf63a2444e883e9c2b38543884edd82161eba5a0c25316822164105811d1db7338c1894ed59daa1eb276cced719913b5630b852b0f4e170415784c50f461e8476a83d10a8a20c439b86411daf09243c74ed58f423b4e4be87370de61b2444f883b02aa013c6eb4ed182161e9a767cdb116953b36455818c8e2701b415884490e253b2e2218ec29d9319f43304ec7828e002a5a9cb530ed93b0e1f68ec308753b16003809c9d8710e46308d0188ce34042374ec18c4e166a30bc6170f553afe410845f0ab238424a7cc55129e11a275ec233032a0c5c63688510d413aee1798abe9d73016473f4829810a014c41446f78dee39ea75bc343127d361e12485c105a220c41798d868e0f08cc2b3870695b708dc56d4eb58ab6178427681fd05d13a860bb8df69d0f11cc7434dd9804a37624cdc3090c010e0e01280070706266a56dce6b15b60c6a30bc6170a5934ee583846912cb07f4075801e8c2f259429489770aa23a8427688211ab605dc0b58b0705d203ac69d8468840f00bc07fc3170632081c07f86169d671e443bd881b0ea13ac66f483810a713abe3c284c50f0d3ab6410845f03e93366121891d059639ac0aa82c1045e3362755c8210bb205cc6f74a018aea2802682c3bd1a093aa62cf86e11d4f31540e38d5c90330f9c6ae8555156207c60f888189abb0e2462a8d5d1ab539167098e45001527f601383871d46150429c81df02a2154c00483cd13fa26641b94ea588ea11c45c38ab103e214ea751c38703e93a860ba8ab09d3f0e1c38d4e9d86c23a6e1af883699f3092467c481f903e07cc1774cdb9d32336c6254e99822604740624e978a8a20c26c4c5c11b113a5600d83a112793a4e0bc8471058d281e2e08a069b8724545e381191b853a466718e8f8a76304c2764ac985a21704448869910620b042a18ac89d1b09243564e8b892e2ad2141c4fb050618f2738c7a10f461df41e88e709d1312941abc11d02320d5c2374e8787ce11a46e1841e934b14ec29c81511349172e00c85ca9d0b09b45084e83894a17ea36ec3f30db93a06047800a84131bfc386856718da08242c44e7f80a60eba73ece0b178d39ee262884d075e136253ac3d114e939e6585841a94eb17145298a7492a7254c34f4a538b8a294a73bc38900151fee26287fa8433156410c82391a0e14fc1dc857c856f05cc15b4dcf8bc2373c73ac069101d33c66788c3a89bb342c238426184c21372078c0ef01e209e2739c10b0f8d3676019805c95532aa46ce860c9ce3090c31e493d88ce24f42354e6f87a21e421fdc6f10d020fec3564e6b85960c5a734c2430f01399e24a87a298fb096463e4e65833e00a2731c3e70831356e0048d5a9cbf0e240fa4e49874e13da6f4cb830bc1257639486e90e421bc40978c6f09860e4468b43a387020e8a022c50f067e25740224c7f83e231fa33cc7ed0cf224726b0c067178d2016402817910422c1a402c1fd0aa205c45c1838119f5) (q (ReplayFast.packedGroup 6 0x2abe2a8880509d127d607487ae93cf0be44c38aaf160924d649a8756915f1ec43aa856d0f2102be15885d910423aac12985bb04ee09e40b680af161120564c387490dd21d1437e88db07a2125456b8815097e10941e3812f0eba1d443ad85111d3631b2429c7c314861f0204bc0970ee103a6025860319e2012c3018e89009600e430185b501d216dc4d685ff04560bc42b0830d01fa04646bb847708f220844fa880f03c20b245c0844d0566309c3d08907199e22bc4298d330ed9214e1e88d3310a61dc241fc83f0f010d5e58b88ab18e904264f387b081d317ec2ff889d0aee0d5a025c10901d200e41f68ea70b3e211c025814b001536fe28c8768978718142db404b87da012c02388971785361658e8a449a830dc44304c4782e2311a69bcbe30c152486179812f010215b4349868f0cae1a940558b49063600343bb822f12411b3616582430d99042608487ac9a1b216c4d1cbd9100104263d480e90072343469b80e91a1a1e842e086710e6e1b2439882d10072114c08487811d520f3c4d1410989a224fc19f84e7170e037c34b85c10efa39c412183d70996133430a80030c32197c358867b068e00541c8820f114204240684d0d9a821e840748d85056200e46df879305a21b0c686876c9b7f25f439b86c90d1e24fc19f84eb02ee395a6c2cd410072113443789fd12f935063d080e90072114c6a049a38b82268a6a0c2d10b8219c439b87310e7a1b24341868f0d2e189c6a087930f020bcc1eb896b156607a45178b05140e064c07f4d418b8219c439b86c9127e0cfc27581550b8219c439b86830efa0b444b5878e9a6f252c1fa83f3001605c44234d0d82ee343c5bb88470b3a15546ae4cc989ce32b66ee8acb9c562b2a545c2f916322a0445e49a38d122a2c4d1867098b737643004c0797fa38da5bdc2f30ea129d60a584e892c722ac2b6492f854a16da2b6c249125d0f8e3da877f0e321daa0accecd169103a63d6815901d20ac4152897d0e7a189c3a98cb70f1d03a63d38159007216ec07484470f421ea426287a30a8a17047698ed881d31ea40ac897d0e6e1cf4379862707c603a40e38d0d0ea6227c0aa8cb704ee094c3c743e387c625f439b86c90de605642b6823f0b320ffc0278cad04f515b61f185c112fa1cf43138737098a056432083cf07a21d5c65b894b0f250f8e0ac87b70eaa170416885450b9e1cdc39e86f30c4e227c0aa83e304a6270c1fa894a87c738cc57e415987c629d40ac856d14ea301c69b456d87da0f8c53a856d088e0acc21d807912c529d63e8878718b61c64159877282b334dc0ac87c10f0a0b4412186cd0eb60acc1558d4082b334dc262815905660aac66785450b8233245bd4159898a29d43c0871d0a8a144416885c10e6e1cec66487070df21bcc3748ccf068a0d0c44f82a902b129d62e0824314e934de3da877f1b0a170440482a905661cf47198d370ea90f8e6df8ec3088e0f8c62dc7b70f0e2b043ae43e39b7e3b0c22383e3180f301c39b897c980f1b243be8c070ea50f8e6df842308a61ed43bf82d10b82151426285111012090c62d87370eaa1bcc341864116c6227c26c832507c536fe73687a89b67090c3be4c8b84922dfc0c6435787da0d5c0144c5b8072239a62cc3d114a728d4529874292cb00fc13c827b1b962592074c3ed1296377a039c25307ea0fcc6158ec7138500fe01f80e900e52b762238c8a9597304c29f4ac184862cc2105c78104161e2a53ac6710e6e19041e88c5a8ce71eec3de820b0f61185e3ed8ecf0fb9082e24a8b4a8073185c01c820b07ce22a423985ad0836245420c80e9101e043a105c0390c2e082c3398a750c062b0253ac6170ce6082c01c860315ba25dc53a483f8f622afc3ab467398b200e430b820b135a180c2ff822b05e21584287883f0ce6333c18680fd023235dc23c882113ea1df456587a89a6f189c58b4acb8f4e0b240f087a115960f443d14acb8f46214e262878f10522b2c75e805910a6200c69b84f68ce7185c01c86030bfe0c2c4d6822b0ce535de30189ad0bb614c423548af9b7e22bc6db485382b62784429896a9a6f1b5c37d849310e20d02699c6c3046e1e5c0b08d3693a31e144e88764998b15d466e4c59841600e430b8ab18c0633c2105c0390c2e199c1054a75904207f4558484981322c22333c527167a25dc2a8866684173164105861708a629d42118ec3088e1ebc4248e5316a71edc6bb878690932d4c3d7856315ce1dfc7198755130e0b2c4244c598c2e0a04105845314ea108c2b68b5296071e143eb87b516061d6a5a9c7af14fe2d063db8b1b8f0e2c0c3ae4a7f8ac629fc573c77d05f22b9655f875294ff1dfc5728b1b130d29d63d3820b0f521ebc521c5630efa1e8426287a31cce29d228ac4c514850ade3b485150ef9082e287820b0a560adc53387a88417082c3d44a678f4e1ebc4d4c563098a261c3a288db0dfa1e8427b84f91cce1e8c3c78e9d15750ade30b82af0072377c761847708f220842238b83056d082e295803919e23aac62a83530f4e00e430b850f0f5e13146788eab04a6158c4c387450de61bf427c818310b2082c08e8313004e0f2c49185430aae31646994923874637a2348c2370f3e38d40c682cd059e1a44347870d04121a9449189a88e7f158c24a873e83af1de43b88b530ece17142b18987098a) (ReplayFast.packedGroup 6 0x6343b687d3120a299a04bc0af007e1e8406c84870416025c0ebc667155d025e34580af007e1e8406c84870416284c25a809703ae1a442a188848d23144439f8690910b2814758468b815e00fc3d080d9090e082c34587d3855e00fc25a866702ee311c0d881cb047607ec5bb468b815e1e8406c868b0f5d121e1e884890f1a333c2e28a4a84170364105803e81b303643018cf10ef9036601f84ab0952121c3e9878b01b200a23e9c7a3007e1224365c3d10b8225f439b873b0d92236c32086e9127e20ec1908251049e2ad425f860d025e190c02d44878f5a1e8c2e083d11dae18f43988884841712243d685c11a66268c1248b4b0f3d03a6105878c81b30a941848b0d187a252a057c0d90fb203a426287d304861ee43e283d11682122412f8453015e0b2c25484ab1a2615dc10284870aa2384c7108d5b001600ac58e879b05e61b0c52986a10cfe2f8c305896a890f1b2c3ef40e981b21ee43e283d10fb22d04244825f08a602bc16584bb095212ac68987df040a03a42bb85511c2638846ad800b00562c743cd82f314a619fc4b58155159e121c2764a53902623645ec8c2f084a064c4014a23854e35ea074c0d90f721f145a084530912234407449a387a21ab43a1883f946a1eba411c9190eb503665a080d90f5220fc25a84c50912097c5098b3d104634cc3e087c70a4e24d62a88acf182614ea411c83f04be2cf42628823126a149c40a4935926a1f5a411c7a10912208a41fc4ab095220fc301802910a6228626287a690a715442bb8ce30bf920fe3d084890f46208e3d684c50d9716542c7867111421cdc36488db0d66109206cc7a916821e84681848904be036462c86cb0f921a1442946cb87a2294c3d746858cce205206ccb410f42340c24484a9095620fc3d1845301b21a1416587ad0c0635d46d640d981b21a163d686031acd03663d686030d0a036412180290ece2e3455240d991a20b2c1e8824305e61b0c41480290ee208142888a2310460362342c2b30b6e143c3c787a705e60b2c121882911a20f4406c86850cfe1a1c340882f0dfe204c46c86f50d4630c41aa8d0c81b30f4436582cb048609941318eb902b6058c06c46cb8a8e28fc3658e7a907f2d0468184ab09521e842448d77107e180c6b3825f089a2f4241fc60304be268c41f8b8d0051268e3018d670d9a1d6c28883d100522dec3a8820514461b5c21285650da61b6c37888710d2a30c44d14a238a220f44121836106be260c346868f0de221c43528c31144535de3e386cd0ec135d615989dc9acf2e2c0144a6992d609940ad8a6898b31f1c62c87e29ac70f5c73d4d038f42340c3d14d4b8052096466e8e3c9a672d2c3e44d0387a212ea675c3db06be2532656c62d1776183264cc2f7160930c651f8b530c22307602c83fe96a715240b1884c968300fc3d5421587a60852552c2cb1a6527ee6fd89fa860f170c183407387da01ca424c005109126a637089a8927b0ab449e4a8984b635d253fc25b19d524366d0890c94a315bc7418945117617ec25788b30a1a00a4111854119c60e6c6774a4387ce3a4a4fac2431b5512861b084a093cf17144f3484984b62122383c5110e0d08262888208936f0ee472a49a9823238320c8c4cd032125ee0048d988183359c060493d87ca364a48bc4a51a0523561218c9890b709044964723921a2a22380c2431c311bde6b18c548cfb170446a4633884636522c6c4731cc510be1dd842e89f309546a54435886a30c226bc333183908061008aa48977090c2e08b9512f5079e0f381eb124e12ec2c6440585ee04a4391435d8fda1c84340891d02aa1cac3138ab90e4e1bfc37882430a2e0b2c5ad805900a60d540f68acf0f8107b628b81ed1cf6056c2a38ac50c5a15941ae860c880331f40cd83091aa50df624b8bbc8323159c0c884f881d30b2c12187b90f8a0f443ec87e70fa603a402982650d0a19fc3438681105e1bfc46c86f50d46216c2008ab906fa21342a4835508090df60b184d704121012074c2cb07a203a4342867f0d0e1a0441786ff11b21bd43518e7b10b628fc55c85490c5a18d41aac567042213e2074c2cb04860f4413289af02c6056c73f80d90a8e1bda06cc2cb0c5a184448b860d06be03643528ab901d21c0427d84f704220cbe2b2880081d319f4319842509260df206cc35f11b61bf4197885b06f902be3ec87b90f8a1e243f0835507a2090c16585c505f228d43a287430e92236c32086990dd22b5c26584cd1bb62ad45798ae314a1012e5ca8670807f012c07480af007e0fb45048cf1133e377c2ea80d9197d02be4fa803f1d86111c5a080af050200fc761844713ea108c2298a7e81b30fb462a83891ab6266423c80d8815f03a401f8ec3088e27d411e8b530ac6261c3a580678c4e1df458c8752807f1ea402580e913ea00e440a89b719e200fc158868b015e094c0338c551b9e0d4c2eb8b8305ce248c1c0893d004a0f2a345c7a70a2226a201fc04b01d227d401c8815136e00fc34549b78f5224d652187a6902b15442738cad09d11a2e2e2823d0d16371c3db87c31b621e643a283d111b6393201fc04b19e203a4152825300e6019c755846908ce00fc1c08b8304f11a2e2b185c5130e1d143a3874b0d1e1bf43868627115e20543c989050f8224d412489e1136e131416682cf0d16190240ac5631029))) (q (ReplayFast.packedGroup 6 0x8bc101815512fa1c7666787370e7a1a0c3138855197114f629e86a311221c7229ecbdb197102a625484ab1c720a2c5d584ab026622a462c82eb00220f9c2fc830d0152088c10e859f0e2a14ec2a08c31170e118c02080fa86af1e743b0878b06ae1f1a054c5f909560c34657828b1bb222cc111821d0022308c62c80a9002231641458d030a7a0722681c01118b20a2c2d981cd0a7b06040ff8e20815322a41f387050a7a150c61c841d009e265c3ce876101521f1a4cbc831199e1cdc39e86830c4e265c65c4c2387ce167c38a8c391a86052c611841885170f9c6818b8b051617fc5fe8d1085172e2c68680390b6e0a2c2cf4d0d861612a40144ac995921a8a681ce4118b2343401c85f91a0534362da85b708920ad2681c3e71a0611242da852b12ee3a9420c4d0391522ed46e483e7056a16dc29589771d4a107c748804f0a86235262cccaf18b23902657c4a51d9531666ec83e706ea316463ac6df1b3531661f38c590dee366a62cc3e7141212ac2fc830d04461c5461c86dd1ac2002a61ccb430a812eae2248baa905b20b44558afc9863149c3458d4304b930be2b98c3897ef15c474f4bd386de292a5e8c847152a05ec00e834e93a7068c1548caf13a52f3e4f7833714952c3601f8b0d021d2e9e6a78710972b0fcc1c48cc0971b15cc2a04b4b801200a41b7857b034d03c60788130968315e41b48506947b1e4c51e842496370eec1df8506961b0e7c6e94b038ba215146dd4225844208942844ad78f821e5c63a875a95631f243c6879f18ea1d8a552c00b07121c6a533c3b9076a24da52cca4b11662114284480786d2201a529c78504821e5a525c50b1956141a4f7c3b9076a141a474c509077a142a2dec5bd0bda23a44f74a4780122a5240ec9fb103a139a51ece6f0f25195632a87c293f713ac0ff84e693cf090447d48eb8566282a01fc8eb006a129401f426980ae09a2114c2290a81256e3c5879d04821e2c4ad876092af0254155895705a51de64aa8a1888bb1ddc0c6879c82b3026c014403588ba00d44fd89e714b21f743cf877902b21d8a509c797031a1dc24fdc8eb088e00d422e89e71c5a2cf415885bb03ae14aa473c2b111cd279e22e8035007e122451a881990321d124c9c755162e1dfa43bc66302cd20964338a348d17149c157820a806b00d401f84890f5e03fe3a9812f116a28d201ac03f08ba122447584470566239c5058034808b24943bf40358a1e0fb4229803514121ebc3d483ed0b8a28d417c87450de61e9c262899306b210f4047800b008a1b7201ac7af0f52333c51a87450e861d2c341868f0dfa1a64313877d05f217142b182cb13ce0b043c7891f10b625ac4f0812d006a07a407f445d91d611741f6882488bb117430288eb007e129c25182a90052067c34584310b71117647583ed08ba20964a58b3c88bb23ac01f84a709460aa422e84311cca1a2e14d829d04b2096c189822304561a2c005445d855223ac22e803f09120fb470485bb033e20944fd8a0904a621dc62e8a058132002a4fdcb030f5e28144fd87b6940b2c6c4fdc5c50a1e0fb42b184c50bd21d1437986fd008a13dc1ac86dd087a167c14889fa904b0254511843d044608ac630854088bb00fc25183ed1296154440a89991c7625dc12c845d09da20940fe8b0693bb36fc3d449cf85522772277c17509dd268e3bd8bf70ea1074610f81d091ff025447f495791660a6a482c9570bd523ee3fe85d091d7168404b48858d9219041fe824d04962f4a429c527055e343a41fc4ed021e13a23ebc24514a91f4e1708a9085f70bec119831a8e7f0d7c5e7454b8a960f245d38586825704ac25f469184661622345c3890a811a161208b948ce7071c56643dd8dfa1a3c1208bd90c820f6c1ee88030c2613dc2b286388cbb1a3c46d8bd9185e0a1c70d84248cab39cc3e046178a4e2dda250c5c10b8a1f8a243c5c50492291a105c177188e03620ebc551100a2abc4bb84ec81d3208423440d983a6073c10d81b0815304bc2b68655015102be22e88210baa28b204bc7ab007e12240578453012e165406c87b70f861e1c07484b50fba185c4e28a350e8a1d0c3a4874b0d1e236c34c86e90c4e2b5c2128c2d156a01e419588990f32021408a87d10fa61dcc0c28ba30c260b3400b411589922ec4309862d0cba0b3457989ce81d31e1c24484a9095600a41028ab10fb625f439b873b0d92236c374883b15762ad41be84bd097e00b41e3812f1479036604b84c5015e128407480d903ae1e9a06cc03f098a12243028673090e03641058115125d082e11e85970b2a163c33387e30f3a082c47d40e981d21a1475744a1807e122425484ab09422ac401f84890f461e843d68667899a132c262858f05a2174439b873b0d92236c374893f10762aec25e802d01ce2952250c7810efe3abc014820509421e2c3018852894313342ca858f05a2174439b873b0d92236c374883b157610941be802d1005121e69987c68417128469f874481b31f545a587d6812f00fc24480af012e1edc3e1878707a2036425a87dd138a171451a87450e86236c56b807911323a343cc40d98f6e00fc24487c30f0e1b2c55887da812f02bc3d080970f46036401f84b5138a1df444c807907a2122421388db0e8a20fa04bc0af0f42036401f84890416025c3c087c90f26171447587450d1e) (q (ReplayFast.packedGroup 6 0x12942448119001a1bcc1c08061089e16345998705160e0f7407a863e80c3003408c8489094a12a425585f30de60e041c4847307ce1ea40308b43160e15441ee84e90b3e0b2470981550016096c3c7877d0a2e272a030cbc900c201ac4078abc8de711cc725844f07f202943d487a30efa00a428b87ed0596090c102871f0e5210145ad88d90dd22ad4574805d0c8618d42b2836105b51a760b981cc8d27004c05e416f82de13a2332c5170f5118fe2ad801f0bc207f4274429195f61f6a0d0c78705ae1f6a08cc1a1094a0a4431f89e507ce20342348dc302320f7452c4291834212944f286f707ce19920d0c291034218fc0d089e50dee15bc1f3880d1b860dbc1ee850683430f9c2cf856f095212ac38a81a10fca0dbc71783dd00822f1a148c3e70522279437b86659bda27946e1863f8ade17ec00684730c110a4625484ab169615bc38a8d13001a0f9c31f836f0522001c1c48aa508da006c50b463f9cb2292a148c36f06620a442c643dd89be043a0d0c4a909562d2c0d0834b0c7d0ade3c78ba30ed10a461f3842f06620cdc7058bc8834312ac254800d13f613ac5258a4302f6344c42181a11b1502ae4cb897d0e621cf438e86970c4e02ac65c42398f3a1f1c3bb83dd0ec1080e377876c801b00341f382b7094a110c4258d3506da0dac65d86030ade167c4f28c35008e002c1788311052222cc52c8e130406027467685210b5e150c00980c7009e08e40bf42b7801a0f9c15b856f0d2612a42558665005237445ff8a7118711a4e2b789e507061bdc1b78bfb0a0e37041138bca8ccb00341f3859f0ade12a425587151696107c70580411ced18fe25484ab17a5172e096831884731e3c11c877c88c704bc3ad43dd92c62d221c1c57918b50ade00683e712da15bc58e800b0712286c0fa8b8b08e2180c3928e7c845b068c6a9400d995e00320bfc7770faa29743c540a99c6224a43ad400d8152180c3d6817f001a2c741f3896d015208b42f987e5001508b61f3800d163a25b42e5821f8696002a0bfc0a902fe16c410f85f30e0a1c54725421f8152180c00682a507ce0aa44ee85b1045a087c15b833f1bda2d0c508872508de08fc2b080c907063abc6f88784870707841708e230e6e1cc437986830d2e098c2e08db7160a1c0417a81d502762bac29f86770a8619945fa89a702cd0ade1f3800d163a36020bfc22d07ce00344b680a90c0618fc2dd8383095217dc2f983dd06ea252c0bf8b4308221c94236800b1822096c584417f85d605fc36e800b04b62c2414b803d178e11c434e854310621cdc3418db7056e1e9a1c1c0a9001a0f9c116863f0b7625b4349894b08c600641c187ef963a002a36fca1100151a4e1f38ded0822315231fc52b07ba00e2116c0a9001a112415585bb0a5600e425484ab0bee17cc38280291c96067c116847088c70f9c59f43dd895212ac2fb8029033e0a7414b825b141d0d5e17089e684730b845d282410ff9081e379889e840704c407780f3083500360068239007211242dd82b30152180c26e80e5976a29946e4400d84723b2c00640ab85c235a4503867d025a04ec103400d847200e4054860307ce080c3ed879d0ec21f1c179812f0ada02041ab86930d1e248432b86a50faa02ac072800d0eee1fbc31f421f87ce229c2388e788407004411c803901520f9c101821f07ba118c300881d0b3e1b7c23788a70a6227e240ec239015200e4008820307ba118c603860088c7118c08c88a702ea155427444639bb20f9c18688b308c608742d881cd02ea229c2388dd487bb087c05482390072180c1f38bb5056a16ec2cf83dd0aee15d401486df08d2229c20889fa8dbf034c06b8b8714ea09721eec60105e22c8c2a18555114e03246c4421f87ce282410f8bfd06ea1b7c65f421f87ce37641ba8c74840702a4008823900720f9c40e820307ba18fc10f802310aa37b466785c105a220c439b873d0d06189c65c8bcd10ae013c0aa841d0b62354c64380d890ab001c004825d1421087e1f38239002218fc01c8bfd0c0220c465580110e3a05540e6821f005118fe01c82af0c7e180401c8bfd03a300a465581d087bb207417887ef199e20c439b87390e7a1a0c3478627197236f4170893304c62b5c3a8875702b6131428882090b820f723f7c03907ce0abc231863f8046354c50481b088c7376418688b3196108e60548603094a12a425585f70be6118c31f84dd08921e2c0148dc9056623ac2dd87051c9611d42388b89045a0704625422d83b208e4116463f89ba11241f3863f0b3e1c5420d806100d609745c38e128c7f1124382878f12be1c141f38d8701921c54236453d80c2107226ec44907ce312403682b109ba112415887ef021e16ea231c0a90c0612242528855015212941f38603091212a425585f30a7a1c542cf87e502662b7c2a18e130a720e0423184ab095200a465f800b1c420bac020863e95bf00443a9878f196e1a94351868f112215b45d28b470d161e0229ec53d10ab1e743b087c7025e15b456f86928a7b14f440ec5450eb61f0414587968a7b1d4c3c78d09196d080e5bc82028517258c65b42038eba1dcc3e1879912c6325a054c28b01522e2c15485b71a2600e2054c28b17560f9c4548caf18b202a42ff85fb00720bc42bb85b5061a04642378469114e0d5c298853708ea104440e82eb0a7a) (ReplayFast.packedGroup 6 0x1cac3138813094a125c24980010f2e28fc30082f10761000624982f319f2000400a44a5801a108c17687ff012e02bc2bb899b07a2168c38f88d9102610941af836119f21e3a1d8c3b11001063666783d10f321e1c17989bf17b20b2c5598829002a063421244618b561c9c38f86ff10261cfc67c44058aee266a176c57b015e339411380230356088c2fd82db05d90ec607183b0802b124c24b83d10b4e1c8438f872b10e21a64409862701c618c431a865f01a2092451781e30ada005431641e3859a0c5c0f182be802b18c432485a70e421a04438801511020d0402d813912390ec64b88611059a0c5a176c0270846008c5a5800a8357001c0d5850c85b70fd429d81f99a0e175464741ab87e60cdc660417f866e0dba0b2c24311a2169c16587210e3e1ca4395840510fe21c434088d90dd2189c1328abb02ae014c1b0865101120bd43278be30fa902be68980af02fe003401f8165128a180c2bb84ab095212940d58b0f0a1214842d7836f163a35241c48e5f03f238ac56682ec84730b44641417f82fe02bc168800d007e07b44be873d0c4e0ada0bfc2db015e003401f81ed02ca25143018577094a12243e3879d0eee09241798237047205fc1ac81570db61a543138285050e29e418d818300f21e2c09285090562069e2d68d4482ff0594006803f128a180c0f68577095612a453881a7149605fc61e8b0d13161b7471742db815e003401f81ed02ca251430185770f761dac16d81ab0d6e14243bf85210e321ed216dc00d015e00fc0b2894503da1dac30187bb05a215dc3c88e3304922b245d141ed8a4a30ba0b2c00d007e15dc25484a5044e088c5fd8cd10a8102be00684a50ba602bc2448165012d075e43e8d2a82cb08143048b8b0522059428b85a30e421c7c3fe8891102634ac1b0835f19f206964be879c82cb1ec43f482da815f129400685d3012e15dc25584a9015e143c3f38551155e2b3c7098e210fd6055461e88210b3e2c1c11f82c9110502be3ff85d302ca2e2c05781a5001a122425280970b461ca4374872b0c4e1c9c37f87210d021bc410281ed03ae0d6418485a30e521ba439586270e3e2364393870d157601e438a83b106c2118414082050c8a2ae42c246458c4219422c2c07902520bdc202807f09820c6c164874f0b0a160c5838a2313a111861e885a30e3e23640158ae9001623cc19f86dc8763168c38f88d9157601e4140872b0c4e1c9c38682050f0e0b2c12186cd15722d6c3ae8ae9144619443b983c70762147a0f6c5a30e521ba439586270e3e236439386ff0e421a04378815703af1f0c3c08ab50596090c48e8ab916b6055402981d70f82154456783dd09d9075e26281ec82cb059425287a306b2003424484a5040a025c2d1871f11b21cac31388130e421a043788577095612a4322836106be33e43b38cf103ae02bc3cb8eb1098a150c26c833f0dba32fc50481dd08c215023b3cabb199e1dec165887f04ca2ae457486508c8b168c39486e909122ad438f88d915761c84395862710261a042bb82050f320bcc1248a2f010a021c0c6878719e202bc75885430c8a0f1c1d88862831b0b2c5f18a7917de2f945624165801a12242528205012e168c38f88d90e521ba4395862710261c9c37f87210d021bc40ab8a3d0f860bcc124818d145e0a1c55a81930ece1e0467881d70f82131427b8165015e31320b2c84d134e07a406b81648ecf092417982cb12d6099455c8be3005a2b14305856509ed069618484a504a6203458e8c5d034a002a16dc7911c6609242d5871f10262364517828703260214043880305b610942b283db19f1174e00684a5095612a424487670c1225141138a5919c62fec287854306b220742d187c50f721f7c1e8842505a227c42e9481d8e421ff444888310f751d9e3d585a70ffe12943b387a2901b381c4a547678e3e23642bb84ab095212240ab8359034e2fec5878e1f187a060c110853b0a8215441c4859f1c5e08fc12b871f10261c8434089bf0f2e1dec37787668fff00343d046cb8cce1b2a3fec7210e3e224446c81571a551f963dc87b50efe29b43b546b7854a094c6a4464587a2168c38f88d9084e0214043894302ae200431c86450d6e016c1b2832111e51f5630880e709791c6e011802714b2279238ac309034a096414f47058a8a1dda208c577136507e600d80190e36157c1c48e288233010400540d7872212f2030c9c70bc1003600687ab00c204641f3871501ae00e40fc8ec30fca1c14012811708e210444fd87ff0f4d1c16030811900720f9c5048705001a1f5401447e580c2046401c83e714121c143d647d58c122272382c3e708e6253c38241f995f6003403080d7023200e43d683e708e62abc62a8ded058d045e62a846906e2045c43040d78232035c14885171115035e08c806100720f9c239846908ce1c141c080d3129e035c00f880f0bc205bc16481f903fa2d0c2cf896d178e106411f814f00e202d459c81cd184d0b6631a82d88e2b003408c8061007215dc01189b30e0b0f9c2398e8718aa37b41a68d3b159d1bce2658cea80c300343d5806115f61eb2030c3e708e601846d085db0bbe203c07580f508da2d0c5e4406188e60034252811907ce17cc03082c7067e1bcc3f38b430f52168c39086f10f4e257c4d3470185460a62379c3dd155d018623984ab0952))))) (q (q (q (ReplayFast.packedGroup 6 0x333c38f87290e56204c32b862703ae24b44d141d79c66264a0d2c3ed1b35063e7078dbc822f03443f381170b4505962988b2a822f003400080af0e3e204c2ff801500720fb40148ec318c20dc408b8451000e002441085d5036214fc4cc8c1303de097472b82ad03950346057801500020fb401480fd001a114c4f2856f14a20bc437b8ce1104211e423b85d90baa2694683834f1332366c748800b03aa08fc01585a70e421ca439586810d321ba431387a102ca169c39586270e421a04393870d0d3221c40f080970efa0b2c5598cd9057e164406883fd0cbe0e5430d41658efa0b2c5598e6b057e08cc2c180d1097a197c1d9863081cf145c43240018f5602bc00083a9015e005407380011b063552073c00d0002114c0738164830f159c113416583ae0a4417683d10b4e1c8438f872b10e2224434c881311b2189c0d281f901d2092417989bf01c60a1c0ca81931002021432d84110681039e00080af136903060a681ac8003000406085511401030605780150002061c2ba86011bb2003407380390fce03040b287c10f021f0c262835c82cb02bc00a83a50aea180417881870b461c84438872b0c4e059434c868108a6063c3c285750c020bc41d281e30a8628020f1c3d10e4221c451f872b0c4e1c9c10482db0761063e1218b210596247455c8e6b17c62d6c1198053158a200409d865b01a20afa0b2c3d10fa205943c341878aea18046ec86f70dc20e1c2ba80251d46150458e88211826305c6dc40c18fce168c39586270e421a04178877f0fca061c4c98243059639ac0aa82a704ca0c6411781cb009e049414a844b0181039e0008575015e0e1c3008dd90bf61bdc37082f1004a00544ff8ea30a822cb42ea81d518262b4c1fa8db9182e1424064850f0b461c8434c877d04860b2c15f40018f4602bc00680150002063401c881501cd061e3db86790efd039e00080151b06039a0b2ca3f15722c844b88e6a81cf02bc00a8001031a1f9c2d1872110e21ffc39386ff0d02063c2b083dd030e078c10b80fd0b461c7c46c81f90e4e1bfc2b0873f0e4221c439586270e521ba43868681050211841c085310fde04dc4b6845f08ca37a42f087850592090c590891d02ca208c07381e7012232b4091812518dd085e370856118da060c544829f0016085c1c085370a62054c0aa891d0efa12a46cd42179a023afc10b41e3802a00a20c3c5a30e3e23640fc87270dfe1cfc1e887210d0221c40c683f318aa00a40f1882101fa0d6441d81e1129610a427b84fd005a3abc0c3860b12390f760578015031a00a43e883dd08c20e0429887ef094a252c254c45f1bd112966db878718fa1b34153875c88c31184237846b092f3afc61e446181a626a4407853e87bb0fcc49f894b0f0e2e6448e418f815e00546c18600831b360c4f24001815e00340c6856f007220540c6856f0fce063c22980010f1d078e38786dc800300043d4418f801a168c39386ff0ade15843c887b70f6a275427b836108c1063600a80af092e1ffc1ee8039126a1e3c22980af0fce168c390872b0c4e1c7c46c88130dee0bc45178001002a0c3407e868108a6078c09b818f197e06321eec015094a154449a83dd1d1d12963ff83d1015e125c00a830d0dee0bc425287970a36168c390871f0e5621c446c8627147e12ac284850706b2055c24980fd01c625c4735831b062e1dec09782c9197e1d4412a84a889571ffc05784970dee12943cb851b0b461c8443883d106de02bc00a830d0dee2fec2978113001a06fc0ce81c10896336c65f8eb28953366c1fa8ead1d8e178473a827c894b09242d3871f102626fc0c18d22892f02bc30040018b461c7c46c81f910260bcc5178461032a13d4000815683c71e6470787d110e2038c34c83d1147e3adc1248287010a18540af865f01a2078a1d4c5751365057e00b862d0c26057c0428b6685b71ca4374837c83f30d840fc40e78b12161c0738970844f0654636420584a6081210ec1a31b150816048870082bf18d4306808502bd07e6249815683570bcc3cb40bb825e1d4a04bc4970f550056057800d002a00fc672857b044626b42fd809707da1c6c67185410a4216b4339839b0abe10ec23480191979025e0578023001a005401f857b19ca089c0d580271a4d00563d580af0aee26cc05780270aee266c1028039012e1f9c00a89df05e21bdc25283ed017607e416d40bb815e15dc4ef86f70446087411382f107da00e404b899b0046009c7098d070a86037c2cf8a09047e1694390871f0e561a0440986270176169439086810e3e204c37883a90ef61e5c1658bbb1cf50ea601383a88177052c11f87991b6e36f41438d43039601e405d843a894b00343c882490b4a1c7c40983a9850e01e46a04015802a1e8a0fcc5770c0217ec11181f919c50b6e0118b95001508160578577040a0034672871b0bf60bc411382230dee1434683853b0a1e0b6c00580df08f2150c09b84a507da26645048469047e03242d187210e56189c39486e90e4e1c3434c87a103c61df455c8ac5144a0ea425e44a5804e0dba24bc51b0f4d104657981e285db2bec3dd4015802a02bc20840e9892e2f1200ac2ed015e00e400a80978046009c2bb855113ee384c7108d5b1c8a30f4074401588a60814006842305da1ffc05780970fce15dc4cd87a907a2168c38f872110e2) (q (ReplayFast.packedGroup 6 0x8544a342d3835200f210ac48f0b860f4c37386e50dc61b2443383fd07fe0d0c10a85e88227110c15882db00da2eca078c2b104a625bc169811301e1177e292825313a5174e5cf8a7082b3314c1b581a30a4623a410e8a7f001609644e68ce902b1160e1548a0a8403080407c85828b0b080407c84ed0b070e741998c15003d15ee1f4834b083e0804276456d892a122c3cf80010f2907c61f2872f1412167c005834b02ca07c2030c44307da30fc20d84f500c233fc25389888a6f2a343a444a98f3e092425444fd80321212277ca370e6112ce5808754895308f43cf87e30f9220b43b1439f87e630f40d48a72807b1c4401e8ba686b7125447187450d1e236c4f58c56869322d448041c9892a22f441c81568237046c000808f811e0d6c3d8408f86b6276a038c9470ead018627a88cf004a33fa020c44309fa180c0308add10de023c0e4807108f611cc22183e50b3e0d2458d84b7023e10f41b58351083a01046c0434988860f9469a884b06d6011c1a88d8080e307240308add088616ec154886f07ca30fc4de822706620d4400d894900e1089e1f2843d0872047c25441c980c213f40e4834d0696089c4de8acf02ea05ac00f80650015089e4e485d513f1023e22180610b760aa456e808f039213d411389bd062312ac67f4227939205d456741c980c213f461f89c90baa13ba047c06115ba110c43785bb0552023a04cc77b16321d42047c443092612cc27a406189fa180c22183e50a4e16bc2928099127a018404a8a9f044e13d41dd87350b1a2e2425b896f0622070414e4061811e272461f89bd00d6007c1cf8060811f180c22183e5069210f421c808f0126006440781c9021e16320e4c019101e12dc1db81c8869300745a88479003a2d4461f85d518c2072642a8e110015026629284fd0c06110c1f28099187e16342ea81c9109610f450a821998c214e20e4c099187e27242928443092613f42d785d91c3a05cc6f783e50022282439a86031226008c0d882190391026629284fd0b5e149c27a84b30a6e094c04c89c90bb2387204cc44307ca13f430185af0a4a13d404c809b0ada10e412989bd00de0d245c185739c3a007a1a4c39f0692043c00584b718fa009c4e2456d8662233c0058027062631f229bc52509ea149c25980990a6e34d45a8801b08f601c44de453787ca110c2938b430a6e149427a84b3013613f42d78603142a12dc013856d083611ec2ea87f906a115b604c801100e2006c00c8351047600240c081c90526167a29eca81162d14de5998473162513d622183e509e913f622183e5154216e45d585270a4a0abc1548493096613d65b0884a8967110c1f284a90957009408f88cf1a6912a667f809d0836001c252c47b06a1124e1f2841d1b0200f4003884b0eea10f223cc44907d614f223bc5dd1546177a232c449018e030c21080f3173511862a38c6288bf18145504451812a01da225c179003d10460a38a7282c3058428e854516e90f762fb8d7c87b7080469843b38a4a16da1d4c253055601b42248c930b7606f40e282970752031a1d8c52513a50ea674c80f084532b4c114433d8b3a0cf21c1c4b3000212e21aec3ff06b70f4c1e887be869f19543e442ed87d20fac00542db80de0ac42248d15018d0afe1598bd485231ef43e48903187e16ec33a897683331e7c3c6842305960bcc1484021833219ac336860f00420f6c249835b08490a4655887630d1e1a9449941498aa220540a483bd09fe15f46308e2a829314e429d833718c2377429184ed02921b646b783f11b35089e22287f6842f0544436853b073615020f8c59d104d079e1708237131a0c5a0a7c14f0b3a23a428485730a622c4401441e391aa1e220f0c5f30bea048a0ebc0010a82054450d8cf5004e008c69441c7887210f425684af008e002c014857710d906362ba856f06e105965c384ed02f205c467d8399003d045e407892281a307c46ad40af8206040414340ab82f213a200ac9e506120632006c52316ed000600680af002a000401f80d113ca15bc17886f7015614844fb8165031a330c08b83ed15aa366c21d834f02aa111c2738543038e1c7441841c799661eea08bc0010156003401f856f14e202bc4f286f7022e0dba055c001015e003401f856f0bf62794068801503ae2e3c66180ab07da11a421d81c70b5a1422055c00d00020054057803f01a2075c05541c7838e19cc72841d793ca0634185838713fe3a545fb40ab81a2003400080af007e15bc2fd89e50dee0bc400a8453022e330c186836f02262fec28385250b5a16bc5e58c8900260314002814d028e34f429d89c30702150c3d6855f03c202aa0d2c7bb0f221dac1688bf1192d0596006803f0a422d044748117108e2c747634117801a0e0c01f40e78a4a24e2068c00d000200fc05789a0800300043d540398d322c12000c001007202bc1d44001807200041f680af1a0a17ec1c38b2c808b01143c840398072000405780150052355437b80e7015e26d401cc0af002a000401480d100721bdc073c11d1a8100e605780d10072003440a80af002a000406889df0ac21f9c1f68029022e026c4308359087600342d187210d3217fc0b28c6108a211bc29f8205019207542cf823f0f52039c2c78eaf05960b1208bc0d10fce003400080150052045c48b8659071201e404981a50b4a) (ReplayFast.packedGroup 6 0x15b43c942bf88920afa0fbc525055225b4008818196ca24440fb81808877095446a40bf88762e2405f467185522f5230dc2af0fe112de1b5850684eb03d40fe827505d112be15983b288a3148440a443380fe208c2ce82ab086623fc0094433888e0f941f882ab08a110b63018a5082c3202417081610e6d070e4118841085a2f520a4c5271b2d01fe03f83e5029105962ce83b080ff0f3c1f683e500fe070c43e81648667015c43a891882cb0f940b283ed06661ea41e7807f05e2333c08684330eaa1ecc3bf8b170b8e228476044338ea62afc3be433387da0f941e7816500fe070c43e83e507da1ea417883cf086626720e1c603133a180c17886c90efa070c19986710e7a189c4c984ad87fe10fe02b875288671b24759877d0d1e1a0c3648241124a20ac0e182e112d6099419988e1005a190439e860b0c4e07a2199c5bf0eb2206c3d941c38ec2206c3dd407f9aae10cc0b283e507da0fc41f78823079e0dc40e185ff0c02180c03f843f00f20ccc2e086710e6e1b243478eb310b61df2199c7610f3a1e2c75d87ba80ff180c00885b10b5a15dc19981d11d8e05340e9807f047614fc00e838a86671eb43be84ad02aa211c19944ad8f4a16fc17088e10e6e1b24341896b1d65070e21988230b3a10ac2578029095a17f42da85b9143e070c15a44ad895e17cc0eec82303ba20c2219c3f107de10cc25784ad086a38fa219c59d0c0210cc606849b8aea38da219c5ff02ca18042ba83ef0b3a0dc4655809b18e610fa0b2c16509362dac4f283f107de10cc25785f31c5d05964118a510bea0f8c4c8816487c733741b6893682cb29442fa816507da0f9430182b50cea1eb4199c7a50b8219c439b86830efa0f8c58a88c882cb16b421685068293186c3d0410d91ba1544135852102ca00fc0a4883d0c0616b425b833307de04346ee8aad0db220e41c5801b07323ad2086c3ef021a328c48589c7160d12de2a88c61021a2d7c29c4333887210f408f8a1519ae12da0a4c16504d6157430185af0b5a052465288230b3e252c21c843d04ae30da0b2c26b0a42154422183e5121a167c3018333187e124c39a8164866714841a584f5008e002c12c8151013a14fc29d8023136d09ae2a888dd159e0ccc40a844307ca16ec2cf826b0296046459988608667154456784e706662b2a471c52715ba004434548dd8a4e010440a48d584a6095c6b78ba08447088c587817f17190eee4a2856f130204841c1866b143a0eec49b48cf84861982464c75b0e9a1bbc3a7488385320a5c5078005035d17762ee89c71105210e179884291871e941e987a091771dbc1e9876a844f10e421e8227023e33fc20e48b58f4e1df43b485150f5114f611e87570f021e4c29e88de8f3f1e0c1e9877e809b0134005409981321e7a459c5fd024217ea349c69308991fd629287f490ff095443f489d929610144118e068a6f14dc51a487d913a2e2c4dd8028907b20f443e41fb855e05dc00681d303f605dc5d7489f86d6366a44bc3f71411222e29389389107176c54385dc909f01a4151827889030004240455d8aa230ec42e884f01f20592031c063001502ae2ae80aa8ba72a542e98bd106d237421dfc3bf0705112e225827690ff095c67d83330015082e2938011041521f62a8885d0bb603e400f81fd0b0a2b42437c52515b920f62ab85db107a0e74086486d80120cec67d48658776047c0144863854e35c2430c4e709d22b2c36c84d7077214ea42bc8e90a1629cc6e88a46909b2b2c27645878a2215947248586908709245bf8a2e907314ec1dc853e90630fbc1f6882d8a7615041cd838a9053208c2cf4827876a1502411c3f107de002a40ec449056201b4061480d86da2c6c69a469f804a009c1894143898a0d0c1a286fd07a6170c46185630d3e19042f481430e861aac5ae8457006e0eac35f47ff8dce1b94364889117ce31dc5f447fd8f5a042e3d3810b0f511fbe2b18c1e8da71a343698dff13051f9637888711ac5126e45d85ff1a42289a16cc49b05b11f56364835d0f411f4e12982a51612008c08e81af18d11f265ac89e88317132c0c541d19aa6008c0e847c59822027c316c11101f507fe21e862d087105f60ff817c8f7f15bc10e8bfa8f7b009c2b889508e7f0e6c677873e8abf07fc2af4795891e1eba2e7c5c10b9d1dde6b7850d11661dd609089b88ecf00a45e78b90893b0f6424e4763812e168a39fc5310a0d1086210841f07ca113a251c0d308d903b644b838709460fb423380ed0ae227fc0fa880f15991c7600087be8e331f1c3df87570f021db42df88e117da1f4a387c51b0f691c0643c8ca88db7060c48246cd828e06b234acc051072302224ec49d11ba301210ecad30a81056610e81590346314c422811d05360dac370467988e239f2339c52501c119b62a885db09ce0e745c0466b9bb217f41df85fe881b27242068d248cbf037432dc13301f5195e1a8841c893f0a9413c41b5846e14740da43a397aa19d463f42f794e60ce428541c191ce03c464d81c10025049e2478a34821b1544592407f83f608ea03ec3cb074500e62e380cd024e0bdc24f807f0072043201dc24307b2033c03e805116c600ec3434629891618a232ac44d0b69194620e839d137919161298d0e8c6b16fc46488e08c5b10dc08f8a4a8c372b9c3d742158f4e25843a987af091e))) (q (ReplayFast.packedGroup 6 0x154401a80d508fe011c5c3859f12da0bac12d800b02a62a542d7807700eb01d432f80230616026c524415389be0cc42dd828d087903565c380d502a632841f284430415054e06a8b870aa2150c0a9844903ae16741f583e9080e002c0f081a50b5a16cc0f185fb1856027c6a583b71a7907860f087ac83af054c06a80470aaa167c4b6825b00160d2c54a85ad03ae15d4298837514dd075e0eb85fd070a33720a9c0d5170e054c2cf820b92da1cd412d821e82a7154406a8047006a2e1c2a183eb02a6137c205840f0b760aac3d681e105d61f14105830b0cbd082e2ce8601053e34f41db84d682a703540098b8702a601ac155846482a703542a983cd008e00d45c385510a86069427083e906e60fac005859d0e321eb40f081e3013e1c546a5820b05e20b4410e85b9051e054c0ea877d0b9e1cc434b8a06843b0bc41e785f707820ddc16885c10b9e1cf4313821d09161dbc5a48758843b1f243d2420b8bfa16bc52441e380460c2c2fe86010b5e220a0f0c0df0ac215dc2ba802901fa0b442e089dd13ae27641e483c712e106960238551017313ac0aa87ad0d121df2032c551008e150c5da80651b9102d611880a080c31e943a986290f1d011e0308253008e15545c381a5055e1a2c0bb820b1416222c29388e3017202c405a827f192a13ac0758ddd03ae07262bb857503c200a20d2c06104a603520d0c2f31a5d053e1798d2f0e9903ce3dd85c103490186030885301ab15442a180650f59034e3dd87b31a5e1d52064c72f0dbd01962e089fd0b990186023859f10a615541528b71188e1f4c584804900160cec030830904522272030c1df005215d42a040478aa200d43e6854300ca094c11e80610a4e011a030c605111601842db40658aa200d42a1885300c22dc44298bc300c31f34152823d008f38b402385cd0c6e1cf431385630f32325c3b940478fb611744aa88fc806b1554000804700ca0184389803480c3155402380650e26148403080010aa218142e9865480cb011c0008b870aa601944cf82530192252c1fa83f3001605c40d48df9188a054c15185350a66393c691869f053d03260238065133e154400084a101921f8c3ef8db5115a1f6a032c065019300042a884a10a8626c43d540658002011c2a884a10aaa1f8c3ef8bd70f3a01943ed87011b6a01861f6806080cb1f8c71281a080c301841c48d5d06d638245ff8b8c80c330cc4cc4047800215442aa8061008e0f9c23a8d8500ca03243ef81e316790196030804707ce155423a8d8508e200045c385210b3e08740a7825d01aa0194453841b1b4e0c0c25c40c98aa2011c1f3855508ea36140008b870a860324088844501a61f846d7825681a7169c399871f0f1a1e04713877a8193000459e8555008e11c41f380610aa615445fc80c9029e167a064c555008e11d423883e700c22e1c16c800b01aa0194453841b089e10bc6208a4a808f154406481c9008e1f7c3c487b915821d7a023c001167a150c2a8800100c207242aa8521043a12845c381ed0052034c24c844d12f60fb44cc84a7047e35742378469108e002c370853101e605540238ced0246060c17882690f761e74444895a84d3173439b868304d2173439b868f050909a63bd87510f220b5c13444998c0a217a0e4c1c9093108761c38571043a23a224cc0011679072606481c900c10c0e5c380d3094611a4298842f14e10b661c387bc83931eac2a880010c0a12ba064c0010aa2150c064878d0c3e1e2a064c0010aa2018425085550aa603243f187bb167a2fe40f18c53117e30bc1de80291a16314c1ac81a3054e05643e381c905e2218a0f1c7e309422f5c3ce85a70e3e219c40985eb145e15840c18d8a819300042a884a1131d01862a88543019201820d0c8a50bd5032600084a10192168400087e309420be443540c980021ccc3c687870fda22b4390871f09322244433889305b101860008551170e0184064803f180103261f3811108921eaa030c0610aa2150c01f87b90fbe1e243af805703c5018600085510aaa2e1c2a1847108ea018433c80c91c122c9a064c00101921f6c3ee81a11b620be42de40c980021ebc00084a10ada1eb2030c55508ea11c40008551170e009c3cd837100c212d43d683e70aaa11d45c38471122a0354005896d019200042a187bf0fba1e1c3cc83031b111efe1f3855508ea2e1c238891501aa002c4b680c90002154425085430ada1e3411e8d8880c30f9c2218da700c225b470b456d8ac615b43a18891174a1df22b6c3e70bd2202c2448915164e0354522856c8f37150c33c471388ea37f233cc7df0fc233543ec447981aa002a23ac3e707120d2c33c42578fbe1e243f0879b06060b5c2de411383ea1efa03bc0950556004c42480f100ed044603584750835028e03682b10892004c16d8979103a044423c811301461c4c12b834d170a23c413d4479903a0ac42248979022211e46c780a290c301b46f04845812a13d240dcb430e4a308429c481585ce231a3bbc44908e62ccc0358d188ba71484527885f1aea148422488ed0ba62a1442b44838c0616d2131c8cb04c510de1558095086e167447b8822886f0aac2238a9d0fee1ddc24184368eef111c3fb836d153a04844ab884504b2096c3bb44379ade10dc4e647f18242296222fc04108bd1d860368b9c8303149415481808adb) (q (ReplayFast.packedGroup 6 0xdbc1da81f50f7911e62938644878f0e245888230877315143da4387898a1f021c0cc7903590c960aa89ae85ab2c6c3f842918cee083a127c325158d08065088ed483a30f1c24684bc83730b54107419996220e0c233417b8992093c31e417988361074100835082eb154442e8aad0bb61614485416b847e20d2087ce4310d20a62070c0090771026641f80d107ce380404c83e70002167c0a5811916661074302810f0b6902662218099115220fc565838701a20dbc224838107ce00040bd816b095203843be817902e206620b5c16b02ea066600f8479114d05ee41f8acb070e034400084b5182614ec2be852118be142c6cd81b9056902662248011107e2b2c1c0838701a20f9c1fc80010c0a16c42d68473100a34ec2cf863f0bc2122425a823f0dc2052c60d80190a7605ec2b081d1030602640cc8290813308f42f885c50e962414313809886f3131c0678a5f15b20de440044ef89de25f2270c7490dd21d1446d86c9127e30b419083d70fae295a26fcc3d0b3d081e68d82070e6d1266036849889bb10dc422896f153a1cd45c440ad815a13d226bc3e5129511761f284431a6a10f408f845c877314ec29f83b9071512e6155837485b70ac422482db0ec1129e3d28443088e17243e687950f421d4c4a386e70dca1b244488b7d17ce17443be81f7809e07da251cb0d1b0a0dac36e449f8c0a039a19ec999186a10ec1c4836b161a0cf20fbc2c908fd05660ac81f687670aa430283b2893311d40bc889b083a09e41a58c3488eb09ec23a827e88ff094c24f44758af630d2237c9c905ca11f44e4855b02f211bc13e8c3508e30d2c276446f939205e423e855b082e13b2232c48b14d6300a1e2c48d078a12f222fc2f113c9117667f8ec50cad0cbe2b3832e886b157441e442f8f4a1e3c2e38e8c881f1e943be87a108172c543a944078a4a22fa05fce81017d0c0618089f2842713ec10984f687f70a8c5c243f5906617421f8c44305560a9424943ef92aa2832019c033167507de2ef81f682b30aa40ac4181830205944b643eb8c060fa652883ba81470afc0514091854a0afc224806d0026030c16d8979012204c21edc11d05da252a08ec2a504a606a414b885900ab047402a43cd94123b521d2c1ed045901de223807687430a7c2cf439f940a13d21c8c47707b630ea1adc7cf06b5050e24783d30fde1d14364814307f90dd622485ba82231124088877708e616345998e4b101e09d40878acf16850dce26e803e86071cd424283a105d70e6429c428d82b60a3418a42d98b2231c216bc521199220fa14fca2102e20bb2147c54905ba058c5b98810851b16442ca859907f509a62a28cd284bb180c2fe425b83520bb42cf4077886e01da12bc5e30a79071e00081c6847713142c3423180121d9a114c5a10ec5087e26288c0843b30d470a407587de01d2089c56f02250526004814884170fb41cf41e384b223fa0e6c51116a504461f38110834b095430d418784a6213a09bc511030d036e1f9880680e70f9c039405f8ade14e2005c05f0015010e021800a80930124005402b8056002a003c00701b5037600380dc8143001c0504005800a036a04fc00501b90276002809c80ab001404f40519296208c2ce80510536053414c8cdd00aa2e1c41c40558b3a01441f8829b10460fbc76383e500aa09dc2198d1f108d01562ce80510536208c14c8cdd07e20fbc763814d01ea09ec17585c9034a20e2028c1e310460f9404a8ca509a2026c1f88095086a0fbc2ce80510c0215d47024051904604dc1f283cf05e20c2466e8a0300a21d743a780010eb2171c12187550b4e1c843958ac30d021ab4313891d15b634da028c3a5079e00040288a9b0f0604bc2d387290e56220431086e90c4e015424884c306361fac0e64051879e00043bf87b30b8e0b2c12187b70fd21fb45e08b5b0e421cac26580510d02189c30689af14b62f8c43b41e390460f9404a8ca508661d7c3dc878900ae00043e582cb0486099434386f516f9078653c874c83af12445de41cd92e20f4c1c88624834b15443d6407f804e008c1c1840480cb150c2a88035008e0184032807f0f4a16fc3d6407f8f4201fc05cc7a309161e9203fc07f0b9a1eb203fc7ad011e1cdc364873b0dd2236c26884bd0f461df421286b3097501962a887ad00ca149c56e8543006a011c030807f0b3e08fc3d0877d017203564f487371b9a1d4a05ccb310eb101860328527008e00d42a980d500c22b7422184930b060d2c27a845f19422ea40e3406180ca3254032806101aa149c023855112da167c12d800b069602e2030c0350f461e941ec806082a70f6431440d580ca149c02380350aaa2e1c2a8854307d60fa464a800b02d613ac203840f0816160c3d6801105d60b4432f85cf00461cdc39e823b0d1e189c0e681830f1e28bc65b8b7a80cb01940238b3c80eb28a421c406580ca054c2a8803501aa11fc0238b87034a21f422385b110920bac03a41a582a6035402380350aa2150c0d289dd0f5a1e944f487370e721cf4364870d0c4e1da43d0877d046e367c1708969067e16b454a41538aa200d406a854302a6075c15587ad0f46004c3d289e90e6e236c3ea8c03009e01e406141d781aa054c2a88035008e150c38c87ad0efa2e9417087370e7a1b243138e4712361d4a0d2c3f712d9054e023843310fa) (ReplayFast.packedGroup 6 0x2e406a85bf07a62fa439886a908ae1cec37487370d920ff40e880d7064600bc35d864281ab00f400087a50b7e013405c83d317d21cc4354845b08ae1cec374873711b61b2425d838702ae3334571832d0d6502362df8b0313d1013601e804d021600043d283d3011a03543be86350959035615485bb007a00043d283d305a22fa439b86c907fe013c6fb85bd037a21646348a0519ba0c241b38074811b0134085808d0a56233406a404d8216023401e80010f4a0f4c2e4810f0b62047402680d512960874215840481ab1df401e80010f4a0f4c25680d50d9e15143138dbb01510476129877d133a1b24256404d807a043c2d8810b002216b4200882300021e941e983f90b920474184830b12fa354c39b82950d9235e425683ff0efa013c4b2804c823b043c2d8803d05320a5c04d8431033e3544014410f90fa00f206ac03d000203543d2410b807a111c04a82ab07f2298403b81e310460f7454e408d83a60232068c065199213a2046c08d007a0a94028408d807a00041fc840e80b7059421b8158805f0f4c39b87310e761b2435486e907fe116c4a38ab5005e016a01ec08d01a200f40ca80b9011a1ebc2e484a105ad034608587ae807b0fe40ca808d007e023c01e85c909422cf429388f8811b1ebc0a9803d16de17241d9403d8b9207dc24f819502a61ebc2e484a1007a1d143a186c9112226ac2e88543059211fc498804f07fe0d741e780d11b0900f60ca83f90b9207dc0a982a504a602e43d784a1007a17b42f482f10ac22264634810f0352137c04687a509620e141b483c107861ffc64f403d854a094c2f6811d089a0bc433a803d113107de0ca80b90f5e172425082d707f200fc0a985c909421d143a187d5112207da16bc5e90ac61ea20cac15307f2065416b803f0b92129a16bc153032a1724253815307f2177c19e4195832a2cf20e7c43f0ef906560a987af0b920fe42508433032a073c0ac803f0f4a123c3d4877d0ea6158c3628b7c839f1ebc2238c6711d61e9a0cac7af032a10dc22388eb0ff9065639b86c908660fe40ac803f0f4a1d4c5be877c806b00d401f41538f5e17242508aff02a61e944be823d0e7a224445e8627047a1ebc2e484a10f1e1e8c1248cb707da2bbc3a9415395fe1ebc480878e829305344164035806a0b5a03dc2f307f2004469787ad00f6054c55f814911ba073c3c0407b85e634bc3d6812f157e1df43d3807b0f52039c30187af0f2a0d2203dc12f05e609242e3828107a6114c262842f0cc2210c34686a30dca1bd40ca8193050e0c640eb81d100f60b3416783408667180c1ad87ae823f1df43a982cb199e1e841e9833281df03bc09a409d87ca262421e811f01390e6e1f78a7686232a743fb848906b2254c2f44221923e22ac62840c18442030210ec94b043a31fc1758c690bea150429d839b0abd0bae0a381ae843b094c000893104f603d46e5881f05de31142ba81f3193a14fa04ec09d1d8a08720fdca0919f5024e2b08001062213f456682eb0ac2000440d81fa803b007440d84ab0935007600081fb187e00741cc8acd0a7238ac2ba8a290052024c425469f89ea1802274c06509d11a464b8831c80b3014c02c8816845b149415486eb034619c411680110162101c2fa829c8d13242401f4687892a1db204cc0350131125624a848b0cf31ebc32fc0010f4902e605c8e670f5d02e600080b88caf122c3d1465592821da21b8ccef196a0dc2322c47b139211cc0ed80e0869f1f1c3e0834f1a361c7228fc32f0a3d18de2a2823717e507de0fb85d0894f129c6f54311903630fa10dcc3f062226f20fdc3e5088630fc39a848483a7111c2c18013072e01da0e7c1770a4e0abc0e781d3043607ec60c893101b118a6097897284b32e2c2fd82590bfd156e486855a89eb009c0118382850716642c9885111b20a0a208c41109d104ae5208b2902550a2e3c7875305161e8a235c48908d628c2188c31109e90c4e6548aa714ed0966662831280ab096402a461f9daa1f4c67344ab895613d21cec39d08bb2d4422e461b99ba17d42fb83c08933112415884988bfb0be43d743f18ac2158c12e87ae86273714189439f873e0d2c1f8439f87ca0fc44b6839e8be301b44e485d90559103620682ec8bd705f413e45cf87ca2cd227ec01d09f9172e2b78a1a8b7b05a46fb43fb84a60fea156c2ad1b2116d676a841a893301b424c84f905d916ce013802317a5168602082b5111d16361c180291bea17fa0f0c2f91632078226ec59d09b9147628e87168b0f0bb41f281a905ed16160bb8c43055e21cc20a84748afb251c3ad457b825e228c2d545678ace1a42214c9e110062312141c28308510d6e1ad87a28adb20ac30542df85be172a2adc7230a4e10d2286c9ed0f6d0e1e1c387c2860f1314183435b86b61d4a02ac29b00aa0a5a0dfcc3504a6143425b8c89037e06f413f45558a820edc4164553986a09da0c4c189032a1dca153c3d31101078e15381e28a7b238c157805084570c8c51d42238d3e0c4c11582228a6b1b041bd45338a4a15bc284819d03da15bc28485070002286c39f8cef0a7614c600e8ad289ef11bc20f834d06962e0c6d144e799021b8226ecc9302d20bb225ac01305b50e5e1f2844909b902ae56780ab0aa2139c56583971bba27246f444a986d6143421c8d5f08790ce62cf88230672)))) (q (q (ReplayFast.packedGroup 6 0xb443148752812700043d283d90b8e180c2ad88b480b7108c032878f00a7004c02d839703e2180c029877c80b707ec13040538f5a110c24989dd15da1c24029809300b507ee301887c83e32234550839f0a55041e29588e682071e3c1248c2914ee2adc5a340f78ac6041a032c2810f46007600083e508860194020801d043613f4081824b159a03dc20b848509260e640fd41038886149c0298102803b010464a801c815b110c4468aa1175a0abc0568527073a124a056c44307ca106c61f80ad0435052e301847680cb0f94221827300ca014c6508735083a13b40a581f110aa0462139c44307ca14ac241888f003a092c15a8e85079909863d68255801e1e820d6c41110ae16cc0d64241848229a2126c6e50115092e22183e50456117420e408b817612fa02ec5d3056a317a022c77f008a0b7c018893300ba33dc045424586061062116c3d91d92109a115c4430ca1089628e87d10a321dc2111c3990e81087625387ac842f0f4c247877d03f31b1c3a941f792e20c7417d82dd0c5d034611b851706aa0c74068812d144a147a0f1c41f09ee0d342728de8806f145c2b28cde806300c401b41d384a62e0c0c38572837b0a8c1298b83030e112a0dbc59509aa23ca0d4c80f0bae34720cfc5510c8a05c46f4834d155906562b7859f1b820544413821682ff09844794115898e04520a9c2ed112a047209ec4db04960a12085cab50215047617685b4821f0a7c27b841509d9042e51284c08207223c1f284430926107413984ea81d3180c1dd40d596920af4548406b88361064035834d0c7d034618b81030639031e12087210d02099439586270e3e204c5f189251266005c0168646811b180c2ad4061879225fa029c34d06960f9400080610b3e0dc40e3404d93de05fa01ec2530446137c0d48c68806f00b4143402f8f021f040b0876c801f014c007804d006e00f400087a5005e14f43d3878f011a1ea2017c053007a00bc244800f009a00dc00087a507f21724063852b11ce1d4c0d0878e818f019406880c71046167c61a80d5088210e422385ad12261dd42ff40d598c20cc442640c7801205c412a8a0915a2006c6e5872d056209da057c17109f2100c276408d898a0352017c00f04be00f400087a5011a12f40e883c912fa16fc1e987310d52115c39b86c907fa0c8c29a85bf0c9600ba046caf90dc9014e026800f0172097c3d486cb0f45003e3be80e9011a031c026803d00021e9408580a5088e23ac4ee80af0b7e238412085bf07a61cdc3378641099613342df835700a6183c3158769001e06da085c03d0002102c3d240e9809a1ea2057c0370f1d023602687a9007a00043d28037009a031c21180e9021616fc1e987d10f2e294c046835716621cdc39e80530d1e190431384cb099a183c327810f015e0bf46b4410f8116216a085c5bf098a042c39b8d1a82170f4c32082410f1d03a60268037007a00043d2877b0f0e3abc3c280d58b7e0f4c68d85450a22081c39b8739198e1be409e86fd0e1a08241268343068a000c307823b0d822004248837b0f91031e0268037007a00043d285bf07a6172405c80c701aa042c3bd87871d5e1e1468d85451996144439b87390e621f2446d888504120a0c1d580e90c71042e2df83d317be1cdc398873b0d92236c35486e908ae12ec0ab83d7065a043a06ac7930f020d3c1c38684818f134405c803d00021e943be82e101a901360268037007a00043d285bf07a6031c292856f13ca25f424487310d521e3c22b83770ed2257c64240c7807a013401b80010a6615bc4f285070a122c6c06384b7145208942aa40c78d3e0e02026c03d0a66031c01e804d0bee17d401b83f900021c6c28385091ada32242cf83f7029a0db441840c7806e14944be873d0c4e0b4415b405b8caa15143d3404d807a260401b803d024237645288382806f00f401b804d00b6042c203804d006e016c01e843701720aac00087a50b7e25f400983f909ea0f4c39b87310e761b2435486e907fe115c25f804f06ee0494063811310ca1a4a085c437055617cc1df8a4f0a0235ca02dc037007a15bc01b803d00b6337445c803d00b600dc0268437017200043d285bf07a608b44be87370e621cec36486a90dd2115c1bb804d007a00dc21b80b919ba0bc415580010f4a16fc1e983f900261da41ff84bf097a079c027812507861df405e861b04a6167c44b83690091016e300803c809b00dc01e804d1ab200f401b85050099014635b8a2900a233742bc810a80a30a94129805b113231a402882d282173374080c3e306da208c6c68440814f15bc2cf89e507c6208a026c97d0e761ba405c8071097e1cdc0538752806f013408083f9089a00da080c2d1009a1e8c3d480a501720a0401e80010f4a16fc1e983f917d225cc39b87310d92236c3ea86a907fa2aec0fc8ae908ae0e3c08080890456193a06ac5bf07a62fa439b87310e761b2435486e907fa115c0e880d706461aba01bc2d1007a013405c80010f4a16fc1e983f917d21cdc398873b0d92236c35486e908b60354085863d006e04743be82a50faa25cc0278947024a36943a9411d89a202e412287a3127e0c8406b8a5482170354268803d009a00043d28be90e761ba405c873711b61b24085877d0f46043e0ab86b31999042e02680b9119a29f433387a281ab00f400087a5009a) (q (ReplayFast.packedGroup 6 0xbb4034841d08362d0c5668cfa80d309c410040478002011c0b884e315960bb4111841880a3009402887ac80531eb401280290886014605c897d0e761ba4045402980020094005802901de01bc028893104ee00742ce8c35016a001c0e487250489014603780011b9609bc1778a11188a07cc0708ed4805311d413d827f0b3a0142012c2b1004a00a416d8375089201b424c8af10c06004c0e281a504fe0bb4028cdcb02f100a601282610c06258405c802504c2180c15885b70a1e2584000808f0ab6002c69c87a50b8e1ea43d187a7098a01a436b836106be0144014825d093608143c7842f04921bec1168837043d0146262860300021e942e382590bf61e3c217849b04921bec07e822d026e0214214402989ea04842fc8051005101a601280010c06156c0058d3912c20ac42b083f1127622cc27a858d00a30c341db81d30aae14e2012c7af004a126401a87a5091e398401284990f42002c3d780250932011c30b8035118617143d2848f146a1d0c35587450d1e1b2415880af08ae395c1bb8de3037900963d7800b004a0dcc3d2848f00a21e3c034807d0102230c243408191421ea203ec06d175606942f882ed1cb901a615887ad12ea003c22487a080a3002c1b987a503820ea43d787a30f421e9c0a187a8804b1ebc158800b004a01443448a311cc212d40348897101e2f743e98edb18d1014611e800b004a1ebc2e288191b8d0096083800b804a002c03e8561013a149402885210562258404884370c060cf411e87af0f4a29342478a350e861a640408d0700d30064034881481031e3c12481d5018231fc1608d650592154a028c025001601f404e8525021a01440408603004a002c03e809d0ac204340288525010216b42d7833d0f4a1ebc2e2848f0f420f4c04586e70dca1b8c36486ab10ce0ffc22b8ca9009e0ddc3c78dd70746150204ec56113c612dc284836d186a26640a4833880fb0094071807c80a30f94221804100a101f6005802500fa0274473896110de10dc28786030f1e1ebc40587430e8e1aac3868655067a1e943d0848f0b8a0f4c5ae848714821e9c0678bb108c102760058011013a0abc29281c302b214cc0f6859f0f1e08f43d78d53047e171436d409d8016009403e833d0f4a020430187af091e022c37188670bdd0206005833d0f4a294410a87a080fb002c012804108860f940488051850a252c2cf82270a0610ea005c00b0f45009600587ad001e00943d880b901220b443ab80710dca1bb444886271d2e2a443e085850ed900960128525002601f4078808109ae0142040c0250a4a01f4152821d0c0a223419e407d804a14943d6807d0f5e02044be878f0e6e1cc4347886706260cf2040c7af0b821e9424784ee80fb009429280130a421eb4007807d05b61ed42a280f280fb009403e85af14a101f600080250a4a00f41f284430a42227c04e40258f5a003c473807d004a0abc073888f0c0a1d5471980011a5e1e9203ec8e7054a24bc44780510c0900964738025000200f41f2843b0b3d01ce3d6814f0f1d00f63d6800f1c66034a012c7ad001e1ebc3028aa10965002e05182610846028c00580250f4a171c24a844d18861e8404586e50dda1aac3138b5d0ea603543b4400b801600943d28495007a12fc3718867024e0fa43d7403d8016049401e83e90bf900f600588ef095e028c21182b1004a1e9424a83e90f5e28d434a87a10e8a01e43648c4f0d25002e15880250f4a180c3d780a30846002c11e869500f2125451a87490dd212fc092807d0e8a1a3c24e83590f1e0c3c2588073112e00f42cf407d8a4a069a039c2f70306329a01ec2b1186a00f4621852503da142c1188073017a048c0dd800705ce09fa039c0690166001c091403d8562004c5d085ad17260312005c2530b3e028c211802507ee059412982b108a21c44034800b101e0cec4368acb05ca24c2012c0a3092a108c000808100e60094129807d19e2252c1d8820b007a004c2d68e99040901f63d787ad0c0a003c2e982690f690096051800100e61ebc2e28495084628d43a18891004a1eb4302800f0b9a174c1dc4025892a00043d78a350e8e1c343a288db0d92028c2118073010233c422880db079e30f424b83f3084a109c1a9835900f22104009890700fa16b40ae80c3004a01a41e5811680fb30f442084970b3a16ec17b890f13c6141c36686550ae202dc2a1807c81b733c42118a090b3e30d406d810903da0f1c41085d90f42313c156410997420d640ab87a081b70e2458686dd01b613fc0cc81f5104101ce051800101021ebc24a8073021228d2039c073129504263a486e90e861a643a288db0d1e108c05180010f5e114c24a878f115e003c1e88abb17d630b455a87ad090e021408a875b01c7148405540818f5e125421182af05620a943c7823d146a09241cd87450e921d2c0848081010e1b2434788db0dd2189c1e881570e9a038c2438c2d030a2e8c19582cd02bd028e05180010f5e0f9c0488423129608e61ad878e8147028c3c78091084608e419983908473028c3c787a501221eb414a8533029f25f411c814e852b1e943d685c7092a13bc3d740a38122108c1ed40918122028a142c3e5088612a46cd428384a61c4430f8b0884e710b43d6421b8082110c4ba40f781ee29ea0f8c08d0f59024e3d180010f4a122c2e380930f5a) (ReplayFast.packedGroup 6 0xdac02987a500ae1eb402085a111ca01ac0098417139211f42ea816f017d015e2e3801d0f1e0b2c179800b199e2bb40d083f50d1a1a8c1ab826313ea04a45d182e3027608340b382890cc6193459b4053800209ac3024047808e01f2028c01d0f1e0bcc2e082d10c6d011e005801d199e0b2c02380510f521dc402b8265009e014a02bc01d0f1e19fc341886710261cdc1898e9704e61eba029c3e508860074005822b083a21541a84051803a1e3c16582f307ca110c1fc800b199e01043d685c115da1a8c4438afd05be1ebc00087a517d20d5c39b8731009e1a0c34b822b083a092c33e8351057e033c18f8a690fa1011e3d4801d0f1e0bcc53c86a50d461a843478aed10ce1eb4189842d0f5d00ee26282cb05e6171c49282210d1a04b434086ad03160f84534403980021e9401487ad0016180c2ee8543003a1e3c2e38ccf0f5200e43b28eaf0f3e322a01cc2cb0d861dac3b888bb098a2d3404886ad10860d0c34d870b0d1a1bec11d8104805300743c782f30b8e002c007877f03ce1daa00ec03907f200ec01f87a50052002c00e8077042e014c3d7401d8052002c219803907f200ec01f87a50b8e003c3d688dd003a111c02387af0f52158c18887a6803b00e400787ad00520aa41fc803b003a180c028403b80161df401484370ea6090c014800b00720fe4219805700b6128c3d283d30075016e0388029001610cc02d87a51b0a03b41b58a4b0136196202dc039005210dc02d40718072003c3d683f908a1016e1e9800b04860b2c0e78b6c80731e8401c87a900520f94221859f1c020dac25482930879011e1548095088e2a741ee85b8807313c4014800b0f42110c01c87ad0b820b44023805b055225d43be87a700021e941218aed1012131438382070a8a012c37d87090e62056c0b1823b075a1a5c547829080b7002c2788b3d0052002c02940478052110c005858300b62cf201cc029008200940fd802980521e8405187a90f46003c3d68029014600fc3d280390556171c047807d0486002c24a88d1008e1ebc30185b70bba143c2a1855b0f4e13143f2863b0dca20bc104837d199a073451240478b8e28d40a184e0807300a4051803f0f4a171c047807d048600e43d78a31005e28d402387450e92190437484c514ae01c201cc029014601f40398039089a160a01cc029014600fc047807d0072024c3d8403980fa0b2c01480a3007e1e942e3808f0486125403d87b70eaa14343da812f0072166c31d86410a22189c41786ff0dce0d540e6810a80f700a403e80a3007e023c0fc4073807e1e942e3808f00e6024c24a80af0d8e01ec3a640af80e6003c3d68603007e156a039c7b10eaa01cc3b540a380521e84014800b001e1eb405182ab015e1ebc0128525034619c42038451030202c43fa829d06b20ef41b782f105aa1bdc3d2849d0f4502be00783eb0f59028e014844d0ce2003c04ec7ad07d60092017c7b10eaa0b2c017409384862aac3ab403b85962db2014c00b00521df2017c5c505f22a0a014c243005e00a401d8bab192a024c3d7860502221e943d182f9060e1e9a049c029007632342878c95175600bc140800b0c061eb43d381970f4500ee01780290552028c00087a5013a16dc4e7850f01261e8c2e3824307b21d4c3d380af007204ac16586f3098a151c2a4846100761ab44a686110c1a1bec1b08191100102be1ec85c704861d4c3d3812f007204ac16584c5119e2d34320894d0dd2035c35283610d21024e014809309120962051c7af0b8a1d4c54587a2813b180c3d680b915da0932049c2bf0022024a017c029005e00443d48093855214941d240478b8a1f0c545875c805f0afc3d440298052011c22484b914c6009400087a50c061ea43d680b900160b442e382ab12fa1cf431380931cd21e043b6802f046e0c7447d8125009e3692049c97d0e621aa439c870d0e6e171c28783d91482116c06680cf00fa090c32084cb099a184c307832f0a96153400b407d80161df2023c00b167a011c005807d0e9e04bc3b284950d4e08dc49482c905a2052c3d6407d808e1254005802901261ebc51a8a8103c101ee3ae85150eb501ce16584951329011e014800b0f861e043b680f701261eba014c02500021e942e3800b005214840238a630c061eb43d3877d02c21da2023c029008e1674176825b00aa16bc1f4404780521484000807f0ade06541f485cb0c0616b45a182448053161c000807f0ade0654283804d0b9500960058b3c803b086c023400b80f60094008801d001600fc039803d0f4a171c086868b086a180c518802880f7002c012801d007e1e94039875300fa1e3c17983d30492171c03d87a901221a945a4876881231a3c32084c5142501f600e87a080e70a94005801d004a011c028860304c101462dc887d0899011e01f87a50f5e123c07f401d804a002c00e804700820f940868a090a56252c125888f1d0a3b52023c01d008e00941c8860300a21ebc157847904a6284407f848914662cbc6f683cd1791014611c87ae808f00741c886030f5e0094005823904a60e84152852b12960a0c2dd840900aa051c6eb401d80a20074012800b0886223455088b1055e14ac04c80730f49007600e860480531ebc11e8779020500763d68025001600a4152801d051500a60058029008e110c02840478b76011c295817302d2))) (q (q (ReplayFast.packedGroup 6 0x1c7c40981ef0a76072403c8c510f1d022e489849b1af207646834087986a15bc1b58d0703b206fa040c03d014210740e487f880d300fc037846f009616ac38f8813002227242ac8645081a104c76a894b01023284034808704da0dac01480d91cad020601f806f08de012c2d587290dd201ac32b808a809b09f40b6827d02e60132037cd19160e1784037809b013a027c26b8080813b2c1c2f08543072200fc319809d008e0bb40d484dd028e055401282f70f4e01443d4409d960e17842a1804b007e026c2d587210de20cfc04e87a71a2e1ea204ecb070bc230841988b430225020632f8d1900de178458380a3013e00041988ca1013a19a40118133010203ea04fc03d013d00661298053000b006400240a38bc23464610806f0001027e000841b066a308203acd8f088a2d0c1a88331145a01d2007c05f0ade003a04ecb690c5a244a02bc55100ae067c5c18275021e054a02ac47b007a01540a9409b808a0e4202ac19b00a9026617282ac812f1cac31382df018d01de1f28a98808301cc7018076804f04b4094862e803f0a8c12987210e3e21c446c883b084e013c03c8de1053602f40dd82ea80131df400480198046009c129857703ba167a004c0190efa0024020887c8013150c002c87d04a6197c00f8575093617d4606820501360a6415081af0012053429f807b003604d400281c8803f28a4129860119ba252c41c88230a72304c0ed837f003e37e46f44093892218ba048ccdd0af2356408040198efa150c00ac56f0a76017c129865f07d201042cf80530676006466e801500f614c470340198ade14ec02f8253076e35441bf8a6719ea37a40648019090102261d383d906ca1ad435c86bd0ca60224571838d08b1023e1b186b50d72183c0c8861c811b16241c9858a810f0f941134057853e015a003c453000d00162298004810b114c04f408188a6037203ec45307ed01ee229838a80ef11b43d2407388ce1e92038c4690f4901ae23987a480cb0f9c3d2405d8b2e15b202dc59d038d015e23781e280a7356405340518a261fea01dc70f007500060008420809b000415d404b8002025a023c001058d0116000860680830004304403f80021eaa01ec001089d00ee00087b8807300043c4403580021d7a017c0010a5900a60008528804b0004297402180021f9a009c2ed1daa004a00ec4630985004e08e8df30839003e026850680170cd42764001805e004c00e878f05e6003c3478a2f00421ebc00087a507b2002c6678029004a190427987a8804b125436a401380421ebc2998024801f00843d780250a6600843d7807d059600043d2800b001e007439b8be90f5a180c335858d116615843c782f30d4a2c5c01783d9062e08cc014869b160a033c55c8ccf002600d43ad818f098a144435686fb085100d601087af00fa0b2c00087a50016003c00e873717d21eb400986030cd6163445985610f1e0bcc01783d9092a00946678029056616dc3d480810a1e1b5c35683610da500be00787a2804300743c7807d05960bcc007800b199e00a4010869b0e8a0b046e3898703aa19cc2b089e3009a1502010c00f0f4600743c7807d05e60b2c506874b0c4e1a0c01089af02c61a3c5ec800b199e2edc10882df144a125429b40218f4e00743c7802f195200843a2402f801e178c51880990069008600e878f00fa002c667868f176e060c341802105960bcc012800f005232a412b874b0072189c6054021803a1e3c03e82cb05e600940d9800f0016333c0148495141a0e6c3a287430e96021c04289590d061a64313818304220b0418b8141045e00e401780990f4a0f6446d8020805f28343a58627059608443a288db0736021404382f3005e0f4401040398a4e0acc19281ca8053171c2e28678804b00a401240218cba0082014c029001e007400580010f4a00e401e852100ba215c3018a930f5a0d2c16881ad0a86353401d403d8072002c007803f0f0a1d94028803c807f002c007801d00021e3c17987a50b8e333c165803f15722e8c18b876d0d0e1dc411a823307b201043d687050096361c3e484c906f1010600780e9007100fe01c800f0d462bb401ec0e90f5900e63d4800b003a13c401c80e480771a8c15b4039803a1e3c27880010f4a171c005800f00520fe46678603002619ac23b858d059203f44598c270ac20bcc361876d0d0e1dc41ec86d1098a00ec3568843010a1bec0c9818910062612014c02900721ea2014c09d004a000401487a480730094278803d0026089401c403d804a000402387a480270004046400f8016003c0228b3c801f003c009804109e200fc00e852711ba2b7401e4045801e004c02084f1007e09540f8400f808213c400e800b00a6003c301804518f614ac15a844709050116007805300ae002c00e8013008213c401f811f0f49003e009804109e200fc3d285c7003a1e3c211800b0f5a003c1688e231c661dfc39b873d06ae1a3c3138ab90089015e3018bac80a7004c02084f1007e1e942e3801d0016333c3d7848f14321d1404088c30c8101063d48041004a010400980010f4a2944301804780521eb2020c00b0efa00740098533047a21bc57287a08027108c00e878f002613c40328047008218140564047803a1e3c009842309e2019401240138f5201f402384d107ca110c211801d0016217c290880d03fe) (ReplayFast.packedGroup 6 0x12c01c804d0f4e168c39486e90ad615a401385490a8e15fc01140278b461c8402380270bce0102023c5a3008e1c82013c5a30e56189c39486e90ad615a42f682d919fa07a4013404b807a169c390871f0e521cac40986e90c4e1e9c34086f10f5e15ac2b480450a36012c02a877b006e0a3c2f285e705b2009e01388d680ab01143d7804d824e33ca025c56b0ad20bfc4808cf3009615242a38581004e0c6a025c2ff0a361bc42b58569027a011c46f8ab50b1e164c16c8cfd09b20a1c0f48b97004e020c0fb877c808f1794020c0370ef900f600087a08073143c45f8906806f146c3788681051e21c41828301177e0a344008ac507aa3072019c3d3183900ae3b58e5b0369006e61a8d2d1051003e4b884610b11001e1e98a3e800300fc003802b0efa00042a8800f0cca1694390871f0e561a0440986271b66006c65082cb16b605ac1a5834d0dc200cc02d818d043100ce3be8681123a197c1fc878f088a0bcc018818f00522f8c02e401b8cca1694390872b0c4e1c7c46c86990cbe0b2c2e3801b00262d6c3d487a309160f646078ae900661ab2007c0010aa200ac003877d1b660b2c00783e5006a167c42a887b0d021a640b5834d006d003e2b7853b00be003c5a7852317f61b6406084710dc2096a01bc65f0b8e15bc02f853b00f607541db845f058100ce266880280570004022890c8037171c0668c988003000401f401385ea2d52000c00700021df432f83f90b92004c00d87d10b8e090c16580210b4a2d6c39087270e3e1ca439586810d32062c38686ff102623643748627123a2ae40158033007207a449381eb03ca0bd40978037058a18c43248b568073247402782cb0cbe00e465086e1007a2d8c3ad8445012a28aa01ec13f0c16000c30782370e060cbc2c4808d0a9d00e609f87c10916303c574860b10060bd453c403395720b2c12185c717820d541f08039075a00cc31c81eb006d00e61ec87c10b8e04e409d84fb058a0d6422a89670af900ce307860d01a221da015c681123a090c0d5879700522f8c018805c80530b2c12185c70d021a640c586ad123a099458282c107c21154065813b0c4218543248d9c802f090c1d68a5f0cee06e400b401b8052004c00380010efa197c1fc80210b4a1c8438f87290d021a6446c86e90b8e090c165801b1772099426484c51b6e00e40678b63005a2c143ae8c0305e235fc1c3401b8efa0b2c121865f07f21a043568bb9123a09941f083df02b60eb430a86490036169c16587290e561ba43138ab906320bd431c848d021500a60038ccf002600043be865f07f200842d287210e561a0434c8627177200a4015859107c20f7c01e40298b1e13142638799031e383c16580a505be00a2015cc250cbd006e09680328027001c000877d0cbe13c400985c704860b2c00d80470f82169c1ec848b0e421c7c34086ad11b22474132813f181e2ba419580258c32133a00dc00700021df400982cb0cbe0fe442a81ab0f2e00941f28ca100360464025802b0af61d6a012c7c10b4e122c39480970dd22c7a009c001000e009402385a70e421a0403f856f0efa197c02083cf07b2004c6f3820280830104023c3e5006901062b7877d0cbe0fe403f85a70e421c7c39486f10d021a6446c86e9051e171c12182cb02f61bbc3568265007200b46018be10eda004c6f34039898e171c5d886190c8619ec01c820e804b001c00080250cbe0f7c1f08591199e1df41fc851b0fe61c843408699177200f6165891d16b6056c1d6860d0cee190c10784550c422d5a015caf7094a173a012c00700022154667877d0b4e1c7c46c802b0cbe0bb45f08c0f06b20092015c65f003600ac2e3803c8037167c2b7865f02a23704683854100360ed403d403d8b4e1c8435684c7062a1a045dc87290dd21a6432f83f917621864321867b0596083c132803994be01845ab403580a6356404886e10c020dac6a3844080532c140678240804b2fec2b7819d004a141a011c0270985004609688f4800300043d7803f00220192000c7af007e0044000401392da139c2cf4011891e170c51c40018026001c0358001091200440118035007204bc3538b188047004c00880070b4e019c395401180d6173c03b8b4300810006008807100e611145858b430001004e3d78045002601ac4e4847d08ee07cc01f85c310f231ac2b08d068027011423b85db101e03d4075841f168611ac01f87af0b4e209438f401180ca2d140394007807e001c5c182e505ce11ec02b801100da026c009825310c20a8c011807900522f844a54029809616ac38f88d91806197a011c29905360c2c6328131037602f2009c013000e0b2401f8b8308f6015c008804b0b561cac313855705ca296c31985ab0e56189c0368023008e137415b4023968621fc5658c910ed1004600884d7000e00445c1847b00ae0b2401f804b0b561cac31380230ea62a443b4402385420152008c007007e0b245c1847b00ae0044009c2f30f1d004602585ab0e56189c05d8318800f00fc03789c908f611bc2ac809b0096001c03683fb013201d401285ab0e3e204c0078e56800f026c03789c90ab21914237800704a60064508803d0025001e034806f007e11bc04d804b0b561c7c409847d026a00444e485590c8a0e44206806b009a30d40038081010e00a404580230362027434e8e56813b)) (q (ReplayFast.packedGroup 5 0x2f02003c0130502008c32f800109e2003c00580070b4e1c8438f872910e21aac46c86e903ae00346b587c0800f002c000802300260014007856f00721df432f85a70e421a04378828f0b8e169c390887100661bc400383150b52091c5cb817e80170004009800b0f69003e2f183cf006a046a005c001000a008c2d3871f11b21c9c311865f00162fec1ac8c0f1ad61ec2005c183034600aa003c5970b4e1c843408871000e2ee418a84c700b2099c26981b6801314346124005807e008c32f8001000a002412985510b3e006403e8015001600bc055400b9d4205dc0058042801b0ff41ff848b181e300c666846506420222004c0230cbe00f41e98001000a154400480ab0a1e189419f8aad02ee00ba004c56f00be003429d80c117f60cdc6ee801b169d001612f80230cbe00040098253001e1ed41e982290e421c9c394872b10e21c34374862707fe075c027801110fa014c004800500421f442b385d7101e09e406f81870542007405482cd1449004600080230026003c3da82290e521ba432f83d300fe1f04012848b11ea007c2be400f8026094c011865f004e0f4c114872110e20ffc027800f10fa014c00285d70baa1564407827904fa061c1508c6502fa3034042865a801f009c011865f002608a439087290dd21c7c39386ff0e1a0a04012802107a6171c0bd81d110e20ff41a183ff000e236435581d7005a131455486ad04a2183c400832f0426003c008808e805b1f0c2458c0f180633342328088803f049400f4025804600941f440278026094c011825f0cbe178c000803b0b461c84393871f0e521cac355870d0dd2189c0e8802710fa014c00480050f6e01442b385d7101e055406f81871bde1d54723862112ba0b34049402783a223642e3811b0f6205ec2458c0f11a612f422b80cf07920ca435f4025804601fc129865f000215bc4a5801500fa175c2ac880f03be150419d804900c622dc2f540138046197c00080130f6a1e5c0d585a707a6171c12487210e3e1ca415386ad10e2204c374803107fa28bc0eb81d1006e093c0a28024802700043d0878f0046197c1e985a70e4221c41fe83ff0e56189c38f8699002613142e3804080270d0c40983d30b8e270462882f3004e05ec009802d059a2e5a020c3d31d1900de2cb83271b51004e124801317460b0c067892a804f04b41678318804700fc0228023000215742a885db10ba03e417481fd02e9008e3d7802300420ae400087af0046009c01085a50e421c7c4338af515c2158c3e885c5006d009e0118021008a1ebc2d1871f10ce0132011c0450046157433685231679008e43c87af130e00f402287af0ac2) (ReplayFast.packedGroup 3 0x7e2bec3d6803f000a008c3be85a70e4221c432f803d07a60ff419f868100022a5c5564001807e008c002800700021df4004865f0b4e171c393870d0cbe1c8443887d10e521ba40eb8ac307a60ff4010800b099613343078003065e1ac41ca83468017197c1e98bc08013000400280230efa197c2d3872110e200cc1e9868115860ff41d7891c8003000400385a70e521ba439080230f6a14343db80090016075c32f400b8046197c002877d0d0216645dc83df0b221a6448e802905ea056c1d68017078a18e2004c001004600143be80070b4e1c8432f800b0b260022005c7b70a1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466112 : (runProg 6 (evenMask 217) (s2466112,get4 s2466112 0) p2466112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h28 h32 h36 h44 h46 h48 h56 h58 h59 h64 h93 h100 h113 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u29 := (R (R (R Z4078 u36 36) u93 93) u100 100)
  have good : Claims4 f s2466112 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1103 70),(R (R Z2141 u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨Z484,Z1322,(R Z2377 u112 112),Z3564⟩,⟨(R u7 Z691 7),(R u32 Z1544 32),Z2627,Z3791⟩,⟨(R Z896 u66 66),(R u117 Z1886 117),(R u56 Z2863 56),Z4053⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1148 71),(R Z2169 u122 122),Z3333⟩,⟨(R Z524 u67 67),Z1403,Z2399,Z3614⟩,⟨(R u71 Z732 71),(R u1 Z1644 1),Z2675,Z3859⟩,⟨Z931,(R u70 Z1951 70),Z3052,(R (R Z4102 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z402 65),(R u57 Z1220 57),(R Z2222 u123 123),Z3408⟩,⟨Z576,(R u29 Z1450 29),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3670⟩,⟨(R u1 Z804 1),Z1698,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3881⟩,⟨Z987,Z2005,(R u57 (R u29 Z3112 29) 57),Z4125⟩⟩,⟨⟨Z451,Z1277,Z2313,Z3462⟩,⟨(R u6 Z638 6),(R u32 Z1494 32),Z2580,Z3756⟩,⟨Z860,Z1763,Z2806,Z4030⟩,⟨Z1057,(R u57 Z2083 57),(R (R Z3209 u122 122) u125 125),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1116 7),Z2147,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R Z495 u3 3),(R (R Z1346 u28 28) u59 59),Z2382,Z3570⟩,⟨(R u7 Z701 7),Z1578,(R (R Z2642 u113 113) u123 123),Z3827⟩,⟨Z903,(R u117 Z1895 117),(R (R u56 Z2881 56) u64 64),Z4060⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1155 71),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨(R (R Z550 u28 28) u44 44),Z1410,Z2422,Z3620⟩,⟨(R u48 (R u32 Z749 32) 48),(R u1 Z1653 1),(R (R Z2694 u100 100) u120 120),Z3863⟩,⟨Z939,(R u7 Z1967 7),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z409 65),(R u57 (R u29 Z1229 29) 57),Z2265,Z3417⟩,⟨Z580,Z1481,(R u57 Z2497 57),Z3710⟩,⟨(R u65 Z824 65),Z1724,(R u56 Z2766 56),Z3885⟩,⟨Z998,(R u56 (R u48 Z2025 48) 56),Z3158,Z4131⟩⟩,⟨⟨Z459,(R Z1294 u58 58),(R Z2325 u125 125),Z3498⟩,⟨(R u70 Z664 70),(R (R Z1528 u93 93) u96 96),(R (R Z2589 u113 113) u122 122),Z3762⟩,⟨Z873,Z1784,(R u56 Z2814 56),(R (R Z4036 u36 36) u100 100)⟩,⟨(R u6 Z1074 6),(R u121 Z2098 121),(R (R Z3232 u59 59) u64 64),(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u7 Z1127 7),Z2154,Z3320⟩,⟨Z506,Z1360,(R u48 Z2386 48),Z3577⟩,⟨(R u71 Z717 71),(R (R Z1583 u93 93) u96 96),(R u56 Z2648 56),Z3833⟩,⟨Z911,(R u6 Z1918 6),(R u57 Z2924 57),Z4066⟩⟩,⟨⟨(R u1 Z376 1),(R u56 Z1170 56),Z2203,Z3375⟩,⟨Z562,Z1417,(R Z2429 u112 112),Z3641⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u65 Z1670 65),(R u117 Z2729 117),Z3873⟩,⟨(R Z950 u67 67),(R u7 Z1977 7),Z3097,Z4113⟩⟩,⟨⟨Z424,(R u57 (R u29 Z1235 29) 57),(R (R Z2275 u100 100) u112 112),Z3427⟩,⟨(R Z602 u5 5),(R u32 (R u29 Z1485 29) 32),Z2541,Z3716⟩,⟨(R u65 Z835 65),(R (R Z1742 u66 66) u100 100),(R u117 Z2784 117),Z4017⟩,⟨Z1002,(R u57 Z2067 57),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4147⟩⟩,⟨⟨(R Z468 u66 66),Z1303,Z2360,Z3512⟩,⟨(R u70 Z673 70),Z1534,Z2594,Z3776⟩,⟨Z880,(R (R Z1795 u67 67) u100 100),(R u117 Z2844 117),Z4041⟩,⟨(R u70 Z1089 70),(R u121 Z2106 121),(R (R Z3236 u59 59) u64 64),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u71 Z1139 71),(R Z2164 u122 122),Z3325⟩,⟨Z516,(R Z1371 u123 123),(R u48 Z2390 48),Z3591⟩,⟨(R u71 Z726 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u56 Z2654 56),Z3840⟩,⟨(R Z921 u3 3),(R u70 Z1940 70),(R u57 Z2928 57),Z4071⟩⟩,⟨⟨(R u1 Z386 1),Z1190,(R Z2217 u123 123),Z3385⟩,⟨Z571,(R Z1424 u96 96),(R Z2433 u112 112),Z3651⟩,⟨(R u1 Z795 1),(R u65 Z1681 65),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3877⟩,⟨Z979,(R u71 Z2000 71),(R (R Z3101 u122 122) u123 123),Z4120⟩⟩,⟨⟨Z440,(R u121 Z1257 121),(R Z2298 u46 46),Z3441⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 Z1490 29),(R Z2562 u58 58),Z3722⟩,⟨Z849,Z1746,(R u117 Z2788 117),Z4023⟩,⟨(R u117 Z1034 117),(R u57 Z2076 57),Z3200,Z4155⟩⟩,⟨⟨Z474,(R Z1318 u122 122),Z2365,Z3522⟩,⟨(R u70 Z679 70),(R u32 (R u29 Z1538 29) 32),(R Z2616 u59 59),Z3784⟩,⟨Z889,Z1854,Z2849,Z4047⟩,⟨(R u70 Z1097 70),Z2117,Z3257,(R u70 Z1097 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1105,(R (R Z2142 u46 46) u58 58),Z3291⟩,⟨Z486,Z1336,(R Z2378 u112 112),Z3566⟩,⟨(R u7 Z694 7),(R u29 Z1547 29),Z2630,Z3817⟩,⟨Z898,Z1889,(R u56 Z2869 56),Z4054⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1150 71),Z2170,Z3335⟩,⟨(R Z526 u67 67),Z1404,Z2419,Z3615⟩,⟨Z735,(R u1 Z1647 1),Z2677,Z3860⟩,⟨Z933,Z1952,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z403 65),(R u57 (R u29 Z1223 29) 57),Z2252,Z3412⟩,⟨Z577,(R u29 Z1451 29),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3706⟩,⟨(R u1 Z806 1),Z1701,Z2753,Z3882⟩,⟨Z992,Z2011,(R u57 Z3117 57),Z4126⟩⟩,⟨⟨Z453,(R (R Z1291 u28 28) u58 58),Z2317,Z3488⟩,⟨(R u6 Z644 6),(R u32 Z1496 32),Z2583,Z3758⟩,⟨Z863,(R (R Z1768 u3 3) u36 36),(R u56 Z2811 56),Z4031⟩,⟨(R u6 Z1060 6),Z2086,Z3211,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1118 7),Z2148,Z3317⟩,⟨(R Z496 u3 3),Z1349,(R u48 Z2383 48),Z3572⟩,⟨(R u7 Z706 7),Z1579,(R (R Z2644 u113 113) u123 123),Z3828⟩,⟨Z905,(R Z1900 u69 69),(R (R u56 Z2884 56) u64 64),Z4061⟩⟩,⟨⟨Z368,(R u71 Z1156 71),Z2197,Z3352⟩,⟨(R (R Z552 u28 28) u44 44),Z1411,Z2424,Z3625⟩,⟨(R u48 Z752 48),(R u1 Z1656 1),(R (R Z2696 u100 100) u120 120),Z3864⟩,⟨Z942,(R u7 Z1971 7),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z411 65),(R u57 Z1231 57),(R (R Z2270 u100 100) u112 112),Z3420⟩,⟨(R u29 Z590 29),(R u32 (R u29 Z1482 29) 32),(R u57 Z2502 57),Z3712⟩,⟨(R u65 Z826 65),Z1727,(R u56 Z2767 56),Z3886⟩,⟨Z999,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3167,Z4137⟩⟩,⟨⟨Z460,Z1297,(R Z2326 u125 125),Z3500⟩,⟨(R u70 Z667 70),(R (R Z1529 u93 93) u96 96),(R (R Z2591 u113 113) u122 122),Z3763⟩,⟨Z875,Z1786,(R u56 Z2815 56),Z4037⟩,⟨(R u6 Z1076 6),(R u121 Z2100 121),(R (R Z3233 u59 59) u64 64),(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u7 Z1129 7),Z2156,Z3321⟩,⟨Z507,Z1362,(R u48 Z2387 48),Z3578⟩,⟨(R u71 Z720 71),(R (R Z1584 u93 93) u96 96),Z2649,Z3835⟩,⟨Z913,(R u6 Z1921 6),(R u57 Z2925 57),Z4067⟩⟩,⟨⟨(R u1 Z377 1),(R u56 (R u32 Z1172 32) 56),Z2207,Z3376⟩,⟨Z566,Z1421,(R Z2430 u112 112),Z3642⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u65 Z1673 65),(R u117 Z2730 117),Z3874⟩,⟨Z951,(R u7 Z1978 7),Z3098,Z4114⟩⟩,⟨⟨Z431,(R u121 Z1246 121),Z2276,Z3430⟩,⟨Z610,(R u29 Z1486 29),Z2545,Z3718⟩,⟨(R Z840 u113 113),(R (R Z1743 u66 66) u100 100),(R u117 Z2785 117),(R (R Z4020 u36 36) u100 100)⟩,⟨Z1003,(R u57 Z2070 57),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4150⟩⟩,⟨⟨(R Z469 u66 66),Z1309,Z2361,Z3517⟩,⟨(R u70 Z674 70),(R u32 (R u29 Z1535 29) 32),Z2610,Z3778⟩,⟨Z882,(R (R Z1796 u67 67) u100 100),(R u117 Z2845 117),Z4042⟩,⟨(R u70 Z1091 70),(R u121 Z2107 121),Z3245,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u71 Z1142 71),(R Z2166 u122 122),Z3327⟩,⟨Z519,(R Z1372 u123 123),(R u48 Z2392 48),Z3593⟩,⟨(R u71 Z727 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u56 Z2658 56),Z3841⟩,⟨Z926,(R u70 Z1941 70),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4074⟩⟩,⟨⟨Z391,(R (R (R Z1213 u72 72) u96 96) u120 120),(R Z2219 u123 123),Z3386⟩,⟨Z573,(R Z1426 u96 96),(R u48 Z2444 48),Z3661⟩,⟨(R u1 Z798 1),(R u65 Z1684 65),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3878⟩,⟨Z980,(R u71 Z2002 71),(R (R Z3102 u122 122) u123 123),Z4121⟩⟩,⟨⟨(R Z442 u2 2),(R u121 Z1258 121),(R Z2299 u46 46),Z3443⟩,⟨(R (R Z631 u69 69) u93 93),(R u29 Z1491 29),(R Z2563 u58 58),Z3724⟩,⟨Z854,Z1757,Z2796,Z4025⟩,⟨(R u117 Z1037 117),(R u57 Z2078 57),(R (R Z3205 u122 122) u125 125),Z4156⟩⟩,⟨⟨Z477,(R Z1319 u122 122),Z2372,Z3524⟩,⟨Z682,(R u32 Z1539 32),(R Z2618 u59 59),Z3786⟩,⟨(R Z892 u66 66),(R (R Z1875 u5 5) u53 53),Z2850,Z4048⟩,⟨(R u70 Z1099 70),Z2126,(R (R Z3258 u123 123) u125 125),(R u70 Z1099 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1110,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z490,(R (R Z1344 u28 28) u59 59),(R Z2379 u112 112),Z3568⟩,⟨(R u7 Z697 7),(R u29 Z1549 29),Z2639,Z3823⟩,⟨Z900,(R u117 Z1890 117),(R u56 Z2875 56),Z4056⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1152 71),(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z527,Z1405,Z2420,Z3616⟩,⟨Z739,(R u1 Z1649 1),Z2682,Z3861⟩,⟨Z935,Z1958,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z1225 57),Z2253,Z3413⟩,⟨Z578,(R u29 Z1453 29),(R u57 Z2490 57),Z3707⟩,⟨(R u1 Z808 1),Z1710,(R u56 Z2764 56),Z3883⟩,⟨Z993,(R u48 Z2013 48),(R u57 (R u29 Z3118 29) 57),Z4129⟩⟩,⟨⟨Z454,(R (R Z1292 u28 28) u58 58),Z2320,Z3491⟩,⟨(R u6 Z647 6),Z1525,Z2586,Z3759⟩,⟨(R Z866 u2 2),(R (R Z1769 u3 3) u36 36),(R u56 Z2812 56),Z4032⟩,⟨(R u6 Z1063 6),(R u121 Z2093 121),Z3225,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1122 7),Z2150,Z3318⟩,⟨Z503,Z1351,(R u48 Z2384 48),Z3574⟩,⟨Z709,(R (R Z1581 u93 93) u96 96),(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨Z907,(R u6 Z1909 6),(R (R u56 Z2885 56) u64 64),Z4062⟩⟩,⟨⟨(R u1 Z370 1),Z1158,Z2198,Z3372⟩,⟨Z556,Z1415,Z2425,Z3629⟩,⟨(R u48 (R u32 Z755 32) 48),(R u1 Z1659 1),(R (R Z2698 u100 100) u120 120),Z3866⟩,⟨(R Z945 u67 67),(R u7 Z1974 7),Z3095,(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z417,(R u57 Z1232 57),(R (R Z2271 u100 100) u112 112),Z3422⟩,⟨(R u29 Z596 29),(R u32 (R u29 Z1483 29) 32),(R u57 Z2503 57),Z3713⟩,⟨(R u65 Z830 65),Z1736,(R u56 Z2768 56),Z4015⟩,⟨Z1000,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4138⟩⟩,⟨⟨Z463,Z1298,(R Z2327 u125 125),Z3505⟩,⟨(R u70 Z668 70),(R (R Z1530 u93 93) u96 96),(R (R Z2592 u113 113) u122 122),Z3764⟩,⟨Z876,Z1789,Z2823,Z4038⟩,⟨(R u6 Z1077 6),(R u121 Z2102 121),(R (R Z3234 u59 59) u64 64),(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u7 Z1130 7),Z2158,Z3323⟩,⟨Z510,Z1365,(R u48 Z2388 48),Z3579⟩,⟨(R u71 Z721 71),(R u32 Z1589 32),Z2651,Z3837⟩,⟨Z916,(R u6 Z1924 6),(R u57 Z2926 57),Z4068⟩⟩,⟨⟨(R u1 Z379 1),(R u56 (R u32 Z1178 32) 56),Z2209,Z3382⟩,⟨Z568,(R Z1422 u96 96),(R Z2431 u112 112),Z3644⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u65 Z1675 65),(R u117 Z2736 117),Z3875⟩,⟨(R Z973 u28 28),(R u71 Z1997 71),(R (R Z3099 u122 122) u123 123),Z4116⟩⟩,⟨⟨Z434,(R u121 Z1251 121),Z2289,Z3432⟩,⟨Z613,(R u29 Z1487 29),Z2551,Z3719⟩,⟨Z845,(R Z1744 u66 66),(R u117 Z2786 117),Z4021⟩,⟨Z1004,(R u57 Z2072 57),Z3198,Z4151⟩⟩,⟨⟨(R Z471 u66 66),Z1312,Z2362,Z3519⟩,⟨(R u70 Z676 70),(R u32 (R u29 Z1536 29) 32),Z2613,Z3780⟩,⟨Z884,(R (R Z1797 u67 67) u100 100),(R u117 Z2846 117),Z4045⟩,⟨(R u70 Z1093 70),(R u121 Z2109 121),Z3246,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u71 Z1144 71),(R Z2167 u122 122),Z3328⟩,⟨(R Z521 u67 67),(R Z1373 u123 123),Z2394,Z3596⟩,⟨(R u71 Z729 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u56 Z2660 56),Z3854⟩,⟨Z928,(R u70 Z1949 70),(R u121 Z2944 121),Z4075⟩⟩,⟨⟨(R u65 Z396 65),(R (R (R Z1214 u72 72) u96 96) u120 120),(R Z2220 u123 123),Z3388⟩,⟨Z574,(R u29 Z1431 29),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3663⟩,⟨(R u1 Z800 1),(R Z1687 u113 113),(R (R u117 Z2750 117) u125 125),Z3879⟩,⟨Z981,(R u71 Z2003 71),(R u57 Z3106 57),Z4122⟩⟩,⟨⟨(R Z443 u2 2),(R Z1263 u93 93),Z2304,Z3445⟩,⟨(R (R Z632 u69 69) u93 93),(R u32 Z1492 32),(R Z2565 u58 58),Z3733⟩,⟨Z856,Z1758,Z2797,Z4026⟩,⟨(R u117 Z1043 117),(R u57 Z2080 57),(R (R Z3206 u122 122) u125 125),Z4157⟩⟩,⟨⟨Z478,(R Z1320 u122 122),Z2374,Z3543⟩,⟨Z686,(R u32 Z1540 32),(R Z2619 u59 59),Z3787⟩,⟨(R Z894 u66 66),(R (R Z1876 u5 5) u53 53),(R Z2857 u120 120),(R (R Z4051 u36 36) u100 100)⟩,⟨(R u70 Z1100 70),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3259 u123 123) u125 125),(R u70 Z1100 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u7 Z1113 7),Z2145,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z493,(R (R Z1345 u28 28) u59 59),(R Z2381 u112 112),Z3569⟩,⟨(R u7 Z700 7),Z1552,(R (R Z2641 u113 113) u123 123),Z3826⟩,⟨Z902,(R u117 Z1892 117),(R (R u56 Z2880 56) u64 64),Z4057⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1153 71),(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨Z528,Z1409,Z2421,Z3619⟩,⟨(R u32 Z745 32),(R u1 Z1650 1),Z2688,Z3862⟩,⟨Z937,(R u7 Z1965 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z408 65),(R u57 Z1226 57),Z2259,Z3415⟩,⟨Z579,(R u29 Z1454 29),(R u57 Z2496 57),Z3708⟩,⟨(R u65 Z821 65),(R (R Z1716 u2 2) u36 36),(R u56 Z2765 56),Z3884⟩,⟨Z997,(R u56 (R u48 Z2019 48) 56),(R u57 (R u29 Z3124 29) 57),Z4130⟩⟩,⟨⟨Z457,(R (R Z1293 u28 28) u58 58),(R Z2323 u125 125),Z3495⟩,⟨(R u6 Z650 6),Z1526,(R (R Z2588 u113 113) u122 122),Z3760⟩,⟨(R Z868 u2 2),Z1783,(R u56 Z2813 56),Z4033⟩,⟨(R u6 Z1069 6),(R u121 Z2096 121),Z3226,(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u7 Z1124 7),Z2152,Z3319⟩,⟨Z504,Z1353,(R u48 Z2385 48),Z3575⟩,⟨(R u71 Z714 71),(R (R Z1582 u93 93) u96 96),Z2647,Z3830⟩,⟨Z909,(R u6 Z1912 6),(R u57 Z2923 57),(R (R Z4065 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z373 1),Z1163,Z2201,Z3373⟩,⟨Z557,Z1416,Z2427,Z3632⟩,⟨(R u48 (R u32 Z758 32) 48),Z1661,(R (R Z2699 u100 100) u120 120),Z3868⟩,⟨(R Z947 u67 67),(R u7 Z1976 7),Z3096,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨Z421,(R u57 (R u29 Z1234 29) 57),(R (R Z2274 u100 100) u112 112),Z3424⟩,⟨(R u29 Z599 29),(R u32 (R u29 Z1484 29) 32),(R Z2511 u53 53),Z3715⟩,⟨(R u65 Z832 65),(R (R Z1741 u66 66) u100 100),(R Z2778 u53 53),Z4016⟩,⟨Z1001,Z2064,(R (R Z3180 u58 58) u64 64),Z4139⟩⟩,⟨⟨Z466,Z1301,(R Z2328 u125 125),Z3510⟩,⟨(R u70 Z670 70),(R (R Z1531 u93 93) u96 96),(R Z2593 u122 122),Z3773⟩,⟨Z878,(R (R Z1794 u67 67) u100 100),(R u117 Z2843 117),Z4039⟩,⟨(R u70 Z1086 70),(R u121 Z2104 121),(R Z3235 u64 64),(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1132,Z2161,Z3324⟩,⟨Z512,(R Z1370 u123 123),(R u48 Z2389 48),Z3589⟩,⟨(R u71 Z723 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 Z2652 56),Z3839⟩,⟨(R Z919 u3 3),(R u70 Z1938 70),(R u57 Z2927 57),Z4070⟩⟩,⟨⟨(R u1 Z385 1),(R u56 (R u32 Z1181 32) 56),Z2214,Z3384⟩,⟨Z569,(R Z1423 u96 96),(R Z2432 u112 112),Z3645⟩,⟨Z792,(R u65 Z1679 65),(R u117 Z2742 117),Z3876⟩,⟨(R Z976 u28 28),(R u71 Z1999 71),(R (R Z3100 u122 122) u123 123),Z4117⟩⟩,⟨⟨Z437,(R u121 Z1252 121),(R Z2297 u46 46),Z3437⟩,⟨Z619,(R u29 Z1488 29),Z2560,Z3721⟩,⟨Z847,(R (R Z1745 u66 66) u100 100),(R u117 Z2787 117),Z4022⟩,⟨(R (R Z1027 u5 5) u53 53),(R u57 Z2074 57),Z3199,Z4152⟩⟩,⟨⟨(R Z472 u66 66),(R Z1317 u122 122),Z2363,Z3521⟩,⟨(R u70 Z677 70),(R u32 (R u29 Z1537 29) 32),(R Z2615 u59 59),Z3782⟩,⟨Z886,Z1852,(R u117 Z2847 117),Z4046⟩,⟨(R u70 Z1095 70),Z2112,Z3247,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1146 71),(R Z2168 u122 122),Z3331⟩,⟨(R Z522 u67 67),(R Z1374 u123 123),Z2395,Z3613⟩,⟨(R u71 Z730 71),Z1640,(R u56 Z2665 56),Z3858⟩,⟨Z929,(R u70 Z1950 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z4076⟩⟩,⟨⟨(R u65 Z399 65),Z1216,(R Z2221 u123 123),Z3390⟩,⟨Z575,(R u29 Z1449 29),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3665⟩,⟨(R u1 Z802 1),Z1693,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3880⟩,⟨Z986,(R u71 Z2004 71),(R u57 Z3111 57),Z4123⟩⟩,⟨⟨Z450,Z1269,Z2307,Z3446⟩,⟨Z633,(R u32 Z1493 32),Z2579,Z3735⟩,⟨Z858,Z1760,(R Z2805 u120 120),Z4029⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 Z2081 57),(R (R Z3207 u122 122) u125 125),Z4165⟩⟩,⟨⟨Z481,(R Z1321 u122 122),(R Z2376 u112 112),Z3563⟩,⟨(R u7 Z688 7),(R u32 Z1541 32),Z2626,Z3789⟩,⟨(R Z895 u66 66),(R u117 Z1881 117),(R u56 Z2862 56),Z4052⟩,⟨(R u70 Z1102 70),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3260 u123 123) u125 125),(R u70 Z1102 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466112 ok2466112)
