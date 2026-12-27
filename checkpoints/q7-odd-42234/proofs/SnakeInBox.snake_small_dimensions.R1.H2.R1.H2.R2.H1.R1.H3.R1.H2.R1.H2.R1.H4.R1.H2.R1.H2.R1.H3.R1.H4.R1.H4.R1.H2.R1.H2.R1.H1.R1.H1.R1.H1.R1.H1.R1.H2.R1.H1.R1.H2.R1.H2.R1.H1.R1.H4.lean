import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2438883 : Store4 := (node (node (node (node (node (lf 548899) (lf 17114325151) (lf 17249018097) (lf 548899)) (node (lf 10805813403) (lf 14966972619) (lf 3342661) (lf 10805813403)) (node (lf 7315267629) (lf 995415378645057692) (lf 92369177608216) (lf 7315267629)) (node (lf 8120639513) (lf 69826572574767) (lf 8120639513) (lf 8120639513))) (node (node (lf 1433759) (lf 4765294659) (lf 3178765) (lf 1433759)) (node (lf 6375596055) (lf 6107619411) (lf 3473751) (lf 6375596055)) (node (lf 4228243499) (lf 122610245099727) (lf 131952670539816) (lf 4228243499)) (node (lf 34638710399003) (lf 9445818464107209818288) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 12147990677) (lf 5839118407) (lf 3195163) (lf 12147990677)) (node (lf 1351717) (lf 1540278906820018198) (lf 3178861) (lf 1351717)) (node (lf 1369155862660481064) (lf 1908901) (lf 131953878499386) (lf 1369155862660481064)) (node (lf 68723570810925) (lf 136904768684216) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 6789122479188201341064) (lf 15906513101) (lf 3506485) (lf 6789122479188201341064)) (node (lf 10920724719606218145828) (lf 1558297154224275530) (lf 3473785) (lf 10920724719606218145828)) (node (lf 11363464596172608667668) (lf 1941613) (lf 139652339056726) (lf 11363464596172608667668)) (node (lf 16980091037) (lf 1720444884026638398) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 145138219417609) (lf 12819308721) (lf 3195139) (lf 145138219417609)) (node (lf 14832378013) (lf 16040845519) (lf 3490121) (lf 14832378013)) (node (lf 11611234469) (lf 1826911) (lf 117657945423896) (lf 11611234469)) (node (lf 66524279021593) (lf 140203907735727) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 1237141) (lf 5704818755) (lf 3293453) (lf 1237141)) (node (lf 12819095707) (lf 1744981) (lf 3440987) (lf 12819095707)) (node (lf 7449600047) (lf 140202699612319) (lf 102266661453876) (lf 7449600047)) (node (lf 11584834533905444192282) (lf 24830951474) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 117110136316053) (lf 180325276221448) (lf 3195173) (lf 117110136316053)) (node (lf 11611218085) (lf 122060287959190) (lf 3441009) (lf 11611218085)) (node (lf 16174686381) (lf 15637979301) (lf 117661971955796) (lf 16174686381)) (node (lf 12685107373) (lf 25502392380) (lf 12685107373) (lf 12685107373))) (node (node (lf 1270064574955225115) (lf 1695823) (lf 3424567) (lf 1270064574955225115)) (node (lf 6789194545579406164104) (lf 122060556427466) (lf 3375485) (lf 6789194545579406164104)) (node (lf 103366241058964) (lf 16980517101) (lf 138553095848026) (lf 103366241058964)) (node (lf 4228341807) (lf 140754602934462) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 630813) (lf 17248542881) (lf 3285391) (lf 630813)) (node (lf 8117414157133615939732) (lf 663629) (lf 3375445) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 6376087583) (lf 138548666662936) (lf 12685025453)) (node (lf 101716973658265) (lf 1657386792662171728) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1220629) (lf 14295867589) (lf 3244303) (lf 1220629)) (node (lf 2214846489) (lf 121510330671253) (lf 3440993) (lf 2214846489)) (node (lf 11745452199) (lf 1144036915261587614) (lf 1474612) (lf 11745452199)) (node (lf 103366643761306) (lf 25233924152) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5838675991) (lf 1679437) (lf 3260715) (lf 5838675991)) (node (lf 2751782947) (lf 136903762043093) (lf 3391859) (lf 2751782947)) (node (lf 3959857203) (lf 24025874470) (lf 136353669906516) (lf 3959857203)) (node (lf 103916399665309) (lf 140754468831420) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 14698373275) (lf 7449731147) (lf 3391803) (lf 14698373275)) (node (lf 32438613270563) (lf 121510733455565) (lf 3506557) (lf 32438613270563)) (node (lf 1396146674166186006) (lf 139104396091565) (lf 2064508) (lf 1396146674166186006)) (node (lf 69823216705567) (lf 141304359002353) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 1679533) (lf 1153025970829459616) (lf 3514795) (lf 1679533)) (node (lf 2080595991) (lf 16107839694) (lf 3539285) (lf 2080595991)) (node (lf 1433647) (lf 8523604047) (lf 116559507521576) (lf 1433647)) (node (lf 16711622825) (lf 141303419363561) (lf 16711622825) (lf 16711622825))) (node (node (lf 46732801187861) (lf 581699) (lf 3277077) (lf 46732801187861)) (node (lf 10805813401) (lf 120960574849172) (lf 3408231) (lf 10805813401)) (node (lf 62125695688745) (lf 193520355377184) (lf 139650057355316) (lf 62125695688745)) (node (lf 33539064504349) (lf 136904835801273) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 1253401) (lf 7315497029) (lf 3309873) (lf 1253401)) (node (lf 319523) (lf 119311374647448) (lf 3375481) (lf 319523)) (node (lf 11363464596172608782372) (lf 16175145129) (lf 1753174) (lf 11363464596172608782372)) (node (lf 12685058221) (lf 69826438225983) (lf 12685058221) (lf 12685058221))) (node (node (lf 4093878299) (lf 14027448523) (lf 3309887) (lf 4093878299)) (node (lf 4094009387) (lf 139103053766813) (lf 3408255) (lf 4094009387)) (node (lf 3825639449) (lf 8523751535) (lf 139654083887216) (lf 3825639449)) (node (lf 12819325103) (lf 17249067249) (lf 12819325103) (lf 12819325103))))) (node (node (node (node (lf 17314627618) (lf 140200551866543) (lf 1157564759124410608) (lf 17314627618)) (node (lf 14832345243) (lf 16040714443) (lf 3375433) (lf 14832345243)) (node (lf 4094009381) (lf 1135028616763703452) (lf 98966247473176) (lf 4094009381)) (node (lf 31339638497305) (lf 8523735119) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 1695903) (lf 5570601027) (lf 3195149) (lf 1695903)) (node (lf 10805829787) (lf 5839151171) (lf 3490135) (lf 10805829787)) (node (lf 7449468971) (lf 140202699612375) (lf 136350717116456) (lf 7449468971)) (node (lf 11584834534455804051498) (lf 9445818464106941382832) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 14295474325) (lf 1687751) (lf 3277083) (lf 14295474325)) (node (lf 29139809902627) (lf 1540282755446259734) (lf 3195245) (lf 29139809902627)) (node (lf 11879702697) (lf 1941701) (lf 136351925076026) (lf 11879702697)) (node (lf 68723570810909) (lf 2072701) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1269787) (lf 14832738501) (lf 3522869) (lf 1269787)) (node (lf 10920724715757726105608) (lf 1558297154224275482) (lf 3506553) (lf 10920724715757726105608)) (node (lf 103366442524836) (lf 68727060930637) (lf 1785946) (lf 103366442524836)) (node (lf 139100905971885) (lf 1720444884026638398) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1245321) (lf 17248542905) (lf 3219847) (lf 1245321)) (node (lf 12684861589) (lf 1712209) (lf 3342667) (lf 12684861589)) (node (lf 12684992683) (lf 6376087639) (lf 1245208) (lf 12684992683)) (node (lf 12416622761) (lf 131957436039342) (lf 12416622761) (lf 12416622761))) (node (node (lf 1269909) (lf 46734412128323) (lf 3326221) (lf 1269909)) (node (lf 12819095703) (lf 186922681647172) (lf 3318163) (lf 12819095703)) (node (lf 11879702699) (lf 140202699579599) (lf 116560312827956) (lf 11879702699)) (node (lf 104466222637226) (lf 2039929) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 117110136348821) (lf 50032947060803) (lf 3424553) (lf 117110136348821)) (node (lf 12148088997) (lf 118761685827734) (lf 3457393) (lf 12148088997)) (node (lf 16174686377) (lf 15906414757) (lf 119860995244116) (lf 16174686377)) (node (lf 12685107357) (lf 141304224653533) (lf 12685107357) (lf 12685107357))) (node (node (lf 12550643867) (lf 5436465223) (lf 3506487) (lf 12550643867)) (node (lf 8560118009301034123428) (lf 122060556427418) (lf 3391869) (lf 8560118009301034123428)) (node (lf 846777897163456660) (lf 16175177933) (lf 139652607492186) (lf 846777897163456660)) (node (lf 4228341791) (lf 1153061708313116862) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 147339658756124) (lf 12685090993) (lf 3416479) (lf 147339658756124)) (node (lf 2214846487) (lf 7583965261) (lf 3391829) (lf 2214846487)) (node (lf 15906250925) (lf 6376054863) (lf 139648178307096) (lf 15906250925)) (node (lf 136901614280873) (lf 1657386792662171696) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 29139004497941) (lf 14228750533) (lf 3260687) (lf 29139004497941)) (node (lf 2214830105) (lf 120960776315076) (lf 3490145) (lf 2214830105)) (node (lf 12819226795) (lf 23623090256) (lf 131953475846196) (lf 12819226795)) (node (lf 104466155389082) (lf 25233924152) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 5838725143) (lf 5436448843) (lf 3309867) (lf 5838725143)) (node (lf 3154452519) (lf 119311441764505) (lf 3424627) (lf 3154452519)) (node (lf 483379) (lf 24025546790) (lf 138552693194836) (lf 483379)) (node (lf 139100906021045) (lf 140754468700348) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1286173) (lf 6375989319) (lf 3522875) (lf 1286173)) (node (lf 1342097980676988962) (lf 139103053766869) (lf 3539325) (lf 1342097980676988962)) (node (lf 1396149972701069334) (lf 16980484301) (lf 2080894) (lf 1396149972701069334)) (node (lf 8523341871) (lf 17249067261) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 13691617436) (lf 1153025970829394080) (lf 3547567) (lf 13691617436)) (node (lf 4228112411) (lf 5839167571) (lf 3359063) (lf 4228112411)) (node (lf 3288719399) (lf 8523603999) (lf 117659019165736) (lf 3288719399)) (node (lf 16711622809) (lf 141303419347121) (lf 16711622809) (lf 16711622809))) (node (node (lf 1243039678521868309) (lf 647239) (lf 3211543) (lf 1243039678521868309)) (node (lf 88521290514584) (lf 1761367) (lf 3424615) (lf 88521290514584)) (node (lf 62125695672361) (lf 23622975520) (lf 116560715481146) (lf 62125695672361)) (node (lf 68723570860085) (lf 140754200363224) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 18143619768341) (lf 13758980293) (lf 3375413) (lf 18143619768341)) (node (lf 385063) (lf 136354006220952) (lf 3408249) (lf 385063)) (node (lf 11363464596172608782356) (lf 16712016041) (lf 131955757547606) (lf 11363464596172608782356)) (node (lf 12685058205) (lf 210015244632158) (lf 12685058205) (lf 12685058205))) (node (node (lf 2214830101) (lf 14966989007) (lf 3350935) (lf 2214830101)) (node (lf 7315234859) (lf 139103053717709) (lf 3441023) (lf 7315234859)) (node (lf 8120639541) (lf 7584211023) (lf 138555109113976) (lf 8120639541)) (node (lf 12819325087) (lf 141304224751857) (lf 12819325087) (lf 12819325087))))) (node (node (node (node (lf 1122313) (lf 140200551866527) (lf 3162371) (lf 1122313)) (node (lf 10805813397) (lf 14966972615) (lf 3424585) (lf 10805813397)) (node (lf 7315365933) (lf 1135028616763637916) (lf 102264782405656) (lf 7315365933)) (node (lf 66524279119913) (lf 8523735087) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 1695919) (lf 5570617411) (lf 3244301) (lf 1695919)) (node (lf 12819112095) (lf 6107586627) (lf 3359067) (lf 12819112095)) (node (lf 4228243495) (lf 122610245099679) (lf 138549740404776) (lf 4228243495)) (node (lf 11584834534455804051482) (lf 9445818463007429755056) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14295670933) (lf 180325276237892) (lf 3178785) (lf 14295670933)) (node (lf 29140078370853) (lf 122610110881943) (lf 3309933) (lf 29140078370853)) (node (lf 16174686383) (lf 1941669) (lf 138550948364346) (lf 16174686383)) (node (lf 11658617006051033448476) (lf 25502392428) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 50031738724379) (lf 15906611405) (lf 3359031) (lf 50031738724379)) (node (lf 10920724719606218145800) (lf 1558295504352788506) (lf 3187075) (lf 10920724719606218145800)) (node (lf 103366442524820) (lf 68727060930605) (lf 131956025983066) (lf 103366442524820)) (node (lf 139100905971869) (lf 140754603065566) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1376393) (lf 12819243169) (lf 3227907) (lf 1376393)) (node (lf 14832345237) (lf 663631) (lf 3195219) (lf 14832345237)) (node (lf 15906218155) (lf 6376087631) (lf 131951596797976) (lf 15906218155)) (node (lf 12416622745) (lf 1974385) (lf 12416622745) (lf 12416622745))) (node (node (lf 1269911) (lf 5704884293) (lf 3162383) (lf 1269911)) (node (lf 14966841503) (lf 186922681647124) (lf 3375457) (lf 14966841503)) (node (lf 12819243183) (lf 140202699579551) (lf 117659824472116) (lf 12819243183)) (node (lf 104466222637210) (lf 3080313) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 954862087519273109) (lf 1486230763086635074) (lf 3457321) (lf 954862087519273109)) (node (lf 12148121765) (lf 999917878962077846) (lf 3482023) (lf 12148121765)) (node (lf 1080961229026328744) (lf 129757942939812) (lf 1736788) (lf 1080961229026328744)) (node (lf 16980091067) (lf 139104127525053) (lf 16980091067) (lf 16980091067))) (node (node (lf 120409073885339) (lf 6376005711) (lf 3522871) (lf 120409073885339)) (node (lf 8560118005452542083208) (lf 120960977551514) (lf 3416479) (lf 8560118005452542083208)) (node (lf 1396149973103820838) (lf 16175177901) (lf 1966192) (lf 1396149973103820838)) (node (lf 8523341883) (lf 140203706269886) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1417373) (lf 855787295642878112) (lf 3449251) (lf 1417373)) (node (lf 4228128799) (lf 925777) (lf 3424597) (lf 4228128799)) (node (lf 15906349229) (lf 8523604055) (lf 98967321215016) (lf 15906349229)) (node (lf 136901614280857) (lf 1657386792661942320) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 46731190542357) (lf 1630279) (lf 3293455) (lf 46731190542357)) (node (lf 1297054836638056472) (lf 120960776315028) (lf 3514795) (lf 1297054836638056472)) (node (lf 16040452267) (lf 193520355377184) (lf 136351522422836) (lf 16040452267)) (node (lf 1548349) (lf 25233924152) (lf 1548349) (lf 1548349))) (node (node (lf 1252047977422454807) (lf 7315497035) (lf 3178801) (lf 1252047977422454807)) (node (lf 3154452519) (lf 136903762043033) (lf 3539315) (lf 3154452519)) (node (lf 1482805) (lf 196819963920422) (lf 139652204838996) (lf 1482805)) (node (lf 139100906021037) (lf 139104060407996) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 2214830107) (lf 7449731143) (lf 3178813) (lf 2214830107)) (node (lf 11678351531) (lf 121510733455517) (lf 3359103) (lf 11678351531)) (node (lf 1515577) (lf 16980484269) (lf 136355548954736) (lf 1515577)) (node (lf 8523341855) (lf 141304358969585) (lf 8523341855) (lf 8523341855)))) (node (node (node (lf 385055) (lf 1153025970560958624) (lf 3383707) (lf 385055)) (node (lf 6375596059) (lf 6107603027) (lf 3408215) (lf 6375596059)) (node (lf 4228259887) (lf 69825364451415) (lf 119858042454056) (lf 4228259887)) (node (lf 136901614182553) (lf 9445818464107210014896) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 12147957909) (lf 712775) (lf 3227927) (lf 12147957909)) (node (lf 2617548835) (lf 1540282755446358086) (lf 3457383) (lf 2617548835)) (node (lf 1369121227842879528) (lf 1941737) (lf 117660227125306) (lf 1369121227842879528)) (node (lf 68723570860077) (lf 140754200363192) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 119307817394325) (lf 14832738507) (lf 3391797) (lf 119307817394325)) (node (lf 1425575) (lf 136354006204568) (lf 3424633) (lf 1425575)) (node (lf 11363446580124630417428) (lf 136905372803241) (lf 136353804124246) (lf 11363446580124630417428)) (node (lf 16980091061) (lf 210015244632126) (lf 16980091061) (lf 16980091061))) (node (node (lf 4093911069) (lf 16040730831) (lf 3547567) (lf 4093911069)) (node (lf 3288703013) (lf 139103053717661) (lf 3473791) (lf 3288703013)) (node (lf 3825541145) (lf 7584210991) (lf 139654620758136) (lf 3825541145)) (node (lf 17114325179) (lf 17249050873) (lf 17114325179) (lf 17114325179))))) (node (node (node (node (lf 2751668233) (lf 17248542909) (lf 3187075) (lf 2751668233)) (node (lf 12684894365) (lf 16040714439) (lf 3457353) (lf 12684894365)) (node (lf 11879686315) (lf 1135028616360984732) (lf 116558433779736) (lf 11879686315)) (node (lf 66524279119897) (lf 140203907735759) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 13825851550) (lf 1613893) (lf 3260685) (lf 13825851550)) (node (lf 14966595743) (lf 12470404365078758056002) (lf 3391835) (lf 14966595743)) (node (lf 7449468967) (lf 140202699612367) (lf 139649252048936) (lf 7449468967)) (node (lf 11584825526706189451290) (lf 679987) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 117108525703317) (lf 180325276237832) (lf 3277089) (lf 117108525703317)) (node (lf 1315079681447600162) (lf 122060287959238) (lf 3285391) (lf 1315079681447600162)) (node (lf 11879686313) (lf 15906709669) (lf 139650460008506) (lf 11879686313)) (node (lf 12685107381) (lf 208915598770236) (lf 12685107381) (lf 12685107381))) (node (node (lf 1270046982769180699) (lf 8707854109071898132676) (lf 3408183) (lf 1270046982769180699)) (node (lf 10920724719606218129416) (lf 122610379350171) (lf 3219847) (lf 10920724719606218129416)) (node (lf 101167217803412) (lf 1639371844329504812) (lf 136354072559706) (lf 101167217803412)) (node (lf 1564735) (lf 140754603065534) (lf 1564735) (lf 1564735)))) (node (node (node (lf 368669) (lf 17248542897) (lf 3260675) (lf 368669)) (node (lf 14832607389) (lf 7583965263) (lf 3227987) (lf 14832607389)) (node (lf 11879686309) (lf 8523604059) (lf 136349643374616) (lf 11879686309)) (node (lf 16711622837) (lf 62129856946257) (lf 16711622837) (lf 16711622837))) (node (node (lf 10335994004) (lf 1459212463857246274) (lf 3211535) (lf 10335994004)) (node (lf 1318945) (lf 186922681532436) (lf 3408225) (lf 1318945)) (node (lf 16040468655) (lf 1004422578034032798) (lf 119858847760436) (lf 16040468655)) (node (lf 855787295844155546) (lf 25233924152) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 1237015) (lf 13826097355) (lf 3195179) (lf 1237015)) (node (lf 2751782947) (lf 122060220711062) (lf 3359091) (lf 2751782947)) (node (lf 434227) (lf 24025874502) (lf 131955623329876) (lf 434227)) (node (lf 103916399665325) (lf 140754468831452) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 12550660251) (lf 7449747535) (lf 3359035) (lf 12550660251)) (node (lf 8560118009301034107016) (lf 122060489179290) (lf 3441021) (lf 8560118009301034107016)) (node (lf 1396149973103820822) (lf 139104396091597) (lf 2031736) (lf 1396149973103820822)) (node (lf 69823216705583) (lf 141304359002361) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 1679517) (lf 1153025970829459632) (lf 3482023) (lf 1679517)) (node (lf 6375612447) (lf 14027440332) (lf 3490133) (lf 6375612447)) (node (lf 8707709976289488486564) (lf 6376054815) (lf 102265856147496) (lf 8707709976289488486564)) (node (lf 12416524441) (lf 1657386792527724592) (lf 12416524441) (lf 12416524441))) (node (node (lf 46732801155093) (lf 5839052867) (lf 3178773) (lf 46732801155093)) (node (lf 10805829785) (lf 118761551593620) (lf 3359079) (lf 10805829785)) (node (lf 16040583343) (lf 23623090208) (lf 138550545711156) (lf 16040583343)) (node (lf 33539064504365) (lf 141303956185305) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 14429659287) (lf 7315529805) (lf 3211569) (lf 14429659287)) (node (lf 335911) (lf 136903762026649) (lf 3252619) (lf 335911)) (node (lf 33538661834773) (lf 16712081641) (lf 119861129461846) (lf 33538661834773)) (node (lf 139100906021021) (lf 2089087) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1946378261) (lf 7449862223) (lf 3277117) (lf 1946378261)) (node (lf 12483674283) (lf 139103053766861) (lf 3383707) (lf 12483674283)) (node (lf 3825639465) (lf 1957999) (lf 138554572243056) (lf 3825639465)) (node (lf 11732696719070832476190) (lf 17249067257) (lf 11732696719070832476190) (lf 11732696719070832476190)))) (node (node (node (lf 148439304618014) (lf 1153024871049330848) (lf 3227913) (lf 148439304618014)) (node (lf 4228112407) (lf 5704933443) (lf 3424599) (lf 4228112407)) (node (lf 7449485359) (lf 69825364418639) (lf 1376296) (lf 7449485359)) (node (lf 1531963) (lf 8892402629997261095088) (lf 1531963) (lf 1531963))) (node (node (lf 14295441557) (lf 5839052867) (lf 3162395) (lf 14295441557)) (node (lf 2885984291) (lf 1540282755446358038) (lf 3539303) (lf 2885984291)) (node (lf 1369155862660497452) (lf 1908933) (lf 1523770) (lf 1369155862660497452)) (node (lf 68723570860061) (lf 140754200232120) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 119309428007061) (lf 14832771277) (lf 3424565) (lf 119309428007061)) (node (lf 1384489) (lf 1794139) (lf 3449251) (lf 1384489)) (node (lf 11363464594523139899412) (lf 136355549880488) (lf 138552827412566) (lf 11363464594523139899412)) (node (lf 16980091053) (lf 210015244501054) (lf 16980091053) (lf 16980091053))) (node (node (lf 4093878293) (lf 13893198023) (lf 3178821) (lf 4093878293)) (node (lf 4094042157) (lf 1135028616763703500) (lf 3506559) (lf 4094042157)) (node (lf 8120639529) (lf 69826572574799) (lf 139654889193596) (lf 8120639529)) (node (lf 17114325167) (lf 17249050865) (lf 17114325167) (lf 17114325167))))))
set_option maxRecDepth 524288 in
private def p2438883 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13e22abc0b509ef103c22344a9888a02d203ac29d06660cdc1368427088e02d403a807b05c60ab424484a889db13ec2f484e78762137e0bf817b0a29135e26b830f062a155a26bc561061615aa26ac15302d9134e2ba850f066e0ccc05980b181621346149828f0b250b0e02882c2899f06040bf8500898f062400380e6814f029c05d44c38a7e12ae0f683de894f144c293847b852a001c123401388f6004a00fc4ab003d109e2638426881f131c2074003898e000a215c4d70855103626b840c887b135c21e441f89ae107a153c4e7054d129627384c2889f139c227444989ce112221ac4df0869123e27684d0891b13b4253447189da11c2219c4f7086511f627b84a488e711f423943a989aa0ea221ac4d3075110ce26783a8854f1234153442b891e0a9a00fc435003d109e219801e802710ac0094425884a004a207c4270025000e2078002881b1034001461787fe185a345c3fd0cd91a260c785fe8ccf062c333468784b6093a342c1e70b851a0e02b82dc84f70a2413d83a284fb0e7413e83a48d0305e42cc467f83e60f7233ec0c901dd117e26f845e8cf70a842a44679852a0cea216c42d003d08be2f985488443091c1248221045d19de0e183c88ceb04a4093816c8c4307d4304c31b07bd00ce01981c302b510a600984ab0851132630484c8897712ec26f84fb0c4119ce11a82c68ce30d6c1e044098812000a205c13d0026102c22b466f823a046c0b6466d839a0f42335c0f5035519a606c83508ccf032c2ff40a386460fb2040c0a3010202ea1b5c36d06d5199600f842d08a9198e0a981ed0349198611e83ad0c5e0b0a329c4ef0962194c1e442fd85fa0bec00d426184c20a5a268c4d10751197e1c4820307cd19761c481ff07cd139616882b4840b009c102832d07d110b6272842c89bb0ea426e82bc8cb705440ac463387de0f9224ac3bb0c660ef2244c4df092911ae0b7846b091119661fb83e88caf0fdc1df4655874e0ab2242c4df0909194e03e833688db11f42364627805a189a328c3f307d1193e0f383dc8c9b0af41a784a1897a1282266c4fd072a132e26684ca8c070de411e860307b5192e251816e81b705bc06d816c886310c400f45858b0a0eb22edc5db07590ee61dc821c8c930da4312462d85420c2c3164647803e10cc2638447016912d60c383b0896712d4259449b854218b220ec49b083a13a41e444eb83760f22209c41309d60f12322c585075d190e0228168882b16cc20a83ac8c8300dc0ae463f81ae0d4231ec16d0c7713ec234c4df08d118e626f84ba8c6f10641d94635847a0a5415e849b083a12b4199463383360b62251c4a308d712d423544dd893a13b42684415882a1372318c1b50791165e14d85968c5f180426c462d80a20afa1cfc377073d18ae0c983bc8c530a6c1564627849e0bba312c3f107a1188e1f883ce8c430c541ed461f852a0e4230ec0d706a5102627384088b27164c00f461b8066056a210c421002516162c284dc880f00dc1564405880e101230cc23d057918561d680370833138c20c82ac8bbb0ffc30a826306de177230ac3d307a20bf42f645c1879213a427ac41d09ea162a131c1e10b8108ce131823283bf077c1b983750c29185e0ef837106de18562ca801b0c2707841e941df879e0f440ef85948c23158416885548b2b0be42ca4279850609e41d1460f83ba0592306c2d30595182e27d86098bd20eb2243c4cd090d170e2e183ac8c0f07b42fb4605862a17dc301c5ad0579127e26f849e8c0313dc24d45f3847a0d3a136c26d0be517fe0e381628bfb06ec0d244b7896e13dc24145fb80e206ca1b5c36b003517e61c183da8897137c22545ed86de17b22c1c58308bd17de18a83de8beb0f6c2df84ac882b105425845f384de0f6a2f8c18f077d1176276845c8bdf125c1ed45ed86e2006a2f5c199078117a620a84dc887f139421f442f803e01a4217844189ce11022f3c41d09ea0f7a226c2310035105e20b844c8bcb0dd400d45e3833217861ad83bc8bbf1104273843a8bbb0bec1e745d78bae0eca2edc4db0bb313b427545d789b6104c27583c88bab0b441e045d385a20efa2e8c18f0779173e0fe858c8b8f0d6c2e345b7861e0f7a2d8c5b101c511960b685b708c9118e2cf81588837106c23145cd89b60ec22e0c1df0035125e2e083b08833106424b45cb87fa0efa2e4c15d08c3125c25a8460892713b424945c783260f022e2c18b019603aa1dac379076a170e1ee85c189b216fe27b84f48b7b137426f84c88b770c8c1674411882201a22dcc487099a1382237c41d08dd16de20e84d9076516d61f983ce8b6316c422645b3852a0cca2d8c41709c20eca2d7c241057a09dc1a745ad893e137c27d45ab831e16a620083bc8b3f0ecc228c59f08b90c3618683328823110c208845101e5169e1f981dd07a116960a881bb02b1076e27b84b683b3076c0ec801a8b470b441644205840a080c01345a1870e0fc41f2459f89da136a06dc05301b512f626684bc8b3b00c4156459b80e20baa2ccc05102dd165e0288037057e0ab424d841d0921165617b801a8b2710bc211c0130817102c2114405880a000a2c8c0030026101427284208b1f13dc232458d838e06b22c5c1ed07b9036e06c80db0b13000c00f840909ce10ba2c3c42f003d16161e28583882a13ba2c0c049056d) (ReplayFast.packedGroup 6 0xc6c0a880f10aa2069e0c281ed0b160ec436e84d881e30c5418c831b05be0544078857b03da05dc2c586db037206dc1ff8575070210b42688445016a0cec2588469087903c60f680e0801f060c1ef81ef03e20f6c0a8865b0af60ffc2ba837f08a6110426981b7018a05642e4845b053e11bc07881a7001e01a2269c183006e016426984b10912117c37080c302b9196e25a822b09c612cc136461b82a206e430d461187fe0de42ba4003806e060c0a884b509b61174001815c845700dc0c18151096a129c26d849308ba0574061822a8ad70f7c0f781f109521a8c27184b3024d03860c286d901c112a60c283b108a21b52253c1850dd1126e26886c8834703cc0d440fb837a0f1c07d81a288cb0e04352445383e207bc2c3443f83da10e606b84d4886f054c356401d803a14c2202c3df03de07c41e483c5066609b40de82570b250efe12b82590491092e0b7804f0591034e06b84648077033c06986de803b1a9c00e83bf0a4e05dc29381bb09d613a4237815108a615ac0d280650dce155427884b308fa13bc2f4848508d2117c32d815902b6030c1d8857d087e00ec350816e8077144c01d8691086e10e42b08405081e0a8412582e088a7149c0bb85270dce155427584f1096613bc2f4849f090a117c2b5815102b20ec42be843f0d3a144c01981e903d60ccc268857906ae1b1c24d8560887f0c2426b869105a21b1c1638357046a129a1dfc01d0d4e10fc0bb83be887f147420dc1ed017d0efe35381ed017e1bea129c26d066e01ee216807b09510486019830f04da0ccc2c384230812094c15282e0817f0c3c37b401d877e149c0bb80bf077e149c16f86a70242007420d84f309d50076379857d00ee05440dd865b02b2056c06184eb09de13a4234848508de06940d1843f0c22007221fc03b086e10fc0b78099813201a2090c0bf077e155429382df02a21a9c0dd86f30afa13ac27784e908be1214237815b0d3a144c308803302a2117c293865b018605643758429034e114c09044a7894e15e2308c0310aaa1adc3088007052208f412346b7856e089c35b46eb81361baa090c12101e51be62cf815a877f02fc16f86a703da1be428c86fb02ea1bf41ef84fb0bd20eb429183bf0dff05e428043bf85ae0efa37ec175062a146c26f85d30a451bee37b8077085d1be60bb841180ee104200ec429003901de0a881bb00ed104616f815103761044275401d8dd6114c00e441189de13a422f846f0b7e196c0ac81a503460f741ef80c302460c6c208401d803a03ca03bc67709de13a422f846f00ed1bde1ef86f58de213e2019c6770b0600ca217c319063605440dd84eb09d211bc2df81a5034610bc1ee46f38762136c378c5d909d51bbe211826d0b0d1bb616882d70a111bae0ac840f088601a2374c59f0da102fe35380bf0a4e1b9e0bb84eb09de17a422f815103760ec40ad857d006e144c348856102bf0a6c21a40bf8d4e07b427584e90b7e0f7c18c831b07ba06ec0a8846f0346048c0d284ef08be122416f84270b0e110c034803902be0ab405f829e8dcb0b641df426d863209b2371c3790a6508ae216858704560a7c31b422b806a108411584088d4f1a9c2b846e1880e0a7e14f84088d5f0d5c2bb837901ae1abc1ee46d98762136c22e81590daa138c25984d90b7e030c00186e103e207bc1ec81268d4f077c35346c585361582093c6d9016a0cda070c1510762136c22e815d006e056436a84e3096613642df84e1082e0f741ef831b0632038408fc42d088a108405a86c481c3047c09380e080070ec426c85bf07be0c6418d83dd09b6117436a847101860544001829f091d000e001840d088610c4034812303511b861d884db08ba1b5426c85bf09260f6c1ee831b063207bc36fc42d08621084206822b853e08ac15546db82a21b6c22d86dd8b1e10f236dc1510daa10f436d8466887b05bc33a843d00a91b6e23881a5085e068a36cc445085a09b613683328daf0a6c15f46d582a206e401c815a8d8714942bd8185076213642c781510d860f6436a407782b601dc0d242a7854e123a36ac5250af6061406b816c8d8714942bd8185076213d627a84d88d6f0a44124c0070491126624c8576885f048c21746b385021a1a353c53102a21b0c35b86b30a4e15542b5829d0daa1a9c2be46d58aaa1a44289829d02a21b4e203843309211ace359851e8da306140acc15102b11b16148833a89330de42c541a1853a05440c18037080e124424c847d08360b8c0d0815a8b93060c01b85c9080d1ace36286b28d230b5434846c785a20eea361c6c70d851b3e152848e8d9302d419d40d581aa03442c446c38ae61b0c36446cd892e12aa365c29106651b2625584fb0bd2139c2b74159836e03140ac46c38d6e1b0c363c5730d8b0c3c2b146c38ae60b441dd83570d7a13fc25983570d830ccc35fc2950ad91af635483da8d770a6c34646b78d6e15ca35cc55b0beb0de42fa85b28d6f14c426b86b30a3d1ad614d86028b5b16b41ed46b3895607b40bb80d70d5d1ac630084ad0b651abe31d84d48d5b07b40b746ab89f20f6a354c3790ad91a9e0c286988d4b04e41ca46a3830a0ec2350c05b066d1a7e27d815308691a7616b86908d37053c247469987621a5e24784da8d2b054c247469382a2123a348c19b077d1a3e2df84aa887b10f4218468d891e)) (q (ReplayFast.packedGroup 6 0x109e150830b057d10861fb83bc812f025404b83de87330fb41cc83e8882308a42c844078c5e18620b7c1f502de02841ef413b838204ea1e3c46d02e106e614e81b880a7014c15f4393881e11dc0e241b9806e06e21bfc1c7035507c6097814c830f07c430440e7830e039a1b9c29d05590ce614a82cb8cde0e52153c07f0c510a8e18585b2853f066c1e04291853618d2142c1fd0cb10a0621984e884b70a041764253858212841a9424b896e091a11bc1e303ca006a115c29d080d042e0d6810b036506e60dd815b08c20ab20dbc18d0bfd069e1fb8690824b05bc092817083070ad415b808f0899048e1658285048504861b483ce81cf00dc25a845102b500ee214803a819f0e041ee406586e61792019c0e701c6046c09f401d803a033c2008121006614e428a853303060c6c18c829503da048c21681a509d216fc0324123870204e409141a582ba068421081a386c60f120d0c1bf0791060e01985330a72060c05e83de830700cc0f6853882bb06f409dc365078d033e09083c3006614e428a801d0a6a100c1c681ed03060c6c18c8315075a136c27084d90bb211c420b858f0b7e0f7426f815309aa19d407d80cf0b0e10b422a815d0276112406384c6830707b41ef84fb0bd2139c29a415d827e04040de83c682b3039407180fd027d0486019801d0a6e0ff40904123899a0f72090c0330a6e14e400e81210a6a14541d684d90b7e163c270848707fe14cc20a830906360c6418a852d024607b41ee84df0277054c21e4123852a016400382dd0ce6091a090c0330a6a137c01985350a2a0eb427184b309b216fc2c784e1090e136c2388539003a0ffc299829502421054136812282430a5429c8249044e12ac184830f0241048e19d8309061e0c6c29782f305d6018c0a9858b0cea198c03e8646824314bc179811f85d603c601582b881c30ccc04b833a80eb08dc03a4033800215ca001c363072100060198003000200740f680e108021482070c6f500c901de2c1815a80eb0a8c15e4033800601d418a831b061e06ec0a8803303da05dc275807709de13a4234846f02de069402a85df0131030e09d8365072500ce0a8818300660c3c0f6842e80eb000c37a84aa807713141b340038002007400183fd0a49000e000801d00060ff42a984010aee01d427d80bd02ee00ea05fc29b057901d6200849880cb0de41ee4047852a0e52001c001003a07b4001804709f613fc23484b3080201d428882d700c901d62bb8151030605bc02780510abe168c18485b2808f17dc2af82d1008e1444032c17703361abc1e040478bee157c16883df06120b1c2d181510306011c2008576808f08d40278007052a11ac123400380020ff400e40018002011c29181770a4606ec0a880030ace0c3c05f84eb03e207bc27784e909e2117c23e85bf096616940ad815901860484129404789be1bcc000400383da1042000c00109da148c0bb801d0002000c27685230af6154427d80e100770c6418d845f0daa0564234848902a207b401d816c801f024c0b74003800213ec242801d00ca0c2418780030a4615ec2b382f3001e0bac1ff802b0aea0ae411382950491000e00084fb0bd201d400084fb0bd212d40328315061e0c2402385010a3a000c28d406580020194078857a81f30cdc1998093016a0a4c27b40f1803a03861ff8575017b13fc25985b280eb1a8c29240658c160002023c00109f617a4351401f80ca0b8a000c4ab000215ba007c30f0ace0c542ae83090a1e000e169804680031b0c00781870762136c22e861b09c2132c238831906360c3c184800302a20074000851d05e60bac031807507ba06a40d280f9024606d42c3801f07aa108c22c836107fe0a4409e83970a4101d618c831b03de0f6400f845907fe1484034c29507220e54080813c8003003c0c383b109b60c3c001801d094e07b41ee800107fe0de42b2400188e20c240a882f305d6018c0d48123062a0c6418d830f0552161c22780f300020a9a023c2f3056a00ac175400f80060c5418c831b061e054400781a70a39003e18a830902a2003c29285110abe061435182d309b2163c0f6824a801f0c2417982eb05d2018c18a83190636054400784df0a3614041d882d309b6136427182b5056611c42c784b30b1619d4331804704b6109c0da81b9036e006c22383d506e2126c290400f8d46136c27184b308e2129c18c831b02a207b41ee81a5035206e4091811e8007054400e806900060f7c0f881ef001e14742918519053a185403a400f87be07bc0f880bd0306003c2a98551096a0ffc25384db09c6153c22e84b30c361344199400f87be068400740bd81c2154c2a8818507fe153c1d784db09c6117425986d107be07bc0f883db06fe109c2238151017a094c0dc815a81c30f7c0f781f102a215ac2b38075853a01d421a84b080070c3c18d83190a3a15a42a585670006129c35184a901c2138c0f784b3084e111c1ff80b50aca134419d40bd816a134419c4069803a12ac0a8831b06320c5403485230a32137c1d881ed0b16136c26c849308ba163c21e84d50cea00dc203858702ba02f414f406986320c6c16f815101e2060c1158551096a129c0f6858b09b6136422e84710b1e186c26a8675019e161c220844f00d2068a115c2df000615ec308858a80070c6418d822b03de000a078c3150632) (q (ReplayFast.packedGroup 6 0x4441af80c9028e0eb426d85d907920f140da836101ee045a1d0c6110d290446088856e87330e240ff83ea8223025c1cc8327065217dc1b483f10c4618942ca82f702220a5c2f383a08bef025c1cc857106520c9c18483ad09b6138c2ec84b3078a0ccc0138361051618f22f3c389004d0e6604b8399012e179c100c20103fe17da21cc43902fe146a2fbc28d004d179e1fc809689e70e241f3447388e613cc1e445b98a9a1564269c3ad09a614fa2cdc53d0bca186227ac323071f02ac054816d05dd03861be838f01c2161a098c13101b90e4634986aa810b02140438164826704cc0d642c3847a0b0a11bc23707a90c7e1e4807d06750c1e1c2867e812f025c2b940d38ada1afc1c840978ade034c04b86de83ab06042814097812e075403282f900da034c2b7860b0d7a0c2417540d38ade025c1b481d506b2034a04bc5730ade025c18f86de81e30c1c29b80f0894b1aa427a431f8ae6025c1ac80d30add072629f81bb0a6106ae35483dc821b072408681aa860f14dc175428d864e0e1a0eac5730ade0a34354809708de16540ea83ad09b216fc3278710851b185c04b41eb8b4a179a04bc573012e07ac2b786a90d0a06220f5c3090e010626038859b021606b41778537011e0974183416d899a0b3a04bc0970ae504760fc8702812f04741848096827f07041e440978ade0eb426d84d909c617642df84b307be0f6c0948571012e0f1208ec57306b204742b783ad09b218042df84e1097a156428f85f7062a08f418f866100ea027c2dc411d82da04fc038859b008a047417880cd0ce104fe2b7816d06b20e341d684e109be13642c785bf090e105c28f853103d6053c06b862103e605c4027813f05a60b2209fc51f0a16062400380c5051a03942168455027d05b61ac838d0d5a15cc2b783ad0ae2138c25984d90b1e16fc26d85d909260f241e2826d020a1c4c0f383dd0a9a0f7c1c2831b0a3e161c0bf80d702da12941d3842f06cd1c4e038858c8d5b15bc1ac83ad09b617642b883c9036a1ab40f3871180e206b211fc019047d0476177825d023a1c3e0d681b1026603d2386c6a90ae51c2e11e83548d9319c408486c88e13035c28f470785221532382c2910a750b9e173810b0a6d07c61fb821b03e20f9a381c1450435062628f81890a151c062b7860b0d791bf60da81168d9304740d5463d87120fe43644001800214cc28a850301ae0de40be81ed0c7a162a37dc4fb08d210da26ec02b09b91a9e35380a3050e090a37bc53d09d614b22dcc0d506a5034e29f80d30a3d09261d685b904911bd60bd85308de715cc36fc6a9075a13642df86de8b2316442be46c58d8a1552373c6e707b5034e0a9817f01a516d61d684e1090e1afc2da824482030e5408083908dd713ac29e46db847a1872226c08b089918d634386db064e0faa294c6350a511ba60c581668dcf0de425585408dc3150427585328dbf1b441ee46dd8286085a36dc2830d0d034e0f680d28753053c1d446d982fe147a36ac1ed0a891b460f6853e8d9305141d046c38102086a35bc18f02c91abe124850a8d5b137c29881eb83d6147a353c323058d17c61fb85f08d4b05fc06946a387fa077a350c4eb0a610236046808f02d11a5e1d684db0bb215c4347c53109d614fa09bc13707c91a061f981de8ce70ff43484671823a05a2331c07109b9196e01682ce887310e428d41af847a06ba32cc3df07ba0de42e446358a8614ec07385048c5f000429f461b8bfa14fa308c54f0536156a304c01d0a7d16c62d885608bcb14f414d853a8bbf15fc18a855e8b9315e418a855a8b6b08f42ac45b1852215522d2c3150ab1164618a855c8b07051c08b41eb829e034a0f4c1e903d6161a0b5c0cb031605aa26ec25b0d0e0bb20f0c5b507a6078403241898312001c2d8410f821e05320d7c29b09b9022613283fd0b06086c10b80890336006c0868081035d160e13281130036020c0d6456b84020f9a1b7c3d3079e0dbc11b45698396072400d41d783ae075400d4567847a13722a5c3e707d204d414480268a7304141c9453785ea0bc400d4519864e0ca4013450f86120fa20edc1db0c39140614182ef005a16ea172c203035604d41f6428d84760a34123409d833219c2033c2e505c202740334387870e0f92278c20109db07fc01344d38536054c34b44d1803a14a2236c48f09f20f8a1d4c1530a51093e12e824e86070a6c14083c4847f005418340db853613741d48241047e11b406d42ff826e0e2a000c1550001005e17f8017060500061eb8000837305440dc44cd84fe090a263c1cd07a5116e0f684d4812f0f2419b8105012e116a262c30f066512fe1ab85aa894f0d6c25344b7863217e2254c0cb0316058a253c2d7033b06741e043c7878e12fa250c3f70d39126e0fe83e688ef077423b4499829e05c223bc3f307a511be0e683d488d71a3c2744463829e1a02230c2570675117e18783da885f08b4155405f80e206c2026c05f0099101e2ec867683a30a8420383ac839f0a84346842e823b073c0e8801a819f0474067440d84ca023c00d42a5854a103222dc6cb06660cdc146807d0b251166196845384020fa2228c3ff02960e9212dc25b05d510e621c853c889b021410d4447811202ea222c17b029e118a15ec23d05420c2c15e431f863e17e215fc2a1063a0afa217c31d07bd) (ReplayFast.packedGroup 6 0x6542c0833f078101760af815d09420fdc02e8327050a0fa41f28201012e079c1bb82830ba2108417783a90332018c2ac80870a4a02842884087875214c4043852101421432043c3b7022d01760af808b09420fdc01381ff00ba0fa41f3854b064604bc2fd80870ba20ea42ac851f0142142a043c571010e00c4226804501760ea410e821b02ea06d403b853082bf0fdc0ef4087867e0ae415b8447077101760cc83f703fe01740a183e9043a021c053415d81160fdc146840c814308f406b817d00a20f1c30e408b87ee0ca42294021804205740d9405f87fa131a02ec1990db900be02e802f06460a14050404d83fa0fa2017c04d09ee00bc25f8608809b00bc050830902bd00be02e805f0612057c200832506420d5c25f83bd07760b140388027005e04cc045804c82bf15cc0af86bc83271c241a9405f8d4601740df823f00e2062417781f904ba03d42b4805e81130ff404484c6826704cc0d840ed86b6064c076415f89fe12cc36040ad85de093c175405d80ba156203bc077079101760af84bf02be063c1d580ad038e059434480cd0cce06bc1fb85f103fa07c402e86e4835f15341d580ad02be063c0e38165006218a424885bf0ae60c5435e415f82be10041ab849482bf057c1fb83ab015a07f41f483090e0e15b20afc54d0d4615cc354831507b613ec27c84890bb215c41e485310c52055c35d415d821603d20a8c23d08f502ce0598336815b0544056857d0a8616442ae8551053606ba056c151015a14d42ae85510a861a042bd829b02a6123c219849d095e12e424884e9055a00c40af857506060f240ae81a106c606d4211816b0a4616bc070863e82bf0fe40af828d0a3213c4279415f87f2057a0a8c0ad01420c2429884bf04c2054429e42618ab2098405084bf061209ec14d827d0b6215e213ec56d06f211ca13dc2c10aa90986050830904c214fc0c7854d0ab20fdc2f082910742148411e850084c311a4050422f892617642478631074d06be34f84aa815b02b41c840db8376107205bc3a304c20e72056c3a50612055405680db016e15842ad837907b613e42ec86f70d46157a05bc0ad061202dc0a8c7050a8102de0a88309016d054606d80ad0612153c2aa8379045e0f6a06dc3270a9a0c242ac829b07ee13c41f38377047a1932056c309015a17942cd869b093902b60aa80ad01b502de0a881ae815b066c2008469003a052c1ae827b066202b405b40db82aa185c184846908c6036c2b0855f08d61baa06dc15104fa15fc28886d501b5118e231854888d30c9c194840d804e0f360ff83f509e509f614d827c874b02841c8c5510722150a05bc0b704390e462ae829b04fa15ec1d286810afa16441bc8390874b157414d827d0af6185c2ba439987ae1962044c0890d150e3e1c6870c81130f3404442b180321b2214bc2b109b90a061fc8398822b0454206427d82a20a0427540a18d46028205ac3a504fa0a5a050c0a1016a08040cc818f0c1108061fb83eb07ca0fa41468389071d02862b88469016a025c10083bd08020f0416a800b014203b606580ef01da050c06e42018ae2025c1de84010842141205ac0970402063c21084ed016a154c2af85770afe177c35a40b58ab202d4276856d0a2e0c543824517816a025c10084ed0a2e0a6c295c1530d1a181a28bc18f084215542a4853b0583153c303822f89f60de411740b5812e08040c7842109da151c36285790582054c2aa85b1062e0a5405a42c182a60144247849d047a0b02276c0970b5608062b8820109da141629f85730d52162c27ec4f90bb21a82231c4630aa913b604b83f70929118e29584ed0a0e181c31d8462840314fc100801d09ef10042f142018802057e10083e8816b057c25884ef06760f140d0815d016a0d8c27b446987ee11a21c7c38f004d11ce34f83da81b705e406d419d85aa067221bc4370a4d0e9e1d3859d02c9092e132824a88d3025c1de424b84be0e9208bc53d0a2e141411e8295000e092a04bc1170d46025a1dbc1bb08e617f20dfc2eb05d2133432d41398aee0de42bf41178ae204e42ca811702e70edc04b4117812e0fdc04b859506b60f941bb83e905fe156408b84b90e121c2a09cc571012e0d6c2ca80a18ae61aa42b6853f0a3e170435f81ed02a6162c06b81bf09f613f427f84690c72132c259817309aa0d541ca85b3067602840be823b0272191a125c24b069d08be31c822e876f0fc41db83ea8b2b0d5c04b45018972187227ac23d0c090fc61f882c8897712ec2f944ed83da14ea1f8c2c7099a0cf21f5c3e507d60fa21f6c1770a69025e04b856e87d7081c17f433d805a0bba167c05102fa05c207bc1ff07d9025e07b8681012d0a1e2ac85990a15090e01180210715081e143850081ef044407b835e826b00b431382ef04ba0baa08bc5d905060d04177802b079206d40b4868e81ef03dc0888097022e0bfc09a85b904861a9c34182ce826b03dc0888117071604bc09a833f023e14dc2b880c9075a136c2ec83c9067a1bf208bc0f705060eb426d85d90ae20d04177802b0dd21a3a07bc57101ee081c08b85b8840f03dc2dc8097004a0f9405181e7041e081c10583ad09b611c4088835f068203740b180e90a620ea4005805702da0bbc031861a822f045c04b40f781ee025c27883ec822f028c27a84ec81ef0cfc08f8537004a)))) (q (q (ReplayFast.packedGroup 6 0x8fc2ad4137810e009c09b83e8809301240c880cb02cd03b625380ec818b03140e0844483ab1bd42b7402183f600820e7c4df07da148a093c14f0542073c247843503ea127425784f90c5a049a0c5c52d054214ba07ec2fb05fa098c1ba83d081cb14b405185028003000429f40e381ae001c0be8489089618e407180e50cd203f40ea416f87f208ec0c5412b82a6162c25581ed02de09dc21e41078256041a093c1290ca6049a0c5c281004d03be0c583590196052c0778167007a002a106c3c507920b84171810504aa01e401d40bb81760f420f8c30f0d7904f6067813c83cb0a5411041c982aa0a0c37f41798446123a085c53705ce042c01685a282ef05fc293415782ae19520b2c28f0619044e1d685bd072d00061d48000821304bc24e40bf80920592051c051047a035c12940778ada0ddc1c780770ae218cc1328177017e15b41c7837700ee15c413281e701460fbc1de8025029a066408940bf8ada0e3c03b80a30ae20fbc1dd802505aa0b5c05f40778ada0e3c051827b0a1615b41c780250ac6028c1bb820d07ee069429f81c90a620ea4275817900ee13bc01b849f021106960c78420830700bc2b140a38d5215cc05181af0a7e054c0c185590d46158c15083770c660c242b3418381460ddc2b982650c6605de0ff81d8822714c428f856302ee053c0f840a585fa045408980a4817f15342b182070ab1028e2b6838f004a15b42b8835b06ee0df41bd838f0ac6083429f80a30a9a0a740a98435096213bc2d981a5062210b2051c38f06ee083429f851f0942142c051855905a217c429880bf09d6089c0c141e3808a0cfc15b418389de121428f86bf0d5d05960b380cd03060592025c04b02bf0bf40f1815e809708dc032804b03ca0ae41a58168846f011415c8231046d057e0af82fc82c3167c0b04287869a0dac1b681cb00d61c3a142c6fb07c50a0e0bb817d0a0509fe26c85bf0c41076619581d884fb0604285417b879a08ec0bd41098c5a042213dc19b084109e618786cc84eb070c2eb427386ae16a2135c2bd0a7900d601a8636825f124c097837284cb0fbc1f34201852a15da037c20f04010086037802084c3132430f425d8bea15da10fc30f0a39043e10f810f0431093e2bf81390b8508fe15d830b047e1722125c47704ca0f42096c1f30cea0f82087c12d021d076e0ed84d8848700f40b24241809e126211fc0250ac9085e012857307820d5c017833f0ada044405f8558814b087c10b80a5088d07c62ac850b03e20a1a11dc32b070d06761ad819d01db002c076423989f61224119c54d0a16158c1158530842705dc28f4211853a1532107c3fb06ae0da410783bd04260f42107c36906ae0fec1e7824b016908361fb849a8177099408a80ba84130d3411983d481630cdc0588332840f0c2c148420386b618aa100c3ef03f30fa41f382430512021a0f8c4a30c5907be16b829e83bf1ac415e41d9865a009a086c3fd0bc502ee0d6810d0106006a042c0850175075614e8373055610bc01a8410837f0e140f783dc829b0ff42e84107820e0532094c3db02520f7a0d9c35b084106be0fe8088832b0ff40c4c1d307a20f4c032837501061c3a0bdc459004d05ce0bf843e82bb17e41c1827306a905460e085d6828b0afc18e85ac826b0a8418e86028143053c050412f8bb2124c14e83c9078a0aac082807f0247096401d411f89ca0adc11883048147028c0a8411186f212ea084c54d0d8e156207bc2750201037616885ea81570b4405540bf856e00a4055c1230b4502a606b84988147120c30082bc812b08e411d8588810f0cbc012833080bb0eb42bd405b83ba0ff41e8400f812a003a02bc573004b0174017856f00b603dc01285bb00ae02a2012c0bf0156016c07b8087040e0f941fc80a3041e0844105802504fe05cc05482ef067a00ac06e8061001a171434b40bf80b60444055c08701ee016c2d080be8153017416e83f0810f03dc02d8025004e021c051810907d1021e05580a9010e16ea084c3f9071503de2b7855901ee0174269854c81ef1a0402d81108127042407a402580ba00bc2b7805b0126156407b802506ee0eb427084bd026a16ec11a834e817f0fcc1f540938ade016c14080bf023e04641d684db092617642b8856d078a0f24049836306ca0a9c18b83130b25014e18b8052817f016c0ff865080b70c9c194805b004d024e26d84d909c617a424986010966194c31480bf0dae0ccc19b826b025d016e02e802f0ade0c8c2ac81190612047c1d684db09b2138c2498601096618a436b80bf066e016c120809300f504be049805b0c8d047e02e854c810f021c17740eb82f60752056c0c901d5021e13f80ac80bb0174043856e816f051c33e4087810e02dc17881950a6d045e145839e810f02dc1798697010e02dc179811183fa062205bc08705d20bac266865b00ba045c088808705d60ba41fc802d016e0a5c343863504f20ad4104814b041a0b6c0068060822f021c17484cd05d6196c0ae80b7823e021e043805d02220ca4193802707120fe40a280b68117156436d851e810f0174184812f0a6e0bc4179856f010e022c2b78117032b07640afc0cd0c85021e193812f0652021a097c05d064615bc097815d844e16d2097c2b906460174159803f05b5045e2ed868e811710542bb4087804e080c173406385ae) (ReplayFast.packedGroup 6 0x28206ec3db022e0cca06dc1f303ea1bba067c29d08320eb203cc36b0172072c03c40a186360c641ec83950202033c33280a0805305540c2802881ab01c4047406f898e0f4403781d6817b035c167406380ee018a05dc02b00c102de18780e280c701bc00d4061836204cc049402780c6018401340ab87a20f3c0378262814b01f433c40a38752073405d40a1827a050204ec23d03b5016e1f9805a81370b7c180409785da158a047c2eb0ac501c6038856281130bc42b1408785ea158a03bc2f90ac501b6036856280eb0bcc2b1406f85ee158a031c3250ac50186190856280bf093c011405d833e1b9a00ec4390039006600c81fa80b70774125402989be00a202bc2ef0ac5000600081d480a300040e7402f800214a2014c0010a4500960008402804700042bd402180020b6a00ec0010ab9005e00082dc802b00041af400d80020172005c56f000300040118015005200340008051002e005400586b8802b002c00e800d002a15ca005c01d0042002c02b85630542028a005c2bb002e0884005802f05760092029c1dd02be0f4a011c001001a063c2ea8221034a15cc00b800b004600be27d86e68047008c000800d031e1754012c2210042127c1614023800200340c785d5044206942b980170d71008600b80210ae615b4012811100461422012c00d00c60002011c00d00a20002010c0170ada0004006818f004a158c1fb85f10ba61bb411081de803b0034000818f003a008401180250ac60fdc15085d30a35008e01080170a4215cc01185f480430004076800c803b003400e8021002e15cc011802f0bea1482017c001003a0674006800101da146a011c3090ae60004006818f0016088416885d5012e171c10f401d801614fc00e852b0ae5007615d8017000200942b183f70442080c0ef8520802f12fc000400d8002063c2a680170ae205340ee8163068e016a000c00d000213dc0128022800300343518571004a15cc005853f000213f435e4001801a00942b9802f00160c24110809703de0374000400d801a1534029857301fa014c2b98021003a158c2b8822100a615cc250800b0a7e0a8430c849d093e1bc425882a301ca036c27b851480a700742b1800b0a7e07b40298571083614b40c584f480a700742b1820f0ada04d42ac401d801600742b98563061e0b4429f80ab009e0274029857108361342029c00b0a7e07b410785cb00ee05d4142401d85760082006c0170ae2083c2b68295002e15c400e8563036614c402f8137044201bc13481e7010e084c0cd829d00160ea4006853f0ab201d415682ab006208a402984ad066a02bc030804f0c961b5a029c58f0c02147c02984d480eb002c29f84910b1e180428f84d500ea014e02980d4810f142c2cb855880bf00742b1829d00160ea429881a70da6142a00ec0170ae20ff4005801d0a7d0146168818f03c61752014c309061e088c2b1402380161822010c0150ab20b4432b81990a3d005600a80fd0ae100562ac80150942142a00ac2d101ae002c29f817d0be214c437880ab08ce0902005c0150ab2002c28f80210ae2005c2a6802308021a7428580a1011d008e2b68015005215cc11080bd0d790086047814f002a083c35181af011201dc2b1857309ae079c2ac82a108d9002e011808f02aa005404e82d70016017c0cc84f7005215cc028802106b602dc29b86630a6e0ae404380f080bf027416b819907fa017c052868a811f023c0ca8530811f14c42b88017044e1532014c01507ee07f40fc40238a9a04340844015802a008c0148015005e158c03b808f002e15c40ca81af011215cc0f3830f04720f8a047c0150a99008e107809b0ae2008c2a640298ce6059c00ac12705a202ac01482b502160054047870e821702ac014810b05a20adc19f82d10382047a085c0ab00520b4415a82b7067e085c085820b0d8d049e01680aa810f00ac04340518ae2088403b85630ab2051402881270a05059e2b880170a9904a623083c481fb0fcc07e812587e60782070c37b01c1000e14980028023041423a84c1038a00441b3410f87f2043c32e81d8821f0fe4229816e80ff01fc1c94109802e15c2071c4b109de13ec3298333078a0f2420282570a7100f601e8166814f053c0924079842a0e6c10c404186c615b200bc0410ada01e4053819d0046069c00b40a78a6201e401180250ac60fdc0d381b30392010428581b9045614fc24981fd095e15b428785b28083010403c409b87ea021632f823b04090106020802280f3156401180250ac60af4103810880830fdc0bd40238552060c2b9802309f21764187829d091a13fc2598040804715cc18782df0552008c03c84bf04e6066c11940798d7a15ca011c573061e0a74248848908fa13bc1e28023079101062d9820c80470414171807905c209541ef83db0252026c1388592802f0aa41fb85f105b21a440208691071a0aa401783c3002e13bc1e481b5004501061c68077055200bc2b1850b01c6147a011c18f077a1adc0b18349021e03340208029010a029c00d802302da0a641a3826681b714342ad853301b618b200ec5e30039089e0e380450d6d088e04b83410d1108862ac8315061615cc08ac0250ac5021e12d808680870dac1a1804300d60ae408a81ac83f7098c2c141b3833206ca09bc06f07de083c09b82ff0ad507061fe86c68323)) (q (ReplayFast.packedGroup 6 0x191a001c57300a2007c00486e30a6614542f784e7076a0c6c18c84db09c2138c0f985870bb2132c25980c30006108c14a831e8013002402880428013014400f8521075e053c06b86a509b6138426c84e3018a09d40fa81f30bb212f42df84b302ba191c2c381290845000600a8031033e008429881150002037c02c803f0762136c27084e30bb2121c2598677078a04fc1e4816506c6004c20784250902122c221841f001201540f2405f861603e421340558762136c2468493053a055c155806702f2093201fc01f0ad900c60108531022a016401882bb075214c408a8001003e0ec432284db09b2138c2ec858f096619dc09f86e1001e05941b1842300a9008606f8021003e15cc00080df007e1b8c29985ef075e0ed427084d9099616fc050403f807e15ca021c037076100fe00083b109b6176433b84e3096613642df8059096e1884183864702520544377403789b6138426c84e306f20ed42ec84cb0b7e12cc13a80030276036a018c031009a0c2c0e8403180620eb2010c01f00b615cc1d6806500be01cc27080e309b1007e000800b002a0e3401081150a62007c2ac830b05420ec426d85e90bb212342098653027e0b8412a803a803f002c00a80210a620fe4042801e8063136c26c86f10c0209aa015c09d0765009e03183dc8043002c2b980210a9a0ec400a838d0a62136c2ec83c50792041426c85bf09c612cc136827f0926101c01d825908c20c1c15780370c8d00860058021004e00a61d884e1097a022a013c5310042009c2938053075e136c2ec867709c612cc26c858f09c2121c1c683c5027e00ec054825704b21b2c0278249048a0c24289823505a60b32013c021002a0ec41c684db09b2138c2ec85bf096612dc3108307085a130401383c5027e131412b8366804f13642df84db096e138425e83070c4210c40a782bb0552123c2158225032500860108530804703640794021802a052c1ac801f076200841188573006200a4013836a8043008c1d884d9003e052c1ac8573005207ac01581e70042010c1598089006100ae0cb83590762136400f814b005207ac0f38079006200fc04482b88047008c2b983b10462007c0a5835900620dac015802780da009a018c56902960d6405a802b00e206c409981ad026202b407a4027810e023a011c57306b20ec400f814b050e0304064802b00e2008c04380890035008e15c80d50062009c04b8160800b00140114073800a0972037c0050271017e002805e80cb0014100400d800a0032031c0050da90096002802480c30014288405d800a154a02dc0050aed014e002857e809b00142af404b800a149201cc0050a8900be2c78172805b0d8c3224029861e00a41d8402b89b216fc22f85b707b200a627184b309b216fc26d85d9078a0d8406e401980320eb200fc5cd0de214fa00cc12f09b500562b8800580160054002801903ba192200cc015000a00a400c801f0a3e15cc0bf802c80530ffc03040158016007c00a83ff06d219b401480fd0c1100a6298801507fe0da433683a900320004014810f01061a62014c01507fe0da4336801f0c5e15ca00fc01f000a002a00fc14b06d20d6422883ff06d202d412f812080330ffc05583710bda018c3094005802a001423b805b022a006404d85a7068a023200cc005002a0fcc0294015800a14c400a8029024a03f408a80190a9a0a7434c40158ada001400a8115082a0c2c2ac401987e60ea40fe80a2802b15b400283f3000203f408a83b109b6005402683a90422123a00ac00507e604940ec81ff0146050c08c830901fa14c408a821109c612cc26c858f09b612340008165066e02bc10e821b032e06d40e6802f001e007c2a686150c8d00162b9802b000a00641d684e109b2132c2df856d0072012c0ee80150d52187c1b083d5041203340314039831a0774072805d036d006606780058ada000403a83b109c612cc27084cb09b61174002802b00b216cc18d8319000214c428f854d0d7e053c232833b0c8e00e403e815a800b037c00083b109c2136426585bf000a130c05081aa800b00040158197014e01bc0328063079603240a38019026203a400285310d520ec426c858f09c212f424384cb0d7e053c20a8395048e19a418d866f0129019603a854d039a00041d884db0926037c053802b08de0d840328073017201b429886bf0122053c130811300621be41c080ff081608b415740a780020ec426c85bf03e100b624b80e4805715b405884cf076213642df802d03e2029c0ee81890176082c0d6802b00da0ac4032806308dd02c6067802d805a01d42d280b0805b01d4058830900020ec426c85bf03e200b2056c20b015900b600b802c816300041d884e3096613642c785bf09b6117405840758d5200041d884e1099601d406940b181621532050c295014102c6000850b0a62053c09680e70c8202cc08180b0817707742ff805d8176183a02bc58b00ba0f641cc402d858e0b24266802d00ad039618784c2819f077425440a78da206aa041c29d0cf501de2048054801f0c44007833680ab10ec2c38055014d01861b781d300ee17b4046808300c1025e0da813280ef074c1e8406f898e01bc03b8064811f025c359808e80eb002c2ee86a901ca01d406740e5861e17ba067c00b075e13642df81ab06c211bc3684023819e008a071c4cb0b7e) (q (ReplayFast.packedGroup 5 0xbc2d9829505460c2400682c7046a091c003851e801f00041d784db0bb20f240da84a880130aa40028019075e138c25984d90b1e138424384cb09b617640018115079206d40138029078a0d8c29f851f0d7e142c0d08153000e00240078013048d00a6000804502d5009e00c856c803b124c2a7829d02460aaa006c1e900390016014801900b600e402c8003022a009c02e800d000a138426c84e30996163c259816502a6003c032833b001201ea013c00100520124013804b00560132017c1a1052a105419d83110aad00862a0853b03460082014c001075e136c2ec818d00020f240da82428047032c01e4019802a0004001801901de043c1d984d90b1e14fc285851f0ab2054c05e4019800203bc00c802700510066001838d022a00642a640038046000c0118039000203bc0258053001a00bc26c40238ae6008c0198031076213642df8056804700c413c8022806f06f401d4023800200c407783af09b216fc0df858f09b617640d08187096e161c220844f02e6008a019c3af006617a400f80b680670ebc01884a500020ebc26c858f0b7e0aec1c680ef02560ebc26c85bf037e138420b84db0bb206840c384b70b0e10b42208449089e1154011800702b2034401981bd0bad00ce00f80c70065008e26c858f09b611c42ec84370132054c0f6845b035203ec0114031875e007c27184b309b216fc26d85d90c8a175c13f8105006215040d180a5072500c600f84b7071a0044183842c804f00040c682d3017d008600f83c900fe0dca00fc15500030004005401383ca11fc240842d01ee004a004c6750595000e1d784d90b7e01bc01380528003005429880010012000c08a801f01d60082001c01f01d615cc00180370969007e075801f0a4214341d780c509b6138413a85d9090e0f141df803a80430ec426d84e109c6176424686f1097a12cc33b813b078a05941b18013081e1094211848b088603840a786690d9e0a941268066801300fc29880df000203ac1d7802d0c8a175c27084e306ca070c26584bd0966108c22b80e1008e01a408d8350800300540008059000614c4004811507ae01441d786450bae00b427084d909c60d940e181bb0996163c30084b3004210a4211847901c2017c28d814f0d4a003c19c81f68043000402883af09c612cc26c858f09c212f426d8059000614c408a80090bae070c3228365005a0aec0b2842301c2053c33486cf001e01da004c0590006014400f8521075e053c06280d70d4a138426c84e30c8a09d425e858f096605c4027809f0012064419982570075002608a80590032153c169860d059208d418481d906aa0cdc199811904de) (ReplayFast.packedGroup 4 0x160054001800d0002004400f8115000a067c2c2854d0a1601042eb829d006a004a000c0050006003c00681fd0002133c00e8007033e00840358009002e0ebc00d80930bd2094432285d705ca041418486530031007e00683f9000607f400e80050102001c10d811d029219aa006c015001a00460018005001e133a006c57300220ebc26c85bf0356079c0018005000e003c000800d020e00943614011875e19142eb857309b216fc27184b304da09fc001838d033e0c1c216801f002100061bf800080430114000401d8b9e000200cc01f0725005e15880008027007c29c400f8cce0002006c58d000100260b48000800f071c00040058002000c0e3818d0485000e0048001000a04540018175001e004c0068007053a0eb411784da8027000400181750045003e000804904fa000a002c0050de500360c08060800b0004002800302fe03bc02540078302141a002c38d000a000c26783ad09b6176427184b302ee016429f84d90b7e061c0d081bf096e191c09484db0bb2068400340098db2000a003c3c5006e0f22002c0ef0001000e00a8019075e136c2ec8003022a00241e28005002e138c25984d90b1e138424384930792041401081a1003a05940168423001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438883 : (runProg 5 (evenMask 217) (s2438883,get4 s2438883 0) p2438883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h113 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have u36 := (R (R (R Z4108 u53 53) u100 100) u117 117)
  have u51 := (R (R (R Z4153 u53 53) u115 115) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438883 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z1570 96),(R u96 Z3308 96),(R u1 Z17 1)⟩,⟨(R u70 Z661 70),(R u71 Z1999 71),Z3641,(R u70 Z661 70)⟩,⟨(R u6 Z1073 6),(R Z2377 u112 112),Z4015,(R u6 Z1073 6)⟩,⟨(R u27 Z1385 27),Z2815,(R u27 Z1385 27),(R u27 Z1385 27)⟩⟩,⟨⟨(R u71 Z311 71),(R u1 Z1644 1),Z3372,(R u71 Z311 71)⟩,⟨(R u7 Z704 7),(R u57 Z2076 57),Z3721,(R u7 Z704 7)⟩,⟨(R u7 Z1124 7),Z2419,Z4044,(R u7 Z1124 7)⟩,⟨Z1431,Z2909,Z1431,Z1431⟩⟩,⟨⟨(R u73 Z453 73),(R u51 Z1763 51),Z3443,(R u73 Z453 73)⟩,⟨Z845,(R (R Z2194 u44 44) u59 59),Z3810,Z845⟩,⟨(R (R Z1189 u8 8) u32 32),(R u114 (R u113 Z2571 113) 114),Z4086,(R (R Z1189 u8 8) u32 32)⟩,⟨Z1499,(R (R Z3102 u122 122) u123 123),Z1499,Z1499⟩⟩,⟨⟨Z574,(R u70 Z1947 70),Z3569,Z574⟩,⟨(R Z973 u52 52),(R (R Z2297 u46 46) u61 61),Z3862,(R Z973 u52 52)⟩,⟨(R Z1295 u58 58),Z2753,Z4131,(R Z1295 u58 58)⟩,⟨(R u96 Z1523 96),(R (R Z3236 u59 59) u64 64),(R u96 Z1523 96),(R u96 Z1523 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u96 Z1618 96),Z3319,(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z674 70),(R u71 Z2004 71),Z3658,(R u70 Z674 70)⟩,⟨(R u70 Z1089 70),Z2382,Z4022,(R u70 Z1089 70)⟩,⟨Z1395,Z2841,Z1395,Z1395⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),(R u36 Z1695 36),Z3378,(R u73 (R u65 Z396 65) 73)⟩,⟨(R u71 Z726 71),Z2117,Z3737,(R u71 Z726 71)⟩,⟨(R u7 Z1130 7),Z2424,Z4049,(R u7 Z1130 7)⟩,⟨(R Z1454 u61 61),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R Z1454 u61 61),(R Z1454 u61 61)⟩⟩,⟨⟨Z463,(R (R (R u36 Z1825 36) u44 44) u52 52),Z3489,Z463⟩,⟨(R u114 Z884 114),(R (R Z2219 u105 105) u123 123),Z3828,(R u114 Z884 114)⟩,⟨(R u96 Z1204 96),(R u114 Z2583 114),Z4113,(R u96 Z1204 96)⟩,⟨(R u96 Z1509 96),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z1958,Z3575,(R (R Z602 u5 5) u9 9)⟩,⟨Z998,(R (R Z2323 u105 105) u125 125),Z3873,Z998⟩,⟨(R (R Z1320 u89 89) u122 122),(R u114 Z2790 114),Z4138,(R (R Z1320 u89 89) u122 122)⟩,⟨(R u27 Z1545 27),(R (R Z3260 u123 123) u125 125),(R u27 Z1545 27),(R u27 Z1545 27)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z1623 96),Z3324,(R u6 Z262 6)⟩,⟨Z682,(R u48 (R u36 Z2022 36) 48),Z3707,Z682⟩,⟨(R u70 Z1097 70),(R u48 Z2386 48),Z4030,(R u70 Z1097 70)⟩,⟨Z1415,(R (R Z2880 u52 52) u64 64),Z1415,Z1415⟩⟩,⟨⟨Z421,(R u114 Z1736 114),Z3385,Z421⟩,⟨(R u48 Z746 48),Z2161,Z3760,(R u48 Z746 48)⟩,⟨(R u71 Z1148 71),(R Z2433 u112 112),(R (R Z4058 u53 53) u117 117),(R u71 Z1148 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u27 Z484 27),Z1905,Z3522,(R u27 Z484 27)⟩,⟨(R u51 Z902 51),Z2252,Z3835,(R u51 Z902 51)⟩,⟨(R u57 Z1223 57),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z4120,(R u57 Z1223 57)⟩,⟨Z1513,(R (R Z3206 u122 122) u125 125),Z1513,Z1513⟩⟩,⟨⟨(R u73 Z625 73),(R u7 Z1974 7),Z3591,(R u73 Z625 73)⟩,⟨Z1009,Z2360,Z3878,Z1009⟩,⟨(R (R u27 Z1346 27) u59 59),Z2794,(R (R Z4160 u53 53) u117 117),(R (R u27 Z1346 27) u59 59)⟩,⟨Z1550,Z3292,Z1550,Z1550⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1636 96),Z3337,(R u70 Z279 70)⟩,⟨(R u7 Z697 7),(R (R (R Z2062 u72 72) u100 100) u112 112),Z3715,(R u7 Z697 7)⟩,⟨Z1110,(R u48 Z2390 48),Z4037,Z1110⟩,⟨(R u96 Z1419 96),Z2890,(R u96 Z1419 96),(R u96 Z1419 96)⟩⟩,⟨⟨Z440,(R u51 (R u36 Z1749 36) 51),Z3417,Z440⟩,⟨(R u96 Z777 96),(R (R Z2168 u105 105) u122 122),Z3786,(R u96 Z777 96)⟩,⟨Z1170,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z4062,Z1170⟩,⟨Z1487,Z3098,Z1487,Z1487⟩⟩,⟨⟨Z527,(R u6 Z1924 6),Z3550,Z527⟩,⟨(R u51 (R u27 Z913 27) 51),(R (R Z2271 u100 100) u112 112),Z3858,(R u51 (R u27 Z913 27) 51)⟩,⟨(R Z1291 u58 58),(R u114 Z2686 114),(R (R Z4127 u53 53) u117 117),(R Z1291 u58 58)⟩,⟨(R u96 Z1518 96),Z3231,(R u96 Z1518 96),(R u96 Z1518 96)⟩⟩,⟨⟨(R u6 Z641 6),(R u71 Z1988 71),Z3611,(R u6 Z641 6)⟩,⟨(R u6 Z1065 6),Z2365,Z3882,(R u6 Z1065 6)⟩,⟨(R u27 Z1378 27),(R u51 Z2811 51),Z4164,(R u27 Z1378 27)⟩,⟨(R u96 Z1562 96),(R u96 Z3299 96),(R u96 Z1562 96),(R u96 Z1562 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1575,(R Z3311 u112 112),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z668 70),(R u71 Z2000 71),Z3652,(R u70 Z668 70)⟩,⟨(R u6 Z1074 6),(R Z2378 u112 112),Z4016,(R u6 Z1074 6)⟩,⟨Z1389,(R u51 Z2823 51),Z1389,Z1389⟩⟩,⟨⟨(R u71 Z312 71),(R u1 Z1649 1),Z3373,(R u71 Z312 71)⟩,⟨(R u71 Z714 71),(R u57 Z2078 57),Z3722,(R u71 Z714 71)⟩,⟨(R u7 Z1126 7),Z2420,Z4045,(R u7 Z1126 7)⟩,⟨(R Z1450 u61 61),Z2910,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R u73 Z454 73),(R (R (R (R Z1795 u67 67) u97 97) u100 100) u115 115),Z3446,(R u73 Z454 73)⟩,⟨Z847,(R (R Z2195 u44 44) u59 59),Z3811,Z847⟩,⟨(R u96 Z1194 96),(R u114 (R u113 Z2573 113) 114),Z4087,(R u96 Z1194 96)⟩,⟨Z1500,Z3158,Z1500,Z1500⟩⟩,⟨⟨Z580,(R u70 Z1949 70),Z3570,Z580⟩,⟨(R Z975 u52 52),(R (R Z2299 u46 46) u61 61),Z3863,(R Z975 u52 52)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2767,(R (R Z4135 u53 53) u117 117),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1525,(R (R Z3237 u59 59) u61 61),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u96 Z1620 96),Z3320,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z676 70),Z2011,Z3670,(R u70 Z676 70)⟩,⟨(R u70 Z1091 70),(R u48 Z2383 48),(R (R Z4027 u53 53) u117 117),(R u70 Z1091 70)⟩,⟨(R u96 Z1412 96),(R (R Z2855 u115 115) u117 117),(R u96 Z1412 96),(R u96 Z1412 96)⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),Z1698,Z3380,(R u73 (R u65 Z399 65) 73)⟩,⟨(R u71 Z729 71),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3756,(R u71 Z729 71)⟩,⟨(R u71 Z1139 71),Z2425,Z4052,(R u71 Z1139 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z3052,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z466,Z1857,Z3510,Z466⟩,⟨(R u114 Z886 114),(R (R Z2220 u105 105) u123 123),Z3829,(R u114 Z886 114)⟩,⟨(R u96 Z1207 96),(R u114 Z2586 114),Z4114,(R u96 Z1207 96)⟩,⟨(R u96 Z1510 96),Z3198,(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩,⟨⟨(R u73 Z612 73),(R u7 Z1965 7),Z3578,(R u73 Z612 73)⟩,⟨Z999,(R (R Z2325 u105 105) u125 125),Z3874,Z999⟩,⟨(R Z1321 u122 122),(R u114 Z2791 114),Z4139,(R Z1321 u122 122)⟩,⟨(R u27 Z1546 27),(R Z3261 u125 125),(R u27 Z1546 27),(R u27 Z1546 27)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u96 Z1624 96),Z3331,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z691 7),(R u48 Z2025 48),Z3708,(R u7 Z691 7)⟩,⟨(R u70 Z1099 70),(R u48 Z2387 48),Z4031,(R u70 Z1099 70)⟩,⟨Z1416,(R (R Z2881 u52 52) u64 64),Z1416,Z1416⟩⟩,⟨⟨Z433,(R (R (R Z1741 u66 66) u97 97) u100 100),Z3386,Z433⟩,⟨(R u48 Z752 48),(R (R Z2164 u105 105) u122 122),Z3762,(R u48 Z752 48)⟩,⟨(R u71 Z1150 71),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z4059,(R u71 Z1150 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u27 Z493 27),(R u6 Z1909 6),Z3524,(R u27 Z493 27)⟩,⟨(R u27 Z903 27),Z2253,Z3837,(R u27 Z903 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z4121,(R u57 (R u27 Z1229 27) 57)⟩,⟨Z1514,(R (R Z3207 u122 122) u125 125),Z1514,Z1514⟩⟩,⟨⟨Z633,(R u7 Z1976 7),Z3596,Z633⟩,⟨(R (R Z1027 u5 5) u53 53),Z2361,Z3879,(R (R Z1027 u5 5) u53 53)⟩,⟨(R (R u27 Z1348 27) u59 59),(R u114 Z2796 114),(R (R Z4161 u53 53) u117 117),(R (R u27 Z1348 27) u59 59)⟩,⟨(R u27 Z1552 27),(R u96 Z3294 96),(R u27 Z1552 27),(R u27 Z1552 27)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1637 96),Z3339,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z700 7),(R u57 Z2067 57),Z3716,(R u7 Z700 7)⟩,⟨(R u7 Z1116 7),(R u48 Z2392 48),Z4038,(R u7 Z1116 7)⟩,⟨(R u96 Z1420 96),Z2900,(R u96 Z1420 96),(R u96 Z1420 96)⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R u51 (R u36 Z1752 36) 51),Z3424,(R (R Z443 u2 2) u9 9)⟩,⟨(R (R Z787 u72 72) u112 112),Z2170,Z3787,(R (R Z787 u72 72) u112 112)⟩,⟨Z1176,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z4079,Z1176⟩,⟨Z1488,(R (R Z3099 u122 122) u123 123),Z1488,Z1488⟩⟩,⟨⟨Z528,(R u70 Z1938 70),Z3563,Z528⟩,⟨(R u51 (R u27 Z916 27) 51),(R (R Z2274 u100 100) u112 112),Z3859,(R u51 (R u27 Z916 27) 51)⟩,⟨(R Z1292 u58 58),(R u114 Z2688 114),Z4128,(R Z1292 u58 58)⟩,⟨(R u96 Z1519 96),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u96 Z1519 96),(R u96 Z1519 96)⟩⟩,⟨⟨(R u6 Z644 6),(R u71 Z1993 71),Z3613,(R u6 Z644 6)⟩,⟨(R u6 Z1067 6),Z2372,Z3883,(R u6 Z1067 6)⟩,⟨(R u27 Z1379 27),(R u51 Z2812 51),Z4165,(R u27 Z1379 27)⟩,⟨(R u96 Z1563 96),Z3301,(R u96 Z1563 96),(R u96 Z1563 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1576,Z3317,Z141⟩,⟨(R u70 Z670 70),(R u71 Z2002 71),Z3654,(R u70 Z670 70)⟩,⟨(R u6 Z1077 6),(R Z2379 u112 112),Z4018,(R u6 Z1077 6)⟩,⟨Z1390,(R u51 Z2824 51),Z1390,Z1390⟩⟩,⟨⟨(R u71 Z313 71),(R u1 Z1655 1),Z3375,(R u71 Z313 71)⟩,⟨(R u71 Z720 71),(R u57 Z2081 57),Z3733,(R u71 Z720 71)⟩,⟨(R u7 Z1127 7),Z2421,Z4046,(R u7 Z1127 7)⟩,⟨(R Z1451 u61 61),Z2911,(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R u73 Z457 73),(R (R (R u36 Z1820 36) u44 44) u52 52),Z3469,(R u73 Z457 73)⟩,⟨Z856,Z2203,Z3816,Z856⟩,⟨(R u96 Z1198 96),(R u114 (R u113 Z2574 113) 114),Z4088,(R u96 Z1198 96)⟩,⟨(R Z1502 u32 32),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z1502 u32 32),(R Z1502 u32 32)⟩⟩,⟨⟨Z590,(R u70 Z1951 70),Z3572,Z590⟩,⟨(R Z976 u52 52),(R (R Z2301 u46 46) u61 61),Z3866,(R Z976 u52 52)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2768,Z4136,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1526,(R (R Z3258 u123 123) u125 125),Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u96 Z1621 96),Z3321,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z677 70),(R u48 (R u36 Z2016 36) 48),Z3699,(R u70 Z677 70)⟩,⟨(R u70 Z1093 70),(R u48 Z2384 48),Z4028,(R u70 Z1093 70)⟩,⟨(R u96 Z1413 96),Z2859,(R u96 Z1413 96),(R u96 Z1413 96)⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),(R u36 Z1704 36),Z3382,(R u73 (R u65 Z405 65) 73)⟩,⟨(R u71 Z732 71),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3758,(R u71 Z732 71)⟩,⟨(R u71 Z1144 71),Z2427,Z4053,(R u71 Z1144 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R Z473 u66 66),(R (R Z1875 u5 5) u53 53),Z3512,(R Z473 u66 66)⟩,⟨(R u114 Z889 114),(R Z2221 u123 123),Z3830,(R u114 Z889 114)⟩,⟨(R Z1212 u72 72),(R (R u114 Z2593 114) u122 122),(R (R Z4118 u53 53) u117 117),(R Z1212 u72 72)⟩,⟨(R u96 Z1511 96),Z3204,(R u96 Z1511 96),(R u96 Z1511 96)⟩⟩,⟨⟨Z616,(R u7 Z1967 7),Z3579,Z616⟩,⟨Z1001,(R (R Z2327 u105 105) u125 125),Z3875,Z1001⟩,⟨(R (R u27 Z1344 27) u59 59),(R u114 Z2792 114),(R (R Z4158 u53 53) u117 117),(R (R u27 Z1344 27) u59 59)⟩,⟨(R u27 Z1547 27),(R (R Z3263 u123 123) u125 125),(R u27 Z1547 27),(R u27 Z1547 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1634 96),Z3333,(R u70 Z277 70)⟩,⟨(R u7 Z694 7),(R u48 (R u36 Z2028 36) 48),Z3710,(R u7 Z694 7)⟩,⟨(R u70 Z1103 70),(R u48 Z2388 48),Z4032,(R u70 Z1103 70)⟩,⟨Z1417,(R (R Z2884 u52 52) u64 64),Z1417,Z1417⟩⟩,⟨⟨Z434,Z1746,Z3388,Z434⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z2166 u105 105) u122 122),Z3763,(R (R Z760 u8 8) u32 32)⟩,⟨(R u71 Z1152 71),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z4060,(R u71 Z1152 71)⟩,⟨Z1481,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z1481,Z1481⟩⟩,⟨⟨(R (R Z496 u3 3) u9 9),(R u6 Z1915 6),Z3545,(R (R Z496 u3 3) u9 9)⟩,⟨(R u51 Z905 51),Z2259,Z3841,(R u51 Z905 51)⟩,⟨Z1269,(R (R (R u51 Z2619 51) u52 52) u59 59),Z4122,Z1269⟩,⟨Z1516,(R (R Z3209 u122 122) u125 125),Z1516,Z1516⟩⟩,⟨⟨(R u6 Z635 6),(R u7 Z1977 7),Z3598,(R u6 Z635 6)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z2362,Z3880,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,⟨Z1375,(R u114 Z2797 114),Z4162,Z1375⟩,⟨(R u27 Z1553 27),Z3295,(R u27 Z1553 27),(R u27 Z1553 27)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u96 Z1638 96),Z3341,(R u7 Z295 7)⟩,⟨(R u7 Z701 7),(R u57 Z2070 57),Z3718,(R u7 Z701 7)⟩,⟨(R u7 Z1118 7),Z2394,Z4039,(R u7 Z1118 7)⟩,⟨Z1421,Z2907,Z1421,Z1421⟩⟩,⟨⟨(R u73 Z450 73),(R u51 (R u36 Z1754 36) 51),Z3425,(R u73 Z450 73)⟩,⟨(R u1 Z795 1),(R (R Z2191 u44 44) u59 59),Z3789,(R u1 Z795 1)⟩,⟨(R (R Z1184 u8 8) u32 32),(R u114 (R u113 Z2568 113) 114),Z4080,(R (R Z1184 u8 8) u32 32)⟩,⟨Z1490,(R (R Z3100 u122 122) u123 123),Z1490,Z1490⟩⟩,⟨⟨Z566,(R u70 Z1940 70),Z3564,Z566⟩,⟨(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115),(R (R Z2275 u100 100) u112 112),Z3860,(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115)⟩,⟨(R Z1293 u58 58),Z2691,Z4129,(R Z1293 u58 58)⟩,⟨(R u96 Z1520 96),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u96 Z1520 96),(R u96 Z1520 96)⟩⟩,⟨⟨(R u6 Z647 6),(R u71 Z1994 71),Z3620,(R u6 Z647 6)⟩,⟨(R u6 Z1069 6),Z2374,Z3884,(R u6 Z1069 6)⟩,⟨(R u27 Z1383 27),(R u51 Z2813 51),Z4166,(R u27 Z1383 27)⟩,⟨(R u96 Z1564 96),(R u96 Z3303 96),(R u96 Z1564 96),(R u96 Z1564 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R u96 Z1617 96),Z3318,(R u36 Z161 36)⟩,⟨(R u70 Z673 70),(R u71 Z2003 71),Z3656,(R u70 Z673 70)⟩,⟨(R u70 Z1086 70),(R Z2381 u112 112),Z4021,(R u70 Z1086 70)⟩,⟨Z1391,Z2840,Z1391,Z1391⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1693,Z3376,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z721 71),(R Z2086 u9 9),Z3735,(R u71 Z721 71)⟩,⟨(R u7 Z1129 7),Z2422,Z4047,(R u7 Z1129 7)⟩,⟨(R Z1453 u61 61),(R u57 Z2928 57),(R Z1453 u61 61),(R Z1453 u61 61)⟩⟩,⟨⟨Z460,(R (R (R u36 Z1824 36) u44 44) u52 52),Z3472,Z460⟩,⟨(R (R Z870 u2 2) u50 50),(R (R Z2217 u105 105) u123 123),Z3823,(R (R Z870 u2 2) u50 50)⟩,⟨(R u96 Z1200 96),(R u114 Z2580 114),Z4089,(R u96 Z1200 96)⟩,⟨(R u96 Z1508 96),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u96 Z1508 96),(R u96 Z1508 96)⟩⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z1952,Z3574,(R (R Z601 u5 5) u9 9)⟩,⟨(R Z977 u52 52),Z2306,Z3868,(R Z977 u52 52)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2776 u50 50) u53 53),Z4137,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1534,(R (R Z3259 u123 123) u125 125),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z1622 96),Z3323,(R u6 Z261 6)⟩,⟨(R u70 Z679 70),(R u48 Z2019 48),Z3701,(R u70 Z679 70)⟩,⟨(R u70 Z1095 70),(R u48 Z2385 48),Z4029,(R u70 Z1095 70)⟩,⟨(R u96 Z1414 96),Z2862,(R u96 Z1414 96),(R u96 Z1414 96)⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),(R (R Z1718 u2 2) u50 50),Z3384,(R (R (R u73 Z417 73) u89 89) u105 105)⟩,⟨Z739,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3759,Z739⟩,⟨(R u71 Z1146 71),(R Z2430 u112 112),Z4054,(R u71 Z1146 71)⟩,⟨(R Z1478 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z474,(R (R (R Z1901 u69 69) u97 97) u117 117),Z3519,Z474⟩,⟨(R u27 Z900 27),(R (R Z2222 u105 105) u123 123),Z3833,(R u27 Z900 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z4119,(R u57 (R u27 Z1220 27) 57)⟩,⟨Z1512,(R (R Z3205 u122 122) u125 125),Z1512,Z1512⟩⟩,⟨⟨(R u73 Z618 73),(R u7 Z1968 7),Z3589,(R u73 Z618 73)⟩,⟨Z1003,(R (R Z2328 u105 105) u125 125),Z3876,Z1003⟩,⟨(R (R u27 Z1345 27) u59 59),Z2793,(R (R Z4159 u53 53) u117 117),(R (R u27 Z1345 27) u59 59)⟩,⟨Z1549,Z3291,Z1549,Z1549⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1635 96),Z3335,(R u70 Z278 70)⟩,⟨(R u7 Z695 7),(R (R (R Z2059 u72 72) u100 100) u112 112),Z3713,(R u7 Z695 7)⟩,⟨Z1105,(R u48 Z2389 48),Z4034,Z1105⟩,⟨(R u96 Z1418 96),(R (R Z2885 u52 52) u64 64),(R u96 Z1418 96),(R u96 Z1418 96)⟩⟩,⟨⟨Z437,(R u36 Z1748 36),Z3412,Z437⟩,⟨(R u96 Z771 96),(R (R Z2167 u105 105) u122 122),Z3784,(R u96 Z771 96)⟩,⟨(R u71 Z1156 71),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z4061,(R u71 Z1156 71)⟩,⟨Z1486,Z3095,Z1486,Z1486⟩⟩,⟨⟨(R u73 Z504 73),(R u6 Z1921 6),Z3546,(R u73 Z504 73)⟩,⟨(R u51 (R u27 Z907 27) 51),Z2265,Z3854,(R u51 (R u27 Z907 27) 51)⟩,⟨Z1275,(R u114 Z2684 114),Z4123,Z1275⟩,⟨Z1517,Z3211,Z1517,Z1517⟩⟩,⟨⟨(R u6 Z638 6),(R u7 Z1978 7),Z3602,(R u6 Z638 6)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z2363,Z3881,(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,⟨(R u27 Z1377 27),Z2806,Z4163,(R u27 Z1377 27)⟩,⟨(R Z1558 u32 32),(R u96 Z3297 96),(R Z1558 u32 32),(R Z1558 u32 32)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1639 96),Z3353,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z703 7),(R u57 Z2072 57),Z3719,(R u7 Z703 7)⟩,⟨(R u7 Z1120 7),Z2399,(R (R Z4043 u53 53) u117 117),(R u7 Z1120 7)⟩,⟨Z1428,Z2908,Z1428,Z1428⟩⟩,⟨⟨(R u73 Z451 73),(R u51 Z1760 51),Z3441,(R u73 Z451 73)⟩,⟨(R u1 Z798 1),(R (R Z2193 u44 44) u59 59),Z3792,(R u1 Z798 1)⟩,⟨(R (R Z1187 u8 8) u32 32),(R u114 (R u113 Z2570 113) 114),(R (R Z4085 u53 53) u117 117),(R (R Z1187 u8 8) u32 32)⟩,⟨Z1491,(R (R Z3101 u122 122) u123 123),Z1491,Z1491⟩⟩,⟨⟨Z569,(R u70 Z1946 70),Z3566,Z569⟩,⟨Z951,Z2276,Z3861,Z951⟩,⟨(R Z1294 u58 58),(R (R Z2698 u100 100) u115 115),Z4130,(R Z1294 u58 58)⟩,⟨(R u96 Z1522 96),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u96 Z1522 96),(R u96 Z1522 96)⟩⟩,⟨⟨(R u6 Z650 6),(R u71 Z1997 71),Z3632,(R u6 Z650 6)⟩,⟨(R u6 Z1071 6),(R Z2376 u112 112),Z3885,(R u6 Z1071 6)⟩,⟨(R u27 Z1384 27),Z2814,Z4167,(R u27 Z1384 27)⟩,⟨(R u96 Z1569 96),(R u96 Z3305 96),(R u96 Z1569 96),(R u96 Z1569 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2438883 ok2438883)
