import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507057873125) (lf 286739) (lf 286739)) (node (lf 1035923583082487970) (lf 3227975) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 16980091053) (lf 999917878962077846)) (node (node (lf 47830836387863) (lf 141303419314385) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234469) (lf 3482023) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 68725718556749)) (node (node (lf 102814874558611) (lf 17181941948) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499315) (lf 116560715481146) (lf 1499315) (lf 1499315)) (lf 1044953874766020804) (lf 15369789603)) (node (node (lf 106113677910169) (lf 3277083) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107875993) (lf 131957099724906) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 132506789404901))) (node (node (node (lf 1417373) (lf 9298240007368016167116) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 3490133) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 123709622509781)) (node (node (lf 118209782145171) (lf 2023651) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243499) (lf 3187075) (lf 4228243499) (lf 4228243499)) (lf 1459221260487196741) (lf 123710025195727)) (node (node (lf 6241394717) (lf 1157563658807279808) (lf 6241394717) (lf 6241394717)) (node (lf 12684927125) (lf 128655746220096) (lf 12684927125) (lf 12684927125)) (lf 120410282221763) (lf 128108474425541)) (node (node (lf 3422871587) (lf 3211559) (lf 3422871587) (lf 3422871587)) (lf 34638710399003) (lf 132506252353741) (lf 16712081641))) (node (node (node (lf 1812127763) (lf 132507192090855) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 3342687) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238511067168) (lf 16711950553)) (node (node (lf 88520954929301) (lf 1693419987324829752) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 12986944728738600517712)) (node (node (lf 6375612447) (lf 3383707) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 123159664394326) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448837) (lf 56631493189671)) (node (node (lf 95119098552483) (lf 3227955) (lf 95119098552483) (lf 95119098552483)) (lf 105015911211163) (lf 46734814781461) (lf 131407546245323))) (node (node (node (lf 1243008891927830546) (lf 13577312605488510992464) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 837765199746654370) (lf 3342697) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 122060489179290)) (node (node (lf 7969822186296669536392) (lf 8389615707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 131952670539816) (lf 106114751766697) (lf 106114751766697)) (lf 15637995717) (lf 1153045214564843680)) (node (node (lf 14966841503) (lf 3326223) (lf 14966841503) (lf 14966841503)) (node (lf 35737953558553) (lf 128657893703776) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 8781695141208057757862)) (node (node (lf 56628003266595) (lf 3375425) (lf 56628003266595) (lf 56628003266595)) (lf 11658900734477227884572) (lf 47834326425623) (lf 62129722712141)))) (node (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 3195211) (lf 1384489) (lf 1384489)) (lf 35738356244535) (lf 1108007568553853078)) (node (node (lf 47832447049751) (lf 9445818464107210014896) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 3424627) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 1826911)) (node (node (lf 120407194820755) (lf 141304224751841) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (lf 1044953874766020744) (lf 15772442819)) (node (node (lf 123705863938201) (lf 3178785) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953526425) (lf 136355548954736) (lf 12953526425) (lf 12953526425)) (lf 62128917192783) (lf 136905372803303))) (node (node (node (lf 385055) (lf 9298226494919463764140) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 3473751) (lf 101716705222823) (lf 101716705222823)) (lf 864796144299327662) (lf 15101272279)) (node (node (lf 963870386419859607) (lf 16712130791) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 91277957943850287122169894) (lf 3416479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 85837127663781805736280084) (lf 3195139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366039732372) (lf 1572928) (lf 103366039732372) (lf 103366039732372)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 11476967587) (lf 3457321) (lf 11476967587) (lf 11476967587)) (lf 34638576050203) (lf 6107603027) (lf 9150666052579048063144))) (node (node (node (lf 82814444134824463330082835) (lf 132507192058031) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831861283) (lf 3490145) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 9150593986187843240088)) (node (node (lf 88520954929289) (lf 136905775456441) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416605737) (lf 131951596797976) (lf 35737416605737) (lf 35737416605737)) (lf 14430036163) (lf 12986944727638820388896)) (node (node (lf 6375596055) (lf 3326217) (lf 6375596055) (lf 6375596055)) (node (lf 105015642841239) (lf 131955757547606) (lf 105015642841239) (lf 105015642841239)) (lf 7315497029) (lf 13208337187768711561254)) (node (node (lf 125905692565667) (lf 3408183) (lf 125905692565667) (lf 125905692565667)) (lf 855787295844155546) (lf 12544200349672429731860) (lf 130307900137643))) (node (node (node (lf 10537312403) (lf 13577312604388730732592) (lf 10537312403) (lf 10537312403)) (node (lf 3288703019) (lf 3457387) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 68725987057755)) (node (node (lf 17044376608787) (lf 8255135803) (lf 17044376608787) (lf 17044376608787)) (node (lf 864788446912544936) (lf 102266795671606) (lf 864788446912544936) (lf 864788446912544936)) (lf 14027382921) (lf 6913040483)) (node (node (lf 53328528793629) (lf 3178773) (lf 53328528793629) (lf 53328528793629)) (node (lf 66524279136281) (lf 1835104) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 1908841)) (node (node (lf 10847144907794660253730) (lf 3522881) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557187741) (lf 12617996333166656897046) (lf 59930565189677)))) (node (node (node (node (lf 1122313) (lf 139104127639725) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 3211601) (lf 26940786663433) (lf 26940786663433)) (lf 35738356211743) (lf 48934106603545)) (node (node (lf 87421443301523) (lf 9445818463007429755056) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 3252619) (lf 15906349229) (lf 15906349229)) (lf 1017924579749298371) (lf 53332690001999)) (node (node (lf 981871590655615122) (lf 141304224555201) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 59930162520133)) (node (node (lf 1008894837821505688) (lf 3391779) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 16711622809) (lf 2031736) (lf 16711622809) (lf 16711622809)) (lf 14027448525) (lf 136904835915945))) (node (node (node (lf 1433759) (lf 62129856929871) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3391835) (lf 128104984289445) (lf 128104984289445)) (lf 860289795624386718) (lf 14564384921)) (node (node (lf 13745439023113) (lf 16577781943) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 3539325) (lf 16040468655) (lf 16040468655)) (lf 15369609413) (lf 1008928926708908190)) (node (node (lf 10805813397) (lf 3293443) (lf 10805813397) (lf 10805813397)) (node (lf 31339772796951) (lf 125358553464916) (lf 31339772796951) (lf 31339772796951)) (lf 1053955576194228418) (lf 1062977070778040516)) (node (node (lf 15235080355) (lf 3260715) (lf 15235080355) (lf 15235080355)) (lf 94905178124558541550600218) (lf 5839151171) (lf 61030076801099))) (node (node (node (lf 10403111059) (lf 1080995317913796782) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 3391845) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744825) (lf 52232909905947)) (node (node (lf 101715631349909) (lf 141303956054201) (lf 101715631349909) (lf 101715631349909)) (node (lf 11215908654132681343016) (lf 100066832859176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15503909063) (lf 141302345490641)) (node (node (lf 10805829783) (lf 3260685) (lf 10805829783) (lf 10805829783)) (node (lf 7010591510958326464662) (lf 123159932829786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906480331) (lf 131407277777063)) (node (node (lf 15369314469) (lf 3522871) (lf 15369314469) (lf 15369314469)) (lf 35738222026797) (lf 119311307415701) (lf 1071986469458690250))) (node (node (node (lf 117108525703317) (lf 132507192074449) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703013) (lf 3211631) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 51133398294557)) (node (node (lf 50031738724379) (lf 1711436586065690716) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564863656) (lf 123157516910646) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14564335813) (lf 7181492323)) (node (node (lf 35736342732825) (lf 3326229) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279021593) (lf 136354743648356) (lf 66524279021593) (lf 66524279021593)) (lf 14027448523) (lf 66528037642343)) (node (node (lf 100617059377319) (lf 3490115) (lf 100617059377319) (lf 100617059377319)) (lf 16980091067) (lf 122610110881943) (lf 62129722662989)))) (node (node (node (node (lf 11275534473) (lf 139104396091597) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582308) (lf 3375445) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11732412989545260630046) (lf 66526963769429)) (node (node (lf 118208171548823) (lf 811091) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 3449251) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 12913153249393756454942)) (node (node (lf 1946378261) (lf 141303419248833) (lf 1946378261) (lf 1946378261)) (node (lf 12013838485) (lf 117660629778496) (lf 12013838485) (lf 12013838485)) (lf 12175328519692063703115) (lf 13134550210374361710628)) (node (node (lf 2617548835) (lf 3195173) (lf 2617548835) (lf 2617548835)) (lf 136901614182553) (lf 16174948559) (lf 132506789388457))) (node (node (node (lf 1204243) (lf 61030076833871) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3162463) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738221944865) (lf 123709622493337)) (node (node (lf 84628054252200188107210772) (lf 206716307046488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 53332690051153)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 136353669906516) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 55528088969251) (lf 3178801) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559963) (lf 102157552558725185994768402) (lf 109411845445267746617638954))) (node (node (node (lf 1220629) (lf 1974385) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 3359079) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 104576584825607806998102042)) (node (node (lf 101715631349897) (lf 1153058410315055288) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849709) (lf 123156577386536) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 141302345375905)) (node (node (lf 12819095707) (lf 3211535) (lf 12819095707) (lf 12819095707)) (node (lf 9076653869361651826838) (lf 138553095848026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1062963875027697860) (lf 135805726941351)) (node (node (lf 30239321546787) (lf 3277117) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860061) (lf 14295793812) (lf 1071985919098699946))) (node (node (node (lf 1237015) (lf 132507057856721) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 3375473) (lf 7315234853) (lf 7315234853)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 10404369013426501156891) (lf 1711436585126035516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3691405331) (lf 131953610063926) (lf 3691405331) (lf 3691405331)) (lf 14564237449) (lf 7181459491)) (node (node (lf 10625612834976808796184) (lf 3408153) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16711622839) (lf 131956831289446) (lf 16711622839) (lf 16711622839)) (lf 13893198023) (lf 62129454227497)) (node (node (lf 127005338427555) (lf 3293509) (lf 127005338427555) (lf 127005338427555)) (lf 12953559197) (lf 122609976533143) (lf 68726792429645))))) (node (node (node (node (node (lf 548883) (lf 139104396091627) (lf 548883) (lf 548883)) (node (lf 1035927981128999074) (lf 3293511) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 16980091037) (lf 1108007568621101206)) (node (node (lf 47832447000599) (lf 141303419314353) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992683) (lf 3506545) (lf 12684992683) (lf 12684992683)) (lf 97322144410151951708749891) (lf 68725718556701)) (node (node (lf 120407060603027) (lf 16980476092) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532083) (lf 117660227125306) (lf 1532083) (lf 1532083)) (lf 972891882010476680) (lf 15772475619)) (node (node (lf 123705863954585) (lf 3440925) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297257) (lf 136355146301546) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 136904835916005))) (node (node (node (lf 1679517) (lf 9298240007368016167084) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 3359063) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 14564384981)) (node (node (lf 118209782210711) (lf 2023603) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243495) (lf 3219847) (lf 4228243495) (lf 4228243495)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 4093878293) (lf 1157561459784024256) (lf 4093878293) (lf 4093878293)) (node (lf 103366442500260) (lf 131954281152576) (lf 103366442500260) (lf 103366442500260)) (lf 129206375243971) (lf 128108474425509)) (node (node (lf 6644129827) (lf 3227943) (lf 6644129827) (lf 6644129827)) (lf 33539064487979) (lf 16175079633) (lf 136905372803241))) (node (node (node (lf 3422740499) (lf 132507192090831) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 3375457) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 15101272217)) (node (node (lf 84122774184073) (lf 141303956300009) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 125354526933016) (lf 35737416622121) (lf 35737416622121)) (lf 1468220762757849154) (lf 12986944728738600517664)) (node (node (lf 2080595991) (lf 3178761) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 11342749859) (lf 3277107) (lf 11342749859) (lf 11342749859)) (lf 7010609527555859234970) (lf 51133264076869) (lf 131407546245291))) (node (node (node (lf 86321931657363) (lf 13577312605488510992432) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053937981860438178) (lf 3359083) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 14698496154)) (node (node (lf 7969822190145161576584) (lf 8389615675) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030833321) (lf 136350717116456) (lf 132503030833321) (lf 132503030833321)) (lf 13356277897) (lf 9445746397715736690848)) (node (node (lf 8191210140627843104918) (lf 3358995) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023607) (lf 131956428636256) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 9076843046387410583718)) (node (node (lf 56628540137507) (lf 3408193) (lf 56628540137507) (lf 56628540137507)) (lf 11658900736126696652828) (lf 52232641372183) (lf 62129722712109)))) (node (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 3244363) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244527) (lf 1777753)) (node (node (lf 10256632915856673923090) (lf 8892402629997261095088) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15906250925) (lf 3473779) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 141304224751809) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (lf 1044953874766004360) (lf 15772442787)) (node (node (lf 123708011454621) (lf 3211553) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711688377) (lf 138554572243056) (lf 16711688377) (lf 16711688377)) (lf 62128917192781) (lf 16175145191))) (node (node (node (lf 647199) (lf 9298240007367613317292) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 3490135) (lf 97318121824393) (lf 97318121824393)) (lf 864796144299327646) (lf 136904298930391)) (node (node (lf 963870386419851410) (lf 16712130775) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11879702699) (lf 3441021) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (node (lf 103366442385556) (lf 117661971955796) (lf 103366442385556) (lf 103366442385556)) (lf 129207314800843) (lf 130307766132901)) (node (node (lf 15235063971) (lf 3162411) (lf 15235063971) (lf 15235063971)) (lf 94902964506261946789871642) (lf 5704933443) (lf 1925227))) (node (node (node (lf 10134659219) (lf 131407411994831) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 3514795) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 1794139)) (node (node (lf 119307817394327) (lf 136905775325369) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695672361) (lf 136349643374616) (lf 62125695672361) (lf 62125695672361)) (lf 15503777987) (lf 123710025179345)) (node (node (lf 6375858207) (lf 3178765) (lf 6375858207) (lf 6375858207)) (node (lf 105015642742935) (lf 136353804124246) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109) (lf 13208364209916567142438)) (node (node (lf 15369281699) (lf 3424567) (lf 15369281699) (lf 15369281699)) (lf 846779546229620890) (lf 12544182333624451366932) (lf 131407411962059))) (node (node (node (lf 117108525670547) (lf 141303419363565) (lf 117108525670547) (lf 117108525670547)) (node (lf 3020251173) (lf 3178861) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 53332555816989)) (node (node (lf 32437673631771) (lf 2072701) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080961229026328744) (lf 105565330604086) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15638143175) (lf 7181475939)) (node (node (lf 35736342749209) (lf 3195157) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953443865) (lf 126459138850916) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 62129454243941)) (node (node (lf 96218610196643) (lf 3547567) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472891) (lf 12617969311018801217558) (lf 68726792478797)))) (node (node (node (node (lf 17716936713) (lf 139104396091621) (lf 17716936713) (lf 17716936713)) (node (lf 57727649128487) (lf 3244369) (lf 57727649128487) (lf 57727649128487)) (lf 34638576148527) (lf 66526963769431)) (node (node (lf 100615582834835) (lf 1007715) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 3375481) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 53332690001951)) (node (node (lf 981886983952629915) (lf 141303956250849) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416606373) (lf 138550948364346) (lf 12416606373) (lf 12416606373)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 1008911880453079196) (lf 3457315) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288604825) (lf 2064508) (lf 106115288604825) (lf 106115288604825)) (lf 123709085573325) (lf 15638257833))) (node (node (node (lf 1695903) (lf 62129856929839) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 3440987) (lf 128104447385737) (lf 128104447385737)) (lf 1581121) (lf 136903762043033)) (node (node (lf 18143619768329) (lf 16577650871) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745452199) (lf 3383707) (lf 11745452199) (lf 11745452199)) (lf 15369674949) (lf 1008928926440472734)) (node (node (lf 12684894365) (lf 3326211) (lf 12684894365) (lf 12684894365)) (node (lf 34638307680279) (lf 126458065109076) (lf 34638307680279) (lf 34638307680279)) (lf 1053962173398221003) (lf 1062977070778040484)) (node (node (lf 15235113123) (lf 3309867) (lf 15235113123) (lf 15235113123)) (lf 94905178115550791936065562) (lf 5839151123) (lf 61030076801067))) (node (node (node (lf 12013723795) (lf 1080995317913600174) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 3424613) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744817) (lf 104576584825608357357961290)) (node (node (lf 119307817394325) (lf 136904835801273) (lf 119307817394325) (lf 119307817394325)) (node (lf 11216124826914795126824) (lf 105564391079976) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 12819112095) (lf 3293453) (lf 12819112095) (lf 12819112095)) (node (lf 9076653869361651925158) (lf 125358956118106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14027432133) (lf 135805324288167)) (node (node (lf 15369347237) (lf 3359035) (lf 15369347237) (lf 15369347237)) (lf 35738222026781) (lf 14497259716) (lf 1071986469458690218))) (node (node (node (lf 14295441557) (lf 132507192074417) (lf 14295441557) (lf 14295441557)) (node (lf 4094042157) (lf 3285391) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 1711436586065690684) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (lf 15638077637) (lf 6913024067)) (node (node (lf 53328528777241) (lf 3162391) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526455) (lf 138553766936676) (lf 12953526455) (lf 12953526455)) (lf 14027448519) (lf 62129454243881)) (node (node (lf 127005338443943) (lf 3178821) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021037) (lf 135804250415303) (lf 62129722662957)))) (node (node (node (node (lf 368669) (lf 139104396091565) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 3391829) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405495) (lf 53332287332377)) (node (node (lf 118209782161559) (lf 811059) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259887) (lf 3473785) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 12913153249393488019486)) (node (node (lf 6241361947) (lf 1157563659344281824) (lf 6241361947) (lf 6241361947)) (node (lf 12685090981) (lf 123158187999296) (lf 12685090981) (lf 12685090981)) (lf 113813212455107) (lf 13134568224772871192612)) (node (node (lf 2885984291) (lf 3227941) (lf 2885984291) (lf 2885984291)) (lf 9150449853405433495704) (lf 132506252353743) (lf 16712016101))) (node (node (node (lf 1543675923) (lf 61030076833839) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3211615) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 16711885013)) (node (node (lf 84628054252196339615170568) (lf 206716307046456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040452263) (lf 105563317338136) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 53332690051105)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 138552693194836) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5167996997) (lf 1892455)) (node (node (lf 55528357404707) (lf 3211569) (lf 55528357404707) (lf 55528357404707)) (lf 103916399648923) (lf 1744981) (lf 109412288176133265261412394))) (node (node (node (lf 46730922074131) (lf 62129856946257) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 3408231) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 122610245001371)) (node (node (lf 6789122479188201341064) (lf 1121531562716496056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 125355600674856) (lf 106114751783081) (lf 106114751783081)) (lf 1035945575865442498) (lf 1153045214564909264)) (node (node (lf 14966579355) (lf 3244303) (lf 14966579355) (lf 14966579355)) (node (lf 9076653868811560468630) (lf 1785946) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1695823) (lf 135805189808295)) (node (node (lf 56627600613411) (lf 3309885) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 118761551593620) (lf 1941613))) (node (node (node (lf 30238247673875) (lf 141303419347153) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315365933) (lf 3408241) (lf 7315365933) (lf 7315365933)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 87421711769747) (lf 141304224653501) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 136351656640566) (lf 3959840803) (lf 3959840803)) (lf 15637979273) (lf 15504023779)) (node (node (lf 10625756950164884652056) (lf 3424537) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288719529) (lf 136354877866086) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 66527500738601)) (node (node (lf 127005875298467) (lf 3342661) (lf 127005875298467) (lf 127005875298467)) (lf 16980123837) (lf 135804653068439) (lf 68726792429613))))) (node (node (node (node (node (lf 548899) (lf 132507057873101) (lf 548899) (lf 548899)) (node (lf 1035927981531660455) (lf 3342663) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9298023808194401632412) (lf 1108004270018969750)) (node (node (lf 30238650327059) (lf 141303419117745) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218155) (lf 3359091) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 105180088500219139439820828)) (node (node (lf 120409073885339) (lf 140754468831420) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 119859250413626) (lf 1466531) (lf 1466531)) (lf 1044949476048404616) (lf 15504007363)) (node (node (lf 123708011454623) (lf 3490077) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614297241) (lf 138554169589866) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 15638257893))) (node (node (node (lf 1679533) (lf 8855504637150434525356) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 3408215) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309487) (lf 136903762043093)) (node (node (lf 819742003801809042) (lf 1859763) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449468967) (lf 3375485) (lf 7449468967) (lf 7449468967)) (lf 14295802051) (lf 123710025162959)) (node (node (lf 6241361941) (lf 3162371) (lf 6241361941) (lf 6241361941)) (node (lf 103366442500244) (lf 136352327729216) (lf 103366442500244) (lf 103366442500244)) (lf 129207314784459) (lf 130307497681061)) (node (node (lf 87650737709102135901454371) (lf 3408169) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064487963) (lf 1080987069898670284) (lf 16175145129))) (node (node (node (lf 5570224147) (lf 132507192090799) (lf 5570224147) (lf 5570224147)) (node (lf 58827831877675) (lf 3408225) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 136904298930329)) (node (node (lf 101715094462613) (lf 141303956299993) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 126454038577176) (lf 62125695688745) (lf 62125695688745)) (lf 1468229558850871362) (lf 12986944728738600452128)) (node (node (lf 6375596059) (lf 3211529) (lf 6375596059) (lf 6375596059)) (node (lf 135802505339063) (lf 126458199326806) (lf 135802505339063) (lf 135802505339063)) (lf 7315529805) (lf 13208364209916567371846)) (node (node (lf 125905424130211) (lf 3309875) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844221098) (lf 51132995510293) (lf 130307900334283))) (node (node (node (lf 10268876947) (lf 111225344864161882050265136) (lf 10268876947) (lf 10268876947)) (node (lf 1053944578930204834) (lf 3391851) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 122060489179290)) (node (node (lf 7969822190145161560200) (lf 8255266907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607917) (lf 138549740404776) (lf 132504104607917) (lf 132504104607917)) (lf 14564335815) (lf 1153045214162190496)) (node (node (lf 1318945) (lf 3391763) (lf 1318945) (lf 1318945)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 9076870068535266164902)) (node (node (lf 56628540203047) (lf 3440961) (lf 56628540203047) (lf 56628540203047)) (lf 12953559227) (lf 12617996333166656897094) (lf 68726792478821)))) (node (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 3342667) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244511) (lf 53332287348821)) (node (node (lf 10256777031044749778962) (lf 9445818464107209818288) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12684992677) (lf 3506547) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 141304224686305) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282388627) (lf 128655343566906) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 123708011454617) (lf 3244321) (lf 123708011454617) (lf 123708011454617)) (node (lf 12416524441) (lf 1966192) (lf 12416524441) (lf 12416524441)) (lf 1513262256791076940) (lf 132506789404841))) (node (node (node (lf 647215) (lf 1957999) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 3539287) (lf 128105521160359) (lf 128105521160359)) (lf 864796144299262110) (lf 123709622509721)) (node (node (lf 1253401) (lf 16712130743) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 3473789) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 1008928926708973774)) (node (node (lf 10537361557) (lf 3227907) (lf 10537361557) (lf 10537361557)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 11476983971) (lf 3195179) (lf 11476983971) (lf 11476983971)) (lf 94905178124558541550665770) (lf 5704933395) (lf 61030211084363))) (node (node (node (lf 10403094675) (lf 131407411994799) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 3539297) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 51133398278219)) (node (node (lf 101715094462601) (lf 141303956185305) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446957) (lf 138548666662936) (lf 62126769446957) (lf 62126769446957)) (lf 14430101703) (lf 141302345490649)) (node (node (lf 86441664369572614550798358) (lf 3195149) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 135802505322663) (lf 138552827412566) (lf 135802505322663) (lf 135802505322663)) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 11611218085) (lf 3473719) (lf 11611218085) (lf 11611218085)) (lf 855786745484361882) (lf 12544200348022960848916) (lf 131407411765419))) (node (node (node (lf 14295408787) (lf 132507192107185) (lf 14295408787) (lf 14295408787)) (node (lf 4094009387) (lf 3342701) (lf 4094009387) (lf 4094009387)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 50029859676187) (lf 68727732019293) (lf 50029859676187) (lf 50029859676187)) (node (lf 1080969475564880044) (lf 116560447045686) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14564253833) (lf 6778806339)) (node (node (lf 53328528793625) (lf 3227925) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524816023593) (lf 128658162139236) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 66527500755045)) (node (node (lf 100616656707747) (lf 3391811) (lf 100616656707747) (lf 100616656707747)) (lf 12685107373) (lf 12617996333166656798742) (lf 68726792478765)))) (node (node (node (node (lf 17717067785) (lf 132507057823949) (lf 17717067785) (lf 17717067785)) (node (lf 31339370061861) (lf 3342673) (lf 31339370061861) (lf 31339370061861)) (lf 34638576148511) (lf 53332287348761)) (node (node (lf 118207768879251) (lf 1007699) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 3408249) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 981886983818403986) (lf 141303956250817) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416606357) (lf 1523770) (lf 12416606357) (lf 12416606357)) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 1008911880453079192) (lf 3522851) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 136902151184553) (lf 132505178595533) (lf 136905372803301))) (node (node (node (lf 1695919) (lf 62129856897103) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3277149) (lf 128105521225897) (lf 128105521225897)) (lf 35738356162593) (lf 15101272277)) (node (node (lf 18143619751945) (lf 1117028512710705334) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 92369177608216) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 30239992635415) (lf 128657088397396) (lf 30239992635415) (lf 30239992635415)) (lf 1053962173398212802) (lf 1044961022799544484)) (node (node (lf 8338730055520019054755) (lf 3457325) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178124557991190806554) (lf 6107586627) (lf 109412288176133265261609034))) (node (node (node (lf 12013756563) (lf 1080995317645164718) (lf 12013756563) (lf 12013756563)) (node (lf 129204227498147) (lf 3457381) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 104576584825608357357961242)) (node (node (lf 101715094446217) (lf 1153058410315186392) (lf 101715094446217) (lf 101715094446217)) (node (lf 11216124835161333678124) (lf 116559507521576) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 14966595743) (lf 3326221) (lf 14966595743) (lf 14966595743)) (node (lf 9076653869361651925142) (lf 131956025983066) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906513101) (lf 131407143526599)) (node (node (lf 1026915284316102818) (lf 3391803) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723839311931) (lf 14497259668) (lf 1071986469458493610))) (node (node (node (lf 14295474325) (lf 141303419363505) (lf 14295474325) (lf 14295474325)) (node (lf 7315267629) (lf 3309935) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 1711436586065559612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (lf 14027366537) (lf 6913024035)) (node (node (lf 53330676293661) (lf 3211543) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416639145) (lf 1867876) (lf 12416639145) (lf 12416639145)) (lf 14966989007) (lf 66527500754985)) (node (node (lf 127005875314855) (lf 3195205) (lf 127005875314855) (lf 127005875314855)) (lf 139100906021021) (lf 135804250415255) (lf 68727060930637)))) (node (node (node (node (lf 630829) (lf 139104127590605) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582280) (lf 3424597) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405487) (lf 66526426865689)) (node (node (lf 100615985488019) (lf 679987) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449485359) (lf 3506553) (lf 7449485359) (lf 7449485359)) (lf 1459212463857246274) (lf 12913148743045081579550)) (node (node (lf 2214830101) (lf 1157563659344281792) (lf 2214830101) (lf 2214830101)) (node (lf 12685090965) (lf 125357211287616) (lf 12685090965) (lf 12685090965)) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 3422855203) (lf 3309861) (lf 3422855203) (lf 3422855203)) (lf 1531963) (lf 15101206733) (lf 136904835899561))) (node (node (node (lf 1812111379) (lf 13503521126143666798638) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3244383) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 14564368537)) (node (node (lf 84628054252200188107210760) (lf 206716306915384) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 56630151012419) (lf 53332689952801)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 1736788) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241755211) (lf 57731273252903)) (node (node (lf 55528357437477) (lf 3309873) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 48933972369477) (lf 109412288167125515646877738))) (node (node (node (lf 46731190509587) (lf 62129856946225) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167055019) (lf 3424615) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 14899962058)) (node (node (lf 7969714099905612644488) (lf 1153058409375531192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849705) (lf 126455112319016) (lf 132503030849705) (lf 132503030849705)) (lf 14027382981) (lf 1013431976446263456)) (node (node (lf 12819095703) (lf 3260687) (lf 12819095703) (lf 12819095703)) (node (lf 1515577) (lf 125359358771296) (lf 1515577) (lf 1515577)) (lf 5436465227) (lf 9076870068535266394310)) (node (node (lf 56628003282983) (lf 3277119) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 1761367) (lf 62129722712165))) (node (node (node (lf 47830433718291) (lf 141303419347121) (lf 47830433718291) (lf 47830433718291)) (node (lf 90673421238059478307651620) (lf 3441009) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 102815008792731) (lf 17181941996) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 138550679928886) (lf 3959840787) (lf 3959840787)) (lf 15638143185) (lf 15772459235)) (node (node (lf 106113677910173) (lf 3490073) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719513) (lf 138553901154406) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 66528037642281)) (node (node (lf 127005875364007) (lf 3162439) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472877) (lf 135804116066455) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 141841429446674) (lf 132507057873069) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035927981531652258) (lf 3162443) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1564735) (lf 9076798002144061472918)) (node (node (lf 47832446984211) (lf 9445818464107210014928) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 3391859) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 105181121531399715726917660)) (node (node (lf 102815008776339) (lf 141304224751857) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466515) (lf 123157785346106) (lf 1466515) (lf 1466515)) (lf 1044953874094915720) (lf 15504007331)) (node (node (lf 106113677893785) (lf 3490079) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526441) (lf 1917034) (lf 12953526441) (lf 12953526441)) (lf 1712209) (lf 128108608659625))) (node (node (node (lf 13691617436) (lf 9298240007368015970476) (lf 13691617436) (lf 13691617436)) (node (lf 128104447402149) (lf 3424599) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309471) (lf 119311441764505)) (node (node (lf 963857191877664914) (lf 16510632114) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449600047) (lf 3391869) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 123710025162911)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (node (lf 101167016476820) (lf 138551351017536) (lf 101167016476820) (lf 101167016476820)) (lf 120410416439491) (lf 125909316706469)) (node (node (lf 11208532131) (lf 3424553) (lf 11208532131) (lf 11208532131)) (lf 34638576115739) (lf 5839167571) (lf 16712016041))) (node (node (node (lf 3422773267) (lf 132507192058063) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 3440993) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 16711884953)) (node (node (lf 119307280507029) (lf 141303956299961) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 128653061865496) (lf 62126769446959) (lf 62126769446959)) (lf 13893165251) (lf 12986944728738332016672)) (node (node (lf 4228112407) (lf 3227913) (lf 4228112407) (lf 4228112407)) (node (lf 101717107859607) (lf 128657222615126) (lf 101717107859607) (lf 101717107859607)) (lf 6241755205) (lf 13208364209916567371814)) (node (node (lf 11611185315) (lf 3359031) (lf 11611185315) (lf 11611185315)) (lf 855787295844221082) (lf 12544200349672429731908) (lf 130307900334251))) (node (node (node (lf 117108257235091) (lf 13577312605488242360368) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417261) (lf 3441003) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 53332555817045)) (node (node (lf 1269787) (lf 8255266875) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 1376296) (lf 132504104607913) (lf 132504104607913)) (lf 15638077639) (lf 1859683)) (node (node (lf 35736342749213) (lf 3522835) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 9076870067985174806694)) (node (node (lf 10846928735012546469922) (lf 3473729) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557187757) (lf 103366625961301253300994070) (lf 59930565189709)))) (node (node (node (node (lf 13020446866) (lf 139104127639757) (lf 13020446866) (lf 13020446866)) (node (lf 31339370061863) (lf 3178833) (lf 31339370061863) (lf 31339370061863)) (lf 35738356211759) (lf 66526426882133)) (node (node (lf 10256777044239291965458) (lf 9445818464106941382832) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15906218149) (lf 3539315) (lf 15906218149) (lf 15906218149)) (lf 15235375299) (lf 53332690034719)) (node (node (lf 837756402579759250) (lf 141304224686273) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824099) (lf 131953878499386) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 1876069)) (node (node (lf 864779649745649816) (lf 3277089) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 16711622825) (lf 138555109113976) (lf 16711622825) (lf 16711622825)) (lf 1513271052884099148) (lf 16712016103))) (node (node (node (lf 148439304618014) (lf 62129856929895) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222821) (lf 3359067) (lf 101716705222821) (lf 101716705222821)) (lf 864796144030826654) (lf 16711885015)) (node (node (lf 18143619768341) (lf 16577781975) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 3506557) (lf 12819243183) (lf 12819243183)) (lf 14295867589) (lf 1008928926708973726)) (node (node (lf 12684861595) (lf 3260675) (lf 12684861595) (lf 12684861595)) (node (lf 31339772796967) (lf 123159530176596) (lf 31339772796967) (lf 31339772796967)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 12013854883) (lf 3244331) (lf 12013854883) (lf 12013854883)) (lf 94905178124558541550665754) (lf 6107619411) (lf 59930565173291))) (node (node (node (lf 12013707411) (lf 1080995317913796814) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 3375461) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 51133398278171)) (node (node (lf 88520954912905) (lf 141303956185273) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446953) (lf 1245208) (lf 62126769446953) (lf 62126769446953)) (lf 15503843527) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3244301) (lf 10805829787) (lf 10805829787)) (node (lf 135801968320663) (lf 1753174) (lf 135801968320663) (lf 135801968320663)) (lf 13758980293) (lf 135805726957799)) (node (node (lf 125905692598437) (lf 3506487) (lf 125905692598437) (lf 125905692598437)) (lf 1548349) (lf 12544200349672429617172) (lf 129207851638955))) (node (node (node (lf 10537345173) (lf 141303419363561) (lf 10537345173) (lf 10537345173)) (node (lf 7315234859) (lf 3162479) (lf 7315234859) (lf 7315234859)) (lf 9445602263833815416992) (lf 68725718605909)) (node (node (lf 50029725442067) (lf 68726792364093) (lf 50029725442067) (lf 50029725442067)) (node (lf 1080969475564880040) (lf 117659958689846) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15637995657) (lf 6778806307)) (node (node (lf 53330676293663) (lf 3277077) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023577) (lf 131956697071716) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 57731273498665)) (node (node (lf 127004935774371) (lf 3457347) (lf 127004935774371) (lf 127004935774371)) (lf 12685107357) (lf 122610110881991) (lf 68727060930661)))) (node (node (node (node (lf 11342651529) (lf 132507057823917) (lf 11342651529) (lf 11342651529)) (node (lf 26940786647049) (lf 3277139) (lf 26940786647049) (lf 26940786647049)) (lf 11732417495893935505438) (lf 66526426882073)) (node (node (lf 100615985504407) (lf 1007667) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719403) (lf 3424633) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 1286173) (lf 141303956119745) (lf 1286173) (lf 1286173)) (node (lf 12685041829) (lf 116561118134336) (lf 12685041829) (lf 12685041829)) (lf 12175328513094859710530) (lf 13134568226422340206628)) (node (node (lf 1335331) (lf 3178789) (lf 1335331) (lf 1335331)) (lf 136902151184537) (lf 15101206735) (lf 16175145189))) (node (node (node (lf 13825851550) (lf 62129856897071) (lf 13825851550) (lf 13825851550)) (node (lf 6789194545579406164104) (lf 3342685) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738222010417) (lf 136904298930389)) (node (node (lf 31338296188949) (lf 2039929) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040452267) (lf 100065759117336) (lf 16040452267) (lf 16040452267)) (lf 1026937276964839618) (lf 1843297)) (node (node (lf 846764701413228692) (lf 3416479) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638307581975) (lf 131955623329876) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 1351717) (lf 3440943) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 6107586579) (lf 109412288176133265261609002))) (node (node (node (lf 801725406134829203) (lf 1076488969238724782) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167038635) (lf 3506533) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 104576584816600607743361050)) (node (node (lf 119309428007061) (lf 1153058410315186360) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783085) (lf 117659019165736) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 141302345441441)) (node (node (lf 10671579287) (lf 3162383) (lf 10671579287) (lf 10671579287)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906480325) (lf 135805726941383)) (node (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (lf 68723570860077) (lf 118761551593620) (lf 1062978719843958954))) (node (node (node (lf 954848893111279762) (lf 141303419347177) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009381) (lf 3342703) (lf 4094009381) (lf 4094009381)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 10404368998033204142098) (lf 14020088513050138345532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405347) (lf 128655075131446) (lf 3691405347) (lf 3691405347)) (lf 15638143173) (lf 7181459523)) (node (node (lf 53330676293657) (lf 3277079) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416639129) (lf 128658296356966) (lf 12416639129) (lf 12416639129)) (lf 16040730831) (lf 66528037642341)) (node (node (lf 100617059360931) (lf 3227973) (lf 100617059360931) (lf 100617059360931)) (lf 12953559213) (lf 135804653068487) (lf 68727060930605)))) (node (node (node (node (lf 147339658756124) (lf 139104127590573) (lf 147339658756124) (lf 147339658756124)) (node (lf 89464347826477860678565896) (lf 3473749) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405471) (lf 66526963769369)) (node (node (lf 118208171532435) (lf 1666398938913718322) (lf 118208171532435) (lf 118208171532435)) (node (lf 3154468903) (lf 3539321) (lf 3154468903) (lf 3154468903)) (lf 1459221259950268482) (lf 123710025195735)) (node (node (lf 4093911069) (lf 1157563659344150720) (lf 4093911069) (lf 4093911069)) (node (lf 12416491669) (lf 126456722931776) (lf 12416491669) (lf 12416491669)) (lf 129206509478091) (lf 130307766132963)) (node (node (lf 2886000675) (lf 3162407) (lf 2886000675) (lf 2886000675)) (lf 34638710399019) (lf 16174948557) (lf 15638241449))) (node (node (node (lf 3422724115) (lf 13503516619794991923246) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3318163) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779502624) (lf 136903762026649)) (node (node (lf 84628054252200188107194376) (lf 1693419987324829752) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 4228128799) (lf 3547567) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 119861129461846) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 1315075283132653602) (lf 3162419) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 105015911276699) (lf 51132995625029) (lf 109412288176132714901618730))) (node (node (node (lf 46731190542357) (lf 62129722695761) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167022243) (lf 3457383) (lf 129205167022243) (lf 129205167022243)) (lf 106115288670369) (lf 14899962010)) (node (node (lf 7969822190145161576596) (lf 8389615723) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607919) (lf 128654135607336) (lf 132504104607919) (lf 132504104607919)) (lf 14564253893) (lf 1153045214564909216)) (node (node (lf 14966579351) (lf 3293455) (lf 14966579351) (lf 14966579351)) (node (lf 35737953558569) (lf 126458870415456) (lf 35737953558569) (lf 35737953558569)) (lf 5436465223) (lf 9076870068535266394278)) (node (node (lf 56628540153895) (lf 3350935) (lf 56628540153895) (lf 56628540153895)) (lf 11658630518499585654812) (lf 48934106488855) (lf 68727060930667))) (node (node (node (lf 30238650343447) (lf 132507057660081) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 3457393) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 120407194837147) (lf 140754468831420) (lf 120407194837147) (lf 120407194837147)) (node (lf 11289668611578869858322) (lf 1490998) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 15638077577) (lf 15369789635)) (node (node (lf 123705863954589) (lf 3162395) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184567) (lf 1884262) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 13282160193960349040680)) (node (node (lf 819750800968704162) (lf 3211591) (lf 819750800968704162) (lf 819750800968704162)) (lf 139101174472861) (lf 1108007568621101254) (lf 110016824881924623630434348))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35f666f8a929447020c2f449418106250451185e89af70b3c4314d798b4e171a6bbc1ab114d35d641687449ae70f3c4814d71871e235a6b7c5a70b9135b60b686c69a0b341438b494b803e1454503894a9ad7301c38b4bbb913e2eec45f4d6983f61d9a6b3c1fb0ec53596298866493d31c34453493f927e27a26b1ccc311ed358617a833a977b2ef45294d5f86f20c041914d5d8eda22e26adc37308dd35662d889249aaf0cf46aac20d0175354e0418409067535460ef87489a9f16ac2d68bd68fcf1bac3f3849b0e2935363c4890711ad352e46f87e511e5352637587dd0eee1c526a3c007134224a655189289a8b05d44acc959005d350e04185ea8f7f09dc13884428a7f1efc3db853f0a2935060b78411088134fe4a5801e977f2efc54b4c65880e0f12493cc650e29249649389249a7b2a7463485c8927324e454b88bc926f23c449b8aa69a771c545df8a529a73091412486550ca603c40798d378a26143c5eb4a079542281a69ac4870a9e12da1a3c1a7068e0c9a68dc90f1a35014e02980a49a6707d411f43fd87fe0ff2698c5550aa61cc2697c84903f21d7a696c37b06a534a66948d2b903a23f2694cc8711f933c626c8cf09a4f028c01b4d25801a135c691c75d1a431d8c42481fe9a3f21244474d1991fa207440f8d189a3b1bec39a4d1b91fa206c40c8d19804e345e1ff89009a2b2d3c3128b3c9a2705440ae846a9a230e4c0c680e29a1f190c3714d0d87f60c92685c4cf0eb9342635286da9833212460c4d0785ce119a682cc071171340e44882b1110d3406147802699ff29143614937926e33f654a88b899f7070c67cc1eb047933de0d3832299eb329c45c4cf38d4a13343034cf1908e1d72677c7db0e6133b634586c299d72304674cc631529339e37381d70ebd33961c888d899c7250451185e4944f2a645134ce197da179266fcab3144533764ae8a7313b9336e4508cd983a21e643994cd78dfa229a66ac1d10f321bf4400873298e30e1c6384a39954228e2669c30307ca0c8a668c38705ce11924b0ca41126b00bc49a89609437286c5548a44999f0de446d4ccd821a0f32665c815004d33261fd8900934f2a644d34cc7857210b2662c4b30e6132b640c8cac99872ef450e4cc18dd21d1265fc6e90e91325620d8c94997b07d43af4cbb94a2269265cc4d10eb932de15c8036944324e4523493d944223d449e8aae996b1e2446a4cb386f22362658c38b11b132be34f860294a32aa45284cad9036009a4beca4b12f932ae3d088d4995312bc2e949c7938e2acc4f04ca792722a5a4bfcaa112fd329654b8a9913c9328e3d38c60994305842174c9f8fde1dac6164c9d8a36124264dc52d0cc532661fd837308d1325e1f883c6992b0c241aa4c9386421cda648ca9b14be1d1a647c4b5004d3236456830106f20d524d4c3d511e924ee49d89a899171aa42958664991312a42e94c87903e009a642c791072a235a641c4d70c11320647a8c7f952a31f65548aa698f722ac315891711a931e631288da98ef0e2c46b4c75926e296a639c30106e60d5261ccc390435314e19c8c53138d31c6173846e98df286c49b8c6d952a22f21fec3fd004d31ae180837506ad31a649e8a2098cf242c46c4c658b96295652a8a81143d318e5548a1a98c30e3c46d4c5f870e074411c4c5d894e003a62dc74518b330bc5494c57952e2a6453e4c558cd223d2629c941152622f24d1ca91134531464858c4f86fe235a4e9c94113a531362688c3a987330e44d44c4b8f062352624c4c10bca15bc3a24c478716245446b4c4589a21d8a621c95b14032a445004c418de2227a61fc5af0d2a30f626085e49877188c3024c39927630de54d88be986b0c04456837906ad30ce48988d49863130437888390e8926c64c08a73136130be5598a58985b1ba438b4c2b896a1744614c329184f0fe41fb8026984b18943014c23852e092a610ca07154227ca60fc7350e66155c40b8026982716046094c1d84be1f6260dc6eb0fba1eda60cc847006d305e45488a6982b1bac3f287b494c72acc5314c13857a00da608c6eb0f7d303e2a88285004d30362a886629817154447e4c098e02229a603ca5115522a52602c089010e3002601c9cd14bf2a0452f4c0183c607945e1cbc3000d2ffe02c85c897fb0f1c5fdc1610cbd2fe6086865e97ef107c1e34bf5927629525f9c08306752fc60ef833897db2fb45114bef8e06229a5f6c94114312fae1fa8bca97d30fd45f3c3f3004d2f961878be38622003a5f0c7d30fb20a445efc551004d2f7615c81b492b325644a6c01f125724ac4a64bdb905e1d1a492c925000d2f66384852d0fad2f5e003801f124a2a844a54bd586722f4e5498bd19566271a5e7c7770e2d2f364ab8aa1141d2f2e408880f004d2f2618183e5078d2f1e45288a317612f1626885fe978700bc4948aa312b12f064ac802e977f23c45dec93915552eee5428ab315252ee624484870fa12ede25c8748976b026c3024bb38ee222ea5d8c1f50ec52ebe3bb88ba975b070c1934bab80e6175a5d4c36311792e9e3b888b8974b074439a4ba395d62e861b68ad0973f2ccc3b88b36973b12cc2e94b9b97322dc45bd876b17112e665cc8b6b0ee22dba5ccc76d0eee2de25cbcb430c262d725cacb95172e2cac3098b2e972f18643078b40972b2ce45a5860d16c9) (q (ReplayFast.packedGroup 6 0x2aa451849c5955227524cacab313292556559895493872acc517496393d6258a4aec9eb12b927064f589d6930f292c4c3414d94960532094ca4b025126fe5258a2a89072a04241427d950209f20d2ca810349227e547889e936f2a3444f49b59512227a4caca85113d264e545889e8b73285c2dc448393de120a4c8c9ed0905261e4f8848285ff270c17f4985937e0bfa4c1c9c105fd259e4e282fe855326dc154427d936a09f20d2c993034925964c881a492c726540d2414d930e0532094c9850251257e4c1812880932594024495d92ce01224aac963009100be4af802e92a32574017401f92aa007a4a7c94f003d24ce4a8801e800f24cc00349319262001a497c92f000d24b64968006983b1c2c60e4d3991ce34e26d5c0551b5538c63748e309d5b1bf4756434786160d1a744c3991d1139161858e449d0b0e647424ed391623b4a724c8b11c9138b61be8e2c992f0c0c64b4df9916237e2697c7071a5d32164548c84982b237c60a4ee18f3639ca214c8ab08513b7e1c58cd29cdb0e1c7364c4d915e3132611c2691845361e2a78d869dbb1e7446d4edb838607341314ed98c2e288a76bc89b05ee06fc38b4ed584fe0bb2769c3091c913b4637e880b0e653b3e00b80e29d9b14ac3eb4ecb8b22140a764c3eb1201310626c8766950f2aa45438c409d8f062c2374ec58b0615d44474ec3911215dc4484ec18a561c0c42587d09d7f005c2844a69950229a275ec4d10c521402553caa711793aee00b80e4839f073c0134cf1915e33c265cc8af19713ae63e486629d6f22bc4534eb5952a29965548a649d6704ac2344eb1894e1242757c4b10e713ab640587d10a9e1cc2553caa715293aae0ad83c69d5316bc5954ea7900a201c0134ea584ae0f124abc957005d3a8e28f87d09d430a141314e9f854e0a9419c4e9d97ca3a6c1e34953803e28fc4a94e9b820e003a74cc8df1d2f1f7c4794e958cd22cb2749c8890aaa223a748c15508d9395e72b886099bb337401749299252001a4fcca3f13f124ae168801f125626ea747c01f093a253c4fbca9113ed3a3614d829906713a2e12e83c493eb284455189f49d131e9c32388dc9d0f005c06d41af835e06b41e24e85802e191c0714e8391c219a44784aa795522a9c4794e818daa119273fc1e30dea1d1a73ec835106e00bc66e84169cf715444134e798b1e2f365e6802e9cef097c1e24e7589921812739c8ab1b3d39c645588da9cdf129c3984e6d83a2334a735c3cf08cd39a60db82389ccf13242ff4e65829e04ac0c84e63892639862c385029b831fbc72c4a599b82296272fc5af1659397648c8e5b8b46223a72cc8631caf23cc72acc7d14f5394e25887309ca301e41a84ccb879a0f140978be09047205c6654821904200944114e4f91be306a726c9b913fb2a844fe4e4b8e2e1c74376849c9c9307d41a94a5d953229743a34e478ef235ea722c1fb06b5390e0118021104939064808c258cbe1974148842b825e302c013442982ba05846124359885600c4214435186b2228c1a84cbd916232f271fcaab148e19fc47a811f0d85359e38388b11acd38f62138c129c771a443638e398abe179271bc45708960d4a71ac161085938ce3068d789c631db445d8c590e9138be1938323026a01da716c423012e0d52715cb0d07aa2c82714c35f1c4f0bd4712c4090671388e543889e9c4307143994e1f915618bc6554e1d8f2a1ce270dc6250ba938660ae86089c2f1ba43758b769c2b04bc33149579542255a6c3c4870a6129be44f8d870bc925de5508a6e811700bc045895d14e625da709c7f30e2d38460578d6e9c1f237c3f288f09c1b0b3c4344e0b8ed61c52661c8f11986171a50eca991439382644988f09c0f0c244534a539532294a4bdca9912f538163e786649c070b3c2204ded8c4637b2700c06d064927464f589d09bff1f3c1e64dfd83a208da6fdc055021d37e637d8df49bef22bc00584d7014a18226fac301114d37ce1c984649bd3296c3f78aa91bd137c620384409bdf05dc3644ded915e2f126f5c5e50e8a28a652f8a2893cf29fc4f34cb5915232d26f4caa711e1379e25c85e494ff2a0453f4de59172378e67485c69bc30c1c4534ddf8df607443c387349bbb2a5445f4ddb8f2e22426ecc33b180a0ce24adc95b005d316e62d88b89baf1e043984a2182ee1b0c51088c09493292c5244dd591be1f7c4784dd398fe23e26e8c7ef0e29373e2d78a229b9b05dc5118dcb94861b0a4d4c8e31351372644a88f49487337c5214dc783be0cf26e2cbaf0fde2efa6a8c6e91aa1370e6178aa49b832acc53c4dbf90aa1f426dec303078d36ee5df88ba9b73236c1bf89209b6f0e140714db5905e1bc43a24db386120f126bac4b91ae936c60368328952f187c54b4daf80e60e6a6d6c4930bad36ae6c488a69b53124c2814da78c3222e26d2c7db0e29310e621802e9b47288445c4da189a21e3c31785089b3f18bc46d4d9d8c322e9a6cdc61b1b3305dc3614d9783be1d1a63ac1df113e1d1c63a8a8693972a644e54d9595322972637cc6f0b91364e04d837d01c5364604d80e29b1f18741b788bc9b1b12e46714d8b9456292c4e74d898012002c3864d87944a2aa45434d85891a12242824a9786de05dc45e86c31443288454b4d83879e23d2670cce11add36060ef8d7f859e0872659c8ad1965) (ReplayFast.packedGroup 6 0x41562d485c6a0a71bdc4ca50518dee24b2827c6ff0e02003a826c0590bb1412e3748b7ea093403c5c350478c7a175a822c29b04391ebe31185d48347068c3d750438c8e28c26f3c5a71bcd410663e89c8a07f16c42f2503d85961fdc431503b8b4e179281cc78f197140de4ff84c29503191c5404db7813618cc6db447f88fe131281ac62f17892a164548a84a06712e424850319e16198a817c63b17394086810865ca05b2004398502b93560932812c66b204940a618590278e16229a812c0f10ca9408e359902182b6198a80fc17912a2263a80ec6c70a861b0a80dc1fd0ecd40660fb8352a02f27144f150158eea077c45d8bd31e89404e5e58902a0231e1465c500f9012240a7e3c8b301363f1a806c8090e6d402e12187d2a0131fec50450078eea077c5ea88baa00b0f540bb843ca00702bc36150018c262d3a74ac6791d293ffe37d8cc49ffb026c45983549eef3ddc28b41438286010407b4a358c7628d27fdc14b0d222f027fcc6e90ede1c6251ac4b30bad1a16342893314693fde5578a490d853fd65de88f29fe700ec2d985e89fe31e546274f6b86fe3daa3d7c7af04993fbe2d980410bd13fb625685d29fd7260407b45b9800200142dc4fe992fe34fa7c6c8ad0c663e327f3ca5f13253f962b685e487ff23f448083ff18493f8e02f80be9fc31e2c65c4fdf82920cea7eec5ab0b5a24a27edc6fd0e653f664ab8bc112b624b469f8f9d09293f5e0d682609fab1aa47e9c421006d3f46009821a9ef3191c7bc4fcf8b4e2d3a7e6cb2908122bfa7e5c8ad070a191c46c4fc986160c340074fc78c62180a7e2c8b101363f0a7e0c8b31f82182435480369f8718c426886049f83136401b4fbf853a0a9410c4fbd88f2275a24ac5ab092a171a7ddc8b31f193ee630c88bc9f6f18bc7b149b181ee26c41264f9f872e22ac7cf4fb58c8e3d8a7d9c62f0a153ec638582550fa53ebe2d385e89f5b05542354fab8df61e043994fa58fe2162c43043ff87fe0ff460585570cc63e942ec4c259202309447e4fa9979623fa7d3c57b1b0d390648088fd052239047d18135004e302c3318fa5809a3c2a7d1c63b0ba93e86420875c9f3f18cc46c4f9d8cf619dc4a64f9b861a229a7ccc5ab0b5a24927cbc5b712593e5602c85d49f271ffc00f8a6c976b22cc5da4f918c4a22ac46a4f8f93ee12727c6c09b0c053e2e2da89d69f1307740ed8bc29f0f255c4f94f8589663e0e31185d29f0337b46268cb90b06057c3584f7f859e10ea7bec09b06a93dee4fe89f29ef31e6c46a4f77940e34fa6c6cd8d1179338e6718a929b1b36345494f758c8e2b3a7b9c60b17393dc640488fc989f22b46274f6f8df61e0c454875c9edb1bec3984f6b915a23627b4c8ad1ed13d8e4548f6284fb06f41e882c9048a09f27b4c38511b13d9e03c83549ecb03cc5eb4f638f1e235250bc2cf142d3d8624f800713f534e64e18a631a721eda13ec7e904f93d7e37486ef1ea53d764748b5a9eb723f44808f5987fe2f2a7abcc0b0922155c47e4f5582f224cc4c74f538aca13140038a049ea319dc7a7c49b0b8d3d364968a0a9e971ba44eb4f49965a1a2c5954f4796d22d3c3458b5a9e8b0bd419c4f4384a21f527a0c5750afe142279fc00f091a181279ec40907aa10ea79dc25f19953ce62c5858912b13cde27884f711153cd603a83f906493cce04185ec9e633cc45688371156d3cc61b4836715693cbe24386629e5b2da43348b5a9e572dd43bd8ae69e53208c01384b50e6d3c9e15b82bb03693c9612f8ea70fa53c8e75387d09e4300d42bd8f1f8fb228bc1304f1d8f161d7278dc8e311be2c3278cc77b14413c5e2bf857b09213c560af80a89e2715fc26d4f099e123c465c387e516e93c3e5c38b8d16fe3c3641787b49e17056c0874f09970e3c0c5ba4f079c2e1f9438a4f05970e2dd459483d51a953c0e37587149dcf3b9c5c087e516dd35465ba8ae716fe354457f4f018b06215477fc0310d653bf638586af860a229a356c6af00661ab277dc8e316293be638488a69def057c0534ef5912a225c2f48d8b06793bce2578502955312942814aa195522a82778c7050eb93bbe3bc877d16e13bb618288a703560c8a775c32506560c140ea4ee99dd22b441b08ab49dd30dac1af8ab69dcf1f7c3f78b6c9dcb043c3314ee396ba187c5614aa995522d0430b8ac09dab1c2c0074e4581420d52711c8e111c62c12692c2eb05162ace13f87d29553184c30f8abe9547121c2548a8e951700241838a8a95432d945a5861515952a6637481df1523275c3a485e18bc20cf2547c7d1145e20aa546c77d11752a2e0368a89864e0c9414681d4950b18ec540c78f11b529ce204835f0875292e2968490947f18ec518c79b11b528be3e882850fb128ae0bb836b0885285e17a840906be077c19c89c7087528260de8c2c9407244469449f18e0a34924f7c8b11c89277e1558ed4803f277c00f400793be001a4a4c9df129125c64ef8970805f28fc0174931947e24c24f6ca3f140525465398950926729cc499492f94e624ba4c1ca91130524b6548892c93372a444cd496d952225b24a3ca91128d27ae5518a08935b2a8c4d64999954626624b5caa312d52616550898493572a844d5499f9542267a4b9caa112e526d654c89b493af2aa47114991955226424b2caa912c90126554804893ab))) (q (q (ReplayFast.packedGroup 6 0x161290fc8490eca0ab4445521d8f1613443149219115e31346f6815f0d4a00dc697800f0096175290dc78b09a218a42d192190a1222bc37d901119e21d8c42480370d4e181c04c809f003207bc0075219915e3bc42ff88492115485e48088fd07ea32b290acbcb08062402909c5d90e5e0ca2908c5a30c6a1b6a907c78d241b07cc3af520b922a482c234817d004d482e48a82e508cd482626587629a73239469c512191564482903c305240b0c1c0075203860e1c0c4518305001e0c041818f1f0aa2121c245875d0ece07fc6ef878d105548062d189190dc947ee458875f23f61d728ffc4cb001d47f6458878b10823e843af91fb899607ec0074a6da30a0bdc49647fd803e29b43fe51f9975e301c6a451f780da01d40885109a212197a8fac1750cf61b0a8f9c2cd12b140fe239903ea113422454d51f1a28a22e28f7c63d01b947b64858f5aa3d7153c29751e985120bb28f3c36f02ee45aa8f2c93913c9478e097810ea3c3243447e51df850209826fec3871bf942ce2b090b2a3bb1c0c4588766a3b70c94194838f03a9476638191d7915e1d9a8eac70310821d824c3cc49097e14644c34f898dd2471c5eb91cf1f11474e2d1878b0a0947462f5856b0bd12f5e6168a0917ad3e267c48bc1043209d44a651cf83ba3efc3a351cd810217a40a080b8a39724447ad51c9a1ee24028e3c1bd17af06e45eb4ed386f6106c76951c586f60d428e1c0830171470632088d4a37f19047b14ce999d2172a8dec0a306a946ee3d188dca3731b4c28151b78e06213489551b591e6224c38b51b3859228aa8d8c77b118146be0ab80a699bb16bc34585e48833337420c51ad81021a5c7d751ab859206f410c516fa2de08028d4c2ad08d945be15d916ea34f19bc6f251a58b0e14128d1c59b110d23b644a88ed1bc946862d7868b0bd1467e33c8d78a33b242c46b519b8dea24b28ccc65d232f160c3e85195855e0bb21bec37d013632528c9c09b0c5a32ba8c8c2b90401463e63e89e2a31b237c47a518b830a1b728c4c9a103cd461e15182990875403637e900ca30b0be42d689d6a3071b242b0858ea3030fc4194517f91be2a1a8bec611144545ee33788e111e932d64838cb4a2f316a433785c8a2ef244c65a51759a8e07a28b9c271087545c612e83cca2df0acc3e9516d857a10ba8b5c8bd194a10f28b4c79111b5459e24c892ca2cb1a2c76c51638fde23e28b0c9150f4223728afc1ff0ebd457601e80f4a2b722f48accd7d0bd5276649989d89a0f243c68351578c1e22f28aaca9f1179454e34088f0888b0c9c2228328a2a311d428a514f98fe3ee28a6c44f0dbd452e04485e8a2932f4419e43df926627641ef5147917645164ca8a929923077c1b38c911519450e1fd8328a2830f941e24c75905e1bc463a513f85620baa89ece8d10cd44ee3078d6ea273110408f843aa26f15042a18d78a26b44cc21e8121023a35ba899c127024635ba898c2c71d3e218a897c911120144b60f8842106a144ae12e87d2a25331f489188f0a24f16fc4eb512590823f82891cc6313ae1c442e34d6b9ad622ea890c62b223f245c658511d9f32446e4cb81bea2331bb43778924a22f0b3c10c5115859e29ca889c8030fa1286e50d86c2a2231e9c46d510f893612645eb510d932a2a92885c84b1e3d44262bd8662a20f0dc445e51058ff60f6c47c51038c421752880c80d1016009a87fc1df0de60cf4043892ca1fb0e4487dc073064943e60118021105128a62f58a290e912f0e25f84c1178543de2008403004d43d64e8889e80c7018c00750f3820a198a878c9b5155623ca877c801110d43b62d18508a1d7121426d50e98b5e26d2873c083159d439625c8506a1c7174c59e50e1878e0a0c1e650df87aa285a86ec86118ae22ea86dc14f0db90a7e14f819f049543666de83cb056a3a8286bc1d10e654356167877d10cd434e187800ea1a3294453d50cf87ba05c422150cd867642c42088956a19723cc47883dd07b6150c84250c982aa063a863c53b0939264e4c98714a18b0744861c80d10160c8c1938135004d3e863818fa0a1830de41a950bf929a42d285ec38919a542ee0ab80a4a1731c1485bc707001d42d62b590b382962f02858c33b05460cf27f8c9151fe12f6e3788bdaa15f1cac39685589e3f229478f50ad8ef622ea855c4af1f0542a6420875e9a13166c68450a78eea22ea852c5a10dc9428e2d48654a1430b94446509f921a240284ec60f1f5d426e3bb8adaa133183c2d385e9212f35f445e5095922e3daa849caa51386194a4e0c9c11561424663489b6a11f0b1c21d4d17811a0cea625c8a91895280e68b8a02a11b283c2c6508b8d4e1a9401b499397ea264a844ca7f10c1321e40e8c86a10f250c00950858b1a420e00f8a14a103161c372507f8dd641f63ee8714a0231bec808507b8cda171a83cc63517392f163148bc4a0ef1d1444c85e4a0eb22a43c488daa0e741bc8388d3f0cfa1fd447850718cfe0f6447a501986164062837c3d70fee23ca708ca27143a38447d75003943a289c5248d6f20063eba10ec29d054a0872836c36b02ee11027e9c4231fa541ae37a81db0e8d3ffe3c28ffea0d33f244535067a05e2cf2832c947129d418e24985d2a0c31b040a086c8a0bf253c4fb849ea0bb162c2a48860a0b722bc3188bc4a0b31e1439850578926) (ReplayFast.packedGroup 6 0x4db600580a6a6d718a436f532582ae4c929b4c131031d4d9e0b0936582b2197a9b1c10507954d8612b87d2a6bf0af49aec161006d4d6e26685fea6b31e949855357802e08da9aac83717854d4e47485a913ad4d460ef81e3037d4d3e69f894f12ae266c76b9130926324c44ce534d831a1b8a9a5c29f135634fa815ca9f127e2a4c5e88a95138a31f447183d505ea26a4940906f1e8a0ebc1d6854b02361f7c69f9187033e40aa8aec6570ca605148ae534998b24ac29a3c7a511212eee3758bbaa68b027c007534387323aea9a0c091001d4cfe13f82e8a67b1b4c0c58ea7111934b60f88d2ca677011c07a4e119c221b0a99cc16f1e71393e0f7823c93d718ac2ff49ad83fa1d7a094c6791c1e2ab45348e4f182a2a944e18a7f1556294c55787e50dd6237c69d87e70e2e21844318499033609ac2c482971e722f044d689eb1fba24a4611851501e601747af83d90d7a04a299bcd3f1356092a99ac52d0a4a0414086802717ba003a999c6a1006d4cc60fc81b4a65f168c32086daa65b183434586c0a657169c994d10d11e14c9e58787ef16114c96028810e9d2b0d8420490049c171ba47054b519d2a2cbc3378b50a64709641e253218cba4c7e2b8854d0b494c7669a865c9fcf3f9c6da531b83e20d4a98cc193032a04c400b80e0a62f0974665489f8b4e1834537889f098212fc4e88dd8a62b136c989c5070a12154c25b531182ba304a987c1b7193d4c3600b8240a617005c11f5249857600da91cc0a30c0548d674a88f095331dbc54c4c758ee631d2839c8e320e53c661b68f189e7f1c2491a4f078f563c1a510c61f144139164508f3e90a30c347224765825a009a3b0c7650ec1213e427803510a129b644d8a6c9987237c6614c918eea3242708c6111c213c6630f8f18a46b146c9244aa389122a8a510c36f144146b63759238a20f18448d6507191c641c2837c8e320dd409630b91069ebf23a48124a098ede28227a9c47b1ea512062408f5e9e43160c79049f1915e27c2804c76f201147f638191fca41f21249074fc3915e3f0a540c8a9150139164598e44a3271c2c91a512d9166464a863c37b225909be23a90c6834709bc0d14fd785663f5a8efc1a923bd42ee02890baa613141c2b9850a9a17342c01b51af80a246ba6e4c6190cf2230454a8c6318fa37242e353079166229a982c8ad26070e1482153018d22179281bc835206d4bfe17a833ca5fb0bd48bf52fb80b20c9297cc6791c654bde00481cb1c5d4bd618788a69a8b05bc6a252f3921623f2978c3011166026c1bb8356a5df0c047179271001248da976c00b021d400e5559003155d4bae3ca8c46a22b0f5488a52e980e60e3419352e7870e0c8a972c27704e60862971c5e114454b863c188a911b54b7e0d481d493b30fc448143e193b20f8296ec05906554b6e12f87d2a5b3021c19e52d780e60ca296ac1ed06a54b4e2048d60a5a30e3431e80731d754b3e30f8d5c85a710f4221829b05a54b3621e8443129a0a6c4dd82d2a5970dbc02f9297112a31ba964c7a70a154b1e00481a71c5d4b1600684b6a58719e469d51b587b61efc8da52c18dde066438b52bfa45620fa939c7770dd649ca95ec1b71a0927e64fc89bca577294438a52b98936379295bc27504f6110a95ac54b0a8a1b22959c27305a510d621a8218a5631ba43a352af86024302956c7e50dd6352c38b92ab879e4aa60db8322a54f069c0ea52a586da42b2951c7f31a7d29760ef8a5ca543200c47e529f824210f2703c8b31c0d2a8e2568aa2a53b0024087529b828e17a294cc5a71bc94a5e1ee868311e94a561c288daa5270d8c19f51f3858e47ca948c7f7059a218a947c3db0fee2a9a946c37b1c913f962b78fe4a517072c194528992c21a62943c7ef0eee24da942c4930e614a0e4788cef892633ba940c8e307aa23ca93fc077065149f62b0856f10c149ee0db8c2ca4f314b432e4bb18f0e2ec293bc77d1af549d644b8bf2a4e71f746825271864e012c717526f891a136a936c275087549ae3ed885d12060f3c21d52699172301c38c526782d610f2932c10d0795498e3f28716a4c325b4030525f914a22841bd8354a107420c2c7525d8cde375269dc7ef1a75330e3ef8cc299bb337c66e525b8d62180a92cc6791ba9495e24484b6925f043433142ff925e0bfa92ac0e501c6012c05552538fb6222a3b2c8a10ec9494645888a6a49f01cc2ea524d8a1243ac285524b89b6123424587d0a493202c25587d10b021242923c41b248a04b45e4524586e60c92921c3d515d149061738888a47f0e0c46b523d87e248ee18183c4a4731f743da45e1913a17827e8ca9317a2225c19e808701060ce40a388931536297c49d87471d3e2f0c4ab81b912863f4291bc35723220d5280bc00b00ed29ce20482f514e6405c1d6523584be1f5a916c327064604d4916523386060c8c918c3ed07de009a917c3050e020c9c19187330e6a04d42ab922d8522009a915c93514ed48a63bb88b897bb1c2c3e0828f17ba332a913c79118c1489647888f50fea0f6469f5077985e337c83b5223871e0e4400c52218032141290fc2cf151a315c431521d8e021cda7cbc6250ba516d62da8f96a4370c0c87d521982560442303c5a30f1622bc26886291d7a486c90c921d096e34d42ab921f244200dc35386dd02a2181a910c8470d4a)) (q (ReplayFast.packedGroup 6 0xd360da8205069a229aa57cb93295e52c6a658b4e8ea7237c5c34235846a1cb4380830f29621aa42bd8753114e531c33147538e021d4aa54d4a917111d4e18788a70cc61d4c1e081b4a96308d4396870129621e14a6454cb96d24be459e54a997062ce4a548b64a9930c3c453865f298f22d41e0834d036952de8c9884f0b0952c63968701061e00d470388a70cbe22bc1e081b50f3e081211ad10907820ee4a5b865b0a3a0414013830f296208d43d454b7a2120ee448184932326197435486a1296e2e4aa62d4c3200222e2a61ca9514a23c22a5bc769200252daa60cb9716e140065b49001172152c638381c7296152fe48188fd07d6248aa5bd4b71e1152f65c2927316e552ee45a88a6a97319e45ae54b797ea2a6c45c8b90a96b0c8c194838d00ed52ce3759268a96306d43a988a6a95f287c5fa8f08a95b2d2c5a18b491a922d1aa55d4ab295a2af430a8b2ea95b18343088ac0a9572d04595861b157d52a633c8cc2a94f19e458d423583864c7488484af078204149198027046a0a4aa52c8af0c09528e90886350b4624642ea93690db952863558036a93f009c2928f22a93b0c0c3e988051d4e4d8e9189362a9370ae4217549982ae014405554979252523a9a6c91926994f363b692b118b222ea9a4c1d703f607b45bf8ae7279a4d2495254958f2e3312a49c6190c1e2da434f8b4ea9230d7445d548f882610545e0548d83a20e1c195548b82da1b0c0a480bca9130774a43c83b0e8d521648c818d0712521423782df2116343aa42c62d031a520e61390a5923242927f3c6f11fcd52063f78d04a3030b9c3c6823e9fa30c0c8c04c4383be2a6c52f92b10ada2a4c5e888971fa20cf419c8e9f0986051c62152e3944a2724971547fa212361c331547da40e0ca2a3dc90111fa2024643812f026a44243318d870bb151e625185050a9a1242a3bc027184e501a727c1c31c9d343e2d18d0ea8eb1e649d554738b5e1a2c30985e4a8e30bf44ca546fa40e229aa36c8a5064d189e313924ea8d7073419553b780e64eda99cd33908813d960788f64a8d30db47bf54679a6a14129eec6fb27b9519656c877d16c54dbe186803703fa4dba4e0c9c1075d518e4bf80f4a8c30f34159835aa8bf188c9ad545d83e20d42a2dc6cd0ba551663c984cb178d515e16d82369d4306cc750545589ae003aa29c425084e00daa28c17716d12ec637d8bb0a89f28044a7544d86f6500aa25c41b078d4fa662680a121714d7e988928ca13f23f49f4909e9fc7160c9af417182e23f8aa24c0a10c11511e1ec892aa88b016c8e35443909a212c01b5441911e221c14582e8a87f266c4a7543d879e3152a1dc52d26fd50e618083751c9150de1678e58a86b04cc0c75433879e0c92a18c30106ea500a047c03b011d50be37f93aaa85b1df456e542b92ae50a64a18014994b187c3be8ca527dd4fc61ea900527e2278aa13c3cf0655509601384b50ba5508e717942180ee00840ea541f8ebe07f4685541d850e0baaa0dc6390ba950660e58326a82f31fc4d450af864e0c9454490af184d50560e9922d0e6d504e2668600994b3294460541196fe2b9c6ef8b74a6e31a8c9b8540f908a503616e888aa817198c32e815b0d6550263ea87d1036609828acc60f0b4e45649d9540780de0c92a02c3f113b20c940378caca80707d4458835699e7190c18088b325e2026c7be8e2d19e632daa00c66f0cad4ffe01a8033004e044429593ff05de208414953ff910621dc14953fd8cbe19740828525004d33963238ce4a7f7245470f53f987e63a929fbc7a70c760e0c46d53f586ea0c049164ab7a7ea2aec1b18ab6a7eb0dbc1b48aeaa1931b9486486daa33b22a43c7919ca7e7350479c41c5838a1cd29f8cc7d18a94fbe167906ca7db070c19153eb920223f49f4c81921ed4e9620493a4a7cf096c01b53b18de24ec29f2c7850ebd4f8e6438902a7c30f2c0ac8110a7bf0fa41f38026a7bb1e1468553db97d2240a9ecc90111fa0fd46434daf864636bc19453d7921a485a9eac41b06a54f4e56b836d163149b613d926ca2e709dc8b953d19086211401b4c558c96388c62a53cfa79a2b6c3ba8b6aa79b1db43bd8adca7972dcc3bd8ae4a7932d943338b56a78f09ec1ef51458b4e45148ab53c58b5616b460053c3878a0f1c12b93c1820a009a9dfc78b108e4ef62678760a7771ba43b687149b230e046c853b990061f529dbc6270bad4ed60e1800ea767183c45c53b1a28a2eca931c6eb24c54ebe1478328a75b155c2ec53ab83a2435c39a93a98aae48b29d3c5f91e294e961b1902b11754e8e4898e1ea7430a44147832aa73f463c9404eeb80de0e24775498b8b4e184c2e486c31fe60474057817900c225ac4c5539d8cf2383a9cdc78f0a0a14043238018a7332ea49cbc40920554e565e587d2a72717fc304863101494e4601385210cb94c4645883570ec64c443af538f95ea2bc457d8d9d15f14e36301938b80960292755c1611d554e2645188a50ec63bc49c3c2bb03fd4e1631a85d494db225c5365383972623845ad4d6b8eee35aa9c0c3f116294dfe3eb87d1056e09829bcc7d126f21f529bec40926f70d8c6ec53798e164dde15a8260a42b485447e5169915245a28ddc395122a46ea9bac579091614ba9b9c00d0a52098a9b8c525004e03fc32f4c458f2631129b7c0a106b5) (ReplayFast.packedGroup 6 0x55241a6872d09261da4aae8fd506023f4c1b983230d42160c2ba9543079e111c2258b9500b22234a54955716762d342d38ce8aaaf555c45c514d88a24532aaec34d046a548e3909522aab742446bc55598526009aaa8d549085a00d46c38359069a1cb4aa883450cc6549caa15557952a31f4aa588f2aaab54943025551aaa20d32aa9d4f7117155463908df506b1553e0348056aa9b0c049388356aa972e1c3ef8b8caa9300cc6c394d2aa47229c32f865d00aa55121a6c34d2a4608d4a3f810d2a8f12940075545890e003aa91c34d09ee548aaa1c301064d5506007804b246d54fe1b98a88aa474d9ca91553d8096003aa9dc60b29f154e62ea953380da003aa92c0a1001d548ea3f95270ba9543e02880a6a9f32e4445c8a9514a25412a61c38d06490d3669a834d2a1e530c1a6823529f254cca9284930ed2548aa92d4f9061222b4a928d352a6f198ca9ac10d001d54cea6187a129f334d4a6984930ed253e432e54f183be2f6aa61c34d1a6a08d420e82b5055e1094331810d07720414007890309261da42518027052606dca6195232a21530e3d0878b0f4a53c26bbc8c3114d0d3669a94d309e608d424994c3069a10b401b865d0d52160c6bb92f30ed254c6a978b3ca15f0c046864d77921e54c42238904869b34d4a6984f309261da4218842d1aee549c01b865d069a0dfc3d38301215d53e61a68036a987530ca6794f8aa63243c44654f99a6a198ca61803106b253e43c788ad1b5654b68f18902a9f300c469a82350cc6530c32e835909ee0abc15e803509e61384249876929f22cf4a96952f969e2e44a8f8c07276554b634f88b312461814482952b825e4c92a94cb1511ce2e1aa8fcb75170e2e346a48b90a9f3549c44687a5121a1acc459860506864c94010812f03aa0caaa61cd35046a198c32e84930ed253e4a8f84212986548e3c79522a987124c3b494c31679113e228844eaa4f0134a7654c397262e445ba8b8d2926530c914551f806200d424987692a4e1e3c3d3951eaa4f0d6469a866309f613dc32e84f3123a549c35986e50256063c0879325009a0ddc070552789ee34d433184e1116618140288349001e549624488a6a9532e5459c8b8f1696169ca5454f9806213ec27b82af057a00d427984e1092622343d287a12a4e1084a7d94af08aa112c35995250c0a228ca7c552580a2549485d55278ed25422a92d4ed01c9113e22786e4aa471e9ca80507d96e62e1483e8b8a9dcf3b9c47955198c0a1acaa82cf09172553e6249876909e652bca7c83229dcb008c0128404846b08d49b380372a0a546411a8ee526ce00dca3f83b9020a0abc15a84af004e54860e38292aa3308d49b380372a0a5462a8fd4ff08425402a8ec61f159d546e0c58026aa3300c4772800909ee1754a76947eaa2b3b9ca8a8b72aa0b1c2ca814ee5846a3b94a8287010e5a545c01b810b02c219846c3825f0fa61e143cb8854aa2f0c3c15c950b84b206d2a82cee5046a124c3b48d35232619740b08037196e1094a82950b0f4e1e84a879500aa2b2e143ee8b8aaa17058401b8425083a543ca855513956e22eaa88d50d1721543e48183b90cc5542e8c98b912a161e94a86cb75170e2ca45c68aff06c647e2a85c769232654265c8950797262dd4a619030aa0b096418787690f1e1c1c0da94f9836e2dd45c38b910dd653e2a80cae717262dfc5c38b8d15fe3c240ef8a4f185e2f6a952c753172540c657392a516513b9600680091dca1c8425b8d35004640c432e4ee5846a3b9439695011b0e540c01b81612a064d9401b5503857a0ad43e955018cba058401b8cb7056a0c140da4ee5801a12dc69a80231dc953fea7e8ae717262dd45bf8b15170e2ca45c682cf105e0f546e054fd9df62e4aa7dc919111953e693494f7a9262cf2a7ac71916e953ce9408b28a9e3385c3b48b750e322fd454d8ae716524a945c84ee59dca534e0b081590cc13b960048ee4846b08d4a6984f70066002488494ed0ba953be18594d900ea071c01354ed825a043aa75cb73171635245c254e9916617fa9b4c32306520ddc9b44ce999d222e2a73c6f10e8d539659b85a71691538e59a86f11665538641794df8de23242a69c23529a600cc01a8431061610b439694dd89625362a6dc3fd1205536661394d786e60c8aa6ac4f709c217faa5cd4b91661534e11a80331a6a002400684b729a3008c77254cf9206112c47e4d779a6a198a1a6c6a90d42531211ac035061e08d488483c11aee1c0439687990f020d326bbc2350f4244241dc890309261da46bb86a90af61a848c994c4a95f1144226888ca7ff0e2487d4d77846a35dc88483b9120604141e080090ed2197428e85790a5615c401384f70f4a52bc36d8919038e4ffaa57c903092652bca62cb91298a2e4aa57c0330012517c30085d5116601cc0524d77846a1e8411a8797046a003425b8d35004600942a9878b0f4a198c32e83b90d521a842c1830f006a002448194c9083622d46bb94aea9930ba448f888ca95f00d40198323065201dc85e8377085d08d611a94af22120ee408283c10f4e12bca648026a99b0e3c9f654cb871e0c8aa64c1c7006a0a4c76f82eea96f1c1c60b54af846a1e6c11a800d09261da425b8d350aa613843c794af296d385e70b8b6d0de22daaa57c6a10d52464c4ec94aea98f2da459e860d169d)))) (q (q (q (ReplayFast.packedGroup 6 0x50247858051114200d4a8c5349a69230dca8d90210a4a34d427b95c110e61f34ae485d4aba3061490055c980ea01b461380272b87548400755c1986e546c81084f70a4a570c69a551b986e4f4461b84f309c213dc9a495c1095e55442ea95cb0a565714ae487d31142573c359891924024284a8d55cfaa7a1812ae4c5d52b9614acae795c58e164f9c3e955c1896e34d401180250cba198c3e887d51e160144450870b04c2181401a82df29f61aca9a4c7a52691532607f81092b754d2661b878b09c213dc9a495c12992408469a87cb0baa5714355958cab8b197c09693250c025632a64d5c1186e13cc27b94c9095e570eae285d4a99300c425b8d35004a197435194c8ab8330dc9e88c370f164d2427b82350ed2570425785d52b9614acae8870b0f9e570c01b8203004e0b6415f55c1a02a3bec24984b71a6a008c32e86630fa23c2c37380392b814d2661b84f7046a572425785d51f92572cae2882d0f9a1f2c036800f00ea009c0e381b517222ca49a48b74aba31f4c9f395cfab9a094401b55cd80d6009aae2c07500da56eeae280269dab22ccadd88a701423b52ae5c65d2a0e198aae4c4b71a6a008c012865d0cc6056c7858dfb264a00249e8937f0faa22847eb835aab8f197c3b2804d2b8b3ec400755c3804612dc2ea806b80d6003a8f0d32506b539ae1a9800f03ee00da61bcc3723c230dcada84f72a3a12dc69a866300463c2c3c580391c2e1e94a9484930ed239acae0cb75162a2e445bf8ae715fe2cf4a7b82f503be0d9c45f8a9515362a4c52889d714be2f4438c85ab1aa24ac419c81b9125256f62b6948eaa3b51fc2ea950782b6549a735cb9116ea2b9c5bf8b691c2e1a242498d1b12062ca481890f708062a4c54e85370a9e12bc66f8a490cc62cf4ad294f71e1636ac8fa80391166471c5a785b1097e179261bc23509261da4ada8c370d3e1e2c3d28e6b1c2e54a45ba8b1517222d3c5c995051e222dfc5738aff05ea293c0ef8367132630bc5e885e10e9139ae24986a30d4200dca828bf5155a2e4c5c38b9116ea541c6a5837312320b7c7354c37ab6a124c3b484f709c21e94ade951d186d56f6ade8493172253147e495070d5256ec1b98f351b0e56fe9928662ab7b124c25b8d350cc6008c99294c52b7722cc302551d972253e492794f6986f2e445b4951d186d56e65b28acb0c362ce2adbcb75170e2e4ca828bbd1c1d30de5c88aff2a0a2b3c5fa8369186d56be27b84f30db553bea779532a947493c32e95af294556d6ad8931cab6700240ea501596262e3c5728afd164e0d9c2049014ab631974aa895af8066361a715d55f11ea383c71555ad87160c92ad5c6a10b0955a618488ad114d52b615a82af052541fe24484870fae540c5dc83c10cca0584ab44c69967a31a4a56929918ba2e0c83f8b88ab5322bc2ff55a786124942ad2cb7516d22cf430c9268ab472cf45a795752add37465ba8b8d1ba22e4aad0c8af2b3f2f9445354dd86065372acec253001d566ea8182572b331f4c3eb852b10a9565e15a9595883e00daac9c25f001d564657b87df15f1563e63194b0ab1b22d4ab2558b938e4fbaac4c9a9162d561e191832b2b0b0c1c03b558386ce401a68cc90b1a31560647a8b92aaff0ca4191837700ed4d960199364aafb0dd4aa1557b984e5232a6cc30129b155e60da800eaaef2cf4abac61d0c1e2afaab9d54b11e155c61bb8322aadf33ac6bc4ca586de3292ab6c2f518e955ae1bb9542aad3160c01b4ecd84aa00dc3858eccaa7f0c04a9f556782ba0564007830d00ad55966f095639dfa003aab0c057001d40565898afd16fa2e3c80a8ae4aabf2c244d48b1caa93540c2185547984e0c929b2c03508612e5ea8a9365069a2a5445c8b970e2a2fd455688f116ce184c5a6434daa2a0d329b2cb71171e34ec5c44f6b92163daa94ccb3125322dc2634ca5717ea31a454d88b9167235e45a54db185ea451262ec5a70c1e37921a6ca5118fa23c483e4235869a4d9439095031b6208d4aaf816118b953769188328a6cb55249b38db12abe4d94a6782352a8d4d966d8834d046a0af415a950326ca5374452810d0a4a48c41e5555f9b620d3411a955da4f255665fc800eaaaf0d8c45d55499b620d3469a865d1fc653763ea83c10cc54d9615e8bb9001d36c61a68db10e42540c11a936502c255229b2c34d1b621c84a81936529b955267908036a9bb197429580369b63537411a834d1b624d9c01b95492211554632f9549aa4e548e27b85d4a9bb08d41a68db1057a2ee400784f726f301b42ea525795e60da45614db19a6a534c22280370cba3c842c19257004a4de2222c2bd1e864de21a6c235069a1cb422294dd2a9236c462ed4cf18b9537601a82b5055e361c4978663001e0ee408284ab2ab1533e01b857b125d3f565ca8b911ed322e454a8c6329622e4a6d8cbf92a8a1972222d551299e0d342598444889f0c1c6d8444791ea19e459a8e97166d1116aa48447086200d46c39551069a1cb422788a30cc6549c222444f846a0d34aa884472a46552421880351b0e1cb427b84f309623f5461386b3089e3da27eac72d09ee1384253800f0c0a0c1c02584449ed30caca938662888f55441a6872d088e228ca6e4447aaa210841a6872d046a111c3c1879d04020dfc61a830106464bbcaa1844b018e3da2223d55129fa) (ReplayFast.packedGroup 6 0x23d202ac8bb06da0152714c1df1c5157de04b803680ab2b5c9d98ad4809f013c02a8903096243da02ac04f0f2e0152afac639249d577e09084429ed32e145a38b61233e2cd202ac055009e3da4aef55f38d3e1972af8c7df10c557be61392e6abdb016419455df8f0a57763cf94e0ab7713cc27084f70d3e1b74300818b264a197aa70cb8d17222e1c5bf8ae729c22bfa7b4c055009e3da4459872d09661e7c25894d529b256eaaeccca72765574e028800e9ed30154027872d09261da427b84f309661e7c25894d9123a3da436d95bba9fa2c545c88b93167a2ca457394932a960f541b68aa6ab5f3f3458a558f96262c1c33c8b00a6d3057c9b45579952a31f4a9dcb1517262ca4aa59280a6d3055c3304fcf9f9e2cf28ccd58f15293da67b494a880ab013c3cb804f0f0a01526e4c84d006d17ee03885d480ab013c3908055021f14ac8cc4055846a013c390872d0bf64da43cf8dc9021e246c25895af09c213dc02a86b32a76228c3028053012a0c14007553baaf200dc80a953b004d405612882d785ae0a4a02ac04f0e42197c80a88b5114e0154ab155af806600c4ae988551a4a11ac0aa865e821f372402784f309ee4da439095df021e1a7c45a946e821f57a402787210cbe405408788b500aa229a80ac4b12b5e138427b872d0e42197ca6a860111460144abc4f69972a3da26e4c04f26d21e7c80a87691b922e42ac6d109006d465e2959196aa570c041ba8322a6d317ec027872d09261da427b84e109e612cc25894d926d20c04aee5369923a1b9436d86a306024da22fdd5ed0bf529ce34f952a8bf757641e7804f0e421da42fd8787240e229c3a787d3048640ac5888ae3171e2e245928afb11c60b3c539502b9726372658a8dc917193f56a0d839a9b932ca49d28afe8bf73b9448e95d9079e013c396872109261da427b84e109661e7c80a958d1faa56bca95902b240e1aa41e788a72af217ec01b95e50cb6015c0328dc8a0572c445718b7b2b762e226e4d5131e6240ac6e48b68aa57197ca958600ab5f00ccae986ab0cbd563602787212b5e1a7cac65069916241a2aecd5d92bdb013caf5c4b1184d57a629586a10cb9579e32f80570d1201e42f48b4eaaf355e49f3800eaaf31f4c9249578abbf1a8c8c555d9809e576418084930ed213dc27084b32bbb3b547ea55d9923a013c3968721046a13dc27995af0dca1a8c3508133080a4324141956b06ee1f4c060924906a156ee5928a1715f509d6433827510c155deabb8b4b1672184456542a187660ebc150824c9fd724cc7f54eb3825e3aca087c10f025613dc27986dca0572c0459b8aed162e30dc81555b185ea29baaa8cb6117b62d7a6e3cb3315da371c56a553b80d230a2a98c103001d54665a08679165550feaf28036a1b750fc0df4c37ab622bb227dcce9024a3792027c04f186e13ec01990211b0e149448183fd09ee13cc47e89230d46436c32f54f9810e2f0a27dc04f29f254c427d890311fa554436685d52b96149487b44fba9f254c40278c37046a1da425b8d352a76008c01284f709f6197433195cb0f5237ec08793250d121a8434f800926fe228447e91cb2a321b5406e95b5972256d45499512ab6b337c5a78b3d15fe2b3c2d38ed8aa6353e40278c372a6213dc27095b5095e23f4a6d8922ab6b34d4aee865cab63102458b5531a9f23b04a9d955109ee1384ad886b2a9f3013c61b84930ed256d4a7c869f2a62547436688fcaaa70e6c54454f9809e30dc47e890307f6248a9bcc67916bd412e1c38326809f56ec02786a30cbe13dc27990da809f30dca7c95bb046a1da4aec86a10d3e577c3d48b9109ee13ec279804f0e16003c9bc84932096554a027c0370926579469a80372bca14945c885d52bce0aec158904b11760d7411b95e9004e0704007804b009e0d44a5d55e9826204d437284651239579eaf285252b8a1f4c12895ccabcb1f4415b87d6abbf53e4add95d90d4254ec27b84af006e1c0c42695c50fa60944ae685d4abb31974aa88d34ab7753e461b84930ed256ec3c984f709c25764aee95df006600c435588552bce003c5c885d500ce5792af3c4af09263ec40138b910baa01c4af2caa1209622e2aefcc3729f256ec3c984f709c25764aee95df0d6614acaf1d5cb0ba9577e61b94f92b7657643c984f709c2577425785d50d52577caf195e0a0972a545288dd196ea412c6e855e380da073401b800f060a0944aed800eabc301d401355df91421c2cae755dd896e34d401180250cc640849928f0b00124dfc45086051e021acc3ea803504c1576e0f581b4abb330dca7c95bb0f264c7425784f72b8d575e0e081b4abab0d7423651efa3de03841c98192aba700c442a94c8ab8f197429585d52aa2571cae4c03110a9570647c88f511c64c9a084c109001d56eea7c8c370f5213dca9d84af0e061754ab2806d00ea1d3cadd55b18e063b0445795a90d5600dca2187d30ece09447eb553b8e063b0425b8d35004a1f5c81093e726fd2e5ea8a8b96aa3300dc0f8835306b60e04a8754f989261da4a7c953b2a31546e0e68322a9f3124c3b494f8972f2e54a548b9711722a54528907d0e2a52e2a8cd51d2b6153e669a93498cba4cce5c894f729f14a863519332986f30dc27084f726924a84481886f121a546425790f6aa3312dc69a8023004a197433190210fa2)) (q (ReplayFast.packedGroup 6 0x41e42ec8073154222e45c9934b15cd55feb0d957eac4b0c0c413923124660a141e283451be957763cb95dca99f0f9c14283c4a89729943da535d8612512a932d4cf17f107264ec81c897c70c4493241c9809e1e5cb3286fd039258948cb935d17c5599e91883c6a6bb540c9ae41c98dfa0c3c8c9825f2cce149429587d30392009c42a81052a06558ab12d6692ab12f8e8cb95bf0a5a14945f19624acd314b424887d10b0256fab33d19304be06d429587d305762152b32c7970ed24a945c88b9306065994b3386ff0e021c8c0079669152a22ec45c835d29ee01b4193566996fe2e1c378954b14ca3c3c286892eaccf0e745c8804f0ed21cdc0e88ae729c2381c9a588b929ee41e4800534b970e2dfc5c6882f0de2552c54a8a9b18fa299453f8a5f1baa3a5c78787b7207a1d1c29ec1270a7a4d2ab32d6650dfe1c04aac5665809e1cdc0e981cb2c9f2fe432f865d020a593ab31c4c90921598632f865d020a1484013565f87ce06bc94c565d8db6117436e565b8dc213f436f5659871251da895c84522553a2ea818e8aacaf14ac42187d0ac6f1074b1b565583a65372a24c8b32892413a16ac95713720b52b29cdbd07960ad413150a1a142009ab28c1cb001d593e0138521001d59361c58a88ac9700dc0858664a9ab22aca6a5649a1ee55fab23d231060657f24f5c8ab13d559160858036ac6314b40075629a9ba0c0c1409630aa5b54b459455a38de21d22a96c3d5162954065c68c0396fe2b9c5c38b2915fe2c54a788c031c51478e15b82b323ad3c2e180957e97cf22cc6fa48d3990222e211ad5a31721013e027800b090e12245f388d3046a1972759c63f249d234e48188fd0cc640846bb83bb23c508d6a80952d009e121c244943f17ce08d42498769094a234c253878f2585234e243800b0926129c279878f0ed2198cb1489171e163acc09588d30dc9528635494a0a55f22b495756438b06214ab20caf10cf22bb2b1fc30307ca0e2cb1c5501809e121c244943f17ce54b43d3848909261da425395692a0258f6454963b8606229ab1cc3c50556119ab1bc2df08d53ace7598f0aaa5b1e845f3c04f090e2f9c32e533385ce0dec2324be7809e121c0058be72666198c810952ca03722c480d5629962a2e4cb1483d5165158d616f803692832bfc4a08ace97cf013c2518be6ac6722ec54a8a512a3d2f9e02784870cc604149998be712054cce0278487091250fc9995631a4620f12999c7690926129c252933285af0f9c12782d697472e8c1b1836715a558b62ba8583111950fe810810f287d37fe452865b1bfd39de1878e7697c758bc32d956317c60f3412b825d004e04d4007962d299d5896adf865b078e558c4519624ac5f198c1de87d6aac70c3cab1562d82be015ab15cf27006d58a65ba8b872c3e2e4a9e0c65d0cbe153c9e0562782160f32b12c00f2c470c4445356038afe160c3b355ab861e1c1ca8581f9006d4a6612981b4972f2e5c94c5051a0a2256aaced5ff166d558e12f83cca95352dc007404f89ee013a9a4c30307ca4ffa1a6c4b529b9013e11a804f069a43062ea806d00ea0c0c2579231004e56741e24f698652035c191434d809e08d4860892f13b2124c3b49563096e13cc270802326921e843d3878f1ed2003c8c995ab079e0f9470b9515069a1c545fa8a51155a29eca548ae516fa2e2c5c28b27105e391aad5c303078a06a4afe54a99a9623e456dcb690cf22cd21a6ce172a2a2dac5b98b6f15b62c745b694b911be20bc167834d2c053da649789d9060658740079193109e56ac01b8259078a0f3c1f29618972f4a945ca94a9172e22e43758a9518c63da2b10d1b7006d587e7838bbd1a954a665ca8b73168652e494c5349809e08d4860956313b224bc2498769001e464c9a4561d82161a8c330561b879e58669528b9316fe2e345738b29170e552c4179436aa17542c01b527f86060f9485e927eaac7013c11a90c1125e558aadfc7d12bca2152ab1c72d060612c491894dd078a36f4ace8764a1830c0c2a78d3524621cb41e28dbd29ba04343b282532a89013e860804f1206100c87b854f079e23f44858907046a558c3c787a72c2d558eadf8c8ca183013c3c7804f0f42430277fc0351dfd430686084f70baa558cb0955c791462324b0a828d0649558e86084af009e13dc2ea8075004e01b427095632b8e58644558efd2b9d58660078f011f61558e027878f2ac558260fe8352aac7013c3d090c1095e013c31b85d5046a01d401395630716309c48b911f08ce228c1438322aac7013c86086370baa01b403a9609249e1e9c27987692192230cab194fea183013cb04878f0f421da4860849325872dd45c98b7f171a2cf45b486e91df64b0a860c04f2c121e3c3d387a109ee08d43b484931a6a12dc8608b75162a2e4c5bf8b8d15fe1ba43f78efb05ea57cc7e78992a1830094456830106f2430488f92a71dca0c8ab0bcb1516fe2e345738b29142e2bfab0ac8a311920c9ab09d5cb28fe361cb08c0332a4d583e90383229b7f57940878dbeac1b2e4c86fcb1516fe2e345738b2921be2bfab05c8ad1be958263cd804eac0f38a482089a8ac0b0c041bc9543114e06ac544560394f6218a9bcd37916655806a8c8b4cabff2e2c33c8b62a6f34de45be55fd86520c8c1c880769bf7198c8108dfaabf7027c01b55f99df6) (ReplayFast.packedGroup 6 0xc3c73b83cb02b2041475396c2add307245ba96e917215bae5c98b752dd62e42b77d6c3006e003c12e8be2addb0c3c1e556eb8ea63c444788aab2dd3329c3d290309f5b05847d656e7856a0f1a99ec2df108a4cf2b72c28f24595a9e3b4846b08ce1b3c0c6835d003222fcb538502adc73a9c4228f42adc34f7c20e846aadbf002403b56dd870e073411b56db9b12588a14fc29f0a7d5b6624c84faadaf200c0279697242a2204b4156d582ee0182b69c8b306f65b4696a8851001d4b5618592d4ad9f14b48798f22ad9b0c2420d96cba7be4f0ab64c2e32d915a162d09684ad930e1c1fb891908cd5ac640396b0ad8f0fb40e6830306455b1600796c38e16595cb618036a8770034384943aad872114ae256c1923231c2791c7090a5a12446ba8f22ad7f070412a8292ad7b0e4c0c6846ead771c242968a2ead732c2c4d48b1eab13562458056b78a4a464ab5ad3630a4a1f5ab59c1050cc94d8e1819363004d5ac61f682e304ae073414956aba3ea1b044a6855f14225aaab57c10d06222fe464583cd0d56097401b4f3b8e160c3c79d4d6d803e253450a8bc10b1e35b2b56d03f09395aae5e0858f02de1b12a90c2552a415aa6384852d2cc55a9e6038da4aa4759b403a952286fb22cc1be56a5860648c49e156a3900a1494b50c59f2d3f12bc2ac54ed8cbe49e4a2585d9299253b2b4ec44124620c0c20393c280cf019c007569b8abe1d12b4cc59f0ab15a5e87b8902ad2b211416f841d267a11aab49ca9d14922a5452881770c3e4ad4364854127755a460dc87130b9e37940918d4ead0b20140279684ad1b168c31488b3195e028c9e8968d10ee1b6ab47c58f0d9139ae1b98301116613342648fd310a239aa525c70914955a3645994e90c06133426480a12b8a003ab45c54b0e295a26013818b2cb55a1e12b8026ad0b2014b41529f953e24fc54a8c7d07ba4a7c47a56838a4a1562b40c6350ba536963b484931b4a013a860c6350ba6129486052df85024b7aa51c635294559d6341913311e9586e24d87f90e29579e0ba86c8a13f243484f55d98ace4542956ca5118fa4ab2a51d4a30ba5343e48c818d1a1d56464868904aa1f053c095818ea9c3168c31486daa82b02849fac4c9001d40ae7e983549d2f0094a0a4ab5a7ea3b94a9541f786da0dbc55a41c983ee1ca40e4879f03ee3a5c8158d1b29c13a5e0fb87291d2e072637e880903924d2c39b4e978f3e3a5aa25c06d0bb13a5e3cb8b8d16fe2e1c4178b29172207dc394876915ce0b3ca258c031d2e1f6c38f8c8710c62f9cb368a7d169e576459e4e978f2e2e345bf882f16522b9c167944b162a1bc45c881f70ed2240c1e790f70a6e23f449186b720f23a5c54d8a9f14fe297c49f90d5291236d4a34855f0b1a10345e6544b8f2e2e345948b9103ee1ca43b481c90fb6321c40e872b10c659b4a6e8a7d167a01bc6538d8f159d4d2e807828d10121bf40e590f70a4a4dfa815c30106e60fec191872b12053a5e3b48e96a00f1434a258a949d2f22ec1ae961b00aa2c5c9d98b1895a32be4568946915d5083e351865e83ef1e7c8038b9326962c544718797171a2e445bf876915ce083c37e8be7169e3a5c4168837106a07dc1ae837306ee22ec5948acf152a2a7c1ea82cf0c2e31f449f88f3219e10ec94787f5081a25620fbc6fd17ce2d3c1808ae70e52430caa081f70fa61f440e981cb23be4ddc29280312cea0d44013950f159e01e4b369025167a2a4c66f865f0d12427274bc6fd17ce2d3c5738b1511c62e345bf87690c963a5c1ae837306ee22ec5948acf152a2a6c5498a9f07aa0b3ca1b861714fe297c66f893f219e10ec51588670fea41ac63e840b081a41bc4d48d3f129a1a144ab8f99216630f274bc6fd17ce2d3c18087290ed2430cb34954103a6072c9bf800f0a4a009cb36806902062cf47e793b30c1e2a4c66f95e6841f2b9c5c98b1511c62e345bf8769170e552c417943706022ca41b9820f18fa3a5c1e7902b0649083e4178a5b041e539a815c6f111c629943da850d2b95083e53d8a952be2083c54650078f3e4d2c58a8aff05ea1da43cb8b9120562e4c4718b8d16fe2b9ca7083671176401c54a8415082631f48379591106a255c839922516d241e459e967f8d061a0469f559196fe077c1b38b1505ea1da445d8a9317a20cf454d8a5f152a31f48038413082a2e346488e7f0e961bcc25c959129f22d3aac8c079171a2c54b3e8b6920e6249403d8acf07125642b3ec69f0c521802b3dc07d178550de1ea9436ab231ca431895910c0a228c8614bab8c7a2eaab3cc6ff0e025492b3bc1d10dfa431439b56758dfa59a4aa081f703960d44b39c093001d59ae3058b9517562a82aa0c3010e6e0c9c45086ff0e025502861c72b2185564637e87372b22074c0e5852b26fd5666037832aab231bf4b3487372b7e481c0e9852528ed45be379874495bf56441b38ae10fbe2b7a0fbd16f2cd607dcacc56718c1213ac301534da69a2b3ab37cde1001d59b603a85d8ac4b0524b12566b835a45bab32c95b21ff1bd487f504583ba4112b12c1410179586e18088b31bea1bfc38087232a8251b2394c729009d4d2e0e4934b2bbb202c8808105060648c475c83caaaff107401b534b8f2e072439587290e3e1da4aee8e070f3e58940118551172224bc181839d269649fcabf534ba54a))) (q (q (ReplayFast.packedGroup 6 0xc0c1f293491d562b3c967861f06e22a5454d8ca714a231f452f8da52012512c7c186b30af6160ca4887531e2238fc55388f10cfa0f7aa48d6cf183a003a4c5c0f70d1207245ba8b7f0dd22e443b48b3d29ee19e46d38a95153a294463e8a491b4a383c3618b871b4e2a745248a9319be2f4454d8a5f152a318c18183e51d56262c082810d1d4e3c8cb62498b86060f9475584330d124d746de8aff080e10741b381df006e0cfc354813d13162d3a860c235039203dc5c886a10d4624642d1803705be10748609490a9f70b7c3ed8f11108a53eaa48d4f70d421a8c01b841d16ea2dfc374876906060f94b1c96a729220dccae1c4b9298b2a6c52f8d50846b07245738b9301ee1a245ba8b7f0dd22e4442c876916525ba48188a4715562a5454d8a5114be36948048235269b2da4a62934d17562b3a9a6c61f152e05dc33e867f269a1b1aa62c6890dd22cf4a7b961b0cf247d4360934d929a28442c785632d3508d65c88b7520622a4c66f8a9516522e4cb4086a10d4600dc34f8b4f15ce1a245c88769167a53dc7e7909d0bca12fc9a69685246208d29a6cb750dd22944b0d87531e224a5c4eb804317ad08d6181968504ba0f2c9b1865b020a5b8a07bc0f71a3608d2439c90f120a11bc0c38cac846b1e94ae18b69046a16ec9a68b1517263bec07b81c916ea2dfc3748b910ed22b9c54c8acf259e187c1b88a9514a236948048f830bb201d492796a3184e21ca927cb69172631f48388a6517223c445c394c5154e23c433e894f13ee09bc24e87bd08ee0e8c4eb48739d4e21ca54cc63d249d2a2e5738b75151601b41b985d715fe188c17a8a99169d570e11a80f71232484211ad34d162a2e4c77d81c917221da459e823516d219e4ae14235a69a2c545c98efb01ee072432587a50469220601381cd29b108d648c8b3d16ea2dfc3748b910ed22b9cb2d85a3031a1b6c4408acf0c520dc45a78fcf117e2a5454d8a93153a294463189d714be337cb0d900905f6261c11a913b0932017cb3dd4711a7d261e37489d705f60bf4528961b0d0634fc503968d124a3c1c4c3555b967a2d3c7e7955aab87369c54a8c7d2bf21e94ad2cb69167a1da45c88da7152a31f48388b7516fe1ba4528961b07ae34fc4fe88f11536297c6318a930c322b9cb4895a5093251c40ed82fb20d632fc894856d0b4e130aa38cf9928e22492a84d1c315fd541625c8cbea9472014b5b534d873a2e4c07b843303922dd45bf86e917221da41f2934d26922b3cb7887531e222e1c3d294a315ce2da41b892cf0c3e2a9c54a8d0514a231f413b95051c1e151c33f83dea69b03dc1f2839d172610cc0e48b7516fe1ba45c88769167a5bc47888b87269a2a5445c93b30c3a2d3c56794851b4e2da29a6ca5118fa586c38b8e0f1a9609dc34183de932307540d581a92d692206305861d269903de0e48b7516fe03dca8495c3079e2ca45c88769213e43dc200840316d220649c8804f240e220432f85d92896174c992805900e6549c18e800f0c162b3c09c9367032e22e41b7817715362a7454f8a5f12fa24fc05c8443087a0a6cad7835106aa075c4598cbf2cf62d3a440d50901ee43dc0e48b7f2b86206402788fd1102156428685372dae2e1ca94909f162a0f3c5948b910b872da43b48b3d1b4e2a7c49f8a9b14be2a54631861916ea1ba43d28ae706da09f4a4485c30cf63e7469f894f12da5a34ad281b91f32172c4eb82fd238e01844c88177097a10f4b47c40d17815a3624c85bf13ae0bf417d8924ab8703dc1f895088b871da46d38a9f127e2a745248a9b14be186442c87a515ce0db4a4485c32d1a05d41e986c92b8610f2b46cd3f129a255c508816f2d1d570e2068e78aa1303dca76c90110ee240a99bc9d910ee485a2e1c8390e8a15acb5540f7965207245ba8b9116fe2e4cb748aab0b860f3c6a58b87266e3bec77280f711e61f6c93c865d009e481ca7685d9289620b43e687cb00e60c840078acf036a0dbc0eb93cca5330c3c94c533797260f3c6a58b87266e0a449fe533797260f3c6a58b8724f22fe400796c310f3042c32f45c3add22aac5c98b290392170c58a92810fb63c4407b88738cba149432f9279009e53b443987cd0bb2512cae1876481ef07245ba8b9316525ba45558b1525021fec3fc8f1107aa352c4d48efb16fe2e4459e92970cf234fc43c8b688003000417d819b075a0ecc20680f690f3281c59e8b290dd21da432587a515ce40c41b68a9515362a4c52f8bd119be38a457f968d169e3f3c307914518920bf417d8519124a126425f89908b8707245ba8b7f0dd25ba45558a6717262ca45c887690c960e74b7887531e222e1cb7588f307b6049c181950910ee21e487c85c3167a197c32e810b0a1a154460a87bd004e20ec147832306520d7403988bb031e2a543708a5116d2498c33e93368b872e4c788875311e6049c59483db0ed2170aa84c1c92dd65ba45558b931e221d4c479812716520f6c5c3839d14ce2dd45bf86e917221da402795090cba174ca51850d0c162da460a87bd1a0a19f441d933783364cdaa84d6eb17260e743b4864b167a170e3408d3f1356281c3d28b8716ea1ba45c88ae72062170c54d8a5f2911170e5c98681170e3c443a98b750dd22e448189509152a12642df85c322fe34140ce824b0f6e1ef441c8514ade32fe493c800f04be) (ReplayFast.packedGroup 6 0x13242fb8dab001d4d360db9306a66f124c38e530787f60c8c195830507f6240c4078bcb10223ae496ec0692c62572a75cc1051d724d8a072c38707f6005c481904d17960c040378187026e0394743863129311986a5a8009021a4362116c4030ed254acada868924f2481c93c80232d2e100c1918329045a01a4096800f0cc21c2c3e481b4a3732f2c896c04f225a240a8b1c643071a01bc0c48ebaa25b485487b88fb0b3a5a0a826c903298601bc5e54f7d86023eec45992f11efa1aa43558cb6a06f4c1c1ba94e91b12123438681ab1c5d2ae6314869f1316197caf996a90a4a43dcb4b881117961d9408193b5065116f60e68026865f072407b87a90ed20cbc55c85bc9f0f107cabf4dd1a18e00da566d6a9001d2ae65b48b8d16ea2e4c3f78b7f0dd22e441c38ab9167a2a64567861f259e520454a81b714a231f46698dd1162a3bec838906f250e23cc33e83cf129e0c8c4fb920708e2127255cc6790c32369c9439481152a225477d81b718c617241f292dc8b7b2ca41978b6901ee2e340e48b7517262dfc3748b910f5208243b485bd159e187c0bb92cf06de520454a8a9b15262a7454f81b714a2297c66f897d127e369455c8b4f159a2cf47c388951892413410480bf2386473400a8aff128654ac4ab83cf058e110a7c3c7ef154e0f3c2ec952b00b25422566d2cf152a294463e81770fde0dbc54f893f236a2a4c66f8bd11536297c53f8c630dd2187ca4081b70412169c33c92cb2c3617246249163144201641e7869306564d3c1ba8afe95734b3c54a8a5118fa05dc3f7836f153e24fc8da8a9d149225f454d8a7f0dd2192c2ee8ab91f062cf255cc36f0c3e1fbc33c92cb2c36288469f894f24fa28e44a3869d002a522a2dec32f16d207245ba8b7f0dd22e4c07b8b8d17221ea43b4838d0b7a400445c9481152a06dc5288c6318fa36945d58b3d1f9e19e42e4916300b2509a2dec7690b7a2a546d385c395322cf22dec7ef16fe1ba45288c6318fa327c6d281b7276e2cf433c861922c623c41e7889517fe0caa197c0f703922e448dc876911722b343d4832f159e185c30e8b4f167a1a7c7c3432f81ee07245c891b90ed222e456688bb0c162e4c3d495f5167a53dc3078b4f1572262c52d832f1df6170c85e432f86ba2d3c6798aff0c162e345ba8b930fde2dfc3748769225a2aac5298dd1193e16f424c89b5033a0cbc17c8747197e24a481b512d831a4cdc0e686dd0b3a51da566c76911762ca448e955706de2b3457f8acf167a44b4948c60f169d46e65c981c916ea2dfc07b8b8d152a294464f81b70ed2374435b87ef0dd21ea432591b908660e1ca2b8c7d11e623c413b81270a8e4d3434251b9a9222d3c5c981c916ea2dfc07b8b8d152a294464f81b70dd2369454f893f153a25f45498cdf1536297c53f8c7d0d6e1fbc5c887a904121da4594891d25022b3458a8b3d1f9e183cb0d8c4923722b3c1b792cb2b4a3ebc2f2808100fa56ec94881bb26a956ee69f894d12ae284441b858d21b9569635b864b0d1256943df81652cb54b2e34192caab4b34fc4a68a39128a1a6400a9624a3730e3432180172b4a1a247d785e500f212e48dc80e2ab4b190c1c68235246553ee4a7819d133606faa48ca951573072407b869f17262dd45bf8b8d14a2327c0db86e90ed237443f787a9157210cc7c38387167a586c9a6945799a63bea9a6cc7d11e623c413b868307be5a3469f533791e60f3c1914ab9839203dc34f8b7517262e3463e87ef0f522ca448e9281159a2ae458a524f96be184c5a250c191665b427c3d01d1f0d28de0f594568d0f007c51b8686a03b12bcb404f878c6a262caf796810b8656ea791c25f0369399e38581b4959b18d4afa85d50ba601d427990c895732fe418186290b86197c11a8105246252d2545c13102660c924c5c8a31cce481a4c3cab9157626a456645c3839a070cb2742358b3a1b6a07bc7a5046a346c0e48b9101ee08d484f8b6915ce1a245ba8b7f0dd21da4594836d11762a5454d8a93153a2a7c5288a5f19be25f4524893f1b4a170c2dd85d929da3e0c2e98059079e2d3c800863d159e05dc8f38a2b203a1b1c05f80b9028e0a6c10b82110e321d1c81f85631f0e12722e1c1c916ea2dfc3748b9115ce2ca41b68769046a427c45d8a9514a2369459e8987162a5b5ca768b872a520f3c87b87e70b8620642cf850d0ab1261e99b82358f4a2e4c07b81c916ea2dfc3748b910ed22b9c11a8efb162a262c4c38b69218216ec54c8acf259e187c1b88a9515362a4c5288a5f17a236948048a8b1f06176492780752d463a9c7918c27004e003c1729520a1832da458a8efb17221da459e86791b4e569454a8c7d2bf1261e5ba8b7f0dd21da434f86a10d4624642d18b4f006e0b7ca7d90c1130e18d4372818d159e185c45f8a9514a23694b404987969e2dfc3258b3d29ee3f3c4c388bea1830dc41b38acf15fe063421095d4930f1ba454a8a9b15262a745288c7d13ae297c66f90092c364eec17e8987093223dc1ec8bd6931708d458a8b931df6072407b868916ea2dfc3748b9110b21da459496e920620f545238aab152a2a6c5498a9d2bf223cc5288a5f19be1fec6d2934d0d3e5a045a78b151df62dfc3258b3d29ee3f3c4c3423583922b9c5c980f7172208d48608b6913162da4219839d0d122dd45bf86e90ed2)) (q (ReplayFast.packedGroup 6 0xf441e989cd139629fc14c89e527e6383250bc7db15fe35cc50b53eb920e4faab7dc79d06f21c7c6fa56f986f255ac9774297852e2dfab74c2b9040d572601995c8adaf1ba45ba55418716583214bc0e50f360a5a357c7010d5d0a5e14b80e52dae18ecaa08821009e174ab37c82f170d5506b6b80e52a82013c25784a510560a44147844f001e0c1477e88c92459550607287238c76174a38fc7230e3e5502a7fc6370ba553565458468852f03943cd8296a5ef0c1497b4dc38dfa1cdcb3481cb2cdd359637e960a852f0a5c5c9435991560de4b744297852e2dd2178d53d15110a5e07287a71aca5b5c0728769052e0bc489094fe85e35b5c6b2829701ca22ac31785ff09721da41788b69167a2e1c6a88dc327390bc6b6b829701ca22ac31785ff2ce21da40518e6b29fd0a5e07288ab0c5e17fc26484cd131659c4a6a96f11dfa229c32e8297040654f43e587cf2c9a0d6415f82f12d130a1c1448328ab8f19046594d6581ca1e9cb6b96fb2df203943b496fd29fe190448b838b223e08d44519689184e0084ae38323050e119c2379365031a061403b952700163592b7ec0e52dae19043b488ad223e53fab7dc0e50f4e0394b7c96d72df65bc4b0656fb8c82245c1c5911f046a22844519689184e0c8c140828f050e1f4c3eb846708de0af42958185006d5be6b7c8b92adef5bdc5ba56f9962a2dd4b6b80e52def1ba44718b8d167a3f3c5a78b69298e1fbc33c932b11e20bd45558aff14a628741bc8c9f0b925bd60db80592a8526fe4e38e28936f26fc4db56f3834e003ab78c8ad2dd70de477e83012c0a229c91b87092a795ba67c692eeadc7002c05256d78f420392b68c60f166d33ae3078ceb22755b3e04196c586ca0cf2b5aca6314f14cae33c932a93830bd447183d5250210244e04dc1858e20dc6e056ab8afa14c2afdc5d92cda321c6498902959b0744abe49b1851a04bc0134297ace257ec566413b887610f414b813b13615a9eb4b85250fa15a2e2a3968a9c0b12647025691839a54aab46c0510cbd2f661408bd8acef1bcc37a892917863fec2f2565b914a1c8c1915657870e59da786c6f11e192a3e2958a8ea6fb0bd49be564f97c20a0c202563196de2c2458e93a515e558060a9815d01c54c9eaaf88f111ea4c9c3f783d5164557be1c395d583860caaaa3c3872a8d54be5bc8b6b16164de43f788e311e13ad6a728eb515f1548e09183dea87f0b84232535596262cec5a68afd0b4e0bd44ca534d8dfa595a8dcc679166544b60978404a0c3239c75a50379d4e595a805c3d511c631f44e29281075a1f6c8054eb585ea275a702c2fb2cf52a465498bd11536297c54a836703be0bd45484a098fd228226d5c749066a265256dcadb170929ce58e8b5d16862bcc5398ac2957353f4715958f29722b6c3f29281162e4e7458d4a7382ee470a533c18b0dc10cbe384852d287d08ce0868e0517c508b645183248393228c03794c281ef2d34b008b1913522c0a074c095001d03961978769039203dc3d48b7f045a2da407480e516ea2e345c387dd0dd22e441fd83871b56240c5678e430466187c9aa88b90646334c54a8dfb2a5229942868f0e8533297c53f883725620a644314661906e216c8308bc0829b095ca488bd9001d0396074822d16d207245ba8b7f0dd22e4419780f70f521da41fd838701ca2b3c30f89030fb64d3468240e9845a2da40e48b7f01ee0cbc3d482090ed22ca44919215171a2e1c4178b750fba2e44ada8b3d1b4e186454a8a9b153a49cc5288a7f14be547c3f3886310c236d45ed8499058e0b342c48199037e265c4ce899f13fa24944ab895303ce130c074816908221a4c044814c845b0cbc11685f792223322116c1c916ea2dfc07b8b8d17220cbc3d48769045a17dc5c38b29171a2dd45c886612d022a642498acf06de47e2330cb8d16fe2e1c4178b2916ea1ba45c8864b0cc22c54a948a732be61a7c3148a670a1a262c81b91ad1d6a544a539cb3d16ea2e345c387dd16fe1ba45c88b4f1f9e54bc9d9860f0936126454a8a9b152649cc53289d714be337c787819d05fa31247a6851494cf0e3432195f32372154487b4661967a390c5ba8b8d170e1f741f8830314ce2b3c1b78d6b036e1982533cb87171a2dd4321838d064646e40db8b4f0c1e49ca2fbc769009e5a0459e8b87105e2764b4b89032a5216742ac850d235a299c6ca8ca71b6a35749d984b90c1629cc5a7422d865e072407b8b91225a2f2c3ed8b2916ea2dfc3748b8d0f5217dca918acf167a0dbc6c78d6b152a06dc528822d1b4a2ae2addc13d02f50ffe76483feab6b240447e83f121ee155c2a895a5ab961762072c32f039203dc3d480e50bed55162ce850297d72fac480550986c610446ec54e98c3e1874597549184ae2f8aa2bc2b3035a081aa13c15f0d654ed65328c1aa37357cc34f85511316546c41245f7a42a248c8b191b884670e1c1198cd306460cac1838dfb060a01dcaa28f8284671f6c70b8769036e08cc2fb860b1a0936ae70b83fb225e0e1c00b89031c8636ac9aa90bd2a560c8c19583071bf60c14039800f263e34d42a8848b104a140c17096dd01a6081c15c8464a6ab1f6c0db81cd1a0a009c2ab966a9b57390c00b83870c62189c2fb90bd064637ec903931f1a6a122c28145f7839a070c01385550aae154428186630cba) (ReplayFast.packedGroup 6 0x34d4285570ba176197a1acc235119a5944b838c7b2e260d62b83c6fd10124d2c3994359959e2334b288c7b171a3f3ca638b69167a2d3c8f68b7520ca22b418088a70cba4c7c69a87c506b141965948177162a56bc57f8d5306c2020c4e489cf1396318c4be89e51ea202f489a843d27de4192b28c2352e0e5944b81c3912cf55946b8382352ca222b4b855651ae0e2334b28890b18f608d4b8157138c8e197498f9712ae072e34b968c0307225c0a601cb7f18061dcc5735703ae065ccab96cb1515fe0bd45bf8b870de23f3ca948b7521be1dac3ee89931fce124c323801721c95c1eb9b972d1156197cb83973b00a2413c6fa573b91565c628d2c4b923495cb6b9688ad2e6e08d41bc8301245e229c32f86ff2e0a003caa1805103a248dab96cb15119a594448595292e595ce647d8eaf21ed5cb65a78b7f159e2e1c5948fcf15fe1bc4b965737ae6e22ac32f865d2e0a5c1c1bc83012c0a550c45381c3091e1c32b83c8ab2e0d5cdeb9b88ad06f20c0432f865d114e5c14247870d03560c9ab9bc8cd2ca2385c48595292e6b2d3c58a8acf16523f3c57f972d85ea43d46a957198c5e180ab86c55110495056456862f0c0650542ff570b870a44b2b81c8a1208559ee455970aaca3309446650df96ea1dac6014c7b919a241c61248cd846a437c45588cd0c5631ec46a88db12260de4b8c48cd919a0e2cb2849bf937e2c52b28cb93119a0de458a838f07220d745bf89bf96522da456795af15fe2b9c4df9004919b437c77088cc9cf71cc473d8490a33f48bc0e88241047a0b6c10350df846a437c1c5919f122e5c328cfcb93169e2334b818b3d1df62c548cf9303915a4c0c5b48679171a531c5bf85a7159e5944b968b872a9659bc44d82fb1baa330c5558aad154a28745348d6f0f6a1edc02f853b08ea0914b3d56c583a254aa6acc5b31ab1594637e8df4a45f072c917519f846a233486f838b1df65c0c5bf8b1516d23f3c59e94c7171a2bfc33c82f52e5a1bf4b628acf2086228c93c9651155628748cf84931d2e1cc44059476aca3228cafc83cf045a0c8c0329650ad8b0bd4041973513925ccc57381df2d895cd633c8c6318fa275c6b790730de61bd402d8924ae6707449d597318e6a5cbe2539206ae075c0c86f532f922e4cba9a1c64726855cb65b4954b170e1bc4995572189e2224286fd0df17254a56322972ca1bf5c8411a90df06f20c0494a9714a1bf2c5411a88cd2e42437cb97960d0dfa0e3c9d586411146328ab97cfcf16fe3becb95caff170e54ec17a972aae3b1914b8e5295915a191494a572d87322372b90cb932e422dfab95c6f122195c96af291df0fad5c8658a8235119a2cf4b9286470722236c46e88a1115a24845b48b290cf23bec4d48aab2e42287440087312e53124ca585725ae4a0de4b93c3012e295c9659e8acf16d219e459489a9156224fc74a8afeae435c84b91c2f515fd5c865558fcf170e1bc44da57178722410a0cac13702a6065261bcc3715da2c5c55e8361165e2cac58b8aed157a4014b87c9c71aa523364668b92a1bf1904b8848cd919a08d4b8b8c7b2e2e2334455862b2e1e08d46678c6121bd5c5e4669717122e08d4320838b11b95c7e456837911ad5c5eb8b88cd0c8208d4b8f88ad25295c7eb8b88cd2e1e08d4b8f960d0cba197c69a94990c82005c74286d90a155c7eb8b88cd0c8208d4b8ec39111b9354e17a83611aa55c5e4668641046a5c5cb8dc8ad199d5c5eb8b970f2e330e3cb065717919a190411a88db11465c564d8865eae2734d4280848b0af2136ab87c8cd2e1e5c4648985a30db55c3e32088ccae1b190446e5065802a0f448325607956224fc74a48cd919a2dfc5c9838b2c0e2da2466c8cd16fd5c2e31988daa25b191c46d48cda25a2e4c46696f7162923365bf8b6917262334b81960786f20e3c59e960716295c1e31790bb0c05581e33c8b2915fe581c57348cd96d22dfc89688cc93635c1419283271dca26c2896c2351ce523365c997072e0608d4b8588db0c8e2334180865f114e5c14a3683252c0a0734896570b915a2332b84cb932e0f19e459e5703922a08d4623838b11ba197c32e97092e0e5c0ab84d705045a5c1e61385250aa2167c28e888711220ac442b5705809a04b403b5703845a034ca93815908d15bfe46d860b1c815bee1cc88da9c830bcc44e8bff97fe0c92466cb15052f2e4c77d8b2916ea2bfc7e789a90dd20bd4886423581ca0a5c11a8e41119a175432f85d3025a013c5e59612aa030de49774235852e039446182349b87028491b48c39a321e543ce87290ed259c4b4188c32a0220246e15683920234ac87b56718e5222b4b7d5091a122171a11acb7f01ca1e9c11a4a17921230921acd6832d2d08d6072829727d60d645c69701142e24243208901046a43daac2c28f274256141914359adfe039414b95c706b25be4b814359860203941bc88ad114e0d64b38865d0356123c17855c79212571ab7cd66f2e020c041bc88ad1c2e54a43b48b1516522dd45a78ae71f9e531c59e8b69170e43443ee81b71c8e5be41918a7d00b243dc5298a1d136a35bc493853705fa19ec24c8bd6a1a32e1c3ee8e4721a230b2b81c0e5052e4fac5c6570192163322b7fc0e5052e4fac90a91ed12122e34b788a17962a2da43b48b2915ce2dd450b96fd859e2bfcb0b8e2906be))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c36791a9006d586616f88450daa11bc61396851d25437e1ac86a121bd340e6818b14a1bf1e848784d03a1be58646818b7eac332424b4154d58f3a435a878c9130c82168c46e92232499340e1ac86a10d4643c437386f1170e340c6b292832c19340e3878d02a1e30d6459e8fcf169e482c34490f129aa22b41bc94e38c8228c2a6ad20b2e565834981c6fd25070e3c3ce9732a1e3244c3ca971d2e3e2b3c30896f8a1bf2dfc87893eb12124854a948e1712122e34ae390df1d125cd2878cb4f24165b5c878520b91c62e4a878cb3d0b4e482c87888ad16522e4c5ba8b8d07aa1dac3208ca32de25862878cb8d16522e4c5ba8aff07aa1fbc17a90f0a4172cf4489920b0f425c7a905c5a712262ca457f973505ea5c744eb87a3139238a45734297852e2e42832c67918c631f494192f8a05b129c9024ec583a248bc692c241047a0ab41034cefa3ea5b5436148c38dfa40b214bcb7f052e33bcb9b8b93052e33bc46186f10dd21b9c7628d2516113b1637886e72dee34961ac8f011dfe0e2c3cd922f170e5ccc6928f211d5a1acc613816102aa1192461c297122a419414b8cef1d8a1ba444c8b75169e0d64344891507161e5446e860b25d65cb45b4867911860f3c11680590b92250450c4ec58dd20e2c373835929c62cc440088cd0f2a1cc435984b102c2309c9054cef96fe2c54b808ec519de2e4c5a78b3d2dee238c9814cefae022e4c5a783591d8a1a24b7b8b3d0f36169c4718b69298e2bfcb7c867905ea5c5c9949091114233ba762cb15122a3b14832c7a1189d3b165a7970117261e8459e96a706b23bfc21886b30b0615d42bf891507161a246238e9111ba3b1444388a305ca5cb4305922120ca155c1e794d5004d5a9e59e89152e020e2c1ac816102be05546468469079e2d3c5c983590d121e8448a88dd0c165a9ab7ccaff136e2b3ab53d72d20cb238c2d388c315e226dc56048c38b4e19e4afc8aab144e59da14bcb7f162a0a5c37886e920ca2dd44619707170d41961ac8689167a2d3c5948b6917260d1e30686f50de61ba444983d50cf223d45558aaf143a289c52492f91ade3ebc360803b226e3d8214bcb7f052e2c52176c7dd2e810a5e59e82ed115a0d6477f8e35052e3c045c6906506f24abc6468201001206c40d683471dee01bc0638cb311b62484b3893952df141961ac8eff1c6a32340af8eff006e15ec74291af0cc50bb65a78b6905da2cf414b972320ca230cb8391e998062e32832c2ed06b22cf414b97231e022dd45c68b2915ce437c832839123d21f6cb5388a50e161c2454496fd80ca003a8f4c76b2df9419630685a720ca2b3a176cb3d052e5c8c176974316d10bb61c783591dfe230c0e8922f040e08e48f482ed06460a2c45290d6ae870d6459e8297171a18342d38e85159e41945ba5723852e0d6434497431d0a5832942c38f0f4e235a541c76b0fba20bc473860d0b4e37ac6bd84bf14fa2a0c52989b514921f9c38b82fd23ea471a929ca231b16354a6c1cc6318fa275c6c18e40852f0d649f58eff1c6a1a2414b8c8d02be00dc2ba8583172632349578301115a0de45a785a700f21e8446d860b0c8e17a49388a25034e31f410094a70442494a14bc6892e860e443d0864711b622845c982972e462d3c2d388e3136a26545558a19294e52c43ed928516e90a5e3878b690cf20a5aba1cb932956238c5678b4f0b4e2bfc4dbc2f5136e288aa53c8e32502529c47857418ed6391c52c8d96ae7f46b43f38514a8bb0e04a2e573d872a1e9c46e4d03806e2dd45c388011a055cee32085a3237600649264d0392261e842d18d029d2324541ca82e71d8a1acc0b08e90ae6f34648f68e16a47f22b491f572d872e191c8b05677959e288c57f4e858c8e005c3d38f410d66057c0aa8e84a47f1e9c91f56498aaa1692b02c64303061b7a75fc6430b463afaabcc8992ced310e3b78c4297af1dbc5eb5225a0de48928b5c61322d547be00b91eea7e30e749f854f1860259226e1c8ad2c091c861b68dc2861b0024186471f8e421c7a775c3f91dd52f761878bdca86f1dcca7854018b5250026b4c8b11ad1491e1f79246940724445014f898ede3e229ccc8592af146d63fd91b49cf71bfc73d522591c64892548c77515213ae675c8026a3df18f48f752cb8c3a4b2a78dc8e3286d38ae78d8e2aa43f0d8c9cc4dc38ef2487a186c30d1b8537063b58dc08e3f1bec38f42998ed60a62b1cc41d2c71597e1819652aadf0c3cb2f551daa3a174aa02c60f2add479e30991e6a67b0c0ca0253358f924cd2775c0211dd52f7612f8bdca1b30c0c86c41e18dea078236ac6d5267958fe20e963eac530094b14550b861e542a9b7c8b126dd5226378948899e70ddc67954818eee5202a00c8e128014e260069388a65b199c9964fc183fa3f027bec3771ef95b7617096dcac1322c4b0454cd860a53325e2c8af178935a63838d68988b22bc62252478602491aaecc45519913c963858f24a83314ecaec50af86e642ba5d8c8b117614fde1829418a6e722b49fb5219806a4dca8a8c53b22a147ae0a79218890f121c8f5530d87264c32b89d05d093d45ae206816f22d53f6e4048fdaaca31a4c9a6c16f0d85078641b81e10e8d31ee41a8bc0942f20ec0f294e6919b20049a64359919a594411a8c7b142e0d64b8388ab0c5e236c32e9223263e) (ReplayFast.packedGroup 6 0x20e441d895a987b1454a0c8c3ca9472da445b82971aca25044c893eb071e1e8c4568c610c163a1495285a71c2e2e4c33c932b1b0623c45228aab143a5bfc6b780592a86070c594912d159e55a40bb870d0d86123c3448665077246bc6464e859e222e4a72ac2f9125926464a08d65132254545b48b3d1d0a2dfc5948b75171a2e4c5c38ae72cde4e7472a8e46932326446b289411c2e22dc14b83f1299a528c5ba89d90fb62dfc5948b8d15fe2b9cb17d66f2e81528e4c888b7052e0fc41bc88ad1dd926464a08d65116e0a5c4c889211d0a29641818379115a48dc5448ce524e246bc96f928586420f2a742cb3d0b4e2da43068921250a22b46c48b7f16522dd45c68b93170e2bfc744876b2cde2b3c09486931b99362659e974716d126464a08d65116e0a5c18183f113223624a5189411aca264438688b7052e0fc4181838f29960c940e6965f2cc23a14b824991916e0a5c1f88941060626440868be3114e597c86c828111fe231c1914991916e0a5c1f889411aca0c0c4c894a3a9460414afe81d5051e2762a51c3032cbe0f2c012802125be591a4c8c8b7052e0fc418194cb039a5d6cb2f89d90aae1544085865d2ec6003a4a0c8b7052e25044c88dff86061c2c12f9765293a210c01b810b0796528c9184991916e0a5c181899111425d441198eff116e0a5c181899111425d44932823302c237fc4974233821a08ccbb38664932325046b288b7052e0c0cba997652c5e264408692652eaa5da4bb7975926ce36f2bb7d2332edb14944974ce18b4e3382b17c8b7052e2504bb283032ea60e3cb58899124ca5daca659233100a1494b17576b821a0c0cbb4976b06423aac9fe576b821a015c78a8bf8aed301940488056932322dc14b89412eca0c0cba98991001d5d96422825d293926462968941116e0a5c8108990a06f05dc5674991806e10bc81b80232d4925066b288b7052e0c0c4c888a10e121c2c8cb8b691242003c59e810d0c1a4a14b788ce517265d5433c89412eb208cc6de8eff1d5610babacc10d060648c418e852500ae3c5433249418b4e51b491980590a4a35bc3328a190d122502baad2df03aa0a345f1519787e25d54a48800e9323359445b82970606465c12f8991036a5d64b78820505720aec6655759916e0a5c18194cb07da0fbcbac8be0932322dc14b8d65232e097c0e181c713224d8c2a88c1d2eb33c049fe5197916e0a5c18197532eb25da48cb832306520e44b8283cb1b7a09749b3842ea32f48c41f685252eca003c0868c0d0cca465cadf5769916e0a5c181976903aa4b7c147828d2b360f12bb4c8b7052e0c0c0e69765001e043460693fd232e1accadf8eab2ecf14949184c0d981a20aabb2c52d2ec220ac2ab927920425d8e78b86b2aec314b46df575986060fc490a97590646231c453575986065d640ea828f2b364fe2bacc1cd2eab27644078eb8aea722b47cd97519df2003ab7dc8151ca5534e0118021104d438637e830303963c8a6b2c8b7052e0c0c6b297510f2a5becbac975529a61c04827810d2ea6438440b81d307da4d9ca569264aebf169c33c8dccaea70c0c5fc810d1e2a597c18e8056a9a75d74ba9800d0396307c01183ef020a4d8c6de8259085e00cc29894d2aea75d74ba9975aaebb00840e98c1eaeb748c401381052cbd5d56bac8d652ea21e5445b8297245e5d6cba986ff2eaa12c42cf81d124423c4caac5753902a5d4c398575b860648c4919832503a65c14b2f5759aea222dc14b974f102a1e541c8922f2ea61cc44509716aea7153cba956fb8f2a22dc14b830306f222b491795690dfe5becbaa81d103a61c9c00c9237235e413cb2f8bf924623c4cbabc59f0a095d569198e1d902a12c470e56fb8f2a0de491795690dfe22b4181975503a25bec91b57558f2a0de491796fd2ad55d466b288b7052e5d1418189212ea25d5452ccb7f16522e4c5c68b8715fe2b9caa5966f0ee650dc52c8d7aaeab0e3cba588a10f36235aba8c79b2e3d359645b829706061bf46b297510f2a5be4400912b0e66072cbaa96a5246241fc2178eab2ab15d562929753895654daba8c8b7052e0c0c37e974b1aca2bfcba696a5080e5d3cba8835d16d22dfc5948b8d159e2b9c04181df27de271c19f5751a4620c0c919832503a65c149b1802700d2437c331574f87225d22ba6c6fd101614946df574b8f3a0e3c9d55749860648c4919832503a601bc01357478cf22e4aba2d7432e8a2fee1f889d9190e207440f810526c6325c86c825917f610baba2d74307e20de4b38922f13b2321c08290d8ae8720244ec5737a1c2098ab9ac2cf15cd5cae20782c708815c8e456830906a545be25f916eae0f50a405e56fb8126413ab7cc7951185279e43189e708855bde2af874cadaf19ec0b986c2abcf579c4a656d5858e218ab59c6470f4e5beab25c52d2c955a9e3b586e90e8a3e9425f849cad0b47442625217920e485a896c7a12259564e29596b3206d437e296959298eb19043cd88dc8d9f0d6435186a10d9e1a2486f803718ea2dfa8d4c46f055e11a263ad701167a482c1c58917169e3f3c5c98b7515fe2e3437482f50fde1dac320973d13ae26544c9911f11ba2b9c5128a5b149e124c45088a318ea45f46a88d97193e2e1c56784b9105a06dc5258eeb2c2a0c8c5f0806504b6003a367c38b122e22b484a83011fa6)) (q (ReplayFast.packedGroup 6 0x534640086fd2255459e082865e8d9f1b3c58a4f7d831604da764c6fd04ae44043eb4941921225025f1c90927b12f7e52e8bdf0e61297639a828f0e612146428810b17f2558c0074851806200ccb25430d8216083a0c7c909120223f476483f517d2155460586e10db65874322818e852f0a5c5f183590d561aa417688ab10a218bc9fd91671c2e573c59e803716d25454410838b2222236c3b4804f14ba3df418684210032406400784c90a064c7ca6885a4ab9f5c04176516785da5a3414b4851852e2f8c1ac86ab0d520bb445591ed0c5e4fecb468b3d16d20e2c888885111b61da45c98efd1df619e48b38ef91512573c25c8de9971a2dd46f48d50ad1b0e2c770557f91e254be5c693238fde2dd28b3c8a5060e459c0074851806e10844289019001e3be438491678a5a5d846fd9043804600844154e7585761f625f1c2972d1a1aac354862f2afe459ca978be305da22ac9fd9043167a2da470b95152db600dc20e8a5d0ed2235446d8457072e39d4187932294bb4a945c68b930cf223c45bf8ae715fe2aacb378a5ca08718bc4558ee125ea410c3cd8e7511aa0c44086803708ae59eab46c2970c5e2f8c17688ab2a0217fc3018099099a1324b468037001e107412c830f228155fe14b82ed2df255fc4558da5001e0c0c77c56f98c5e22ac2ff84c92d5f3694aac56719b4a003aabfc6ab0d5255fcb575167a2ce0bb2a0cd41916fd5056103823ea22322ac317911097c70bb420d8be322ce0c241bf82971ffa0064b918851115655a40d8800f04023be4244848d055a0acc95283c5079a0f3c732846d122a2da459e862f282a140c34485871726111c33c8aaf14921b0430d8ace97c70a5c17688ab06fe3254051841b10a22f8c98d92d5006e003cb0fc5270cb9409e16e8e1d83e208fa176ce1d05da0a5c9f59671204e1e84455970316fe18bc46d835d137e2e4a70ec2ed0f420a5c31790271156485c46d96710606488c1c888a71c3a5bbc26684c92dce5404b6d8b930e1a1aac01b81ab2df20f3c918859f1f66124c5bf8ae7170e2dd43b7961eadf30c0cafe81052cf55b9e18188a71b4a003c08682330d564e9c01b8057063a59ea70ec391060618bc45586af0dfe540400786a90d56043401b967b24620c6c70e52f58e024bd2b3dd6e70795528e30185ff012a132482794a2ace30a5c31788ab05da1e846675661879e51f2ac5c891110e0ac41745285aece1f525f5c8ab0606229c5f58379061a4bbc0d5800f0dfe370c96f97052509409e176829711561e8c3178c609ceb003c0528e749b4b0c3c8134be391560e0c98d94a085db0bb45f1952f1b4a2da458a95af16fe2ca45c68aff15ce2b3cac58e28aae7142428385530b493696a978be305da0a5c4558633162a2dfc5948b8d15fe2b9cb0b8c0307225c5c714835f0ee60b3c0ef83cf1dfa236c5ba89c9139a1ba4528893b14be36943a482192d5212e40db95cf28f954be14b9421915618bc65152eb873259ea868d52f16f939c63ce838f1d892f8e14b88ab17c618bc7be830106f24bbc73888a7061a370c0d594209efb18bc7be4e7186f259c47384be3852e22ac317965085db0a5c31782ed17c6434452c82ed12420a5c45592eaa1a30bb44908cb285db0a5c3178be32e8a385c14b88ab21a2328c1765501ae16180a868d5732e8a2f8c14b88ab2cc22dfc5948b75171a2b9cb37876b21a206dca8056ef8a0e12249895661852e22acb28c38322214c6e1848425263555ce5f197451c2e0a5cab98beb05db2dd45bf8b29171a2bfc5738b872cde0bb2ac9c7dd1c8d55ce14b83990f4e59ea645c42f07892f8e14b88ab06063bf466b88a71df2465c00796af021a08cc64586ab28a600dc8b6825d17c648c41f68525181a1f52a51d2f5001d4bae3d388d49f1b3a2c01b4e91851a3a2a5f5c3091f1a0e147fe86a928a525065f588fc85ff5db45f44297969e0bfc1c588b7052e0c0c1f2832525d62454b1f8edf12823a4476d83cb2e5a5c1276dcedb25bd3a461f28edf1bfe3a440ea880702993a4648a87a3072a3a4446b92791142564c9fe865f100e0f9c08596eea5d72dfc4a082ff167a2da4306838b116e0a5c18183e5064a016476f81b725d619e46b78a1f17ea50665ba8c9f17194bae17f97011725459e4858ec892830bfc45b82971dbe0f940e581d322ce1e549758ff1122a2284b1f89412cbe5d6c08688150e6212ac007494183a6072c46696f910022504007976b006d459e59e82ff1a3222dc14b8edf03a60e2c18183e5064a459c5c992a500b22da430686791ade28745559572a2cf0f94181974d27861d9420f841d006e14ac3315043872e410a17fc2ff169d41fe0e894ca9acb28744da8c3d8b8e0be417b9166932312645364941895641fcb5242ff967a50646b2899127d6250432582ff16fe2e4c95285a71c2e2da43068c3d07222dd433c8f11265623c45558a53143a4be47a88d6f093200fc5738acf00be2f5a17fc99127d62504a0c8d65116e0a5c181839d06f20cb45b48b75254a385c3068e85172619e499588f11556287497c8d6f0932016401f8a89032e0bfaa0ccb3d16fe26449f5894129460e3c6b2864b16d230f695285a71c2e18345ba8e85172619e49958d8311e228945228aab155a28745348f5125f235bc24c803f16522e1c57f965105ee24b45058c3d182a) (ReplayFast.packedGroup 6 0x712bc4c7850df62972767c3931d9d48760e5921caf0f321c4ec47bb82ee0d848e147b98f721eea0b6c16d1e715e162c48c2184de30848a854ebaa2a294463e88f129d54ebeb4b90f7275d06ce0d988a6af07151c2a086c0af03132c248577f8f524882bbecb8b16fa2dcc4179088aef7115c22e9254aef31e4c11c5777841236babbac82f17b6218c1389350a99349e432e865f0a4a03fc75394c8aee722741d7577186ee0d52bb7c41118015db617181cd04815dae5bb8e0f16d55da6643802712060a343994c0f877a303c48157679aba301c9dd5765871a4eaa3dcc8930f715d8e55b88bca97b52f45c557618aa2240a844c7dd211222e2bacc06d2e9937ce0c08df28fcb2e0c5b887e5171d5d562658500aea707cc3b0574d860653741f6828107955d162458ef0ae771c14453570fae1e4952875d0eb2ae55cde1858c08a8533564a14572394a6327ab87c19302621752b85c8df105e395ab7fc7791a755be631d8ca2ad5f5c3c74a5559871e5b1aa11cbf3138e40129b7c307182d4836426920ca06b22a481a528583ea0e0c9888e48a4cb242446a4d1f9462122c6814ccda8462a22627c84d0fb121265878f4515f11b661c88a808da70e3c94245ef9516064a1dfc18f077e556438287070e0617bc08581612d5d1b2e48a8c4e8bdf1b2c2f7818f2ab21c1c38283bf24ca1aa485c8037084a4dba365c18f2dfe1e24b7c45ef831e5bfc3c488a9188e1b2cb7f818f0f1255643818707114a0efc45490b9021a5c4401a88491dfe59ec2f78761196e5c2a2f7c5f90bde015c18e88da819b1bec45484d10c5e5bbc30288db019a0062365c18f2dfe1e241df89130d961b4c95046cb831e22a41df96ff0f121b2c48986a10db25c8c01b8ccd0556347ab91c18f21725562932ceff24c95c462179502adff063c3c7818f077e5be4b7f857f09a21acab7fc18f2ab21c0c3838705077e5bfc01a9265a4ca003ab7fd6ff196e2f8c3b056ffadfe00dc3b0800f2e170acc66656ffac860adc666800eadf3063c45483bf2ab21b2c38187070e0a190446d800f125e3e9c911850aadc31e244548c46ad5f00c400783112a0534be69780368da7212416f8d1f1d261b4cb70564b84fe098ab23c57f0b061d72b12c78f031d573e2969020aab358f40c75503ae6e0f32365c6cb0da22352a80c2b3056e1d7aa48c7052ab1036606c8018a7472e345738e4716e94cbe12b88070fa54c2e1cb8a809eff305c0c74d698afa15e46b44dc996523dfc57348799a0632dc609875e877f4c2c43c83bf031d2f8e15e8852877f22a445383bf0cbd21e66e48bf9031e1e2445490b910f200cc01a88471a1521e60c7878911522f8c6978879006d2f8e5fc818f0f1222a432e865f02162f8c6815095899e4e6a6e4c18f212a3724b0f932e9b93063c5fc90b9031e22a46e4878f2712132cacf53898ec61d7415d8852a65f063c454959e9b932fe40c7885124f2003c6e48f3aa61742540c7529589964e22942c8db09da08fa84acbf921713e7e5c68b750fba2e1a681c76324921d725f5c00f0996129c5254be38916003a518c57d0af21d724bcc7a707324c2a367c9130f464a521acc02527f9063e14b823311561a7c315818f122e3e7c84a9500831f0a5c119869f06b222ac31589eb031e4e8c18188a7091a328c5f596af14b108ce14b82331a06245c1c58c750d9d08ce14b823312f25cb43d0973b0d424cba4bcc2970466245c320973d06063b7c1f2838b2c7e507463a846f064a4b7c0c69705079508ce14b864104661e8487886a12e211b668b695cf085d08ce14b86d912f228c41198a59121225061f8890084670a5c4a08be304664a14918882b00425244b2352858a4a5874497916d085e307415a800f0e121f62119c3032a061c2c384800f021a08cc35086a3006e45b415a92852cf52f8e37e974d2a0620349b1825d0f9258742174a3192f21b6418182971462592c1f8923114b22bfc292892f17c61f6c5bf8b8d16522dd457386e92e8220b479d800f24f23be498b92a097c7149449796b7065e003a518c9790db20a5c5f18a3114b1580637887b6ab371dcc6bd4a31ae9a5a924bcc6d906060a5c32095c7115a0de451888db0ed25bc4a8a8b9316fe2e345948b7515ce2e1cb378e47255a29ea36cc303052e19043d38ca32ca20e3c45088dd2e96242457f8b3d0db2101cb00959b17262dfc5a78fcf171a2ca45ba8b87159e1dacb378361255a020c30889791392289452d8a7b2cee2fcc19f91d122de57c417c81d70582300411f80112c49566ea81959b057a0abc15c82b504721f640e685251055566e186842eaa07540cacd842f2db71a8c9fe46d986060a5c3208ca311425d2c3d3838f11ba2424b2886b72df21b64a8a92a516fe2d3c5c68b2916ea2e1c3b5966f255a296c53d8db510c212e4260858721961404555849314a63c0a36cc2970606190465188a12e961e9c59e96a52db600942ce852527fa57a4adf8689006e1b642ab93170a0220b425c8b7f169e3f3c5c68b75159e1ba43b586111bd55be632087a7071e23744848b92ac03190400b83992c0210bc01a86d98c821e9c00b92950732493436c9254a2fb169c8be56db8d462142b28c8ad2ca133361888cccad1b57a401b564b860636f41e28105021a4b7cafe53179146228498b5647851e591aae7c2af111d))) (q (q (ReplayFast.packedGroup 6 0x22f48a2829515261be437b8bd106720cec0f480871a8d5e6e4919682aed31aa445784d1271154765c886fb0e525a0c49186b70d3e1a843519152a8f72c643078b16a2a754a43448b3d15fe56bc5c38b29162a53dc7e78b4f006e0d8caab82f524a6451414a8a9515262a7c6318bd1127e44d419d80870112454a5fdcbfb1c09516e8f98868a2a722ec54f893f1526337c5e88a9b14fe2a5463186f90dee5ecc496898912b605ec4189153256e5f3a394d47b12461b34a2d951d096a51fc39481052ed138165c68b9316ea5f74bed979b0d3e2dd4bef8b91170e2cf457f95af16522c54a7b8b4f06c63812befcb752fbe2e42498c9311dad5f7ebed979b0d461a8434f8b870d122bfc594950d29ee3f3c5a79557092649cc54981b719be56acb3b8fd107e2276403290d92172003c32d9780af375f84bef8b75170e2e443ee86eb2a521a2459e8aff16522da4a868b1529ee369c24d849924e62a545498a9d153e2f44524893f23ea5e6abf0c92312815f7e5ba97dd8eee2e42bedd7db17265446ada945b09265442bedcb932fb3248cada57d7a4e62e42beac36115955f4e4038ab311115f460e98732af9f183cbe78d3f2f960be449257cfa26e43742a4854b28095f163c390d6876b050c1da43358c1e0d8c9478334af3f1f7c3f3979f1e050cd63b8860f17522a4c66f8bd11536297c54a8c7d06c6261c19a57bb8fd61fb44a7567f95a60dc455d56078b1a21828a9d27d1c7221824c3c7f522a50cd663e92970c1e169c4a7898714da226c25f8334aa13432c706499194a21ddc78189912f994dee59a860f168d0a7e3788747097e13042d38a171bb20a7c44b937b08224a2214fca6513ae29b44d78a0b053d339e4eb8ce7067149d63a28c592aad261e2d3860f228a1bcc37a97cb0056542207bcc372956171c50c8a1d17a22aac07b928111e2261c93a8ae8abff124c66154e98f2235c29c7c2f50dd64ca297ed6071351452e37d87810eb94246a748abd0c322b02830cb0f16122c4cac79286971741bcb3f922486830bd473f916f1ab25ecc49281e50826021c1a04b6d96da2c1a5bbc8372f752db6589958f22762c246ae8a9518fa29443b695c1161e048c8a54b0d835a07fa57bd30d15bf069c1034447a9fa2e542238b0d0b4e2e2c57b8b7915f233f4aff8b6317021bc417a97cf265242443ed97c515bd2bde5ca8b8b0b4e2c34a7e906116da4e3c57b8b7705ea367454a92fd0dce275a9c7cb9524b22aac65388bd1b3a4e3c1ae836706d22b749aa8ac4a0c32d7c5b09061152a2e9a5c5cb8b16f95daea8a8b9b126d2db633c88590b4e54545cd88b918d22a5454d8a9314a2318c63e8cdf22764964bb588f921362bdc5b6812312960a6464f849b04ee2562be7c2f5117a451454a8a930dee1be463e8bd119be4634478907112960f5c3f597caaf9b1bac3bb91f0af97253c69f892d2f66021c85857c996be35745ae57c78e0e2a22be2c4931d6b074439c4447965e111c59d4cfd9c2e2e045cd8eb519f927e645c8a9b14be2bb450b89f8a67344e499c57c383a25ce4a9557c18502098abd6c1d1071a0c8a84dc4c121355dd645c8a9b14fe20bc2d386f11526337c52f8c4922de2f6c4a581e5180a2f0484e89992f5a1f74bba9272a0c32d7c378906093db27b44ce57bf859a1f8c43157bd90c6218489b91f2af77079495856b58fba239c41982471af65ad460d577186025dc252acf5114aa1f9abb8c0972ee1381645e8a9518c62a7c49f913511ce294454986eb24e647e43f3914522e63812bdcc49905fa471abdbc7e32f6b0b2c43157b392ae249404391d0af1b124c27d509b8d2240ea830cb41160e2bc42d390609ddf3bbc5c4978d16dd3bbe777909b15c54c060059300af4b4d4419c4b0d96022c1c5898b0d161e5e9463f9258a60313249c947e5971e2e0c46f86f10b4e19e45b887e5273a4cac55582f905ee289c6b2894b12b62f0c9805355802e3b1297ec5a720ca2c1c5b092fd15e12e2ea7e8b8517161bc49aa8ba6af63238c17a9128af5f0d8c58e514b8dd2586c33c8c9f250e09dc47183de9bab2d7c5bc8b7d24b22dda0e7c1cf183d0cd68ad83350e91252e349914a888f2cd446f8b33166e2e7c5d387df105e2a5454d8c7d14ca29fc52f8dd5088e3c34431886122de19f433f82730aba252a5d0c36317415eb63498935178227ecb898c5d0d7209d47ce537d86c6230454d8a9314be2f448b7937ca8cf4c7ca334dd9897e13046ec8c050bd10eae1e8843b04d20eaabd5d1f3129a0f4421d57a987a225329f2c6fb27c95e9e381879124195e965878d9d16155e8e9408b00af43309c2334eb5961e239c75a49f9905e2cc445c87dd24e62a5454d8a5114fe297c6a4886317b65a9c138820b13f20b42bcfc4990ef2471c931576f870e0b6c0f99778986f2c0461b8b3aa6ab4d54549496b8b4e4ecc5498cdf0bd2021c0448a2320762f044ad896b14020184262903f19d137662d9889d06c65dbc6ec579da0ee2a4c5d3579b94a20d8c17a8409230a275c19c9173238e4b0488e579993fa2a4c66f8a9514ca17a42f68d59098a092441885650f715d4e3c99752af2f21f415587d2af2b11ac0688466af274f3c45d5791802e08ea16cc78b01c907ae16c87a503d6070411c578f8702005c813578d8ef62b82bc5ccb710f213843b341c58f3e) (ReplayFast.packedGroup 6 0x5c18389271a1a0c94aa38b93079e0f9477d8a5503e600dc2c884cf0a121414321863d0c62124c5b48b3d296219e449e4a5597262e443c99181047e2e3416082db0fde1ddc72c8037105a4ef250fcb93171a1fbc7fa8c9e924f02440c08e8685870b0c205906c84671bec82c405596522e34039805915ce2e1c4938b1500aa08cc5ba86d9260a300a02acb69169e2ca45c68b3d15ce2e4402a877d06da19dc675492796d22d3c5948b8d00e62cf402c8ae7124e2e44491877d06da33ac33c89411725249e03994c716d23f3c5a78b29171a2cf402c8ae7170e0efc5ad8f470cce239452c8b750dd61f743bc85c9124e295450c8a1f18c6126466f89c317ea2914851871723ea3fbc8e34a59ae9e1b643cd9717260a12c452c88a1103a1cc2119c07316d22d3c59e86eb0db22dfc1198f4715050156a948b15298e2da47e78b4f16522e3459e8ae7170e2e44491877d06da01546748ceb273219ecb418b7524e65ee4be6551183a251b4b9951a58c1e2a545498a9d18c6337c5248e3328e61b0424991a4a9b706dcb9286e70e3138267048d04946b01d451a544f87163cd2a15d4290e620ac42788886a8535c84398527f8b522d6a93ac90911f948a61cc9168a2cb0e3c8b4818e9db7227417c82f70bd6252c5e14d4d91523532607caff16522b3c1b0817701061adc2ee93eb171a303c76d8b151aa6494c4e789cb0d221a4c4be89e5017a5cac9f7942a9db74fac5c68acf02ee0fc41df95b512063b6c680838f11a22b9c2ea93ef00b227944bd80b89a030c0c192923300ea340276dc3bf07e2240c2ab8722981f4fac20395af060648f464b83f1077e0414bc395b5181e240c32e8bcb050a3bfc4128edb0aae0c8c46885d2a1a71adc2ee8b5b1e8e19a46e64c8b96521adc2ee83bf167a3f3c5ad8f4718bf199c6e64bd9920221ac4814a03a04200da4c8c5af22c925ae5ec943a8e531bec75b43ff95ce2dfc378966f192108365c98b8d053e0ffc1068afe87ff1974612865f0e52182c2e985d50a9e1294b0993c1009a536c869828f299e1144919420d853e309432f865d0e520ffc5c38b7516d21ddc3ee922924e62a5454d8a9d14a229fc4be951f0926174c2ec8059041a49f47c1863d169e2b3c34983690106470c05d86bd211221a44198217285508365ba9229152a2944a8f8493170e1ddc14f8c250cbe197439483ff0b763e0c93a820c8e53248c31a96810baa361c2a784a52c2604b40268033006a2fa48698c0f19150a7e5c88b8d0e520a7c4b58a03172525ae5c989910e520a7c4b5877d0ee21da45bf8ae70df60e1cb99496b95fe0fec3448b8716d22cf4a7b8da71536297c4b5927f01ca2dfc3788c910e8e5dd457381d7169e317c35586a905b600da93fcb69167a369c5498cdf29ee0fec34486fb0f0a5da477f8fcf169e590c2f296770972240c1c4875d190e01bc116496b970e20b4b37883110662dfc8088b4f12d6240c08b8c869c9b3f3c4a58b4e980b04fc09e833a93232e4c394868913223dcc5bf966f0ee22e1c3788aff174e2a6c5498a9d14be337c4be87450e8e30141b48d4995322b3a602caff170e2dfc378966f19221dc47c28b7f15fe39fc5a78b9d096645bc260863d0bb23014567967700b250a405d49918e520a7c37d83fb2bf6240c2568fa728fe321c397947d020a572a394cb9117260a7c6a48991171a2dd439484331736385c5bf8aff170e2da459e94f72cde32443ee8da718b65dd49399089152a2a6c2c48a5114fe0a64a8f8863093209c41688e4d09851ca65c685bb17361a245bf8aff170e2dd43949275acde2da45ba8b4f20022e9cbce8a9515362a4c26084bf14a229fc52f8cdf2a3e4ac473f96a7180a27cc6ac85e89a9317dc14f43ff92220ffa4c8c29f1a922e3470292750d521aac3448aff170e2dd45b48b3d29ee00dc9398da7036e2a5454e8a511492547c3f3849309320fecbb78ae712062dd45c39273037a06e40db87dd167a2da47219649289e2b3cb6b8d3f129e471c7cc8991007249fca94544f89a218c47e183890a06030c19552758d122e5445c8a9319be2e5457f8b8716ea3f3c5a792732cee06dc85e9529162a0bd4be64d499a922e328a9c24b0f7935266a48e058eee2dd26a4c73b053e1a2457f8b8716ea0834394c72906d22fee3138ace8e5347e42498f82841b2bfc80088b9152a29446a484930bb208341b48073159d083602c8b4f1526337c8008a9514a2352481f8b69153a2924bc1897d17a249cc3ee8aff0b761274106807313e62c5456780832f3108360db8aff2692334c5679677070e020c79980bb0bc20834573429f97222e345fd872917260a7c3b88b7e853f5e6c35186a10d3e1adc3258b7f15fe2e1c5948b4f0de259bc93a955720f22a5454d8a9322a62cf4a7b8a7f14be2f4466f839d2f7e0a7a5fdcb910e522e345c98b9b1c2e2fec34f8e0516ea1a245bf8aff165253dc5a78d5d2cde49d41b18a93279a2f4466f8dd89c0b54445fdd7d915fe2e6c5fd85dd1c2e1a245bf8b3d170e2ca45ba8b692a1a53dc6ce966f18b6422424d849915362a742c48a7f1492130cbdf91f5289d2fee5ca8b7f167a2e1c5b49775169d1ca65c68b931c0a2fec3948b909a8f15743da4729aa3a1bec394877d2f361a7c35086a30e7654a459e8aff2b5e2e1c5948b1529ee2d3c01b836305ea)) (q (ReplayFast.packedGroup 6 0x35f42498b3d17222d3c3078dbf19d1372e2cb859d006e1084a1f4d7d802e032c2b98a990f4e1da403c90590a0517f654c95c10ae61e9c072876900f217f259fc091153257042b987a701ca1e943cf8769019601e41c980171d7642bc0b2818d01572cfc59d8b9516622ce459b8b2d16a223849434091953257042b987a701ca1e943cf8769019601e41c98017012249540558165031a03041838b951a1a2da459f8b2b16722cb48d08d7d11712cfe5ca8b69167e2d5c5a593c90d16372c8d04b3f91722a545498c7d19be4e649de8e63169a2cfc47087ef2469398e45c8a9d14922a4c66f8a9518c645648d084b916b22d4497c8e630d9117f65ca8b3d17222d3c7a388b91afa4272048c5730f4e1da406580790726005c04881811d7601bc2fe90598972290e59e8b9122b22d3a4fccb9516562ce45998b3713f22cba2fec15d287e01643d3876900f217f4a9e84a30a06161c2ce85550a9a4da45218f3787f6240a521cb95148517f60ae943f02be1e9c3cf87a50ed201e44938a59172a17f42818587263e4da4521cb69148622e454a8a9318c6337c70e8b2b23422cb270ecdbf23de1722521cb3916ae2d2c8d08a43265917f60ae80791a6a4da43b489270bf936fe2d485a7167d29662ce86dc924f070c18283fb296917f65ca891b167a2da45c884691b4e0f3c1f289268ae757040658393002e15cc0198099012e06048cf92d10bfa003498a45fd81960e4c2b981811d7601bc02c92d10132570404b8017233e00cc926815702ba54f482c8d250a0e0c640e68321097249bc24580270b3a15549b483c72e4a240c70b94fd1e8e2bfc59e8b69169e18342d38ce12b62563a2b9d5c101960e4c00b8e1d1d760d3c79b906d030e328c52c8037099a131c2b985fd0a16002418380931a1a349410381b7039a08fc01382e7095e36fa52cc0cb1e6e57041c9801705b64c3411f81c303e2296404a93f49c3b57040658393002e01cc032806f018233e4a9e90590a0e131c264803701560b6c70e4cf9801a070c9178cf9006e17f42669312a0b354f42518c27004e0b8482c55c181960e4c00b87931c9e5474ae08037099e3cdc284850700e60194a9e8577094e5bbc65e8cb9015557063c98393002e393c065809102ba06040078ebb099601bc28485070aa650fe613943f004d032e063893d019554760f982db047d54461108762a97b133ca4cc5910a095066abd84b11bbd4ef65aa8b6323422d229cccb5316ba46845a1534396fa2dcc5c78b3b169a2d9c5ac8d5d234b199c34591a4924f2a545498c7d19be0c5c5a68b6723422d6218bcb512b81032e00b8393018e41b4318863d0c86191c065831706560f3c1fd83e5124d41b6566879f233d249e5cd8b4f167a2da45c893b3152a31f45c986792bf10c5e1c98647018e18f431880cb124e06dc0e883171b7e42bc8364927914a51b468681b703a236fa065c0cb018e0e4c00b82e70f4a4d6498681a703a2416461383f9062e167c6c2800f0e1a249c7538b97a7a2222a18bc1c303a206dc318863d018e191c5cb800f062e128c9a18dbe862f070c5cb800f0c62031c00b83fb215e02ac0ae8df304620c5ca3c5343802e1e942cf83170a092e5e0e881b70c6218f406386430c8e0e4c00b8307012634346df87a50b3e0c5c5cb4dbf97362d3c59e8b9127662a54528941917252e5e0e181d10a0a124c69a84a30aae003c1838d0d172e0b9c445823f0576081a5cbcb9b169e2cf45b48b91172e31746df91ef96a2199c5ac506d8c6252640e680c70196309c09b8026a0b33fd411f84650696081a7fac03500620b6c11f8cb708c93cde1c980171d76142428381870aa633ee613946b004d0c5e1c98017062e025426684c90132003c541ccfb006d0c5e1a78393002e0c5c11f930d034e2a0c52c8e2d012607c401b84c70bf92966103803500622962541c3070602081c01880aa862f12e403c839305ce0b6c18b845b08c60caca4695ef26864b4475d81b71506182c18383010606003c24584c710aa3c7c72ccb8716ea33f65c8927319f90c5e03c834f0726005c6b88a83060e0c041828d2501560c5c0ae818108d12a0e173976517362e445a79159167a4ffc22c92d08bfb003c05585f5838607b411e434f8726005c45088a3045a0c9caa381c3069e08fc16d845b08b23a2406d8ebb0c6224f42fa8037116a024c00784c728f117d6318809711690d3e1c988a3064e070c11683e52a8e34344508017044217f49a180db1d760d3c32185f503e61d643ad9479001e249c218803708da164448d85050aae3cda2fec39311460c9c11081c3036e08b41fc83f707ca551c68688a12756005c0c6818108ba3a242fe80e123de182c318893d150607c445a4a839fae228401b8591150614142c08be11d2653f45c88b69167a52f433c976a9507124c69a855726fe22445cd8b968bfb005c06585fd03e61d6c01b85910a1117f61a78207006a0aec74995730bfa296626d800b015517d61c980172686036c75d85f5069e22d23f2cb3915f62dec5a587e516c924f61c980170f26393c49e8a59001e228445184cb28f2551a52cc393002e1e4c727893d001e1c14265875d0ec60aec0fa8a590726005c1819479184e0cac0e68221004e061c06d846502ba10c252cc393002e1e4c727893d14ab5cec007493d8db20e4c3c9951116ea) (ReplayFast.packedGroup 6 0x1e9413242bf96d22e6c15f88b9152a11546318e1d1e91118e32186310d6618f4323801701ca09941e1d4670cb9099600b859f0a0a08d6251800e815702441c9801701c234442998ecf00b201cc0328165030208d41328463062e16441e1857301560a5c07285528ae7118c0488ecf0302005c1c987932a3a00da055c0ab0aa7493428395730aa65db401340ab8f3e1e943d380aa8787024400b839301c201941328ecf0302118c18b8591046a059403980591a22003c245865d07861e9c2b943c381223b3c00b839301c20194688853300e608d4132846303020c5c2c8800f0996122c32e91eb006e431c16d84b9249a349411f919f039a0c8418c8cb724920acc01383c30aaa1f5470b94fd1e8e2d3c5b48aff167a169c30695b1162916469fa860088c7099404894130b22099429984630bc60b84013851d0cb9178e2c88091002e34441c980e100e60a5c07280650a6608fc98681a7001e07440e684c72dde51e401345918a66005c3c984cf0a12164401384f3839a0b849864463806a024476781810726005c27987a72ca23a24bbd8463299a5052279c23501223b3c0b2801707260384032807300b234442b984f3015616f68cf904f06025d92279c393002e0b9c2cc823f261a14240d384c7001d02ae5ca8b6917360afc27980aa8ae72e543b4879f0f4a02ac5b482bf09e722e454a8a9308aa318c66f8e1d16562cb42f19472857f2e5459c8b5716964f2470e868b1435099604880170726038403980591a2209947a0857f0aea1da43c987a701ca140c24982be88ab2a5454e8c63149238743618b5116750afe5c88b3d16d2186493f8ce884cb02447678181002e0e4c07080651a221acc18b93f5002e0e4c0488ecf03020c5c68880e100ca14cc13282be862f070c51b8036857f005c1c980912dfa0382132c6b3001a00dc72290c7294a181445586b101ca3494a3c85bc846b02447678181002e0e4c070806500e614cc68883fb124e003c11a82650196009c0e682e1261a53c43c987a709e6039435842658992131c3594235802e0e4c04880e100ca01cc2998927001e0fec76781811a2208d426584c7006e0b6c86382bf04ca4d6415c8d06857f0a5c9c880e5039a3492132c091002e0e4c070806500e614cc493800f1d9e06042638037218e0b6c26484cb07f634441328cb708aa10746fe8979046e3ea40db8b75172a33f45c3426581223b3c00b839301c201940398533124e003c0c084c7006e431c16d848d0992132c1fd9795121622d41328319114d099600b83930122038403280730a66249c00784c91a223b3c0c084c7006e0b6c1fd979512162e548f58c970996431c246848b097210cc98694b5046e1da43cf82f305760acc3ec9529170e2e345ba89f91b7e5f347f38b7a846b005c1c9809101c201940398533124e003c1fd8d110c02032c01381cd2dba52d485e88a505c253649868793040e0acc11a87a50526005c10382bb056600d49ca96491b520164219930d0ed21e7c3d38b95170e27e46348dbf19d24f22065c4a30a0e140c3d285912c92240a048c393002e032cae085730f4e03940488a99012a026c04c853304ca0fec493800f099217f44c593931a1a0c8c45080c1039a08c4013846509460afc18b85028bfb032cae085730f4e03940488a990a66099404a8927001e13241fd80990136005c27980370d620b6c48896bc89e700d42ba82070a065b74251802684cb099427982bf8122026404a95c10ae61e9c07280cb0a66044404d8393002e17f416d82b9046e5b740e18027001e128c29184c9057e12422fec037086213341f283030796095c12f8027001e128c76544f384ca032c2b987a72b8202443cf8a990132025407287a50ed20e4c00b88210bfa003c59f81c3092613cc2708d35146e00dc70b8b3d17224e0c42785850d4a2da46d38a9514a253ac5a8907c8bfb032c2998091013657042b987a701ca005c00684c9057e0c5c28184a3184e009c0e696dd295a081a299c39300de061c75d431789e612442a685710a650afe04884c90132026cae085730f4e039406580171142229424493010a0615d465b96dd0d621674b2c42658ae61e9cae0809101361e7c54c8099012a03943d2876901960e4c00b85fd167e003426485030b0e33d401180250b3a16442a68111006e124416d88a10e124c045e4951504ca1a2415f8ebb08ca0f3c190823703ae2e1418b8aab1b2a329c6be8b831b4e55445b14b8397122dec5ed8b829afb2ccc59b970b16692e165c78b3b16ce2e1430c977c857f2294373876902ca0304a368325036e089c1e782bf105a35f45288c7d0e2e0c5c5b94d7d948a29ec430959d0d8a2d8a67ac0cb072633d475d818719f533d61c9806f018250fa59fd207001e070c51b8037099a140c2c88c27064517f604880990136025454c95c10ae61e943cf87690726005c2fe818d0182061c59f803719f6128c00781c3146d2cfe2498035167e003425182072dba009a59fc00f2bde0f9496145fd81222a642b9879f09261e9cae0809901ca1e943b480cb0726005c75d805900de50fc251953d032e070c51b8037167a2e449c185fd12362da423486191b4e0f94674906119ea2a4c44c85a90b562aac5ac8b5528e241ca2fec6a514b10246ae085730f4e03943b483930122025c54c8b3f00b201bc06085fd1b96)))) (q (q (q (ReplayFast.packedGroup 6 0x199c59d45918d4a504a279c6f913ad13ae454879111ad118e87e807321ee12bc2ed44558e061e449424453adea172a223cb1513822ca21c9ca310a610b6e7eb8e7484cb2cf47e785ca846b1bec65e8bb10846304a08ac4cb094e1412086c027190e394a055cb39279236fc2e440918726005c04885e3021a1e4ca8e8e4f022a009c05582e723024c3411a80370302036c032826509965bca11ac59f297a211c2ab888a815704340558065127902ae2f18115004e04341c980170f26393c11a91ff021a0e4c00b87931c9e003c0558017021a1e4c31e86431bbe519c15fc7052f0108de2518504822b04343c984f2821b178c05586310c7a190c32380910726005c08683fb057e111c3cf84f709d6045467d802700ca034c0e696dd124e50fca9596e8822b0fec1c981151a1a57bc183800f2ec2154a08ac3fb0c160e4c03280d3124e003c08a82db218e119415c82bd056a107411b81b71cb21c249ca411580ca249c00780d301ca0fec305839308aa081c23186ad0b22334c1918237022a22940b184531ead16460198855004a06dc1188465083e39645e585232811118e0328927001e034c01283fb072600dc088851b0aa63da4118846308c9154e452849088c70fec18c8431209a597a22acf0b0462089c2328c6b0846228464e8036888f04341fd85e3015618c431e864701220e4c00b855305c20b6c013846300ca249c00784471b0a11542c88f69044252ec21183508b230c0418c8d2488c70fec0488393002e343474395ef060e06042314553821a0afc2f180ab0c8e182c1c98017047e4c340db81d10aa642bc68683c3114a0aec15993950ae72e345c397d716e9154e2f1930d039a009c0e18393002e08fc08683fb0156019406996f31fea15cc22a444787f61554481431789225bf215fc3fb07260b9c439410d8156191c318863d0c86182c0488393002e0afc02c906d1d0e059418b83070aa604341739359088e0c92299cb75069f1db45bf410d9726005c1c982bf00b241b405586471736190c18b8307012218f41a78b3d17222da402b8da70cf2043454a8efb18fa55fa1a7c01707260afc02c906d0156191c5cd86430122182c31e86311d0e05945b4834f11722a745248532862f02441c982bf00b23a1c0b2801720da02ac31e86470c62190c30583170aa71da43d280e516d20d3c45c8a9d149214cc59d8b4d16b2199c676453396a23d1c361434f96d22e2459c8b57171e2dc45a587ef27921a2c7fb8e82862f02441c982bf00b23a1c0c085e319f6005c18b81c3069e08fc16d846388aa003a22cc6e91a0911562518455006d0d3e0488393057e016474381810bc633ec00b800f09460d3c65b8455898e52621a7c00f0156191c321809107260afc02c8e87069e0c5c110844702ca178c67d801720da18f4318860b18e6119c1e1891b052a0aec77f82650b3e222c24587db100a19743f292a51e8e4d0c5a888f115562abc6538a490d865f22223c2bf00b20c5c11081b7069e02441c98e870bc633ec00b906d015618f432386310c86182c21983cf07ca112422e8c7307860aec7498b9b167a2e445a788b9152a318c63e90d116da482c50f8b74862f02441c98e870656116498642bf81220e4c00b82bf02ca036c03283170f3e467c9178301285e003a18bc091002e0e4c15f816501b60194055863d0c8e18c4321860b062e12e429985e307260b9c3d2935904ca4c3400696f2862f0afc05586310c7a190c323860b0726111c0eb831705ce4d6218bcb9b167a2e445a78b690b4e22e454a8a9318c6337c2e486bb20750afe05586310c7a190c323860b0726005c18b84b9057e41b429982e726b2075c223c44716962d1422a8b42888f2e442238b31166611563b68d5d18b232fa223c5a7088e169c22a8b751aba2dfa22aca9518c617245ba876d26f1111e45c8a951536318c52f85c916ea32fc9bc42bf81560c5c27284df09d612e4318863d0c86191c3058393002e0194069846308aa154c0e18321001e131c01b8573047e0b9c15f864b12362e445a7846902c2107c2119279088d15ce1108573040d154e323863d0c860e4c00b823d261a075c1738b9b167a2e445b48da716fe2a6c52f8cbf16e911560e8922f0e6a361400743178726005c2fe8065062e1e7c2de4317815617f406980650bc6164418b80350c6218f432186470c160e4c00b84550aa608fc1e1930d034e0c84132891b1ab517f62f18591062e00d405586310c7a190c323860b01220e4c00b906d1d0e11542a9834f078631cc18084490649178e048839300de061c743459181220e4c00b85910f3e467c180842324be4eaa2c8c091002e0e4c0c080db006202ac318863d0c86191c30584550aa64c341e183210ae7108c6f9455385ce14ce5cd8b3d17222d3c5b48da70b4e2a5463197470b910f0e1c9801715ee08fa18bc0ab0c6218f432186470c160e4c00b831700ca00dc8368cfb05b60f0c22ac7a501ca0afa1e1c6b3047e49241e1859f1116155c28243c387860afa18bc0ab0c8e115418b80e5006e118e04880170726036c16d8ff506424c3218bc0ab0c6218f432186470c160c5c3cf87a5057d0c5e00b8393062e02ac318863d0c86191c305809104ca0afc6e8919e84cb0e4c00b976d04ca009a22ac01707260c5c05586310c7a190c323860b01a641b467d8463057e) (ReplayFast.packedGroup 6 0x421c82250e984fe08ea869c5a30f4a1422868c2e70f4a397283ec78d23a941d649697ba922b18ec48a50738c821e848764ef38b3a3bca836c5a30a0541863c28760a0b3008412b9394a09f20349b050398b621bdc4eb4ff79fee236281bc38f19f93fde46d87a312413fd62ff86050d561aa485d803700a659ea56fc63f002e3a241cc970f006600c4926888526b22b7c1204fe78c5213443004fc1995a01d48814cf98c62005c1c68099012a33e40074fb3aae615dc2844f6986c63ee27a4c30127553c2e45785f902be340a77bd6471a06057ca524db780be172261bccfd06f230da2f7c391060236dc7fe81530bdd3b2e2688da1207215dc9c44ea1a73e3cf2749c8a90df63dbc73ad3870ec5398e452923129ba1d941e5967b0f8e3a8272fcfc31fc2026460c4e59914622841c393aa9c8b228c03a92129c3f2bfc5a78b3d159e2ca458a861124a537f645196669be749347a086da98eb22ac45486410f36168c48990f118ea00d41c59223288216042844dd39dc2488c7d94dd186ce0dc457f8acf1b970c04b2c4dbf9ba6369a6d4c05900e636162e48b3c9a9b245c320973c9903320445d4d25895a1762655c3872d8d322e197953698d331f463188e10b5245ec47885c704f6048c2a48933003e25bc4fd8061000600fc894849e8f132384001803d2802428c2b3c5670a2d1b1631b85d4818f2e145b488eb19fa0e441c78379170a1e244548c47018e1a2436285dd1e8e26c4181963d296e52424d8caff162a0bd44d846c5818e1a244758cfd071e0de46348ded169d031e67e9223018e03dc3c488a9188e34946a68b2916ea2d3c0bb86c5148a31f44d48e0f162a32ac5c346c599161b126a6ccfd07222b3a692ccfd07222b3c3c488a9188e2ca430a8cfd06f2031c07b8789115205dc3618aff148a31f45238a270c2a23ac5118f33112a12e44788fa11d0933f65c2907519fa349483a862f1a9935f61e997a89a9b1b646a68b930f1222a462380c71afa2d3c5948b15135231f44e487891152311c6a68a8519fa35f43448b29159e2c546a9972715fd35f667e8a8520ea2e141df8d258c5e3d1a67ed07519fa18bc5a74d23962a34861df8b5a9a0f3e8442093750fa133f636c8b8516d21e244548c4716521e244548c47170a353483a860b150a33f457f80c71a9a41d43058b931a0e40dc3614d11a77e00da683c30120ea2a1407b87890c16031c5238a45143a31f44d48b75167a2c547078d6f170e0164381884123fa4cbcaa192852b6533f65c98b6916522b3cbaf8b3c999f16bc8694c9d96362bc45608d53160d26c6ad78b6916522bfc5c98b4f159e2c54774942286270c4c00740c7993a0de454280c68be33cb45c940c7993a0de46a683010f1222a46678b8501ee311c2de85f1018e4a14a018cb500a242e2063c5bd077e0c041bc88a9199e370c0638357191a26c40fe8159085926c645485bd077e0c041bc8357191a07f471a865e8be32e1464e83791a9a16f41df83010f1222a466780f7188e26c465a8cfd19ea17c43558fc106ad33f63c48b85193a22a41bc83011a9a16f41df8c472e293336544804b199933d618083791dfe38d49578c8d03f60bc40058ef6996b500c32f86630be215eca134afdac822bf264ec8a9170a32741c78d4d16d22e4c33c96f91679327661b8cb50f1222a42ea85d3062601b40078705193933b603694a8996b18ec61b4c9d890a348a635cb3d0cce2d6a61bcc3718d218bc65a4c698f1230dcb818019170a03dc4548c4718d231ac2de938317262ca459e8acf0c3605dc64e89a911e22c547428cab8e0658f264ecaaf14921b24645c5871b4131ae63487891152311c61b9703077e31ac5c98b1516522bfc97e8ace98d75c246344c37986e1b645674c37986e0efc90b8b850b7a1e244548c4716563d1c6348b29169e02b4a558dcd15fd30de9f587891152311c07b8b851f9e1b646348c37159d31a65c28b68986f30dca558b7517262ca457f8b151df619e474a82f52252278a62ccb410b4e2cba5fdcaeb24862bf25c2c7891152244c8e04b8387960f140ac916c96db101c1e295ae96572fec6df8b2a86270c14a5b40f78f1222a418981cb1f562db48a5886b11aa19044548b6d22961e24189922f06f21bec0e58fab10d6387c4098c1f0fb60e441ae8735188e28d407b4b6d9706244c5b64b838df61e2418981cb0e6a22a426f88d496db0c4c0e58fab10261f6c3c4922f07220de41ae86fb183e22a4623886b202228d437d873501ef52ac2498b9316522da457f8b3d169e3f3c5678c8b2b5e19e407b43138df61e245c1800b170a47ec1898b8310d62db25c2cb8311521e245c24c13967a529c58a4bfb9b7e397a5c2c4a70996377c5c24abf957e2d046cc8b1886271bec5c188a90f1235c4b8f8b8511ae121468e8313182d2c9e593866f162d2e3e7e68f44970b1bec690914a97071bec9b7800e96f70c1c07d954e96db1bec3c48e6e96a31e8c63041938d42165c36d414f8266053c0c94b3f8f4e22ac3128c60965b12346bb4af7aa36009a51bc0830c2a468250fca4b1aea5aea50dcb5b270643a24fcc7f1254525e60e98026927b494c57f492783ea311248ac915195521ce23984c2909f30b443192c104e2082c86d47e596d21ab630f8bfb200117f69e48b388bc72cc45a9866716b916f65a88b5916ce)) (q (ReplayFast.packedGroup 6 0x22bc5a78b2921a61e3401a842f020e185c56784cf1d7d041e75387db1146434c57f8363172622f454a8c7d250257a458a8b5b27062a9c47883cf0cde0f1c59e812d2709027e48c890d110a21f416e82e310821c0c8cb8027013e3a8c01b409f85c621043819197293e2d6c01390d315fe2ca41b1878d013e41f43af84b9115e1f445a7854f0b5e041c90d915b002e439a083c60b0c1e438a04fc2e310821c0c8cb949f16b6009c16e82c121a62bfc594836317261e340eb81ef0456271c3e88b150a9e148c00781070622485c3ae809f0c16142a04fc00f117a2a54631921b2116027c30180570c4201648ff521b89722d3c2d7850b0c86439c8ad52178eb614128ffd1791679465e171878d10821c0c011919700661f448ff822b21d64dc42438504a42719bc59e51ffa1d641f28cbc2dd0582434c57f8b2906c62e4c01b9197162a271c0eb93bea32f0b7401b8ec10046210438187d126ea484a72dd0d315fe1e344208b911cb60b0417382e305ba2ca41b191d5004e465c01b842f0b36221c3ed880317263a8458a91ff0dc215fc909d07d0452088491951ff831250d4a878dbca32f396c17188410f1a475401390d315fe2e441738b2906c60b04381919720fa1d7c45190eb02fe1f443ed880310fe2e4c7508b150dc247fc1e78eaaa3ff1b94b0e860b27062a9a8eac8050b42221a8cbd0d31cb60b9c16e82e30f1a210438182290442465c40187d30fa2221c4828fd70a9a2fa28cbcb9105822bfc594836303ae21045c989c7162a465c753887f02fe0fbc9018eab0dc1465e42087030fa2221c2a69232938f3cf44e38b8e9cb71e344208e5aa1d74dc49ba50d3916207d43c68fa8a1532cf43378b5aa0ff168c370502d899e3c722a1c5431c193ea638190a896172c2c58f8af51aa62b12731cb310eee2cda6e7c27f05d5373630b8dce9b232d3c5b49001234135de1bb8ffc99f3190c00b90d298bf01d486441ff834e07fa604c4c919f12ffe4948fdd08e6172a59fc38d002e1e7c0e89765245e3b148168d1c965b005c7dd809b1b22055498c49418c261b0a468c79f19891f1e1c5891711b9123630b88bc8853217422142ef8c5649920d9c38b18cd01960d9873b0baa01d4214802500da43f42d282ef001e0194191951b051e006447f924d165a2aa2032c73b0baa01b403a8429004a1694177800f24460194926848d1192229a177d0fd001a53340e384db00320c8c28488cf120106ce2ea8075085201b402a80350196003ca6681c706460e2c17787c711fe0a4c46381b28f8f1cec40891e88853009c8fd8902819712942e94065894a1cec02a838b071e488c28388cf1f5247a202ac3f106062504484890b120e019400487c70e762ffc065805500da10a419291db06f2488c46788d1004a175cbac810721d6113e01a842e80ab2ffc032800900aa113cb82806923de2cfa5ffc7c70e7601940048941120e242c484805506060fc483f801918122ffcb3d8dbd167e202437e8cd72ad235dc462842f0e6200cc8754bff97fe0192604c30300ca00244558cd7167e2ffe0809786967f0c0c1f883cb167e597a3e3c3030f8e22ac4538bff0df62dfa5ffc7c711560c0c03288a7001201541f88429089e5c141e58b3f2cbe1c0c5bf4b3f850a2762227c06500120c0c1f891db004a4eba214c0cb00ca22ac39289411216242418183f100da113c3128b3f0852370c96f842f079600d4028925a8f8f1f1c5a74bf986f20c92497c37915fd1f1e4a089090e4a3d1c032805506060fc48ea8b6916b62b3c2d781770c2a1f1c59e86671b9a1b0c57f8a4706f228745ff47c780da0c9446885d48e4b01940058009077e2fe4497944b232e3e9a065c06500120c0c1f88c97009a58a48ed40659282241c485890900aa0c0c1f889d900ca1c948ea80cb064a01dcb828e43079659ec6de87c72ad20efc2178eab02ba302446288a6981330245a78f47165652ac5b48aff167a2d6c62f8ace981322ac30140cb92821c9403283bf13b2241c485830307e20e3c1bc88c7019657f401180211cc6229a065c30307e20a3c96f81d5247a0f2c5c180cb001a06ac0ac80231c8610bc3ec80350a5d1c9639289d9103e20241f8830300ca250402a97052cbe4bdc4638c088e4b0fc418189d912820c947e888c70e4a229a032c9d912820fc40328c87103a01d46808fd111a247f639785da80cb019431d894113b2241c8e0882523f7155c2e951c19796338603a85d480cb27643ed8941120e0c0c1f880251022207caac8d0123aa0de446388a70dce42e45ba8aff171a2b9cb178b7e80ab0fc4480830307e20e44191921b077e0c940378065019606a402a88ab001e229c37f911125bd032e18183f1238101564848b6907220fc490d83bf16b62cf43338303064a0194037805906463d1c5a794c700aa53340e696b3001e009c4628ce1002e12e4065405592162424483830307e20e44192806f00aa47be5e589d8a3d7005c96451d592162ca28e0d3e12479467e31284d10f1e37b48a5cf412ae518ce643872b2b3117be3f78e8289df5c0c31985ef013613bc30050f1af06171a876c63521d9421e417959a950f2394543504586ce2a4c5e881df1e8a104c20a82f519be30fcb328a908e8f2a4c5e881df06ce2a6c52f87750e8e226c19e8339028e1bcc3a5906b1276020c0438bc3124a) (ReplayFast.packedGroup 6 0x1a402c8703241a2024488890f14620fec14183870fb60c141818319001e5154983900b0eba1d8c01987c10922124c70c8465058208acab9860b0bc629f45ba882d17222e343bb88628bc728742f185fd0b9e2ce22f1cca7143a22e473185cf0b96178c2d48b558eee2d5270cc1611c310c46381920d17960fec1c3832b064a57bc1818307001e5154805876302fa08841884573922228c41fd8283070e15cc3818bcb241a3cf419295ef215e0c0c183800f201605f409b80ff1d713cf61418a310ae624441c38f3d06020c649838eb8a0171c0c01b8d1f22153cf65f785738ae6243c1fd8283070e363479e8f598df64eaa79ed72f1bbd3ae67a38b911d0f2b3c57f8b4f167a0da404190989b1b390cac288248ae70a0c518881d101e15542ab89110c92243c1fd83870a02132c9038323036e55dc2b94a3191521e4472d4283870e0a0c24685570aa2512c51883fb0646070c6c64e5b921631da518c283091a155ca258ddf070e28c40f781c30e0e06d46c888210f86174c3c9823d1c4b13b43b04d918f1a0b9c11c4d8d857e003a683cfd3287128c60078283091a155c2a882be891b0e1c79a8c2715ed0a0e1828307001e12941838305114a003c2468a310f260a0c6ef882105ce228c1838305114a003c1c38c2709965e043ae8d1f10d6341a518c7930506228c1838305114a003c1c38d1b094a377c6c68825051e28c26c6c8a5091928c641282e1047207cc26597810eba28c44294d0788de054cbd04c5391e22e4a141c283060a228c0368703001e12942659781138f1f043ae448d8aa25e02141c7030506271c451920d091a4eb429449c7a75a551a294c387274255ecaa3882b1082480a246c3871eb23434af78307001e12942ec4311826e0bfe0ac846485070e1c17f828306222f2c7ac880f215e0cac09b8d01046211940ac843085ff1e1c3c68387274221340f982ff0e063d64116876709c21762141c283070e00dc425831117963d64aec8d0d025657bc6de8307001e14a478f43118f0e1e341c393a105ff4eb44154283870e05f49d68cfa813f1c0c5c8884121a6027c5b4828305fe1f6c40188051d4e2e4c1888b151df6271c2468a9518fa4a0447988f116520f3cb8482e718e20e1c2338f352cda05f49b288a32f15271e57f836906c62b3c5948187184e31c2188c2ff013e434c57f88410e062e4418889c71cb612324e3c84110062e4c75387db16d21c0c54a8c7d1d062d6c08289c717263a0c4f1c66316b5271e3e4949c86230bfc75388030fb6027c381884121a62bfc5c88b2906c6123454a8c7d0f1a0c445c98b691d0626468798b5a86231c0c4208803172620143ed87c9293a0c42246cb91117a3f84800431196d22e445ad93751d063e8455588af194e400445e42ff8506434c57f878d10821c0c5c89241110e222459482c106c60bfc5c9848d020e0c42246cb2915fe2c54ad782f51e7a402c4f1431190821e34141888905c6009c8698aff17224904594836305ba0b04443809f16d21c0c3e88571006e3f8407e900117522a7c49f848d06220fbc1e343118e0621043e887d311460c4486f89c6891b101c0ae8153088205dc567838d00de3a1a17fc8410f1a0a0c44482e3110e1c0c3e8854d1a0e009a141c78d10821c0c24688030fa61f441418fa90eba07bc245800f05fe0094b118fd685ff1e3424688030e0621043e987d105063ea43ae81ef241e28c401b82ff03ae434c57f8b91121e2ca41b1809f004e416458a82f51c4a3f844e8900122a90bfe245800f0046008407d93751fae0bfc32f83111d550a0e04f88af20022d3c8698aff172212344878b2906c6200c38188410fa62da43c68d0705062b3c00b899105c641641408b152b5e5e4417a81d718a526468008b4f10061f445c88027293e153c2a68b5b1e8e14142d78d8c85072e441b188030fa6240c141949f16b6425c4c84d078806240a0e4c02321ee0722246c09f16d2434c57f8b91123e341c753848d114622bc8008d91152a22f472dc36901222b3a6c8cb4f0f1a0b9c4428c631b222cf4b84913b00b2551a6c8c78d05ce221403a9546891b027c48f878d10821c0c3ae84b91f52075c04f90d315fe12345c84d078f1a027c8698aff10821c0c5c88d0703ae36443ae84b9091b02447f08acf15422d3c1b48083091a456c549889d2291364604f8d0703ae0b9c3c6888521a62bfc5c888a3115e2d3c0488acf06d2020c2468a9317a2337c19f833d1b22101c17a8b5b2d962c52683c2e710821e34445907d09d20e1c8c0488590821c0c402888b020f15343e8409f8f1a21045c88e5b013e041c40285a11115041e5c88e5b020e434c57f8919165224341b1878d1f52027c381920f1a0e1f6c4038ea710f621043ae8d0b21d63ae40bf81ef0e061f6413080fd110a182c36e908b10fa2d3a75cc0ff0cc5341e420888b0da2166c01b94c9138f1c0c68341078b4622bc5a78b911cb6243404f90d315fe2464594836317261e34420888b0fb63a9c403887d117a2a5463e9281162a041c07e817f2db6221645e8a9518fa2e4c5ad9383154e23c41e7866f026e01d459e41079cb624345c98b91013e21043c6888b0fb6246459490d315fe0d8c4578b4f1d4e201c43e88bd152a31f49408b150e06041c01b81f320fa09746278eb926e921f6305860f0c2e2cf42fd8ace820f))) (q (q (ReplayFast.packedGroup 6 0x1c0c9284e759cea1d720b6c6c302da1b028a5d14b0bfd494e317879b1b42134480885772ae548263cd97171142228c40f92090806494a47dc6fb03a25f1464388fb2b314be63ce8d70a33b0e2c8ce52d1a8560a1c1744dd78df6375a964c2e911154b0e037837706494a8e034800e903f207cbe846458722191497052859142228cba5525f92f20c8a63bc91718ed496e455963aa4a70e44a034ec58f3a3b1476e84f90e69490e234846f055e0baa904c79b0219028632f8b5a812748247e481f521a61e341ba9431287233f4203815d26222e4460c90b90ec20284049804b169e2b3c19283cf2486133c68352438c2e2ca48f3836f16d2427c5c992a51d0a2a9a904c78d116207d43829208a47f1ba43758b7f013e2e1a90dc8db11b21e844904ccf96b61854667487190e221bc37281550db51d4600680092de61d443995217a6e240828ffc15302a20d6a849d09311e10e0e45487930706235c46d918b8c8224828b8c76b106a5a6c43050f58dd21bbc0f445638e1e21649d18ae70ac61de4706444f8066113a872c30307953ece17a90f51e89387e3e9857d0fad31064258c4099770c0c70f8cbb1ce31c0c60b4e1f91560c0c01a825d2cf60f1421282bd2176387c19483251b4a229c73881d51ac61c2431280251e860efc2974e71806a0c0c6d288a70c0a07546b187092dce00942978f429c3f0c0cb3d88ab009a3be4b384cbb860632ec191832525be0f141e581591c3e00da65dccbb11560c0c1bc8fed25be097c19488a70e12003ca9e804d078e39c401b81612e3139c6019842e9c3f22ac026812d2e0a044431286a92dd64e3265dc8ab06063b7c1f2838b25be0c941e28a310796106c20e80372e0a42ec31284cd0c09319e64f8cbb18cd384e1bd8c949b870c742ea4cf5884a45c2633c2cf0ef20862551caa31f2d29be1cb8c6689d72b9c02a8b15159e186c2dd86b70da613ac4838df91b8633d4b82865e949b00cc01a842c920f2ca416781770c361adc5ad8f471eba1b0c5228a4d13aa24fc8518a2b07424fba275cfcf169e015435b84ea8da722a42dd88590d6e0bb43c786d90c5e134400c80cd1f661d72275ce1f181e3d1a176c7a7071e01548888b15169e0bb42758e89247e237446b8b7f159e2bfc305863b0c8222847e7818f25063d1c7ae8b750dd226da176c38f2222242448382ed167a2a14b7c93730c762dfc4518065195243da176c90916d2242c1c79111169e01542dd85a70c1a29bc7a382ed15021b4c6074a6f871e44445a7890916d218342d385bb12162ca44838b8d00aa2c543d3918b031e2dfc5ad866714de2b3c70f81772f861b0c5ba8a470ed6287470985c694df16ec0c78f5d071e44445bf8b4f0b4e1e9cb5980170c8e22b47388aff16ea0bd4374955b14de124c872518b9502444402a8e1f0da733f436c88a90f4e0c04a18943903ea49c40ae81cd085a465415e86d30ec12f1e5e394029c27241c5c686e912120e3c50e85a90b76462c2e484990c96384c8ff8f5d232d47fe4da803f125a0bec8cbc0551629384e50e85a90b76462c2e480590936124c5138a5322222d3c2f284b9232e191cb3b8acf2a86017c0db8e13129d465e3d396510a0e005cb3b518ba842531a336c1a10ed61ba43368671109e443c86d8718909f1dac3f9884e9fdb0f2c1e28159085d01ae31b94250baa3fb4035518187d60f128aacb7f16522bfc5738e291629452637d8d1d27521cca0c8ca8b0321442e12f96eca1e719a48498e8294cf24645334f8b8de63e2a874c1c121d2575a875c4cb21cf129428050e39592185c5a450df8d4e462a862c70509ae425ead486a52123529478595a8a0fb054436e4f739ee63d62647c7330e62074c647500b9592187459b4f5997223cf6567861d16793ae684895b89cb3510c3e891b70a3e00da6fbc6fb0f0a2d526b1c28f03a92d56b238d0296a71e1c7ac49c796aa2d4a294c8a90f22358ca668df70a521c0c2a89375138d14a66b194cd1bee0e1c3c888a911b6182c63b89170e0602ac14185290aae39641839781001d39664058025299a1f6c8ed8059167a4e0c2de8b5b0b5239642e445298122358ca6688a92f4e02ac14183870a523ae419190c5051e20aa75cc307001e01dc010882b094e377a72cca1d1556314a6fbc8a90f225e9c3818283077e4dbc453800f2b9e402a6b1c0910e0602ac14187db07f2309c1f285511bee22a43c88c77089650e41f283cf070e236c30589170c5e3d1c5c98b2b1ac638665558a272cee2d3a6fbcdfb182d358e71188f297db45e43378d6296f7057c92a4b658eae229a5abc55306452d2e4518322959707bc0da423184625442518c41f0789089e3ae82270ecd17f6acb93768bc7008c01083f900de523441540ab812202aa2b9c30124a10c4645287050e0e5bf468640ab81563322098cacf06d22bfa055c7931222243c51883fb05060e1c09888a3116222bc1168e5906460164b82828f038602ac331865f0aa25c3477f857b1e2a009c296803716f6003a055d57706222d945658afb169602ac5ab8bed146d0c467a38e868263243c1fd83870ae604c47768311114a0c04183920728aa4e2401996471bed0c461fd83871dda243c51887db1a1a0c8c4538729036e1b9c382953d289a2dd45c68b91159e2bfc1b48d6a8457134430441318e06229c5e583110262) (ReplayFast.packedGroup 6 0x96e9068e2e80af41e402b41f9954e2e4a02bc80100ae2e32035c35d00d62b847a48af906c60da459185e3159101ae1b6836706e22c8c57c8dcb1591015e0358b9104b607e4035805701ca2024aee880d10161bf45bf87db0ee20d7458a8b93167a2d3c9d98a9518fa4a045948dd1216f5ccc573425b83f22cf45a787db1002202488081172bba01ac02b825b171a1adc3258b910b4e53f48ab860f152a2a6c5498c7d14fe337c58a8b9316fe261c8378b8b0ee2253451c8a11217249f434c8149216e17aa85cd03b098242de3a1960684b7200412d8b8c83f307e4880425b84b642da0fcd5f30d3e07e432f852d2a6142de02b8b7e84b72cf4aee8b150fb6202488095dd00d6015c12d80e529fa2e4c5c88bb3152a31f44799281079e2ca41808373245e4b741924a03a45e1d2e951832484b72c545c98b9115fe2ecc3b882f5152a2a6c12d8c7d14be10542098b8b12ae20d486e855f0e95096e19c89d1153e2ecc5c841f980d62034880880b1012200434f865f0eca04ac9b5891d0d5e228c0e58c2880af1bf402b825b0a561f243e08a03006e07e49f288a3169b072c0da4a0384b620349b8425b80ae1bf412d95e91405096e12d8c4e80af41e402b41038a5a12b4ad2405797d62034880806b1012577440587db0dfa1e14081865f0d461a7c6f088a3116201a402b80a903125964bb28137079e2e445d186a30d3e1a245a68efb29ee2a9a671c5a70c1e338c8ab406b901a1bf485b800900d64dbc0c750b7901a1bf485b800f24f214b4950806b031e22a43c19501189d42de88090b7031e01d436250b7860a1bf460b50358efa2b9a5a6cb4d00f202a484c941b16753fa6ab18fe318393de64048b929bc7183c2d38de322ad395e25397549c67063432186dc9c5f00dc4258d0a8b2318a42c84e15913a18642e44e0189a218c47e2829f2b512eee44c889511e216fc38a477b8ef62eea6fdc613207638cc4a086c1207e05e42af898913fa1312695c2af2839331e74f895a823f047c0938940996b01ccab54c8587ca334cb1f941d08dd309654c818e981f22a47bc4a1991c2286450e89c31556194c32a917b0a7203d41ed8fe8975b1e3c7e18307012b025485c4a5587f2119243cc16110f123164f989fb1356255c492801f18461a3c2db8f5e8e47174c2ea947f095e1d92312c63b24350706455862516a1012e3d3838f009501b60e082408097012c036863b11b901b639180510096295449096f9299a228c462822d091a01b4644800e94ab1c8c02586370d8a53fc46d88a32c2651fc026951b299a5d6c254800e8e47012c39194ff0d8a584c417c4af24611c8e1e7872300a2545402585bb271a2da439288f3155a29a45558a531c2e192c5c38b8d16fe3c3c5ba882f0ed6382cbc28e568e4b01445c94723809618ec605463f914a380485c462b98321d82276c63f2451012e025864722c90c1e81a8cb880ef18ac8b2404b831e1e44454903718160e3c02590b900ee591c9c484ed0996393c0074077809601dc52a866480ef063c81b879111521c94183802300ee1c8a52ac04b031e40dc3c888a92e0a1c8c183818f00965c1439190b9263a5e02391d207175a003a366c64118150c1e290872480970e3c0c78c0b11521e446b883bf00a20c1c02586cd122e5c52025c30700121c8c0c78051206e54541c783bf271a29548ed804b28622cf45c38b69162a2dd457f8b930dd60bd4888932b169d2956028818f206e22a43c88d7112420e3c1df938d089650e48889515170e2da458a8b751f9e2bfc5c99709271d1c8e1c7818f181622a43c88d71206e0efc0288025039a1c8c18394cb184e462a391c1cd0042009471787251bf50ff62758b6887272294189c30526c1014602887230db2063a028c2ed0e46063c18983fd0726242452a800b240e01449b78723031e1e3c06694ab16d22d3c7e78c0e981722a49134051801222a41df8379181633340288791196a3182605cc8d186a4d9c6634a5586261c8c0c786fb26dd0e4e189800b0e46063c45488fd14aa1e0c37d8d2b190e0e4c70a4a5591fa24041488c2527d61c8c0c788a92e1a2094a7490210aae15547db8a5487fb1c8c0c792f3121632144808c2500320ff460585570aaa40846d08c8514ab42548df86b286271c8c0c790b9062622a41df8a551bf6229a52ac723031e0c4c52a90b91c293e8e48491be9c2b1c8c0c7878311524da433190210cba04bcb23890112121aca52ad3eb062629547218e15120529561898723031e22a41df8dfb14aa1c8c0c78313077e37eca5b4bad871e2eb2189cfa30e46063cb4b852106253e8e9f58723031e22a42a887250f06209472182911202233cac247258e4a5d1485b83928e4b15f442996ab006242e468f47238e461c94b098fa2a71b4a9402a9528a70f0ae4102537781fa3aac1e3815d0c0131160f78c44a6d31bec26890351edd4d86180830728aa39d27d9c4091f654d660af938b0bad4d0e5a785af16b524f658a8acf127a2ca298cc7051a3d027604e800ea4ff49fc59e52d1a8524b4439950358c5e1e3c26890350b06424298ac18d123211ba986c7972df532661808355193205440c8445b91c231f44ea88f50caa0f3c07383c885d7222c22d888684ff0c2423282eb04fe0f12175c30905d60aac1e25307831a190c37252fd8dea275c0d08748a4a3)) (q (ReplayFast.packedGroup 6 0x2a7463e8cdf149223d413d89d50c2616bc2f4811f1282275c32a813d008634fc1d29462a68f246417385a3268d136645784d8a733222c9cac599006d4e4e2bf85790cb913a60fa93bf02021e2c724940302ba00dc60c82af204e5d4c274888a9d872224761885699fb0de467e51a3923230648d18c19006e0b7c44444f385ee13ca6c8c1c31b21025645794a50bfe026404a8b54a7233064445538f8c864802815c30120554de67e981109c3b318c70e53719232309c234846703164dbe1728026a6d70bd41b3877aa6d31e2c2cc888682af4da40ab8008a6d3574c0ab800a89b3188426c85fea6c31b0436185451a89198641a885b2bce19827b1d31106a52a063168bb4870b0e145404db98f1e22a46dc8f62a69b3a7c95f5339915218bc7db84d1122e452c00c839522d145de31b917695931c0c56452f386f20c0445481fb06a630d496ec15d014d4b0e77e9532a57318ec7b150239e42408a183c78f060d11560808454a453134434f95a898671e6c66247958f2a30ca913cf49159a48bc90fc6ff2a65481676d833c81db03b449a4cc992123322801c68b0cde400c2f74a6f8c8e29ba6b2c61b06d628744d38d651ea217248d5805f129d1d0644d8741067947f644a88932d164ae28f1c60f1605476e0fa88b102020d6a8ccd2f1208207c48454da19c1a433c9f949eb8c5e22ac65180191f6e36843c784d122961b444f549f5893e27d42c740f58b52238432a86530f1203d40158516a2e31a9c04c8fe6a22f1a0c02f8c6ea1ff07ec04e4b0f8bde2c3a11ac787046a4a32634cc6318d245e2596c3810c622cb26a0c779059e350489c933912ae27e470650c395e61ddc57c50b98e0a1c1ca9e5051a202323a3dcc7b90f7a20cc4189050a1370a0c86b508983a612c4b2c5045813a03ecab050418c5a3eea427c01d109d2b7eb968ade9c3b16ec70e4ab991d62ae281bc89b21fd3ed637491709ef31ba4ba04ed59f923b523f2c7e5172136fe33c8dbe971f0cb45c74f758ef25ad2774c77721110bc690382f08a5340dc2944ec58c1a426a3ddc6150f75391615897969c33186cb6b4b4d860a2d326bbc301258530de81b8c3696ef1dac5bb4cf5861233d2088c3011aed0406a2c8fc8801f040400740fb81f6003a026c04d001d00e601c800e8017002c088400980120442052c0090149029e00480a69bc30dac88b4dcb8cde2b526c2c4cd0c621802695cbb311761dd45704c0f8cce4d325b6c8e92089232e34b8089213904ce099812b22151cae44c8d968d5f10249f8406b9bc25d42034c6fd2c1601a437e806b06065d2c405974f003248c402b880d220220243ed925b0d5e232c545840716da36f412e876501fa00dca6e872f0e562fae32085970a152a2e9c18b9316fe2bfc59e8b2916b62b9c5678b4f0106077c774866f067e41044784a358ee63832465c0750c6e47f4a6e46af8dfa01ac405806924b65d3c02b880917262d3c5b48aff1652333c567421b86061bf412f81cb1cee545c7f640698dfa01ac181880b2e9e48c44069101289e0e2c76f92f7064a1cbc0348765001e0f2c1e387c90bfa131c248406ba20228d4035880910021bf43578301043658341c781d11d89086e4048b9310161abc18082f300d6202402b88010fb61e6c1c5938311ae236c48b85bd11e22aac50e860b184e0e2c5c6927f16fe2bfc59e85c900b255ec1958ae7036e1dcc0ef8f751396269c1b2821b01620cf2357c06b1012015c9c1880b10021f6c37e974b0206430c46d88d70c161abc6138917064a16f402c8b9311e22aac50e927f1b091abeba5960b2c19040e1c583792c1901ae4518057101a4404405880910021f6c035922d0e5e59b44518a8b250a22b445593831656040c6139659052e245c7a385bd29562e4c70c88f0852f11bc6958468820722b4b06406ba50a22b440488012a81015e88095dd00ae01ac35782972cda01d4081872f0baa228c46583268d5f01ac37e88a90f063784357838b245e2faa357d5dd00d622a43c18fb51012200402b892125f2303cb8f89b080d71abc6fc88091726039402b86fd0d5e2f9c8ed830110122004aee94fd101a440440587db172201ac54a8c7d11e623c41e78f791b9639140814dcb9b96563a7bcc8012202577402b86fd0d5e2f9c5c887db101253f4405880d01ca0c048ed806b152a31f461588f09b974a04a538b168d5f202440080572bba2034880880b0dfa42e40728dcb0c16476c35788a319c23ae4bb28f01acb258326e5c7db10024404aee805710123de485c8b9101ca203440586fd1b96228c0358a9518fa3c0456ec4b32cd901ae45e88b906ba01ac3be93ab0ee22b72780d4fd11e24de4ace8f01174d372e6e586af8dfa3784357800f1e3f129cb544f01a9fa2a5463e8d8911e1372e85c80e51ef2015caee86fd116a2e440818dcb039648bc39a835d0926466445e4dcb8dfa378402b95dd1002003c29692791df23c0477f8f1e82071bf40818dcaa1733de402b8fb523b642e45c851db972a12ccb3550b990122004aee94fd0fb61bf45c68b1515fe487c5948c2b11e22aac65388b9117a42de3b4877d06ba42da615c05716d2577488088092e12040cb368075240e1cbc61585d49f6b1bf47cd852d24f2135ca5091e3189d3e6e37e88af1b97229c3579204959322c47cd9029001d178e7da930b1241) (ReplayFast.packedGroup 6 0x29f453c8a531a721c5c3448f47036e13bc97740cd819a2e4c1c1c383171a332402a878f0f4e571c601438399920e0a1c2cb1505ea24ba1c1cfa30c820bb493288ad02f301548f440cd970e2e343ef88eb0b764e34478866f16b6063c1df953b122e46fa01cd38d171a2e1c1c188eb0fbe17942448b3d00720e14629403982f2508401c86cd15cd00e6558893f1556289c0bc8489167a03347e7938d105a4f245c69421170e0e0c27585e516522d3c454835f222a2c541df8b5b0cde00e43ae875f0972075c3068b750c8a2b3c04186110bd518361678aad14fe2aac4d387df0dd61de4b7f88691afe124c32085870022142a01cc489167a0e0c2758b8d156224fc2f28b2906be0b3c5558a5328422e1c37d87070e0a2dd401c87792f3e1b648678ace891350840bc84eb0c1a0bd4244460d82f220b49e48b8d284203341c184eb0bca2ca4454863718c22b9c196860d13ca445424447b1a05e2dd2244cb15060653fc3628c17091233b2306c8a90c6e236c1c88acf18c22b9c4e5839703ae1d7c38387052a661b122f2c179284222a49e48c7689d705e457f93c90c825c6a1c2d53b0cde34821c1c17928423e8c5c94179819a2d3ca1088a927920e144758179070624846b84383905a4f24a10838511d605e41c18aff2a962e1c5b480cd0e764e341ca8a851f9e36246298b3d298e2aac2f28a1d16b635bc025805928310e0e1c181f502024a343b084cf1fa505e61c2954b16d24f245c69421019a0e14275938d0c1a2e1c475882d106620c43d88fcf165236246298b3d298e2aac5578cc3143a289c52484931ade01642f3869312a2263c1bf85870d9204740bc80ad06024bccb8d964d09ca3dba1bfc37f11524e6c84a84cb1fa63f24b04835306aa43fc01b45e786fe22a436085872736425425c84cb1fa6179c7e48f668f6323ac31d8db88c1b2e341c284eb11d60334a10938d0c1a2e1c57f8b290f620e2c54247b19f9e36241df8c53167a531c58a8aab155a0bd436c8a1d144e29a44da8acf1ade393437c87b10f66016c3dc460d870a13ac0669421271a2d6c57f8b870c1a4ae42d788eb0e7624842f2930b0c2a2b3a306c68b0b5e1cec91a8aab144e183498594c72ced18362d7860d162d13ae2758bac8c1b18342f24bad870a10cc47580cd28421cec9e4938d170e2da457f954b12424ae45d68fcf298e191c2f28d21136113ae1c2843311d64f24490971e870b1c947fa942111522e349e48b6917260bb4628838526722cf463584eaa67350841bc8a849feb03349a18b93019a508445493c916d23d1c72d8ebf8db2015449ecacf0c2a24f22f2c68b1d063afc8798aab05f20bdc5138f530bc93edea998324872f2d3cb678afe85df229438387052a665f1a066d4212792033417783972671367e25c8ff4819b0334177d3c9284222a46cf40cd819a50849e4882d05de3edc65c8c4d2172440a7dbd3c9284220b41c7942a975b22a446a42ef92423eda066cbad28424f2441688a905de0bb465c942901992eb65d69420a857033465c54298032467aa11c7050e0e54ca9f9cc95235e4d72229ca5118c6114c38c4d8b9b162fca64cc30119324fcc2118190a8432e34a0dd66f16fd4f265c6966f0f1e2dfa9cbc37306020c94ae5852d0a4a53ba5cccb93173222ec54a8c7d14a22c54a7e93af0fde4e5c4798aff079e2dfc1808c9f165206dca6b539791762a4c5e88a9518fa29446e2906f0fde23cc1ec8b7f05ea327c41a86e92d1625344a7948f13365e927b6cb99162a2bfca7e8b75171a22ec54d8a7f14be2a5463e8a5117262dfc9cb8dc520de1fbc3748b772d16218c4798d97288d1e0e3c18f6ca63b016498e431391561c0c453962506254c761e78bf8a47f21043e9474b916e48fca0a870f013e2dfc1048b6929fa2e4c58a85bb0cf218646d38a9515362a4c54e8a5118fa297c524961b18a641c4afc89a90ff634fc4a783cf1652266c9e48197263a1d2a9e4c1bf28e2126438c474b870e1d2c0128021143e33ec026865e8e9702441738387116e0b64a1d874b2792222c41693d10e8a042425c86650a0214943248027268a4a8cab053c98b0e167c2cc86c9004e00dc0b2953114aa4a8c9e4474ba81e167c3a58026a82b1c3c45b8f2b0eda027c5bf541388661c3c45c8d5d175240c43bb8b7f15fe024c5c653f597fa59ecac64bfd82162ff2699c7931a6537763ba8a871bb94fce1fd8297064534966928326925721844348271053a24aa9f8c6950d2e256a65ec793197937feb528dff0a4a201464553e1aa024cfc4454bf986022fe29e4c15d2ac134966929206a43f1c0490f53bd914a481c2568736a31f1fcc5e74e61915e3f0c31880991bee56a240bc7350e721c0437f8823102e0fa4007965298f72e4c5948b7515fe2b9c9d7918f2229264e41b8c7a90cb26d44c98a7d0926398443253af8fde4a029d6c66f13514eae0ef8fb29f2f1c14a924ebf8cd216bc87987b1265131a6528871509263e5a604c5af0d2e02042f44a838cde31a2070c4c9099a005c3058c0901c2038cb7e8183150517d600b85f50b46190c75f850b090a5bf4b3980e0a1cf132487353a98d4a517a91cc8b30d4e48e29cfc749054a1d127ddc37721f5364e01185a12191013e02794fe92830da405f43a58c62005cbc78d9303023eec7a08036823f1a2c3348a951526)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c63b971b18f658ec58a410395ce2e145c6891716520b3c01c87030c821e3c454926517264b841ae971b205e2bfc08187db10163a8458a92310606086c09487c32a02457a081cb3d15fe22a4b8b8acf0f1e08cc399849303963a4c25c84d1169e3f3c04186110bd628945168c6313a2171c6a9866f1a4503363e987d70afa14ba028c10324ea190446a91bf020603342cb859d00a20c1c45688a3114200e4b06923117fa3e32183c64111aa22ac45688a3114246fc08180cd0b2e167446e80510072583491892231d16215492587d1090e141a0bcc763035a39d2094c3c517063fb415c875e82075c743ed80cd0b3a190446e8051237e235445088a3115a22ac8e48129205e01a40c7882702062a2c142829118c904a6410882b00420a3c1428291065258341e28b831fda0f2ca8b8a2f0062013499a800a81b3514c1e240cd8c82237406686e301b246fc46a88ab1be5033632088dd244619047a08641237e2354455924c80a3244c3d0971d0b46244c3d08641003241cc28584851b26014425b91771f2237ca028c64100a1013e323804f0d9e014663a8794809f5cb43cd8b2927d64c145b480f72e2e5c0c9428b7f114240bc5a78ae7261a2cf40c7835f2e9e4e0c7a38b152b5e0d1c44f404b877e4e0a01cc04f155e292455289c3155a29a453f8aab12f6294c5c38b8d00724e34066804b15ce0c1c5ba87dd183646b43bc805117260dfc9318f09071606dc0dc81bd08ea14ec76f8b15048e05e45b495f110c2085c10a8589025216ec61088c504dd04a65b48b930dd61f7459e8d8902520e0c46d878f031e2d6c93f868f1a710e0e305864729162b3a0bcc641223d01461c18055162a4e3401c8b87009e2ab45348b8d060e2dd460d824500a22d6c8d685130a1e09247b2804b15ce1de40668aa513862da427586670b76428c7a3862f03661b4c244817886ff2e346bd8b28860f40bc0669717159e1e6c0258ae7009e2abc5248aab1b2a2e1c5c68b3d060e2dfc0c7943715fe5c6c305862f0c822d3c5b483fd1b123d1c7084307967a012c066971700322b3c3cd804f155e29245558a27143a1bec183927f1d962d3c308837f233a31dc5c985f116d23d1ca5896770926179a1bfc0cd009e2aac5138b8706fe5c6cb8f864107fa24821bfcaff16b62e345a7861122fa020c7a385eb0c82499425c8b930a0e19bcaff43078df60334b8b8acf009e2aac4e583bf060e2d3c1bf835d07160de41c295af17e62bfa1bfcb3d019a5c5c56786fb060e2d3c3088fcf0e4a014402580190f36013c5558a27143a538c46b94b11242124c3c18a5d104e15541bf850515fe12e46a1404b819a0e3c02584ef147e4a0c37d818e89df012c06685150c821e741fe8b87171a2e4c3ef8b5b071e012c06692f9009e2a9401c85f1124239b458a911126863d1c69c86e72505012e1c7911100962d6c5c68b75019a13ba1fec3fd09d513be5a78ca32df20bb4b59860b0c822cf45c98acf20062da2066c04f155a29a45558d9514a62e1c5c68039271a228445488ad11562dfc57f8b4f0de250dc57382ed25062e4ca8a8b7500963054b008c9f0ed62d6c50d851304d6066c17c8930809f2e1c5c68039271a033459e84ef0c6e17945ba86eb0c1a2e4c41086cd115222b44558b7f15fe1dac3d98ae70c8a365c3e38a5b009e29449a192632ada06dc76f8b148f6713bc6a680cd167a13bc31b8ce10c1a2e4c5c38b8d2a763a64aac83cf004e53fc2ea94cd095254ca366c0cd167a13bc31b911f2df219163068b9316522e342f28b871d320f6c9c68b750fba23c4093953b06061bac27786b7019a00e457393a30ef229f453d8a5314ca4ab4931968b182a0de40dc8d3f0d0a144c3268aff124a0be44da460d89de033459e890929fe240493a855721ed179606690668a2b0e3c76e44ef819a2cf48178b87171a03342758b930fbe2da459e8039271a2dd42f78e0f16b619fc33e804b15ce1de431d85d309263c0c5278a5114c629ec60a8c1b207a57c4430850d12a6007c2c489b3141a14540028c23073a578a275cb3d1d662cf42758b7f159e0bb457384ef0bca2d3c4558d1516fe2e34573877316d22e1c01c805503662ca4601836b02ee5c6c3cd8b750fba218c4f38a7d079e294c93d8d5e8bcb0144176801915ce2d6c5b485dd0d1616bc31d80550bca3dac0d983fb114601922f2cb1500722b3c5b48615171a1dcc5c386f11bd612e49c68b29127a0dac0bb971b0f362dd43ee886313ce219453d83a3276913be1608b8d059e13bc59444eb967a1e3c27544ef92160e2c1fd84672bb211ba275c8a900a213ac27785e5268513be277863b2e3513be45484ef0bcb31e4911919e89df2da45a78f471d7d13ae48592b8819b2e1c06684eb09de17941fec5bb07fa0bb43068b752e022e1c5c68b7f15ce1dcc01c817900aa122458a460d85da2b9c1fe85bb16d231ac5c6860d1a3205e49828acf120e465a306c2ed115618bc72d971b02f10ff65c685bb16d231ac17688a91cb61b641fe45e596d22e3492c8b9289df03345b48b87171a496439244eb8b7658945c380cd0f362dd45c687dd16d216ec01c938d24fe48d45c987a715ce13ac57f878f16fe55b48cb44eb915a16ec5ba87690f1e01541bc8b150912242c5378c9889130de457388ad16d231ac93f8b5b0dd62e343ee8b291c8e) (ReplayFast.packedGroup 6 0xd7c5ba86e916d22e4c796938327562c541898b3d298e360c198cb3d169e28945228e4d1f5e4cb48fa86c300f2021c50c81651b52037a189c07321f620bc2eb4065969e011c5948ae701da2bfc1af8b7f03be2dd40288b6900322b3c04181b3031e18ec0328b9313620c4c5c683310b3e16649188347080e0cfc4e7897d1f2a1eea1a3d3c3078a0f1c391824f2c890cc63d0818f0c7649349c985088627020c30a835f03be1dbc16787ef0762319c7bc8a7913c206f441b8da080cb18ec076804716fe01449f5805500ca0f3cb0b41b3959e2d3c57f8b2916d23d1c9a18ccf127a01545c940ed808e2ca45ba8b7f0dd201445b488ad06f206cc0768b930c4a486c59e94c71f9e063c635804b0c8e360c7a38acf148a36620d9c379115a011c028862f243603b69f5837e808f011c5bf8ae703be0cc41808afe808f03b4573805116ea011c31788ab03664fec5c68b930fde00e41c58b7f0dd21dbc1a38313070631a452d438391563bf43748749256212e4416860515460bc21a3cb930fde1ba49c185f12dfe4ca424985d324fd03b6573805116d22dd4023862f115606cc9fd8b8d17261fbc01c838b16fe1ba43b7889705e60cc40768a5b18fa31a4478818f18d50cc6023862f115606cc5c993fb171a32c45bf8b7500a22da457381d703be2bfc1c18e3716b6357c2f781b72e462aaa076c2f316ea1ba4573876f0e9212e44538ef90c0a1c2c178404796ea2dfc374805116d22b9c5a783472e5a2e3401c91ed17261fbc1c28cdf089610fc179804703ae077c57f88ad1f960e0c61a8e3716b601e487e94c72341011e0288b6916ea2dfc37483472e5a00e48f68b93171a1fbc1c2844b087e22744e18c2f0f562d3c573876f0e924ac426084bf106e0cc457f838316b63d1c2f885ef21e61954b7f8aab0a76011c529851717ae03b4506433196d21ba45c9972d171a1fbc225843f19be2d3c1fe841706623b6a225cefb2692012a21fcb4f2656170a20bca99298d0ff65e88b4f08662da41fe94c70bbe4d2419e82f516290ff65e885e10982337c37483b11296021c4a88bc313ba0bdc4ca833911c6105a1c2c7ef16fe293c5528e0b1d06124c5ad8bab031d0d1e5a7838b16ea2dfc3748ae70ede01445b48acf0c2a0d1c57f83650106077c1c2863b22c22e3401c91ed17261fbc1d88a4f20c6382a1d8cc2f17a2337c5bb9204870b2d3c0418b690c2a0e2c5bf8b3d1f9e063c6358a291e8e4b8c77a8c6313ae26dc72083e516290d1e5a7805116d22b3c30a838b16ea22b41808347255e323403c838316b646845128c7d070a4b1c666438596b62da431d891503662e342f78b92870722b40c7891506ff5bc401c43478716108c1bf936d068d0dfe18088ad07160d5c91b92c7034e18ec6af844b19610d1e05382f081d71c0c075404b80963bea189c18f062630dc01c421ba7d62e4c59e8c6318fa26a458a83bf16b645ec98e9178832705dc1b580bc82cf19745ad41039896216401c86fd24b65832075c301182d014635b8ae70c82040c5bf821b16ea0144484891712262e4c5948b8d00721eac075830302ce4e0c0c786c519c253fcb7884af094a009cb52953304ae4e1c38581c70369059e0288913171a086c5ba890917261fbc48b8b2902062dfc573876f0d6e059c5fa8a51155a29ec2b1950882cf040c5bf821b00a2244c484891715ce1adc5ba8b9316522e3401c87ab01d60c0c3f7876f0dd2190464f90090e2a06dc249816711e60f3c19188c7119e0e449118beb0a0e32ec93788a682cf0c0c5738b8d16520b3c5c987ef00722dfc3b78aad156229fc49f837f10d2158c41688370a8216345078a1112ae253409c811702ce0f74221843f06ba0dac1af8407064e2b3c57f92af1e7601ccb7e8201031e002c67a40eb859e1fbc3b786e9162a53f41ea92811e3637045558aad154a20d45298a7f13a6327c804871510d206e42a0858d141e28444d58957129a093420680eb076101460818b7f15ce086c5ba876f0dd2190402887a1171a00e46598aff03be48545c987ef068e32c41c5912111462d3c0c98b1529fa0bd41c1818f167a49fc5ad8a1b0cde265455588f7149e0f3c9548c9e870757d456783971392294438a849329fd064e3208cb111460e2c76f963f07ca321496f95ad21ca28c40c6970523ee064c01b434780a21e845c6821b16ea00e490a8b930fde2b9c0818b7f0c8232cc57f81df165258341af8f7918ce20b40db834711422324b0a9233169604d42ce8be104be0e0cafa90c887072e4c57f8039171a2dfc5738b750ede1ba40c78b3d27062d6c1c1866f159e34ec6f496fd092612e42918490868f2e4c5738b7f19662bfc0ef8b75171a2ca41af8c67036e1fbc7bc882d2c1a00e467288d9159e0d1c0c78383967a0d7c1678b930fde1dbc374938316b649fc3378c531a764ca45558ab10936126417c8a53127e433c5eb434786063be41a3806b04be3cec9c381b4868f0c0c3858dc32a660ca2028c64100a1086e320879b043601463e3805084371e6c0818b7f0c822b9c484891712262e4c5948b8d00720b3c3b986fd00d21cc46198733092612c40c78b3d036e2d6c93f866f04362bfcb06835f03be0864ba789a524b62b3c6318b4f0c22171a10dc79b2e35040e320821b0206312a183d1d12511086e5c28b8d0c821e3c45492650072)) (q (ReplayFast.packedGroup 6 0x3ce43479360800f5f8458a892317222e345b483791eba001c5ba921504de2cf4635927f055247221c5c05918dd0aa630c8b8716ea14dc40e84b104662dfca0d87711b3a1bc462d8de51526265423982fb05fa3d82137c4b30bb2487c03a8c8719262412003d7e1162a0de47ae8b2912462e445c68b690eee001c59e921504de2fd454d86ad117109be59e870f17222da4a8f849304de187c80093b7159d09be387951f09262e1c59e8b91171a1ddc5ad8b6911720e1454a8a9b15262a744ea8a6519be2924137873b1f062d3c7a394732f0640fc14cc4c51ef61272137ca5f14fe2e1c3758b8d0fba2dfca0d8f0f29ce0a647d28c1b2f7e218c23a826f25822312003cb91171a1ddcbf08b1506f23d745ad8b2916d218646d386670b522a5454d8a93153a379463189d514be292424c85c905522e1c1c1838b05e6226c17a82fd28e22bfc003892912d228141d88cef0d161a341c88bc124a24e7c5bf43b18d1e303a1c8c4c30aca15ac329438b971a2e44bf08b1506f23d745b48b5b0cce18643bb85a91bca369c54a8c630b920aa45c384931526337c5e889d51246275c37386e916fe0e2c5ad8b69169e3d1ca398ff30902194a1c5cb2909a222bc4538301240e2bfcad78f570aa60d8c19c90f703ae23fc3e0876687071bbc1bfc2fb13290de6bf08b1511d62ca44918b91171a2da4325979b242a56d45ba9529170e2cf43bb87dd0dd618646d38d05152a2a6c5498a5114ca297ca8f82a906fe5f347e7838506f206640cd81b917b6306c3de8ae716fe20b428684d12ea6528432e43798b5a12645c383791f32001c4cb8a0d07050e162c488311dd10e0e24c8b870dd62e343ee8b910eee192c8a8973f1e1e1ef44198e01048a2f0456781bf081a32921bfc4990eee369c54d8a7f152a299463187dd0c321bac68282fb05fa3854003867b141a443c13597bf0f7a20c48a842a989322a7c49f8a9b14fe1f743bb86eb1a0a06dc59480590b825f3417982f505f60bf4194832715fe24a41e7835d06ea372415485632d1d0aa654f893f194e0b1c8c3840b1066091c154437992523f7482943479266253c4c0892d08ea4572189c6c10b123ddc3294103a70617c4ac040f791625824afb835481db572c02691090a61033642287d304a2527a02ad383077e53f2028c4b10a15013eb8f918b2e35012e37e8fdb10125c9439884870962129c01a91df0199011e573805116d2011c3cd804f171a00e437e902f167a03b439887330962012c7b8890b241201549a58019159e2c54b928c6b120e4dd4455862f2295012e023804f00721bf43cd80ed0e62129c2588733205e481c0e98f7f00964c1436c974f1e01012e0288047009e00e48178b3d16d22b3c30d86fd0f3603b439884a709621ccc0e9802703964a8c9038b93009636242498b8d24fe171c50e8aab11ea0f3cad68bf9124206cc317810281db0144023804f007240bc59e879b16d21f6c034880900ae178c5c98d8924fe4e0c00c8acf246a494c30d8aab155e2d3c7a38a1d144e2924a58967709265c7c2f38920809f011c8178051008e03ac59480f727d61e6c5b48d89031e013c98283792e362b3c770860b02ee3d1c10d8cfe809f011c07b818f24fe2d6c9f58b93009601446c48b3d01d62ca43cd8b6915fe03b4323971707225c0c02788a1169e531c7a382f520ca0cc2076c051008e03ac5948ae715fe0d7c07b818f24fe2d6c9f58b930096362459e8b7f10b21e6c5b48019159e06cc4df861b0c5e03b42e485c700b2124c4618dd30a0e167c264923129ba074c0e58027001e597a076cb3d0c3605dc5c98c63143a291455586c30d924a5c47a8c530d1a0f6c95a908281d703dc9f5879b16d2311c7f8972d27f640bc45088a315fe2b3c5a794c7167a063c986808316b6309c8d095ad144a016470e40c7a0062d6a023cb7500a22da4573804711521e3c36c8acf00ca031c5a780eb0c2a46741c58c4717262a145c6803900961fbc59e8d890ef21c0c4788aab155a287453f8d6f2962016402f805b2c9a065c963910f0ebe20b481e40c78db227ac9f580c7172503ae02380ed19fa03ac01c40ed808e1b6402881b301da00e4063872481db1e3c738806586024a54903404796ea01445b48ae716fe1dbc374804716520194451830106062bfc8aa95af03be0d7c4e689cb14fe24ec52f89e523561d246cb856d01da0c4c567837f13610c4e1af8391225a2e345bb8d4081db12e41808aff06be481c23888a30bba18bc4c586050986057c5028053129202b41c88013225a35fc5c64065808e2ca45ba8b7f0dd201445b48ae701da2bfc0ef835f00ca0c4c567834722aa26fcad789cb172627941bfd3eb27de2e321a3c34700a22dd45bf86e9008e03b457f8ae703be2ca41af80650626006431788ab0ede01545c9921b07063c441bf8c690be2296c70d8749063a367a1c1cdc319750dfe5c9862f16ea1ba401c8f112b6e1e84634849314b62edc283434780a22dd45bf86e9008e03b457f8ae703be2ca41af806506262b3c3b78b69167a063c93f8c6b16b60d1c58a805517264e0c6b28aab273a45ec5c383cf19750c4e31788ab16520e44612921b08c6015493f837e80cb011c5948ae701da2bfc1af8b7f03be2dd4374805100ca30949a1831300aa0dfe58a83479eba3eca189d3431e8e2d6c1c886471652) (ReplayFast.packedGroup 6 0x2da45c980af0eee1fbc05b8a9514a2318c63e80ed167a362462986191b7e2eec70488e323fa09dca9185c881db2e4c5c680af0fde2da400380b7152a31f474185bb153a25f45498cdf17a22a6c53f8a51153e2e443bb87e504de2d3c07688931132226c37786e90dda4a1c479867f0cfa2a6456782a90e3a392c24989f313f617644bf9119003e016403e83d712ba17a40a280f8855309dc86d8d3f06e2471c4fe807d2d0a456a076cb4f0fde16ec3bb843329021c542498bab159e0aa494388f30cfe19f413b85d91a7e253c076805913ee0dc40dc849d1ab240fc8e6927d0d72255c1628480855306dc5a788971df60f941818cd306520d741c3837300b22b9c57f839701063552137cb930fde1ddc311826f20c61c52137c6230dd21bac5bf8b87115e31347c185d51dfa1294a9e40ed8cfa253c49589f70d725ab205bcb910eee2da445c8da70c3e0aa2057cb9317222e345b48b7501da1f6caa580af1ffe2dfc05b8ca7174e187c6a440b78dfa1f6c66283fd1ffe2dfc2598f83270617c45ad8b9317222da45a78f472686400471f8ba71466291c3fb87df0fea047c3798312815f2dd45c980ed2a961bf45c687f70fea1f6c0038b9116d22cf46c48619016e291c53e8aab015e09bc54a8a9b1526318c52f8379082e1e141fe8b7f16b649fc08191790d1e171c091894f129a27dc4c98478882f2f445b48b3d0c321bf43ed84330e621ccc86b84930962129c0e581d315ce379447694b10b9e481c6e880271132227493f85ab11ea229c02c81172a623e6c9e388b31a7e55845bf947115fe01e40ed833c86f31bf41bc426f9b4e42dc7dc40b796d2329c1378486815f2da45c68b9101da2cf46c4841718c62e4caa5861916ea1bf43fb87f50fb61b04361885f10b6059445c8a9b152629fc52f8bd109122b3c70c816d129e27dc23c94b10b8e173c44e80af016e42c45f38afe88f32dd42499713046611e423984a18e8a2dfa244cc7d18c6001c0768b932a962da45c88b3d0c3236245ba86fd0fb6246c04883890912124c398873707fa0a5c1e7810289132cf4a5885c70b9e18c493f805901be3c7c225d3f701d1105e30c8a45152a105c360443f883a579429296ca882f217c6d340ed96ea2e345b4841701da10fc59e8b931722121c54a8c7d0895121e6d38d9d0efa2dfc6ef8ae6887f2dd420b843f1f06400221fcb69171a2e445c9843f16b63a0c5558ca716ea105c5d388b90efa504221fcb7501da105c5c98b91171a10fc02b92a511e2174c7c18aab0c1618f45a78ca7159e40945d39410887f105c5c68b9107fa331421f84a081db2dd420b800717222e342f88d890bb20ff424384a1185612242318827114a1bfc3808291050a03b402683ca8943174c30585d90e623ffc37386ff0e021bf45bf804d254a2e1c5d390070cc512266c48b75082e17c42e9863d1f060ff400385510aaa569432e940b0afe39b491044879b122dd420b85f10ba618f47c183fd000e2e3421f8cc51856506c2318551090e082400c94bd2815121e5ba909b15cd120645c8c5710d1118e3988a5d104d105e20b84b31b1110fe37d86fd2835105e2498b93000e2e445c68b6904de2aac74188f116b622543a980570dfa12cc59e861906f23792137c4930966329c50e8b69167a18642e78da71b3a01643be8b7f28322b9a003cb91171a2da4594800704de105c21f8b750902118c2598b3d1b12121c5558ca71b3a2ea45bf8df915fd121e59e8b931d06314c5ad88950ea6379437e805706f1118e5ba8b9317222da42318a9515362a7463e8a7f12fa4a047418b1516b60ff42258d891f0617645d5966d169e016490f8acf0f7658ec39a905115fe22c40e88b8716fe421c5734481882e2ca45ba8b6917262e442498463152a31f47418b5b07fa112c6c486790cfe19f42ec8bab2cda128490f8acf13f641441b7801f254a4a3a231c8bd174e0db4a08444b9d0623c45ad875307fa1bf402b8730887f2e34003826f082e2e4c5948b9116d21ddca098a9515362a7454f8c6318fa29fc4be8a49127e4a047418b1516b610fc22592871c1223e444a8753036e0f3c1ee830308c62cf4af685c888c70c0c2498bab06462b3c194835d02ee288402c86c90d1249f405c854127fa052401291f32d39112e5949413153e24fc54e897d1526337c54d8a7f152a31f45288b9316d2362433e867f0cf2124c3bb8bab159e3e0c2ec836f02ee2d3c02c91b5017e253c4a389f7002a127470686b9207d10fe5c98b291722504c54a8c7d25022da458a8a510eee1c3c38a8f091c161c7418188930dde2dfc0db88f3250e0f3c09382771b1219f486d92512eed105e5c88b690c3e1864154c5c3159d09be0038b9317222e345b487ef2a962dd4137860b0c322e7459e426f97261fbc5ba86fd0fee1fd43ed8b29172209bc59e8d8905520de445c8a9518c631f44d48b1507fa435c181873115ce124c2588de529625a9444e8e070e52101c57f958316fd0ff63c280e48553362459e8b7517262ca45ad938324fe0aa41bcc7690efa435c57342a99172234c6f28a9507aa0f7463189d51a7e253c8bc897f13ee457423a849e84df2e4c3f78b750fee1fd43ed8b9116d212cc7ff88d1198a1cdc5bf8ae70ed203940db8ba706da0b3c5ad85f127062a6c54e8c8114fe24ec52483dd043219840ee90d50b12))) (q (q (ReplayFast.packedGroup 6 0x1dac37481b300d2013c02385d30baa124c38a8a5712fa129425780c70bf63a24036802705c22482063c04700d24dcc57f804f0ba612bc3d385d500b22d3c5b48acf0f762ca41ca88db11461232036c7a7073217ec00b806700da009a034c04700d20e6402780eb031e23741768091124101a603488a902d101a659e8acf0366011c5b4861b01d600e45c682ed1726031c5ba86fd00d253520d9c18f1156013c6308046831f1e9c0234169809e328c02340eb809e011c8dd87a301d645940b48b512e3622ac0d9416981d6013c02387a322ca49fc5ad93eb1b120e3c59e91bb16522e4c5b480ad2e365c0c57f94c71e8e05a454189a9066105a65578a4915562874027804701d645945ad8b3d27d62e4c5b48b4f29624cb4249858723d503ae023804f23764fac3d1818f01d6011c02791bb16524fac5c987a316d22b3c1c781c12e3605a45a78aff2d5e1c8cb638b1481d703ac0b493eb008e013c8dd87a3031f13b497583991fee22b456f4169808e1e8c02791bb03825c6c0d940eb808e013c2ea80eb2bc6149403a80270f46302c1c7971b09d503ae02785d5008e03ac45080752ab237fc9fe8fe3293d03ae0238b51009f18ec3058b69008e2cf43d3862f0c8e0bb45678d8901d62ca40b4818f03663d1c0278d9b043629120b4c8a9186e2484a7440eb8c8e18bc30580eb16ea011c1ca82ed1b1201545678fcf169e1e9c59e8b6902d25b843658b7f031e2bfc3748b5b1e8e28dc4db8a25162a318c4eb83e51c8105a6023839505da362402a8b93159e3f3c5a78b3d16d22e3401c87ef11e22aac5298a1d144e171c2e4849300b217bc06388a908aa14a4b3b8f4702d25592063cb4f167a063c06345ef8e0651b49878b7e81d7011c0759303007117a633193f50a5a2f922f3cb91151a2e322f2c6352401178e32180de8bbf1adc34245c38cde2cc22e0d64710f11626381923e88ef11dc7de4563967a2a0c5c944c5893e3dec262455397a2455229dc30125e246447fe451589724562289c60f19e62d3a287c04717222b9c1ae836d08de2ca2277c2ed124113ae9f580470c7646ec5948b6917261e8c57f8e73169e2b7c56796af2ab22c5224bc1cd06020c9c244cef92a65121e3be8b8c88f30f5464044179072365a1f1c61d159d0efe3ba8ae686f3134473a431395fe0d9c57342d182162fda154c8cd29a200dc20f8eab10a109be3c680e4841b0efcb848b3d0cf21adc19697e1016e0fac5ba900f053e52fc8b38c868417162434686c0816f2cf45c88b8d0eee22e454e897d152a294438780af000e2da433b867b07f6240c3ed802f0dce226437486ed0dd62dfc5c380ab202620444078ae71dd637440dd820b016e171438e420b98d62cf46748493041622bcb54946e84172bfc5678b4f1d0e1aec8e141bb860249420b4c7090a5a5e04b3440ed926a290434e402f97222e343bb88b9153a292454a8c6314a21c3c05788eb000e2da45e78715036e124c0768117005e161c0dd83fb04162b3c0b986c30d1209bc10681691e8d0836311820c84df2e445c6877711722a745248b69000e02bc4758a9518c60fec1058acf02e61b0c344811712fa2a6c52f870f167a017c2e48fcf04de561c1ae838701725dfc14ec07904e322bc115426f89721324268920706460e1c1b98d50841b262c19183870032140c28584d10f51082e1c4832b06462d2c0398da90602481c7e7927f2d521324318829f0bfd06ee08b81b717221c3c0dd402f822e2e445c6877711722a545288bcf036e1c3c01781bb8cd619ec5ad8b3d02d323ac1fd826b20260832017c77711722a6c53f886109020a7400d8a9514a22f3c0db8a9d1492318c21986c90d8205cc0b4927d159e00bc5e089bd05a206e41fd8389065601cc6d48fdd167903b65c68b910eee22e454a8a51179e06dc38a8a9d14922a4c5e88a9b14fe001c2198b6901da007429b8547092e15047d297830d92120493e8141053a407c4ad802f137a0b440dc8371041624b4a6c8aff05f201ec19e40ed971a2e443bb88b9152a29445e781b70e2a2a4c66f8a9b14be1c3c057800707f603b41358aff037611c423b8473240e51f49ff83232a662b3c1c38d51014a350c5a740a59bda31340af80a483771ddc45c8a9b14fe16ec3bb81bb1d1d09ae18094d683770fec0db8271037a218c573890305060e1ca0d832b01f301d480940ed815e001c1fd8b8d17221ddc45c8a9514a22f3c0db87150e1e2da459e849901da09ac13b8271037606f42408ae70b120e1c048952b19a60cac1918aff162a0bcc903901700465a5c6c680f91eba14b4ae540f9938a4614a4b83ac81db1ddc45c8a9514a21c5459e849907f6124c5e781b7153629fc4e288eb08662da469f894f12a625344a389db07c603b407c89d70b5a3e648e3819b15ce24ac1c3952b0b12334c57f8b15291e0eb207cc2f314da0c8c1b98afe81db0fec59e80b7036e1ddc45c8a9d12fa2a6c53f8a9518c610cc5b488950b9231ac07680f915ce24ac00a80912a561afc567894115fd03e61fd8b3d152a318c44a80b70b92240c44b81b70e1e08248e380f9159e42f47758bcb2a5103e663581b7153a25f45498bd1015a0dc4b8286630aa2536457f807b1aad03b67e8947d2a52003438492790a5a5aa481140b7836e0164195838707122b9ca228ace815f001c2198b91171a) (ReplayFast.packedGroup 6 0x44ea075c057065e01dc58a8b750dd200e45c88ae70eea22e454a806928fa54fc0db8aff24d20bd489380ea85b71bf4be842a9804a2b9c01c8b910eea0cbc58a8c27240e4e5c9ff8aff159e3cc417a81df11762a4c5e883972a4254cc3d7424d86024912066c70310821f4c0668fb12d76309c8ef953328f903ae01c8b9105ea0d9c0ef958301d632049e68e31082610543fc83d90ada256210dd2070919070683581db197e15b426141b38e0644920c7d1830d8505a659e8039172253dc30c861d16d2343c567412b96d2186459e405782d23a9c1fc805716ea00e45c89415100e1f6c03b8b150f56192c03488eb031e04ac3e0852b036600dca64921729ee362449b41b3967a0fe401c8b9105be06cc6d388bb16d20d7448c8ec683670b7c14a8b3d07f2045c03488eb152a2a4c5288c7d138a2f445dd88f111e60e0c3408d8907ae254c499891903165b044d989811ab611ac287824d15fe101c17a83b5067504ae03b81691d4e0fe40c7805716ea00e45c894150fb601a4475866320421974095868929ee22e454a8c7d11e2362448c95e92be600dc16f96191ab60e24743418f80ae2dd401c8b91282a201c75387db11d659b403a84930baa182c45c8a9514a21c549dd871d0dce2dfc0db8841065251f445192030a5a121416d876682d3015c01c88eb015e05a40c795e90cc6197c60685250a5a1f243e286890d461a7c1479207006e06cc9c288a72a664cc445a41b3a40e0a3c01c8b911d0e0e24916418f80ee05a401c8b9100ae23ac057818f1056485c01185250cba155ca9393252be61a24ad28e87071206342f1418f80ee05a401c8b9100ae2dd45c688eb015e0084147828507ee063c1ae838707122ebc5678a9317a206cc0e092ed28f907060ad927928f906ce5738b1515fe0bd4ae59527062a14b43e28031114e04240da81d7040a22bc1cb418f85160fdc9d09527030a0bfa0b4c03911d602bc03b830106e657a40b4818f051e0fdc191418f86e60c0402b882b242e008c94e9527006e4c948638a8882d30dcc02b95e90cc6197c6068fd30a4a0fdc1458e812f4101de181807681d700e45c88dc51b7650545c6407782d201dc384870b0f8a54da03bc07704ba10748a0407782d223ac01c807701d65b2caae8805254202ba075c077083e00dc29580eb0fb20edc1e093f481d714ac0b48fe30cca4ff40e0953480ef05a401c88eb04be01dc60e80eb006e4f44af480ae829b070c97340eb883e589a03bc7c10a56565479d406991d63bec3a99383031e01dc1978be500d101de4758efb0ea603ac0c79383029a01dc44981b300722e4402b8b751d4e2e343bb821b1cee1074b46421b84be1c2c3ed93df17c20d64af4924929ee4af4a8541b380722e4447593830ea6015c5ba8efb01d6063c7538b8d0eee053403b889303664f7c1f3852506b2155c60695e929ee0ee41de83bb2a6a00dc45c8ef90e12292c54d9317189e12e452f882d094106ce47593830ea6015c77d80eb031e3a9c0d9830303824ff4950825d083a0f120e0c52d2d76533c7f1865c83672f94a9a83cb050a30320c7c1b327050536351841f10a103ae03b8b3d11d6482c9c187531df62254449843300722da40578d89038203ac181938300d301a4292818f27be009c21f82d11d9a0532075c433112622543a988eb2706482c03b8b3d16d200e40578d8903823bec5c883e9043650545ba80eb0551086e03b88eb1b122cf401c8b9116d2186444a8da7152a318c2e480590ea63bec9c1802307d2041488580210866224c90580af03820c0c9b196a505a217f49e88599295e0c920e0c039172218643ed80571d4e2dd408b94151a0a37946df849b04ee0f7a0d9c10507d217a2063c38719a501de77d875311d64e0c0b487db112600e45c8807715ce031c5ba8f2b26922b3c1b888bb152a294438a84932d0259b475380ae82d305a4034818f8e121c2ca9a88a50f9e14949ef83ca82d303ac21f80690a4a14ac9ef82d1006d03ae5f2830f0a5a322a063c6fd00ae0ff4662407791d64e0c3a9807716ea1e7c37e8057198901de47593830ea63bec4498039172201dc5b480af0f4a505417396a3013e4f7cb668b7f018e107c20e93d1078600dc56785990a564b3c445888f183a2a543ed84512dd229447348716818f5a8c9e18be5094a5aa42968a4b098e502a03bc8eb27061d4c77d803917220c3403695e9006e107403b80c701d62dfc3818793241903ae3b688bb152a29449dd84932d01031e01c8b9106ba4c6c57f83692bea2b3a03bc8a3203a5b2a036c7db0fde4d1c5c6405580aa19d4339895280ab23d447883dd0ff2254a027c1cd008f32a40134039808e0bb45c9804f1a9a2ca43d38641071e328cb8d8c0b1ce62374451928515fe2dfc5a7891316ea1ba45c687ef0ed600e467080552d8e073458a94fd25d201b45678bd11aa5015601384af29fd00e602780470f4e19041c788dd122600e43d58c0b16fe328c9428b75171a1dac1768b930fde1ba47398b4f2e362bfc4518b3d22ca01dc02a8b5b00da19bc61789951a7623c45bb82f905ee126c24c8aad125a29fc50593f11f6a145c8494077809e011c93f80771f9d01b65278aa50e2e23cc0db83cf299501a68c98c8a809f011c02780eb00d222a43c8916911aa0e54277406980d21ec402382ed01d62e345c987ef16fe)) (q (ReplayFast.packedGroup 6 0x2a6c67190990efa2a9c6dd8a5118c6297c25c8079010e049ca1b80df2f3e2dfc02c8b7504ca0ff42499789245e39ecb7e461ba2664f1a30ac5e927fd17be1fd8091071206342f746118b52199c30c8c6e8c1b071cb7e45fd8c8606341c4832303a62964b2c45efa13e17ba03bd2070c7a01da2fdc58906ce2bfa2f8d207114a1da40328e6f279d17be47f846f0516490a2f4d20700ef01cc03b44eb831a0e2436f84eb260e1a942ce8037184e46a22f1c707115e134467b87628b1302445734529831a4e3a289d2071405143e268879306f6249c5e38d671f2d13be4588e2d1832507a04ac79309a218c404a44ed8b461e5c87744eb8d4e5812250c7350e72229438086ff10464a8c194446b870e0ac43cc81d1184e118640a8eae88af1bfc6fa445597c2097cb27443f8926230a1e1c7850df6134465c85010aee42421e0c2f71ca90ef6576860f15dd0eee18081f528720dd4a18931121720c921dbcb01162645ec58243b5962a388c4748b5887331da43988b9a872b097c12b8e9b01fa148c013438f806200cc06c8fec86b31a047a7433181060cf419f889d0296288a18ac4d11cc10c362ec84b5095a43dca3e42ff8eee1f7486e42eda43e1762158c79f03a20c8c45297308553003c013426f86ea1e7c91342618f3e3d22128c30927a9083e18083fb29ad05f6400858880973f6c025814dae864d2a075c0a3288501de25285d680db1c0ca21876680af00e45c8807700ae0cbc075814d1142229437e87030e162dd45bf817d159e01b41078a951aba4b3c305861716d217545a7953d195d083e01c8b9102aa0cbc528848d2a66149482581ad8bb2124ca6d406d80722e440348077162a03ac104814d0dfa2dd43818b7f02aa2cf40be8acf0c3a22e45498a9514a231f4373961b041e0e1c475806d035a36247e78d82841f23cc6168bbb07b20f5c1c190da835b01dc01c8b91029a1bf45ba815502fa2b3c59e861d11722a74524870301ca2294075805711d61fbc0368b8d16d236243a5868929421b042c3940e82fb02440754155a82a1ddc5c6414d81d6015c197807700722e44475814d02aa07440e6972516ea1494613821b004e4a8ca98865f026e1a24a7b816503162da40578d890d8650546d1415580ae053408780eb070e0cbc475803902aa02bc10780372bca1494613832b202a4a8c013415580ae053408780eb070e0cbc01c826f05ce027c11c815507ee40545a5829302fa081a0aac0391722015c0758cd916ea027c5bf876d029a0e1c197807726fe1494613821b05da0caa0a6c0eb070e015c19788eb00722e440e1814d04de0b9c04f8cd904722dfc5ba81ad0eda1f5c2928c27043657bcb5f82ec829b070c1979207007202bc0a695e902a905361979207029a0fdc90b4155ac565712075c057065e01dc475803917222b9c0668b8d015e098407280eb05621f443e985250a5609447d881a902aa3744a6c82a916e90946613825085630cbc903803911d602bc5c68b910dce1bf438595e916ea083c01b82b12b96013495195330a4a197c01394f7184e40540db948085632a24a9f835d05532e647b640eb84c22dfc01c8b9100ee2b9c0668b8d105a03ac37386fd0e161f2c64895cb2a7e2bfa075c261019a015c01c88eb015e57a442a82b1056e0cbc90395bf0a4a309c15482931e4e03aa154c039019a2e34130805711d602bcae495e92b7e1494613885505620adc15e924901ca2dfc19781b705fe0aa45ba82db01d50aa60db8261019a01dc02b803911d602bc5c88ae7171a57a442a82b1105a2dfc38786e90fde07546b5948119220aa41b88aff167a144c56742ff984e00e45c88b4d2a422dd401386e90fde062c52a835d1ad5098602b832f0072033490388eb015e1c0c7608261109a00dc17f9217041e071c0da8759114d0bfe01c88eb019a02bc02b8ec104c2213401b86a30f9a1972130c0571d821c0c01c80cd11d602bc19787d10fa61494613826104a3083c01b825101d5083e084820e84c33ec490b93e682fb481c1b98fd318e60cac1a981ad2a7905563e88525184e1f4c197873305b606a4075c027254654c47be40cd81d61c0c02b88410fa214943e98ec1065e01dc01c8b91240e309c0be802105ca3ec4128803702124d9ca64868902be0554a509561019a1194b7e83731d0d05f6075870300ae21043e885250fa60cbc03b80391722527c7eb826102fa0bb495187691e5606a4399417d90821c0ca4f87d10a4a309c19792071d8205f4b619531064a04dc32f956107120dcc0c59427274e475a130cc272cda01d4a3e84b325bd03ae02b80770072039407582ff061a1494ae58260861b0cbc0138c272cda01d4a3e817d2d8612cc0ea42ff81d6015c1978039172201dc5738b7f0eea481c07282ed04c214942958027184e05f401b96c327a20b7ca9883251112118409b4261865e481c81096c327a24dfc3ea86fd04c20aac96f8a891112115ca3e417d804e309c07f817d026d0bb601c8b9102d222e454a8c6300ae01dc4758059065e572c292852b004e1d94951865f2d8600c417640eb80722e4403b8ae716fe1dd40728057065e23ac133802505ca309c1549521167a05a445c8a95153a318c52482db01d60164ae5804d0a56197c34482ed108a222444589190b0e2da46c486c085db2cf401c8b91006e52843518b4f1b12) (ReplayFast.packedGroup 6 0xdc3128a990bf6024414583ff05be119415e845d280e009a22ed4fd00425aec97686631b0e123c74b845c88df1aa4b0f42d180d218c405b81f904b2309c2258577153217ec0488389001a0c1491785e3096e140416884630e1613d4237457781321aac30044f58b3215dc547446f8b4a00dcb6182df10f611ba231d4fd08bb4f3c45d8a9518fa3a146c48c5285a30b4431294a1006e1664990444b80d218c42fd8091071222dc2254237846e0c4212cc1f904b20a2a225c4b909a2132418b831101ca48ba188d6fd01d2037a12cc02500d218c41c488b705b2167c12c83e506060b44312831129424f042804259812201a445b82d904b20ffe3188e5f09a227c4a52870701d109662cf88b705b201a431885fb01220e2412c80df07fe140425c84c908960c5a1ffc069013217ec04883890926128c2ab84b1240e03a4b6193cf1c2e22ec1938a95036e2944a7a42598b3e22dc16c863104b20c5c25c85010a9e572a12cc0250046208c98684b109ea1ce20fcc0b7116e01a42fd809107120a2c16c82590972134426481f92dfa08de917831683f301a426884b9030e17ec048838903f2309c013832b03a60c5a0fcc18100d2133401b82df0992481c45b82d9046e2a642fd83890b3e53f419283cf08ba22443ed816903f1096616c8237030218c41c4825905be0ffc2cf85090a02032406785570c0a224422e822c87ff061c3188a990712309c01383ff065608b40e3860501924c940748f2f0a0d0ffe31880cf0182141c30288a12eba34d4ae5429f8c62262c30080c1064908de0c08311046e0966a5080370b320a7a11bc30307ca0e2420e967b2476093c12e82592eb60c94a9a859f019e08da188c30307ca13242668037083a59ec91d82592a690a7e31895a90c0203940648508851717a405bc28b00d218c40488389116e02dc686829f131502de68d806907f618c40488389116e01bc14f898b06464f8c48180b70cba0a3cb86429f9a3623ac05b829e85170fec30d809100d20fec3188aff0bf60e2414581870622228c182920707fa132464386051ac60304195431185160fec034863101220e2445b8d0d0646033c06083ff006a13346c281ff1e8215d42c185030e5a1ea418891d687ff0a2c1c48d0d01820fec1918181012201a431885fb0d62180425c84d109920ffcb7e428b85163cda1ffc1cb062f4f3ca6288ba85170e24048806907f618c405b8317114a228c18192071316132430280990d623c5c9b28557094e11941458824862f02441c480b700d20fec2fd88b71a1a0c8c037828f190e596427a970d254e155c2aa83ff062e134423191d6862f22dc9e783172b8622ea27ac1ab2dfa1bfc0ea43178c6214043d481cb062d118e89f8be308c90ffe3188035099a07fc2808503018636142c183ff03aa1ea40d591d687ff072cb2d8f172df90ff631888a505e6228c1818305240e262c2f884c911761814549807901322f4419e86b103ae3c84b018b8707fe2e32106d6fd064905361558dce8207388c47a40cdada22d22034ca990206118c57f85fb00d102de1fd9013201e3baa034c8b7172a02441c480ad16d23f3c0348d1b0c6e2a5454d8c6314be02dc5c380cd2a520c0c1068da91a1902de68d83fb071202dc6d48d0d06560c0c1829207029a358c4b540b7816e403c5ba40cd9a362e341fd8b3d01222b9c1c488b7286e2dfc18880cd016e240c5ba8633103e20740329658819b0fec0488ae7071222dc6d48e411a1a1dec03283fd16e901a65a78b3d16d222dc5ca8433015e36245c988bd1bc621640668069152a2a4c54e8b8718c631f466f8a49231a314cb3a8e4d04f615244a68f551422063a081c4630bf602b445b84f515322e540818b5b0c36158c636461b921e2402081c8b7172a0f3c1fd88bd152a31f408146158c7a185227ac46315fe17ec04884f5071202b421988b7165618dc5ca8a9518c617a430d83031a1a2da46358da88c3718dc54e8a491526337c54a89d518c622dc5ca8b2b1e8e2b9c5b48b5b18d62cf45a78b151ebe252c5b68dfa8bd322dc05744f5871222dc31e80730bd23434057446395fe17ec04884630bde18ec29b8641123257d4219863709ea0e745c990a90c6e2a5463e8c63270623d447886450c8e186c317464795ae1df45a44645a7062e4c59e8b4f18a6320430dc60f0c3519062f7863b0b3a4c1a2f7c9110bdd18ee3218c270c2a118c0c68aff0bf6024490083890c6e13d42f3d74909ff4e0c5ad8b93167a2e345ba866f1b8913d654a8b4f18fa4e0c5ad8b93167a2e3458a866f22f6261c6f1906f1b8a0bd41ec847720bd118e321818d0bce2964613912f1a1e57d457f85fb0122118c27a80370b2e1b7227acc27027213d418182d089eb18dc5498a9529fa2c5466f8bd105ea31f45c98b3d00ae2d3c7e78b8d2a962e1c3078987228a41bc47888f320721be409397ca88c7190c0c685e714b2309c8978aff0bf60e240189255071206343218a59184e189468795f5012253f45738b93167a015c5a78fcf162a183c5c38e3305ea4dac27f84f5228a2dd437384628bcf22dc29485e7053e472c5c945e795fe17ec2f346378c6e2b5c5468b488c6f455c45d862f95aa1df459b4625883a48ec15584648bcf22dc47583890a521a24afa8643031a02445738069167a015c2f39493169e2e34aa58b87152a)))) (q (q (q (ReplayFast.packedGroup 6 0x129424985fd12022434488860d116e184c033861b17361c1c834950c8c3722dcb194613876a438c8fc8b470c2e2b1a306d0790bf9081e1039457108a1f4a2fecb4f0c262da22fdc4cf0b3214222fcc23d050e08fa2fac3db256e2a9a2f8c7a50be9115638584548bdf0c0c8a045e992b6268c0f3425b913a225c6178cdf04b503760c1934101b9179eb2b84b509190dae7f08ded189a1e2c4238f0a86173f04ac8419390365642047c17706d6064c04780be829b0c2c0a645e39f92549491b45bd8dfa41422d2c3050e0e229a2c4c1c32af915de1808fba8aeb0e34a3545638e06212c3ec4507a682558227fd0cd2e0d13d640c96a089d701cc1c681d11a490ff625a83fc896f22c43af446f8f320dd4913446392f25362230c5a10ab111766788c19135a00da029c15f00a5116e220827307c1112e2ab872f29b1111637f87012df90c5e1848317006d10c60e8837508c248ca1fec8150e7105660ac812f07724a721dbc1c3018d0ed6561861716850e86918967a8733049c3424365a79e22e218bc4272a050c5645188a509963c72188d3cf1b750b665c88b75279a2dfa168c25f1ccd0a7e3f687eb1a7d0a5e0ba816f1fd50a2e73f8bc319810a0644d8a9317a20d9c3a39037198d096e6d585ea84b332745a0423796162d12106c73d26a21c620fcc08306ca0cfa0c3c3e5146105a678888f082c3190c910414d86ae4b741a940e5abc24e12067c7a50a0100be5bf8b750dd200ba064cb111606338c58040c38f261c0c12d40c18e0a1c1c9a240b7870e0ac2034c069016e18c406092290bde22bc2689171290a2a642fd905b1bee13fa060c38900d202dc0c68631153222dc060869f01ca29644c58c270192112cb3e83250186141c69a95f2818302dc2f780690712521406083e5031a2a6431885fb012205842ce80cf21be1b7445d86890d4a2a5401b841d08ca2d6c5c9927f2152053422d4161816e17bc0348389290a030454c85fb0bcd030603480b70bde2a642fd8169184e03040b080c909fd058631886d109d50326318898b0bf9030605b818d00d218c4048838901921da49e7845d018103262fd8aff00d22a6405b85ef076a2e4c0b48c270c62024445d816101921a244c585fd09fd05860b08b9282d302dc2f783b500d2063454c863115fe17ec04883890b3a2e4c36e8689019e22ec0648161a1523202067d3cf09620302064ca9513aa2b9c5ad8b1516fe49fc854865505ea0e84ac140c18c621da49e7922f0a02132418840b780d218c454c8aff0bf6024405b816901820f3c61383e50a6e032438784b1078653f406780c1184e02442fd8aff00d22a6405b816907ca0fe406484b10c621da40b0859f1046230c98685010ab21bfc266853482c302dc0348631012217ec57f8a9902d2030461383e5019212c41e185890efa040e3ba8b78819f16f445d8c81152a2d6459d8b6716262df430885a90c320bd47c589d71bca033c37a803b1ec103261e785bd0192061c45d8a9518fa040c1db8b5911d205820c3d465138e398c9e5914f18a9058617a83cf0b7a22ec6408a9516b22cec5b38b7318fa16a430c912318a503262de86310b3e0324268878b036614042498f2b2b6d03262de93cf11762a5463e8103076e2d6459d8b7d16e60bd406440cf91762a545498c7d17a2040c19e8ae503be2df2064c5a911d23d2a060c0690712032406084c92c1d03061c480c916960cac06080690c621814061960f0946140c2a68b568193030401280b700d22a643188aff0bf602441c488b70192075418a84b102ae132437f8491261a15342a885230732140c45d8a95152631f45e880cf045a0c9430282f300f2371c19e8dd503be2b9a067c0cf02c1055e903820c819301a454c80b702d217ec04881cb034e06ac0648157279e09620abc63109a222bca52960301321ac2064c30507120c940d581a9039602dc182800d0182008c0b48069153217ec04883891dda0324457800907960b440ab416192360a5a0abc8b70c62118c18b84b90c02030c98987a903f22014aa440c98c62026430084b909a20c5a060c16900d218c41c4828b0182061c0ab81810d623d0406480cf045a18120abc187018201a40b486310712055c06f860500de228c5a58027050e0a040e384650622058400582370d61055e0c380c100d205a41458a990c6202441c480990d623d042ba8583018614041958157004e0b6409b922f094e574a0abc389065605a40348aff0bf60244010828727420a040ab846511160ff411bc3cb26c9061e06080b700d205a41458a990b7a18c4048838913160a7cad4860101320c94191965900de030c140828f03a60a1c0ab8507279e11941e584931a6a10c422295b6818301a40b4828b016e18c42fd8091071222dc25c84d1099213342378237030e009c0608603045a18345a540c1818203a40e3832a846f0e2411b446f87121ac42fc818102c2037c234846500de4dbc48d445da45e129c18842d9a58a0752168c29f09720c5a145c76902d202dc54c85fb04b322ec54a80ad16b62cf45b486190ac507e6234888308c905a645b816905b20a2a0b4c0690c6207e412c8c27089615dc54c8aff0bf60e24168831108de00dc22e82f311461814145807905be1194203833b13a22a7c0b488bc88bb0e240fc8259184e01a431880b7089615dc168831108de) (ReplayFast.packedGroup 6 0x1fe447c90f3148a14e4360490da20a2ef48044455897e11548b7483da54604da376c1e31cfe38c42b6883c8d9705dc0c7465f80722cb475c45b793ae3e2c5f885b7124a446a32ecba915e6357457a4455a73e20f2145c6ed0dde5f2a13ac039156e2becbea8b24841b3b8c3b686ca81df1674282405780ae4a9202ec4932575012652881e503c6225c44a8893051653e426084bf126a255c4fd8a15132e1634430827513f20834077849d00ba0122145cb7705150aa63e982a90fa1018e0319560865f48ac41e410f912e0d8c5ea955680af4e0ca7e84550216015c5f2953504be1c2c08787d91996231499a852b1f0e514c217410f807253f422a810b27a22e345c9805717ca54d41978b75015e236438581051126043caf487c1006e197479382bd036e39dca40860b0f9653da197c10b020a5774087c70b2d6e043c01380371d223c9a02bc52d0cba00e446c94fd08aa24345ba8155172614b43848105065e1f6c7538b8d015e015c9508b2904ba313c3ec8b7f105a1c84573890f1172555c32f8aff05225a42487c7db0a5a1c244498a9b121e297c01387450aae40ca32fc52d0cba00e4a7e8455020a2e44013832f0aae182c2e994f688ab326ca7e8be527ea197ca7e8b9300ae48c41f7852508aa54da32fd4fd17ca244c3e683cd1fc6197a489c66529fa3fa4a9b491186de2b3a487c893152a2a6c5288a5f0e2a124c50f490d8216041429687092bba3b24af280271e7e00da485c61d0b8e172402f910e921318f45ce490783ea22c408086fb1ec51ac670388b30612241cab095351d361ac431186028d63440c3584907861206c4a29835a920b2da446c88bb20621db446b8b7e89130f3c0db826a80a7481c4c584c900a630ea18cc31909110aeead48053294906a645282ba832306a4be040d381a606423cec70b0f3923fe1848ef91b4a549247ccc7d1d0523de9188d0087730ee4ab048ed8612494246ecea3004d236e90f830c91b300e45c848d7917a17f430f8095159d15f674587d70fa63fb42be80d891ab20ccb6a48d18f462f02467cbcf0f7e443a466c30106ae4b1c91b48c99f7e4afa186c5d9061a12d43979696918f200437e9494918b1c2c96d403b807e00ea45bc30121ee35dc57b472786ee0c0487b8d7724bd198e30f91e51d290d3690f87270699102625a82ec852f1c0437d88a1088a59cc1bb866280830bd42048a9515262a7c4e28bd1127e4b4c1d683af087a10ec1348041052d03b62b080ec8f43253c887896d0f4122b60b78147087922ae26680368873063c0098439043d22a603994c28e831d042f5489f8606335a448c3e506060ca4192838703a91fae33e87eb1b751fb63f683d7154d22160a5895691070c041b988b3022231cc23280a3032121ee1b9830106a521e6459876690cb06dc5e7885f8fb6276242dc16b00fe02e242ac71722e642120a3c14702964272428d1370901211691884b50e6f1cdc19085d8862b0ca419281d11fa9032e0658314905f032ca9c46d191121b4444548278b461e5c44743958b461e5c44342a984ba095c1ca80370a3e486415441078aaa041a412c42326e1201e3fc894c8f8f5c149ae42b1870e0ac231ccded189a440c353938a82a30dcc1808fd308ca06440a8803120560d4445881a6814f0c0424686bf0c72246485286db030a1f1c22487cf25aa07b445980a706a11f3e64495388f970c842ea47c78602123417384671fa647ecb164639831a18e48528c270c291f160db93370bb11f0e73293328f730b9c98a46cd8f3e07443668f49167d1ece2088bc08f630e343cf93548f5333cc03445cb80b6172a3d3ca9319be2a6c53f8fe524fa38e486e47a381120cec0a590988f43172c27d80608f3b0c3c791479b8df622c408088a68f1f1e1437d8cc50f1e2b744114795aa02098a3c7c7850df633143c7879195ba321a3c7c7850df612cc3c7966d20a11e3e3c284b31a3a072c37d8cc529a617645ef97812a650d2e1a593108f071e1445886fb09a2028ca9284a71a3e12423b9c15f20f90c562e985d5095e573210dc2e71082221424683150435054e173846718e249040a98c188ed73f944198bc08bd31ba465f939f0bd11d9e381963a8ecb0d7455b8f490ea707dcb3f474b8006417a39ec1e5081e0ce239aca9f127e2a4c5e88411180a10f2396c85d132604fe21d813f08850f268d783c88d9f18a436747258df605f442093e08e470db43ba81df11762f4c94946d987ba577a2a1c7f50a851b4e0bd844288d31fdc97288f284ff06341bb83e5083611a448c827e8d9f22cc268878b1ace4314aaa46cd888a51b2365cb5f0c3e493c5968ac48d8b01bc2228c1e8d7f0dcc2d0859b1fa64dc235dc76d24da45cc22c46b9999a40aa15dc7070e0a5bf4be3403b80760cea102c183012e038a101c203040a4e1c15d8f3a8d5b25b44ad42b1856257ac6ef466ba8e2283a168c1ed05a1198e566923684030acc58641a7834e0802330cba30c6d0c16182928a8ca34a044e08aab0ca226d2323ca17178519163ba8747117d1906591836315f118ee8e591ed1a3652fc1818f5b10122f2c4078f3500ea12342288fd125be48f2319cded115e13443558b5481570fec05589028c5f38145c6462586f604040fa935e80cf019c481461b8ba6184e249860d96ea2e1c8fc8b8c80cf182c2e9860b2382)) (q (ReplayFast.packedGroup 6 0x2da44a587dd24e60fec1c28493036e18541358acf1e622bfc05d978305323ccc5a78623189a4d646f640bb96d22a744be8a9b14fe1a246f68b4f0106176402c91c301761af410b886895bf1e7c2598ba511b641e40574add9f0e0f1a56bc5a902cd2b464598608958f22ccb048d2706a92afe0e883752a992ade51680a0956333642d187972eba562a557c3772e910dfe1bf9470955b1c1426b849088bb1bec3c0845c8b0314242c0924c9547061460c4aa182161a8c0504a8f8b361a843704a8dac6e00da545c5a31bb52a1607f85f894df1e6453742498926375a0edd30d2eba51da0d2c24903b60692540c325065207441cd4a7d86ee48bc29d4317915e39d468180a313e1094618488b31c0e4bd4128967b062e293c266944894f712c42538c270a26118a53cc1df2d9d29ce3808e2094df074466c834d0e7129b6516956094d30c941918a63ae0a064252ec6fb2b4d1f8e4bf81448fc31f8c3f08d3e94b75b7c182471f88de00641b986ff243e1c7c12682eb0a0a160426d44579bf222cc22b85e280a3167c0284a5986e63cd423184b50bb2487ca4a4a5788e22492128ca2d0dfe229a0d7c41b078a0944b1c8467035e592a0c8d0e52cf606421c7c03103220e3a52ac3f1247a325cb82832506520dd496f4a4f8d561aa401b4a4b8cf636da523c7052a4a09c2522c15b0225290e0b3950713c529067d38d872c22028251fc7072b4128ce77f80a094630c241f88fba81e327544e28f5f01e25dca502c05b221d24de266860883531c1c382830106ee59cca0181a8925f3c4494041e193fe281449481e1126916de19c81e322e616da483c6f1230e521a40cc79f0e7113a61ed894c86bf183c45c866f177d0a06044828086af16a4886917a86a72e84497835f126d0d263c5834883531bec0d442f18f160c0451788b106ae0d4c9df834302ba1bec38290b9006e0bc4192842509d2241c40c8ee4945f22c438381fb1ec52546431854510cd241e1ba90d3120e13a49d080271052100c1dd41f383e618aa470c62921164d6c01b42b9a5e20ae4088484f83121b723b7c25d01b10a2e44c828a8037006c427449786ea125a0e0c76f0381015647080548e4b09d44a84145913a0512352c7810e49054e3c6815284b7226c12d43ff927a2afa029c62300a50d267e283fe85532314154434386860d221c9c8a307250a5e37f829689b31a9426c49e1915e278235ac0211d91192e32586b48013192c004400b8c96002a297c64b0a5d14d632585348227192c089410982122d6a516d53516b528a6a988b5a8a4f149c5ad465b8cb62d6a07fc0ff16b504160828b5a8217042c5ad45218a422d6a355c6ab16b51a8e3518b5a8d431a845ad469f8d3e2d6a295c52b16b51aa63548b5a8a3b14745ad452d8a5a2d6a292c52516b523d6475805711e9257647580571b890a2e44d828a81eb19bc07a45398cfa14e208fc8e1023d070600281c081c30e34070495192a229ca46fc6312945051644b81448e4b20043924153870e054a322c3670c89205e461881690fb21f446c47898cde1e223bcc91512b91abe3bc979e862b481c18a405380ee014a10dc7a504350d861b086ae8fd7237c3f547ed91be1fb2053c387014d18ce3198f8087ff02541ff406d916201b2277c78b09dd2896473936a9443187488b4a1f80ae314a48bd631122d286e568892e93eb543446c48e39386354232fc65f298d11e64718478808f18d402341cf8f32073a1a5c54113e90d261a4834a90b70d8442d44598eda11622f1c8b30bc51176458845c88631e5c2184a199f92411214cc473053114ee1bb853a871f28c41c7416182c214022f8c3770be10e963d283a494071c0c71747518e0e1d4247dc38d11f527ee012974c916f40c446c4421884234b2187c377116d0a5e903829685a30c3c16845fb8f1617ea312c7930c4909861ba8260830f0c0c0c340d9861203624f9c62321cd27c61b9902a93d7211c9b442ef8df60bba4f3c7851cad26b645889ac93cb211c81649e18e0631024eec3751e91276e1c38cfa822b1e1408a49d38c6a3bca0e2c701038924ae3818c4e8d9b0e3436643b5876a245a320c64112550ef61de892e85b7203416d415582aa23624e8c7071889273e861892e939b402c49549219cc624824e4c6fb2f89271ea3d893093873cac46c49bf9dc6245a4dbcb9f1241081600b8643040a07d400b86648917005c3c9848a8ccb1e4c24590271a2117e63328b5a891707d40808d330bf2465472442b581364104540908b03e251744db82b5057a22947e4848b0fb126de459809b07020d5a4dac8a511661c1c0fe8705136104ee0cf813a936354941ad406381d2018a18ac027254630a4aa381d4807300e418a49a780723bba16cc03905b1269601c9552800f00e400340af807202ba064c039019100be01c802e813f00e404f497b80723d624bcc0391ee525ae01c8eb88fcb00e43f2495d8072290a4a8c0392981252e01c951e929300e4abb4941807236ba49ec03915410e6e01c839a923b00e448e493780722b8a498c0391649248e01c89228c9300e4324492f80722bea495c0391711246e01c891a923f00e448f492180722ce245ac0391169245e01c8b70922b00e45cd49138ba6124c9dd490f8386576a32bd0831bdd05163298657028a4cea19fc4bf17863004207833e8a73) (ReplayFast.packedGroup 6 0x2446181891094ab051c89a40d593b2035446c40d7a47a50e452a92df2ae103560338e430fb60fc41818b29170e2cf45c68b75169e183c3bb88b924e62a5454d8a93036e294453f8cdf1fa20c8c781890101a2035c06a8493071a2b9c70685870dba140c3e0c6891bcd0fce5078b3a857b248c5c2869f01422d6c29683f304ae042c01b8a2d17ca0f1415e95c48ecf22bc3b343f58e062db43e086a30d42416457b803707ea041412e967b0fb214b45f24b99a40e1ca25cac36305ea3a7c3d192be97230a9c59e8fcf169e13ec0a392bf12ae27e49dd4b8992ee20fa5c2c69f124602842928105004d1f06426884b0f822dee351803696f35ef48f987f316e342144334b6d8e061f0482c8aca8f8321344258037021617e429287c127b52cee4fc8b10964716a424d907a96231634a2d4af797962c42565c1670a4a14b45f48027156e04148854a4584be3a7251fc6fd10122b8c4818b230a4a2fa24f4c69712c304f484c493d916207ec9f249238d3e059a488c11114a90c3618689d892035b7cb8290d89183102c84748a98af214ba34dc9610d35206e29682be8f5f0a8c16c4659915e56a430184d7147e03a231ec7090a461f4227ac52513c6122e59d810b27a110263c681ef0ec10e9e1c0848a861b04146434163884e058a134d7632a260ed43bb90e284b304d409780f18a82176203ec94d0f65019e03390f70e6e01f206dca9515262a7c4e28bd119be24fc21d8b7515fe2c545a78b6902aa0bd439a88e9075a16bc51880f123e209a4145407d965201f4186806721ee42ac49e84090a6e0fc41e788d901b622f454a8a93153a184c4ea8cdf14922b3c12c921512462c545a78b6910b2102c8b585af146205dc71d8e790d8d0966855952916ea2c545a78b87000e2da437585af09ea28c44ca850d074e196203ec30d00ce43dc85584af04b210241f883cf11b2036c2ec8059063a290c29285212a66065c4888b29127a22f454d8a9d0c26297c4be840716ea2b3c58a8b4f170e2da45bf840b22d605dc3b680b900f201f41a88bc303ae568a309ca9f127e2b3ca28843c8b1322f42b1ca9317a210062008b2884b3019c1f895af21ee0f3c46c80db061a42ac49e88bd15262f4412c8b29159e479c5a74553915e1692186c30d00cd100657f8acf162a354c5a7430d88061004023406780ce404c03a8903100648549c28922844704cc06c859715ed06ae6b4856280ef101c91e95ae80cf019c03b92d7036e01cc9c2830d115218f446c86270bb617f4249822280cf019c3d781aa84472e1c5ba89c3296506ae0339385127a154c18688d912062f64a7687db1036088c1808329064a0dd46b192a70356176424984b711b5088e2ea85d9094a137c9038329064a0e6c0e182230ec222d44f44553a70a248c480454193c63e9c050430b8aa62a4a0c9d42306d5019e03380750325019e03388d901b60c2c83c86131f050ffe5b48b2916ea2b3c5738a311e3108de5a08a3107fd019e03a80670327001c656890280cf236406d86b70c6a20bc5228b6d20f2019c0c9909f0b12269c4608a9515362a4c5288a7f19be2ca45c38b7512962b3c5a78b8d15ce2c543ee8c090b5e1e9c7ba8e0d12ae1504846419380ea011c0c98635105e003490381c71282036c46c8067148a2db448181c7050a2b2c48a88c115262f4466f823716522d3c57f9421162a30fc9be4acb801a481ca118aca96db290c52085d2948b036c46c89d90f224f5c30dc6350c3528c63458b4e922322c42d246bd8a4e1af246dcb752ece2dfa186c901061a248a39bc07316f51ac618088b30c463be49618ed52a4a13343589561148a180a204d0f7103a12d420487368b13070ca95454f9df24b0c194430d90265a5c18688db1206008c01283211e51044e01183010b121764254952521825584ab3811281b7236406d814e844b0c04724940328461e4c1a1414f92222ca206dcb7116f2008c5b6830106ba32d40398a310aee189c5c281c30bb2153c25496732ac2053c06d822506a2559c52681130d66059a5c2c8d916fb2ca41b68ae696f712bc8234b79a03a2dc646c8b6d06020d7487b8577064a0c8c03a8027039a1d4a0a6c1ed02992db65b388d88aeb10042ba4b67965224c61b18afe86a70d4c5d189308297052c94d48fd83f605323d9c40f0f650afe25282be885723f4480829102ce10ac0504b5b8a56059a2bdc59b1e4a3074099857b0dc12d660068f25183a008c2974b578f323ad21bcc6fb0f0a0de25a8c8af1dee17fa11cc7a504712d3690393ed2a652296452870b0e123eda5a4d72514860caa3ebc5250fad179e0e893bd0bcd0aa61548bc8967f0f9457791b71f0e00dc0858dbc967704140c08f251459060629687090fa102660c08098967322943848a2d07952c2e577852526fe278c0b3815b16152cae2958f86964b19dc82e85ce9647579401b86a302cd2c4e8db8703118a1f44295852d0a4a3e1c01b93df1d392bbe381884b15dd2c463e88525004d2c3638a871d0dde09dc86d4b0b806e4f9c4954b058b52369c30c86671a792c0e29689e295f7075c8304099813218c47674af98c623aea57bcf410db92bbe29587d095cb1bec6784ae38a561af6350816680e350940389102853314940b340e381c62dec36f40bb8f562a745248a9319be2a545288209134e16ec5ba80af000e))) (q (q (ReplayFast.packedGroup 6 0x1d9c014421d91662444213842511c10776268901b059903563148769122a1344381909680932e1440882bc80571104959843c8053002403388d916522cf45c68b751f9e2d3c307877711722a54014835d16fa0dbc1b18acf15fe190c1d38017061e2dfc2ce880f0dd2114c24985590a06148c10e4029809223640338b75171a1ddc5a78b3d0c1e22e454f893f1526337c5e88a9b14be29fc54a8c631f9e2ca400486b711d60354014802b0f4e47443f987f100f2077412090d515ce50c45bf86e9189109062af856119c5077658a88d90c1e2ca4ad78aff226a0bd46a980870516253c8a2896d11d21a1c030913a805300245ba804901aa2c5446c8067171a1ddc5a78b3d0c1e22e454f893f153a25f45498bd11536297c53f8a9518c63f3c59486b70482077409c8029081a44d41fa8ae708762dfc16c86e922de1aec1968a5106ea114c249849b129a34fc4d0837f03ce23a496087db05fe5a5a21dc8b101850fd63bb8721059e1f720eec8d90eee183c35b81dd09f644d408e8493080e102c167895b15ce251ca1c801516fe05c46608acf0972190c18780172a89090658a88d90eee183c59495af15fe44d417a87a303bb2de43f897bc81ab2c5446c8067171a1ddc5a78b3d0c1e22e454f893f1526337c5e88a9b14fe2a546318a511f9e2ca43d586b71fca03540ee8b7f106e090457382cf023a0fcc20684410282258208ec3d3088604740908cea87e7255c335801d07e5090635b8b1503ba2dfc46c8777169e2cf430788b9153e24fc54a8c6315263f3c120840d226a1aec3748c6314a21ddc30786b711d60dd42298499093634fc1bf88e90d0e49ac89d8c2d00b206dcabe424184121adc0ee8b7f106e23643bb8b4f167a183c45c8a9319be3f3c7f2882d153e24fc54e897d153629fc54a8c6314a21eac4c9895b12ae251c38e80151722124c24d83f3022e05c45e58acf0c860c3c00b859d0c7a1564281821d8a3e136a0eec8d90eee2d3c59e860f11722a4c66f8fcf1fca20b454f893f152a318c3d588eb0e761c0c65e8ae7059e077495f883f081a04fc5388977226a35f44fc885083bb23643bb8b4f167a183c45c8a9506020b3c54f893f153624ec6318a931f9e102c152821d11823efc89a844123560f3c0db81b906460ca41bb8059159e099467580b30932126c88786871eca0bf44aa40d5962a23643078b292b5e2bfc89a82f5172a1e8c74f86bb0cd5012659488d9001201245be836f06060fc48268ace80930e7446c806716ea2e343bb8b4f167a183c45c8a9f127e2a4c66f8a9b14be29fc54a8c6314a23f3c59480090d6e03540248aff04822dfc16c86e91892006c21d8ae7059e07743a28a5507e910ee46c8777169e2cf430788b9152a29443748af715fd0fd620c91350cd5090646c8067171a1ddc59e860f11722a7c49f8a9319be2a6c53f8a9518c62ca435b83f5116227b4591824116f2156c34a87a723a2338c3ed80790abe46dc86a803715ce109c8ed424191b204e44f480c32e690126033800916522e345ba80d511b21ddc5a78b3d0c1e22e45498cdf17a22a6c52f8a7f152a29447e786b704822dfc16c86e919822ddc6248dd90876225c8fe87a300924a22120c8d900ce2e343bb8b3d0c1e22e45498cdf153629fc54a8c6316521adc1fa88cb164627b45bc885f0f4d03561ce88d90eee2d3c59e860f11722a7c49f8a9319be2a6c49d8a7f152a318c5288fcf0d6e3f941208aff15962dfc374883701aa2bdc5918ae7059e27a44ab8419226a0fca57bc3f110ca54aa565c82d073a23643bb860f0f5623ac39d870307ea32f45918ae7059e27a495f82a7054a44d4a3491ab07c127a60a389e90881090666f8bd118c6294446c87770c1e1adc1208b7f0dd220dc21d889723fa1e8c4ab83f313db045c8f7443b99be23643079145230a0bdc12d8bc311960352120c39d0c1e1eac475873b07ea232c59192bf058e103c74f843b2272226c1f08277231d040638188b10f2607d40808f62847f277c11f8241039a3f5a439c2c72e5644e4add471d933244d44fc97ab003a126c38a871d0dde06fa418cbcb15ee0094b4b47dd8fe61d164a88b708cd72f044ab894d13f2126c705454b8a92152c6bc42ff8b3a0ade292855881ab0fc418189d9202620440828acb2cf63aac35080368013019c00480d511b20666a948b3d162a19ac59482b716ea2e345c385dd0c1a06645d782ff09262a6c2c38a7f1d7a564c3c98ae68cd72e345c38b290d6e20b4a0d8831079a2b9c5be8b75171a1ddc5c386eb0fba18345d78d6b0932126c54d8a9314fe06e43358e0c879b13441e6466b8cd616321e6d753059b422c5e240d5801254a435b806711b22ca45c38b3d171a2dd47e78b4f162a1f743bb86eb0c1e4ecc93997cd152a2a6c54982fb14a2299453f894b0fce1264a388997141e03542c688311a8d03562408e0d059a06fa004cb2911b203542ee80670012066415bcb7d06de0d8c567919915fd06665bf8b8d28362e1c5ba86eb0fba23643bb88bb1ad6183416c8a95153606645288a7f14be006cac987451f6a06fc4f68872818b13443148bc513a21e4c353908b218a5294ba98be52ba6549415b916d079900261f8830313b2390c0048fd1064624040628fc28013276472183f106060644147838f004e5c342ce855712463af4004879303a9) (ReplayFast.packedGroup 6 0xc2c45d40498dfa202431490110f0a134445783c310963f6c8628111096214bcb924029803a0034004802923d200240068029003a54a403386cd04ea012459e8b8d15fe2e1c5bf8b150b520bd49d8404983a21b343cf862900ce1a7c050842b13165c14b9c8a80805318a43c284d10df6425a00ec0092e86002400e804900520024006801d06121ca45948b8d16fe2b9ca108bb3153629fc42f959a80530024014801d801a18a400483f1060600740598b8d15fe2e1c5bf8ae72842537a059c30307e2019c3cf86cd03a22a04b828c9721ca59ec2278ca113be515c01b823b02ba180427181c521b21ce200ec78509a21bec45780c502f204a2006c009001a007446c8b7d010b1e7c56681d12d8a04d4b9c8d2880930c241ae83f100520c94191875300de06440e5838f02ae002c186401d91b2003400486b700ce2ca459e8b8d169e183c8ab8a9b15262a7c53f8cdf127e021458a80d500922dfc3b8810d187e02cc57382cf003a04744f4959b21aa25443a2926d0b1a102c5e640b38dfa098200ec8370c1e455c5498cdf187e1dc454f893f153624ec53f8a9518c60b3c08e89e912ae2624507810f003a0f44588844304f205ec10f8de101661d0c8ac410f9a7e03ac2a58a34821b2024481801b21ed03560428b1500ce2cf45a791571526337c54d8a5f14fe183c7e78b8d1652003419686b7170e54a4086942116fe1bc43b88bdb276231248b797bf05f60bf406a8929058e0b3c8c4410d970e019c59e8b4f22ae2a6c53f8a9518c6183c5c68b29001a002435b87850df6098440f8ae7021a1df408b8403021e20b486a97b7048203aa087c8b10df61e144d6875d127a342c265817f01f620f2042c067165200340049743167a3f3c5a7810f22ae2a4c66f8a9b14be29fc3078b8d0d6e2e1c52e942116fe1dc45ed8c3f0109043e8ab8a9319be2a6c52f8a7f0c1e2e3435b8a3f14ba2e1ca108b7f0de21dc45ed8c49010b5efc04280d481d744dc84240d5a2ae2a7c49f8a9319be2a6c53f8a9518c6183c4a888670e8a163489a8a0f028e0a8c4ab4085859e00a45734049901208cc2538ac880530fc4b62400d8012003413a86cd06a5003600688d88037167425882b6801b0024033800d00362cf45a7915715262f4402587850f3e455200dc0092e86003659486b700ce0034a9495af170e2cf45c68fcf169e2bfc58a860f22ae0bd454a8a9b15262a7c9d889952072318c2798a7f17a2337c49f913525a6389c6a987a3010e01244968929124a26344d087e110e649dc0f4400d8012019c5c38b3d171a2d3c57f9157152a2a6c5498a5f19be006ca0d8b7f0de21dc46da8a171cfe003447288cb230a2f0a00dc067167a2d3c8ab8a9319be2a5457f8fcf170e006c47288cb09e600a2024c8331fca1dac4ad89291402021c23f85ea80531cec0338b3d169e455c54f893f1526337c5e88a9b14fe2a54631860f1f9e2e3400493d90e1e1adc18183f113b21f6c643802924ee2b9ca0886cd09262a0402c82648053045c1f88303105a20cc7f2876b12ae2624014840700ee325c09683051502530c007820109964182014c067167a00a405688fb02f6380c573402995fe2b3c5408bf30106016417c8bff0bd5006e004800d86060fc418689d9078e59ec86c881d1942113c00685310bf1002646c8b29003600a4004836f00922df415a8ace809324c400dcb29001200a406a806711762a6c52f8b8d0c521adc0248b3d16ea021445980eb16fe043c16c8cc10972006c088c69f0bfd006e0eb8a9b14fe2a54528801b14be33043748b1518c62a4c47485a90706275c17e92f1159e242c338866d059e43542af8744821f0024014808501d62dfc0248b1516ea019c59e8b8d01aa18a408788e90b5220dc3748b1511762a4c54a85dd0d6e0e0c4eb82fd023204e40e48acf02220ae421641c9881a22ec54f893f152a318c528861d02d62c8c35d8441087a217416783d321b630b2087c8b30d3e248c301852d20525492075c10f039203aa042c049162a2dd40338b3d001200a406a88bb15262f4454d8a5f152a18a457f82f525a6389c03c81d7010a07745bf86e9198212e430093530d3d07767f3813d039321348454085801200a406a806711762a4c5e88049162a2bfc71381d725a60bd4ad78b75167a2a7c49f8a95138a29445c68629105a3a7c09e8b7f22aa1ba40f18835039223a434f80a101ce49ac1d593bb185a07746028735010a0f4c46741dd978226649a841c980f22c5417a8a9513ae16a49e2869f1246028409c807f0c061494a938acf039215d4013413d89a24762075c10f01d63f9a087c70303b901260148067043a2dd415e8b7f0dd2002401480d511762a6c52f8a95171a18a457f80491982365c25c8ae700ce294418183f110ca3f44191838d2e0a325cb3d842f26ee404a024cb75001200a406a806711762a6c52f8b8d057a2dfc57f8b77167a012454f893f15262f4453f8a9514a2177435b8835027a225c4f683f30822301439a810f0676110413981e3010a217488793ba827b22ec54d8a5f16ee1ba42d48a9f127e2a5435b89d7230a0bcc17b811908220bfc57382cf0e4604f422042ff87e22a744be8a9514a221947e8832300b20e34567861d10b5046641a85a9153629fc54a89d518c629444c9869b07e624a433884990caa04642e642bd8012)) (q (ReplayFast.packedGroup 6 0x2e1c00a80772a5200245b48b29023a019c13e8b3d16ea186444a88e7112e2a545288b7f0eda1f9c3448a9b14be21640468acf04c22b9c504948901722d3c0ab8aff11c6560c62196d9217d02e654e8a491526337c3498ec5126a2f046a28a151f3a063a046ca9514a22cf45ba8b7f0eda1f9c54f893f1536297c631861911d605dc52580b9048a0f844a68b4f120e3fec8f34077970e00541538b7516fe1db43448a9b14be2ca403b836f06c62b3c0ab8afe80ef2e1c00a82a70bba2a545288067167a2dd45bf876d0fce1a245498bd11536297c0048b69165204740ac85ad00ee2c540768acf02ae2bfc9698041029202346be897481db2e1c00a82a700ce002408e8b2916d2056403b8b15113a177454a8a51167a2dd45bf876d0fce2a7c49f8a9d149225f454d8a5f194e18643758177048a03b45739489032e19ec1e9817100be1b24221843d12be084410b90b30752258c7ee41979536297c69f89fd03823e62076c06700122ca45c38b75002a2dfc3b68b6902ee0914153811d02b201dc58a8a9514a22cf43f38689153e24fc54e8a491536297c30c8859041203b44598301114e065c33d83d30d92241c169843d0ac222144dc41979a7e3e640cb870d091e2b5a076cb15153e24fc54d8a5f16522bfcad78a17008200ac6be89ba80ef22745ba8b7f0eda1a2454d8a5f152a1bac0048b6900ce2cf4594811d10b202e4567815715fe09844718ae70ad6560c0ef87b300ee3f7412181b912c902e61ce85dd152a294459e8b7516fe1db43f38689153e24fc54e897d0c3223ac0bb80ed116624440f48427084a017c01b80b900f224da076cb7516fe1db40bb8245152a29443f38a9f127e2a6c52f8a9d0c322bfc50b80ed036225341049583216a238a122ca9f127e2a5452882c681db05dc524897d0cf6017c364885b01d906c61f092cc82b32a545288b3d170e2dd45bf876d0fce1a2454f893f1536297c6318a930c321bac4eb82f3056a22cc0ab88a7159e05dc52581e9162a0bf417d824506ea2b9c5048d3f021a0dfc23880a112061c3420181b102b24782122c2fb05fa2994375845302ce443c28687e9048a1ef20f4c8eb073a244420381e8856b2dd43758a9513ae29445bf876d15fe461427982f5162a0af4567826115ce282415a42bd8eda2a7c49f8a9514a21bac0bb82bd058f1fa43df8c2c857b294415ac10d13b10a9e0338b3d16ea2dfc3b6800916d218643758fcf169e1a4c096829d04b72c540338b3d00122da45498cdf16fe3b1430c8b29023a23ac12d827d96fa0dbc13e429d8dd618643b6812d1526337c7628a9513ae2a6c52f8a6518c6294417e82fb048e45649cf85e901162f045048f9d1215091e25f8bc3125a091c41d8a0b0a7d096e54a8a5116ea2dfc3b687e7153e24fc5498cdf1536297c63181190d7644d41f08d3f120e255a096ca9513ae2a6c52f8a9304b646142798646802b00245b480671652047400a88952a5204b40498b7d02522d3c06bc8b1167a18645ba8a9518c63d4406b829d084e10945678c190f1606a4685412d802a54a408e812902590a8e1a48ace825b2bfc0338b3d00122da430c8015112a54a444b8a9319be2d3c726869100fb2ca457f836300ce2cf40048b690c322dd454a8c631ea22a7c49f8a9d149225f45c3811d10b20c0c1f8812d13862b9c151807d0cf605d489a818f081e2f3203eca9514a205e403e814a82f31bac3f4817882970d8c54f893f15262f4454a8c6314a21bac19d83390296021c0ec87a0854702b43dd839b25f504b6104812d04fb0984567412d953a25f45498bd102ee020c27f40158d122e1c594811d0012019c00a809316fa04b454a8b6916ea1bac7e78b4f13ae0bcc3488693152a294459e8b750126270c3f38ae7116209f456781a9114d09f654f893f152a318c54d8b3d0c322dd414e8b1505fa0bec13e82c3121619ec7ec429d953e24fc54a8c630c3223ac1ce80d7080e44d41204015802a2ca457f83630d122a4c5e8811d02522c5414e92d2817b0bd40948b14802b019c59e8b75170e1bac54a8aff230a2ca41b18a9319be318c0048b690c3204744758fcf169e275c2798691003a0bd41f8878b002a270c10f83330f6601dc2f5892917fe4b7c238805928f900565a78fcf153a25f45498cdf16d208241308acf0c9205dc04180bd0bd6004400a84b92626295c4a14261871a4cf2120c17708b6479a10fca9518c6186454f893f226a3d4452886eb02960f848f387a0843b14442c7806112e228520f4c6bb07c210f20eec3e1115907264588301025a229c4da8a4e82f306f438b40d786120fc406b415791664bc404d81d72a0a18220a5c7e922e61c5a096c553115e0c0452388a68253154c4ec83f1195a041486c411d8012001a08cc14b08320a9c3d7410f8eda2b0a086c7db195a1c5408b910e81ab0db485340498c1e2d0c3b68b448013427c004401daa5236c458a400d966a1bac598400991b20034004801d0092031637e8be6816718a43c290c51f921ca2024c049001a0074459862900121adc03383010e522e34059875300322ca459e8b8716fe2b9ca108acf0de21dc469582cf0c3a2a6c62d8a7f09725efc86a81110b0e157c2d485032f1a1d12059c7270a762074258921c80930074042800880531a7c820401d8012003400e80290092012c3b4879f06a6) (ReplayFast.packedGroup 6 0x2e1c00a804d0de22dfc3738572802b0134378889b1132224c00a8001023a002402080932b5e2ca45b48aff16fe0d8c7b48781115e01f454a8a930d562f4460c8ce680fb204c3c08dd715ca361c0b34041809a1bc44498015023a0004409800916522da457f8b7f169e0d8c7b48dd70926378c33b8903079e01049c0404d80020134045811d011a02e458a8b7f11665cdc0048b69165200544098301010a01f46fa853b0d12293c5be8ae72cf22b3c14a88bd02ee2a5c54d8a9d153e297c524893f12061b1c1e78a2b087a0b24203840d1f3a0d6c5e081d710725bda045c04d065a0054000811d00ce3f3c5a780bd16fe024ca948b1500fa00245b48b29023a204c5be8ae7117a45143ba8a9515362a4c54f82fd05f6318c5328a5f19be24fca44808b01ae2f0c671408b8d261a4412385eb0116292c7ec83d1236501f64098acd00fa2d5a06bcd73115902f66fc8000817322ccb9b83091c0e1bfcb3c8a2d156e293c2129460810b22cc6fa96792e6e204c30486030f2e021426f84570e720c6c481408d91661ca422e8fc90d56028c641407d9482290a026c01500fa00245b48b2915fe3da45498bd106c604740008813011a02e40499529009902e657f8b29023a204c52789d9162a455471392d30f32074466d8b5705ba075c03c823b09f2138c302404d80122da45948aff1ed22a4c5e88a95138a0474000881301262c548aa95af05ea1e6466c81d114e6028437f80e7009a59841d74093823a000440989d8811b023457f407d96522bfc1b1811d0002204c3c089c900fa02365a789d9003901f61c98728802b019c59e400191b20474004806716522cf45b48b750c32000445b8f691aba01f2000c067167a00245b4861916ea2e1c375811d152a2a6c54e8a9f14a2318c4ea893b14be292449f800111ca16a43338b2313ae171c2e48499002901f657f809316fd005601f8b69165218641d886670b52239442c801523ea366c329821d0d81005601f8b7516d22ca442c8a310d1a02345bf876d00fa2df41b78363002a2b3a03ec059011e3e2403e8ae702ca05dc567838d15f102365ba8b2910b202e44e18b7d011e023205cc8590126025457f8acf078205dc509818e811f05d4091818f088610f4507829b12ad023642c807d02ee0a8a03ec6eb0d92420c3f487bf0e2d00565968afe8003005454d8a5f152a318c5288067167a00245b4861916ea2e1c3758b29023a216403b8001112a54a44738f5100fa2dfc3b6808d169e02e40bb8acf04c203b45738aff141252246cb88391a8902365ba8b7f0eda186454a8c631ea22a7452491f5153e24fc5498cdf1536297c52888eb1d8a0234567826115ce2824a448d3f07c222b44ab408d9526337c5bf8ec50c322dd454a8c631ea22a7452491f5153e24fc8be8119048101f60338b3d00122da430c8b75152a318c5c386eb002a01dc00088951ea254a444b8b29153a29248fa8a9319be2a6c49d811d02522d3c84c8ce301ae2bfcb3b80871c9a45f4130807d13862b9c25d8e3b238e052c19b843480ef2a4c66f8a9b14be2a540338b3d00122da430c8b75165204741ae8b7d06de0d8c5678aff01260c3c5bf876d01da3f3c5a784532076124c25c87a5002e5d5a000c067167a2ca40048b690c322a74524801523ea2a7c49f8a9317a22a6c52f8a9514a22dd45c3811d00ee2dfc3b687e7011a02f458a808f00022b3c0768aff2b5e2e3c35d81e31a9d000654a8a510eda1f9c30c8a9d149247d44e281771b3609142df8d3f277652cc4bf8f990fb635cc000408f8bba1db454d8a5f15262a5437589d707060bd417e8aff011e2b3c076c1570572293a047ca9514a21db43f38619153a29248fa8a9f127e25f43758177048a34fc4a9810d221e25cc4ce8903296606fc1e78443087a085c206808e817b0e742ee8a9514a22cf45ba876d0fce186454e8a4923ea2a6c52f8a650dd6216405c816f02ee2b3c1308ae71412522469f8957135627f441c81c118b6092c2b28c1081730e7454a8a51167a2dd43b687e70c322a7452491f5153e24fc54d8a5f0dd623ac363824503d206c4841841715fd023654a8a5100ce2cf45ba8b7f0eda1f9c594800916d2186454e8a4923ea318c54986eb1f9e2d3c4eb90990086023458a829d070605bc04082450f4102365bf800900ce2cf467184bf2132010c5b48a9319be3b1454a8a5116ea1db43f38b290c322a7452491f5153e24fc54d8a5f12760474475839d011a2b3c1308ae7141207747c4408d9526337c0338b3d22fa020412d4077823a00545498bd100ce2cf40048b690c322dd45c386eb165201dc3b489c301262bfc046812909a22c549698b8f00f2075c13886ab0c55023657f8a9319be2cf47e78b4f2cee098400e407796d201dc1518b6900ee04a458a8a9514a22cf45c38b750fce186454e8a4923ea2a7c49f89c5015a05dc6cd808d0b5616b42df94b31e061efc8e387db1a7e4474481897f079e0002046c129162a2a545288b3d170e2dd454986eb13ae0e0c05e82fd15fe024c0e48ae7080e05e4309810d1ae501de54a8a51167a2e1c5ba87e70c322a7452491f5153e24fc6318a930dd63f3c5a789d72132338c0218077162a007417d8aff01262b9c0bc8d3f0f4251c404082c30976255a03bcb750dd62a544eb8043167a23ac1ce80d715fe13cc199821e802b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a403b808500f604ac59e8b7515fe08445738367215a2a745248a9319be2f4454a8c6314a22e343bb8b69000201a456780bb170e18343759273070a1f9c0bc8499037203e42ee815b162a54a417a8a25230a3f748e38a3b291e38647ef869c81f32dd40dc8b3d169e3f3c7268a4b2f960be48e340bb800201a4567873b00ee021403d812b167a2dd457f821115ce0d9c8568a9319be2f4454a8c6314a22e343bb8b69021a059458a8b4f1f9e393417a917d01062fcc7a88a4b0d224564858895b217e28040de847f231d01de042807b02562cf45ba8aff04222b9c1b390ad153a292454d8a5f127629fc54a8c6314a22a4c5c6877716d200042d48667160a2c8c6f2820b00d212645678a4b00b6471c939807716fe00bc5bb8f890fe61a3c0b64077970e2bfc66f8acf146e2d3c6318b3d0b52292c02c866704162f445738b750e7602ec58a88e905ea448c1c18077140a4d34bda40bb8002055c7e88f87083a07fc4f0407b96ea2bfc1088ae706ce02148568a9514a22e343bb800107f601ec48187e50fb600bc39d80bb170e03e440d87c528f901ee5ba8aff04222b9c1b390ad15262f4454d8a5f152a2e343bb8001042e2dfc47186e9286e077c6488b87106a18ec0348b15159e23a417a8a911e8a4bfc7c584c3082a01ec0f0421780020fec10b8615159d085e39d8b7515fe08445738367010a42b45498cdf16d22e3430f8a37169e22bc05d805317de2e1a108c00107f60214108812b015702ac0f4c1e91205084600083fb0156240c3f281e98fb600ba0a5c70302961e4c26888af0d562d520eec8af0aa60de20e4c00107f61e4448141c18572069c978417582ea06fe7e980f681f300041fd80f883630dcc18081751fa60544b04941c82eb1c0c96f8e1f0356358a04cc09b02ea026486388aa82eb18c45da4171949e04a20b2c703115e229c90383930a5a135c55684f70575056e181800107d6276472185531202358c8a14159a8463ada0abc00107d639dc000830317924fe4b82889082972744457822b018642ec9a2812d8a5a17e2094cb5b023b02840858036821b00041f5890320262644296852b0f922f947c3918081db3c54ab040dba1561234451805281af1a7c5e240bd8b523aa2049d0b90ba9023e4d38b6f17022b843758715180e46c2046c5af169d022e6c58a22810b17dc00040778d1e301436140679f16466c4eb40158cce082c2e3868b28e640fc00a84c4809b0c0c1cd8a68809742eca9e89fb2cbd0106378812c807b0d8c2078e9f1136215201dc76d163d00265258a048003236401d804100020474004806716522cf45b4812b007a2df41b78cd521a62b3c5ba8b7f1aba005c3d28b2d234a2d3a01ec04100ce2cf40048b690cce16a4095811d0002200c7dc8a9518c6171c249803d0dfa1e5c398403d8082019c59e800916d2199c09585a916523ee454a8c630b8e2a7452489d51526184400087ab023a2dd47a8849900962c544748383009a194c85186c10aba145c01e8f4c809b23a433385a91f722a5463185c709323d440aa8a9d14920ec454f893f1526184442c8a310d1a06cc0478b7f0dd247c41bf803f12d2283c36580608097019c004812b00822cf42d48b6916523ee454a8c6316ea3d4454f893f0c220164333803b060200041f8832506ee0dd41ff8acf10f205dc52581e916fd00ee46c811d000200ec66a8353008200240338b3d16d204ac2d48fb90cce2a5463185c709261e5c461403b80820474000800900ce012c46c88e91f9a0e745948b3d16d22dd457f812b0b52199c7b4815506c60bd46378a93153e37948f88bd1070624fc24d86e9007602345bf910f03660f4406d404b962a0474026800080830474000804100ee1e5c02540418082236203bc11d0002200c27a8001023a200c9ed4041965200245b480670002047402081bb025601dc05e840710065a5c0458525010a4f440ad89e2810b200cb4b8525004a0214049940905664ee205cc56f065d01de5ba806700120474000804103762dfc3748b69167a05546d380b900ed02f659e8b7502aa369c54f893f152a29445bf8085162a023435d8b7510061eac42c88eb2d2e14dc2928f932776124cb4c40b98d12022a049d6970a4a00940118301030220c4a0488a10e1626c477f408b90060a64b4b40859006122c27a8cf506122fa41e383cb084e095c01b80270a562642020c00900ce04ac00087ab023a2164004806711d62ca459e8b6916ea2bfc0aa83631ed22a545498a9f18c62f4449f804116fe0134ad78b150d762e3c71481e3011a02147a8808a811b05d41e9843c8117436c7c98458810b1ba47cc911d14d61164934849b0ffd01f644e8c3c809b200c4ec4041823a000440188410e06444c29296968003000446c40158cee43c2000c00900ce04ac0208015023a0004409800900ce024ca948b29167a2e1c5b4807d117222f46c7876916fa0134567407d8cce16a458a8859152a2a6c54e8c6313aa297c52485c90b8e0ec402c84931bae2dfc54382fd05f648745668ae70eea522403e8a970ca63d7c03085110d5901f61d8866714621a3429d895b126a2b3c4968a1502ee12540c7404d852e2772020c00900ce04ac00a811d0002204c004806701262ca459e8b8716d22bfc58a85a90cce3da417a8a95150e318c5bf82490b8d005603380090256) (ReplayFast.packedGroup 6 0x12d429281070ab117364008b96899b13242668fd32da517263348b2e8b7f208c75780268b6f132475845a181fa0f1a2cec7810df6166e60c85868b1f109c8de458d830a24642d1858c839f208c3cc81cf0dfa3b0a2c6c6a70c521b8a2c5c6290b46246490086db0316422c41182df1515161e458941e87d32a8448c87811832161c0c583e88b0f24643c08c1902c60fa64118887111216849b7416392320fa45478a8c812f33d401b86a30306025c0b1457f92321e5c2d182b3030a1a8c370457592321a7ca70446d92322a3c7e9846c85672004159456f908209f208ec8af241e293c678811c843b106c1be821c8abf07a42fc852d0a562f9456e455d952a31f408f8e828ab71fb43f5894c853b4cbc46e4057853a106c02b84d32da514fe31a85a30bca5744294921103160064325857f1d4e2aa429f430986122a840f881ed006e540c35e8a2c8a97106c6d9453b8e062a845719443006e3e1c98b825d0a7514fe48c86352422168c2f295d10a523c4c0c593d10032274c850453b925614b4acf4057861222cc70984211a4d010602b804086ff015c1bf453980ae16da1abc05706ad0d7e02b835e8a3f015c29c446980ae11a2279c05709e5000600090428a23015c2fa431180ae0c42286c0570ca105a602b81688707015c1c1450980ae36ea23bc05708ed0e4602b8390868f015c1a3450380ae59d227fc0572a1113ee02b88d289f300046c444f780ae1dea27ac0571f15137e02b92fc89b7000450f44c580ae47c2261c057190112ee0008b26892b00045fd448f80025c22245c00115f911fe0008e8488bb015c4c3433580ae0cd222dc0572c01116600094d288a7015c832444f80ae51c2221c057152110ee0008ada886b015c993442f80ae3c32216c0012c9d10ae02b929e8847000455a441780025672202c0012a750a8602b82a08807015c77343ff80023b921fdc05722b90fd602b914487e7015c94b43f180ae4a3a1f5c05723090f8602b914687a7015c55343d180ae432a1e6c05722510f2e00090f88787015c4ca43b380ae275a1d8c0571c7d0ebe000891c875b015c32a43ab80ae1ef21d4c057075d0e96000891a871f000448f438580ae0eca1c0c05707590dee000840486db00044144367800220aa1a9c00110410ce602b88f0866f015c3db433380ae1ed2197c05711e50c3e3fd8806827f04fc369430d80022dcc7418b5c85ff07a417f830b9656278a15dc91905750bfe16e81e927be0f1c5818be483cb3a7c0f282d885e7015c3fc867d1b750b7640284f485a707a41e3967b1f0e0b2e52782c98a5617e2163c5e11c610b0e02b87fb11e609dc38b429d8c4222cc184842105390af62d190d11aea033a15dc69f24210ae648c81dc856b185c61f42b392324f4444388890b3658d2155c2f905ee2f0a153c0571a7e34dc4d591528547015c3fa86731b750a7684585fe85372bbcb1042998dba543c05042958fb63c4438188410f1609f63e997d311120aac17442798fb63c440f9c70310821f4c3c585a3043e222c722933e81831e341b58ded09a2313406081f3149d09c629687d8842f1f6c10b8f108127188c049426180022e4c5b488d718fe3a0a049c63301263132122c78d0c6a168c87589d1048a0f3212dc36b189a188c049424792325a5484540778f16168c03b4245989a4d1460c42438b461e2c9f04241824e1c5cb4582770d0908ee3c586350a52574400c8c190bf658d472e421f8b461e2c443406780ae16a403340af800202ba10ec7c326b908664b583a5298d085e4208b128423015c5f6420f8cde082e34f8fc703c107a60828ea70915078634f86290b46538436e80a11232543a0eec6290b46538437286d5211507260d888b8837b49a49dd827929f506c65418a9482db00045c9415b870202dc102415782ce14b455b40f992322104381878b0b4639748ea97d305be009c0c58a67151e2dea05bc78b12320b9c0fa862506f6434405887550c55015e0008056816b06e410c401580d225aa000c001002902c60c2842308d902ae4479753272902166898fad04e1000668d8000802b005446c40778c6a142a00ac001010a2e345b483fb00ee1c3c0558b3d025602dc573877d11722a5454d8c6314fe297c00a90af041e0dcc02c81cb08ae403c4818df904ca2e1ca108c8716fe36d423997b7164a41ac08b874b1ec10056055808502562e3405b8ae70efa22e454d8a5f00ee00041fd8aff002a2dfca1b9048802b00040348077002a02dc5738aff015602140958b8d0efa22e45498cdf167a2b3c00c81dd169e19248be80830d12456425c87850a124c7c0b34015816e2b9c57f8367015602140958b8d0efa22e454e8a4915262f4454d8a5f12762a544ea8c63167a01dc5b480010b52199c5828de5092600545bf81df286e2e1c80681b71872086403482cb159e292c058805b016a0cf497f86c9112e0bdc2c58346802b00041fd8b69167a2b9c3be8b0500b20c1409588b9153a29242d48a9319be2a54631870f0e7600545a780bb915e0de205bc07700020fec05b40ab839201de00083fb010a2e345ba8077041e06dc05d812b24e62e1c05580f903d1043680b85e281f30dcc1808175036102ae00083fb015502ee000820f036e42bc1fd8b690aee01d4567861f24e6404c5c3407b850e387c0a8407780020fec042807b0256)) (q (ReplayFast.packedGroup 6 0x1c2ca9090c9249a21bc216412f969e185c6a4411b96ea2dfc3b688bb152a29443748c7d05864a0423c968b153e24fc5498cdf1536297c4e283d5169e2da42fe849720e245ac1878d3f023640146a4411b92fe1ba42058ffb178213046248cbf0bda22746ac8143025d01ee0b68b7500f600245bf8b4f162a2bfc374876d05ea22ec1fa8a951526110c59e8a5118fa27141d98bd115ce0b0c2d985af0b620b1c0f18d59125a265c4d79351185a498c64f87db1e221fe45c682071a7e0f3c47a811b054104be0cf8384822718d4417407b96ea2dfc58a80090dd21db445d8a9515362a4c5288c6318fa297c66f82c3169e01ec7e78b3d07060f0cb0d80450c1e0bf469f910f18921e84503837f1e0e0d3c28c84bf090501ee0048b4f0eda22ec54a8a5118fa1ba41b98301255a2e1c03d8113025e2e343f78c9f09120cba097c37306023cd448c86bf1d4e04bc0588196825f2464173853e82271adc18088bb152a0dcc9568b870b76294463e82c302262e344ae87ef2d160e64197411395c63f4c1b983011e6a3a9c089937080f70c0445d8a9506e64ab45c38f3514a202bc5b48ea705e615740898c27091a53640138577114a4b7c03d41138a4a290c0d68326808b1a0c1ec88f480132dd4004816d022656bc0228b7f167a2c545948aff0dd21db41ea82f506ae22ec54a8a93153e10ac5288c7d138a0fac5e8893f0586352c1c083a902763d12089cb7502261adc022812f16fd07968bd952322f1044e0048045002a2dd445e8a9317a22a6c52f8a9518fa2944004804516fe2cf40578b69162a2bfc374876d273a216483882f305ea0b0c00f8d3f03ca0ecc53b86ed1f3100260b68b75067a002435b804516fe2cf458a8b290eda044c23c87ef0cde082c5c6433d96ea0cf45bf434f8c3a16a433791790706016c485433d80121adc022812f967a2c5408987ef025e2e3216ac6bf12320dcc05882b882271ba43b688bb152a2944b0d85090cde044a15cc7db1e22065e9e8888c822322cc31492391cd60442097c2b91e21044e3b688bb152a29443748c7d05862a4c284832f27760f641cc84991a7e2eec1bf400982da2dd408993cf2f262a545288c7d18c62a4c02285dd16fe2cf45b48b1502562b9c27c90090dd2586c8388933032e25bc1c183b318de379417e800900c1044e02281130cbe22f454a8c7d025e07743b68b1509f211e459441dda972557a097cb5f23725ae2089c53311660c04210804511762a545498a5118c631f45bf8b3d015e2da458a8b75025613e417386e90a1205a416187db099a044c2d4861103920e0c0048de4822722cc527860901461e949e8939881b714ac2c24045808a05b205ac4931e11011608993cf01b6188445d8a9515362a4c528893b14be2f440978b7f22aa2bfc58a8b7515ce238c0f5843305ea1ba40ef900917e2079419e8d97076610542b6847d008a0b544ad80b5125904be08993cf11762a545288c7d01b6188467088b3247204bc5bf8b1516ea2b9c0f586e920122e340ee8b2908f24a0449786750ce61f6c9e885d50ba6253c2498ff9037216d41d982fd238e11c4a998047095e4ea412a852f0fa907765ba830106e6246495681dd170d04be310812f0ba9044e0b685330226036c3108b15069e22ec54a8a93153e294463e89c517a224fc5bf8aff16ea0bd437484f5058607ac5c684a52b5e2e3c594853903c60f544d492630c7507ae3f789128227036c3108b15069e3384459923906ea044c2698769122a011c2d193a9039a27cc01b957d03d654ca269c20911762a545498a5118fa27145bf8b750dd20b0c59483d5135219d433985d309261c6486d82fb0706066c327838482270dd4310923911660c04210848d211600dc08985ff0b26134cb2e8b4c894b174c3b688bb152a294424993bb0fb64d1a1a7c0db2bea0d3c0f08914869f18842e984932bea22ec54a8a5116fe2dd49dd87ef03c22e32097c69f2472549c05040db825e05b406d93cf2f262a545288a9317a22a6c52f8c7d162a2dfc57f8b6916ea2b9c47186e905ea0bcc83890091b2e2fc44a695bc81b704bc06d8b15094a2a641a78b5d15e6198c56144a587aa04bc21995af1176189c30940db965204bc06d4207870e229410388a3169612342929724840f0e1c45282e7114e3bf490382070a5a5c9411c412f82da19b409793cf162a22cc252466d825e5e4c54a88b30cd62ca20e0c1c1196919ae9e7830106e61954333c30120523be4a99953e8cab2dd4329d2ad170d04be3298b29025e2c5224bc4c3041b19a45b4412f87aa2a6445984a5025e3c4410683d2825f0dd445983011df2229c81492c3114a549424b9561025e0dea252c62311762a5463e85d51f064a0425292c31e21194e1808651a1561232323c62311660c0421084cd149e17fa243c48715cd18ee33986751a7e3d9431d442988521cb4090894c87cf0f9c752463b93560a82319d67b0bd1006e405801a8beb1a7c5c286b50a5a14ac7c385f48c631a8430cc5971c6518362b380f48c0b3a7c89e46039d060ce43378b2e8bef13443c28d670f062b42140c1df152a2a4c3a383b317a220d4140833c875b48941d680f3124909ce3fb886304e60cba162cbc1058a1d122fac3e71cee2ada2f4caa115c600da2f2c60b173a273203fc1e31cfe0cf403f89928bc32c245878b06820f) (ReplayFast.packedGroup 6 0x2304afa8d3f159e06044ab8f85056a2d3a0a4c02d00ce00245bf8b1516520f540a48aff2b5e0bd4ac18ae719aa2e1c3788357167a13ac5678361033d052659483d503462cf4337917b08f22aac3b48775194e2b9c0a488bc834711bc573877508f219a40cfd07916d10526305830103a20dd4b628acd13ba197c09a86c5202e22844a48abf24e2430491c81438b2232da016c067001200b45bf8b15165202bc5c683d50d6e1dc45d98479274a2a5454d8a93153e2bfc63e89c514be337c49f8405250241bc46080c50fea2d3c214916f032e2cf47e7860f0d062e2c4bf89ab06fe068c44d86f507020e14492814702860c1c7f741119666187456240b98ed21dd43b889dd15c101eea8786e0805b019c004807b01722dfc58a8b29167a00b457f95af05ea560c5738cd5170e04446c787b1159d044637882f507aa2a54549842b18fa27148bf8bd125020e042d58f45053e067c227402d96520f5459e8b7f0d6e0cb40888b870de206947e78b4f22ae183c1fa8a9515362a4c1e982fb18fa297c66f8045053e267c51c837f097e338c8ad81490d3200b47f28c490e9a1dd40f341a5965200a45678d8f152a31f410789a883031034933412f90021bf40c0946e8223168c3cb86fd1002006c46182db15621ccc253802703964a8c5718a19006e39142e640b980f6019c58a8b2916d213e459e94171f71021e0e88acd0d9a108c39c807fae0a150203dc00920f2019c0048b7f162a2ca45b4807b15fe56bc17a86632b062b3c2758ae680f72c5459483d516d211bc573877501aa11e454d8a930cfe297c3f28f85169e45ac4638b872912156c5e084c10d2220e483b406782da00245bf8b1500fe021c0578b8d17661dc454a82a318c631f44ea906f01721eac03d8b3d0cde16a45c5917b008a281c1e7894f01de2bfc17a84f507c2019c37a80f3075a159ca0040ef8cde093402c9179227618745a78cf3159d01ee05c8b7f171a2ecc057807b15ce03bc57f82f51f0a2d3c2d7828081df0c041b98f350416118a05ccb7f171a2ecc54a8a6518fa1dc4aa58b8728420ce4197845b085e1bc41d1864d07c1021e03f8b1516fe0024387885908d62b9c0438b3d0b5203bc57f82f5017224640888b4f0c1e19146ee882d09da2e1a088cae715fe0bd459e85a90f5204bc5c38f3d1bb903be0438b7f001211ac5738859162a1c3c07781a4810f00242358ae700fe2c545bf808715fe0bd47c29079169e16bc3ba8b690bfa22ec32284c515261cfc66e4087801202fc0d6407f962a2dfc0048087171a2ecc3b88a9515362a4c63e8a5f17a2337c837811115fe0bd40cb8b3d008a11745c5894d00fe2d3c30787a313260d0203fc087162a2dfc5c68bb3152a31f40048111032e2cf4022906f08ba253c4a68b8b15fe0bd45498bd11536297c63180af0e1e27dc3b887a9159e187403f8f9907c21bcc24f85cb125904460048087032e2cf40578b7f171a1dc458a8bb3152a31f4022906f08ba253c0888b4f0c1e3f3c4fb8a9b14fe318c35b82a1024a552ca10886105671e9c07542a18e1e309c23194d9049a072c02c92a304ca11c424f4197a0f202ba043cb1516fe0024387885908d62b9c3ba819715fe0bd40438b3d017215d45a78fcf0c1e22fc54a917f0afe2e1a05ccb3d03be0bd43ba8b69025613e445d95830986142454d8a9d082610541ec83d714be292415087fd0a8a15243608de501721caa150c8bb1536297c2ad95a32b7a539a043c46b20f22dfc5738aff03be0bd43ba8b691176560c5498413082a2f4466f92ff1f0a2d3c2fe80872af2110a0cbc00908d62b9c42c8b1516fe1c3c0088197034b2cf41b983010eea04ac27c88bb0986142454a8a9b15260f3c1ec83d718c609341918e4100b206dc2e78c6f0a9211dc44c8d3f0ffa0694227420b804a011a092c0230249081e2968b48824b1bf40928525040e4404adf420780661a8494e85f883c70f3c1e941db83a22062077c6bf06e611ac3cb813b003203bc01183f90a264dc42538fd3098e14120d6c30106e63cd423184b5104604eca4a859f0e3d065e077811b92320dcc011818b26e22a3c7e940ef88d604ec00c81970f2e1afc48c882308c62a2c1ca84b105be03bc2ac857910ad01463cb813b0c920064028813b00321e5c1b98c2708c6536428986ff094e142c984811b0e61065e1b98797245e1bf416d88c3261a37d401384a7184e4a8c116413b86e61e5c180829703b5040e0818ae0825f1e5c2c682b2824b009437e91010a4a4dfa090c373116611ac3cb8a7d245e006497788cd0bc659e425384c90b6e4c3439885050a4e309c08dc87f02a102fe235830106e63cd42318823096a487422b407b870e074469280752202179a008c30106e63cd44118a58801305b403d800916fe2d3c58a8b7516521ba43b683d5117611e454a8a9b1526294463e8a5f19be5a2c9d792811a960b0c0088fcf167a0e0c307868318920c3c69f8a7108aa113a008cb7500f62dfc3b688bb152a29443748c7d05862c5459483d51a9624bc9d784792d162a4c66f8a9b14be00245a7811b025e004402a85af187e19d453a83b30706115469f82fd1249004635b85bb162a2ca454a8c7d25021f6c9d78b8d14a22dfc37482c32d162a7c49f8a9d12fa1a14afa8ae3022e049409086d9159e02fc16080112bea044c2d18635008e))) (q (q (ReplayFast.packedGroup 6 0x32678880c9242605fa064cf1101920a46a9683d2819300244e383bd01921b740c18c1911160b04750828fa3c62c02064c6890d461a8460c803711160ab416087611d4212e40644109811602dc00a80090f160a443ed8109053225ec45e8a9518fa0a3c19c42998b46190c366838d002e5db4285855706d90a4604580b7002a00244e481091e2203744bd88bd152a31f4715828f848a12ec33797a2848b02dc004808b048725ec45e8a9317a2014400a80d7080103762d1878b0c860e3400b8cf91c9e17ec26582432dfa0372084c09f0011022e02880b7002a168c004878b0f1e18d487592070116042412283cb051e00641cd8077095e5b941b6428f85120a3c14892d685131cdc01342458012005405b80510116168c3c5863521d6481cafa8019073601dc87682ef095e09145b2888a848b168c3c5863521d6481c12280e4850f2aac5ba8ca7116d0a162d1878b0c6a43ac9038ce1022657d42e98047038e0e6c14c84af128248b435182892721091614482871281042631a8ce11d4e07ca045c009002a1e3c05b80512bea0914084823b01162b3a130c5a30f1618d4875920702261c1c0f78409203a174c07284e321d1022e78895af15fe2dd458a8b4f16522e1c17a86eb0c2e16bc286808a84873064a0680368477168c3c5863521d6481cafa82990baa338408986a32846013c02381ef183206d417182850da104262d1878b0c6a43ac0898703240e07bc0e1901d036a09540724051816e00542d180090f1622c436780f900a209844bd8019117a2a546318c7d02121bec352975d261a04542cd89e5004e14c412180bd24260ce43ed8dd7092608ea121c6a31509042605b8009002a0144130897b117a2a5463e82eb00a203e445887031082042490983390fb6090c3e9410991621e2c7d481fb0e06166c7d084cb0d4604240504261801202dc45880150b461e2c0d486430b3600c40c197711c6a1b720bfc9c30a11014607c863500a200642fd8635060222c42d1878b02261c1c0fd8d2f23fe1dcc36e85c113dd056e31a85a324224324372817f0c9503e60fa837505e101463c783010f16056c02840b78012005405b8069018225ec2d188bd152a31f407c82b10032045413087db0672484c0c2c78b0df65d749868027031624640c28a8f183200dc16f882684c31e2c37d975d261a009c61385130316468c7d581cb063e03ec09b423b8b8e2cf207cc009002a02dc03480c112f622f454a8c7d01f23c440b483d3079e076400c821f2426061210fc78b1832468c72e83cb05be0b9401380370aae52f20c2c919030a1a8c83f41d9a1a22a8cb6040f99232030442080f9043e1f6c0c9d2130671030611d8283268d02de00a8009016e0dcc37d859d261a209205bc919016e08ec16386cf1292076478883d3079e1e2c1808373145e0b1c4588ccd064627c46b189ea814b22f463f8602802b002400a80a5032617f445e8a9518c631f460987db062e17f445e8a9518fa00240608ab88327029400a82b500121e2c45784d10366064c37d876303ae0d244bd8aff117a2a4c5e88b8f1629064e55c8aab194e04ac45e40a5802a00243c780a50bfa22f454a8c7d162a3c1400a80a500121e3c060c09f0bfa22f458a8a9518fa0e3c0048b29052a4a02052c0090f1e0ad400a88af0366064c1a48053014a3c444d2826101810ad600a838f00120ad417d85fd117a2a546318c7d18261f6c1838ab9062f5ca46eb43078f161c0c42090d3135a222455982e885f70ad400a838f00121e2c2688fc5036625ec45e8a9518fa2ae460986fb17621f6c9688b50856b00541c780090f1e0ad42fe88bd152a31f404282eb9e220546a798b14810b22c43c587031082434c7d48fa1135a07ec26594412a66139426e85d680a301cc1bb8a2f15110056004878b02a2014400a88bd152a021458a82350df62d3c5b48453167908d645e8a9516d22dd457f8b3d091e3f3cbd8408582a2002402880150f1622bc26881b304561bec80882b115ca4c343b18d031cea309c3a8886b10da0212115c8bd03ab2a5463e84f902d1014618082c712f622f454a8c7d03aa08ac11a80508457076416381d50c921e2c1808373145e22c4788832f079e0eec00c85fb0d7107663c5830106e628bc45887031f4227942cd84cb013a27c20eac78b06020dcc51782c7116213440d9850f03aa3c443018ccd04561aa44f841d58df62b9418b415180121e2c3c7815100d2096c2fe88bd152a2a4c63e8a6517a22c545678b4f03aa020c17a8bf321622da45ba841520e207640b48f11170e19f419786eb0fda0e7c4a68337075615a45e041d9917a2a5463e907115262f4497f81d714a2210404f81550ec22b9c17984b903b2456c6ac8899058634fa0eac00915fe05463c7878b056a17f40a883cf184e0f4c2cf87db1e2221041754151858e1e2c1808373145e22c43c783bb0c7e09ac4f281d5050e0542163c301035213ba15ad3e906d50a0645f8a9515260a041d942a1966e0334541428197a2337c3a0420f8cde25720a6c3750299079e45d8c7f080506b60e48b36834b10d42f0866916c62c6c9d78b5c834706b40284181827601a20a4c1c91579019e94084ba805b0b0c1ef400982da019c004802d02922dfc58a8b29015e2e341ea8771176611e41518a9515262a7c33a866f18fa337c49f8b3d20de) (ReplayFast.packedGroup 6 0x47fc84040bb802a54ba028c30106ea1e4c1128e492afa50c40fa8101077629345f1815d0cca38943e5401d802a0004004801d134e22ec54a8c7d0376101200ec30106ea0894abe8101064a073412c837a8003002400e87db000201443c780bb00d2030a05dc00900a21e3c000801d0fb6005422580bb018725e40f940bbaf120dcc158878500ca1e3c37d81bf1f8a596426786371a622a540b08c7d0c050146000801d0fb6014403480bb12f607ca05dc05100d2000400e801500120a0c4d380c30c7203ca028c009002a00741a9870300021f6c31289a70a1219bc0648b3c800300743ed801500120144000835308b20ac406f806912f622f41e98a9515362a4c1e78c7d14fe2f4466f8339024e296c05d80af0d6e2c545a78ae7170e2e347e78b3d15fe0f5c3be87a70d020bd44a687a30ed60b1206fcdf906a50006028801d0fb6005400480010f0a0ac4880880d1016019408b965912f622f41e98a95152631f45e883391bf21ca458a8b4f15ce2e347e78b3d159e2bfc1eb877d01bd0006028801d0fb60054000806912f622f41e98a95152631f45e88339024e01b458a83d7169e2dd45c68fcf167a2b3c57f815501bf1e9c340808305ea25343d190b1178101b600480d70185000600a801d0002002438180510fb622c41b98625134e22ec54a8c7d065e0f3c03681090116358c1959017148654f429589f080db0dcc18081750645014600e801500121e3c141800106a6269c381881b117606ec9038a9300d205945e880af0226011c12a81c7036a075c58a8ae7159e2bfc17a8396803b0024028806d01ca25ec45e8a9518c631f400e8b3d0b5219bc0b485c7011f124c119401d81ca01b40288009011e007437d8785056208cc39980650962129c0e981cb004e4a8c514956101763c5405480331b0e17e200ecb7501be2d3c5c38b3d15fe1bac00e40df801225ec06b822a811f00241b980df0012005403680e500a225ec45e8a9518fa2a4c0848a511e2205a42018127079e045458a83d7011e2dd45738b871f9e2cf435782fd09ed023e5708b6f166e53945c0808f09ee04b61c182fd221d04563c983ba8213035c05740e7860222c49f488a681cb01b4004878f002a186c057409d934e1422036c051002a0024381806d013a03944bd80e7021202f45c681150466124c5738b3d0efa469a08ac015134e03ca084c015001222bc07f87850e66072c1bc40ff96ea2e341078b3c81cf005445e8a9518fa00241588b8d2646064a072c09d00da014400a80090f1e039400c89a70186039c079c8bb1526337c5e88a9518fa2c545a78b75171a2b3c57f85af12ba0a8c30b808305ea37342f5867521620cec83790be81cf18d445784d11bda31349d489d321161a9c67080472dc614bc4268f4281cb00243c980c30c6a0394451920719c2011c26582bf1de2013c1fb82e10f9a0a4a072d01d0919027603680090e06014404e8785056208cc39982db00ca12c425381cb004e1ca451492a32ac23c54050409d80a20024072897b002a22f45498bd1153629fc54a8c7d18c601b404e89a701861adc06b8b15169e2dd45c68fcf167a2b3c57f87ef06b241bc3d38a2101d60bd44a6860511a1030e00a80ae813b002402880e500da052c073809d1146030c35180f2813b0024381809d070e309c19182070386073418a40f38142059cb8280ff0a4a276a073c97b046a2c52072c0090e06005440d9207114e039c057863501ca20bc12a81c70fa61d640da40e78e0602760128b0a80db0024381805106e61894064809d00da037e3c28a7b046501b600a89a700da2e3204ec373060222c45778fd313e221ecb048ac7235e07ec01b809d02be04b2064c0090e061894458878f0ccd022e45888fc80a300540048069071202444588301035238b40df80510116037c4d38f1100ce032206fc7850466422439940c980d200241c48301037e005431880ae816f1aa47e3408b806a002445880ad002a3f14a218a030c6e4f743b48a9515de0a84036d32300cf484c284405187120c040df84cf116238b4048878f0c2a32d44d383cf07ee4a9c03681e6802b02dc00a85a300120144045810901921f6c06f897b00320e6c45e83d3152a0f3c07380f300ce0912079c78b1046045428940e7816e002404580df12f622f45498bd100a206cc20040df81921f6c0048109011602dc02895af002a0d2407380df01e607ce45e8a9518fa064a079c0bd00121cec4e383bd26f60a3c94082f51d4227045558aa5078603cc4e58ca70dee1be47a28e8d1176084c8ba40df802a168c05b80510116042400480c90692190c07387db01be208c4f3818900de07cc1e983cf026e0c1451441f390fa2d3a06fc0df02fd039e753806f031220043ed80df07a60f3c24a813701ce111a06fc9c7051e0a1c94040c980121e2c0848065011602dc00a81f3019225ec45e8a9501be019c6eb84930e5202f4121d21301f5019e63e8f11162a019c71540df816e002404582430193002400a80b7021207cc04580510b461e2c1a4864301be0324148c6fb2eb905fe788829081bf00543218009069202dc08481f3011601442d1878b01921bec9868dd71f56279c01381cb01be05fa07dc8bd152a318c63e85c72b11037e0c496fd0dba0ab4174888b18324d0407d80df063604da156c0350062192a0bfca290a81)) (q (ReplayFast.packedGroup 6 0x40a785f1010d02ee30580bb105e011c02781ed05c608e2043c0010132021c5be40a78f2e09f2043c16d01320e3c180800106ba029c2fe808701de14cca3a96c503a22b3414b88a107fe03fcaa64087814e17f40438099000211bc06f8a9916520dbc0878ac481bf22e454a8c7d01be2da4a1e8576814f026405340ff826a07c41bd82e3039d029e0008b2d029d021e04c80a70cbe03bc043853281df026445c8a9518fa2c5459484f91351021e66a87a5010d037e0a78000814f02640008a99029d02660b680a7000202dc294809881631a845bd40a7814e00040588130817f2b141b48af4816301a4053c46b05ce02c404c82d5017e2dfc5a78b750eda029c1af8b3c814f18d405340bf813202c4173800106ba11ac16a8b4f01be2b3c30b811b0d7e0c04077800106ba2dfc5ba876d11b622e42498a95017e194a077c11b1101037e173818d08d902c600080b1062602c404c800119e602da067c6290b1a39ac679801920da22cc48c94e11a12422c7e9901926e2128c2f140b1813200041ae80b1026218b40c694830f7102c61738099123200041ae8301116602c421088e0813303bc04c80cf01be068c2fe93cf11722a5454e8a4916d228c433488f90d822dfc5a78b750a8a1ba42ae40df819e02642fe846b16fe2da45a78b750dd228c42d78d5d0a3e1572067c0990002033c5738371159e04ec5b48b150bfa2dfc573877511722a5463e90711526318c528800106e22b3c5ba80df0dd240247e78b3d296204b426240df98fa19ac2bb8cb511420f3c61392df065e1f6c3eb847e819f2da423580990bfa00041ae8b7f16ea2c545a786e91aba1db454a8a9314a2318c63e9071058602440678acf1f9e13e459e94b10706281489d40cf8602123417384af0bb2037c190823903da033ca9940df8602123425785d9169a033e2908a42817f3a9c15b4099813203ba051caf106d22b0204cc0df00020d7404c80a3019e02fc09d80fba5ee115a06dc7971cdd033e9e788b9152a02dc05681c115062cf205bcacf06e22b9a051c09901be00041ae80a3019e02dc0088120816f22cc1808365152a31f433580b70d522d6c07d40cf95b20dc456040b793e23f4c09e90191999028e05b937881330c044598421027a11ac17387a5099a026405180cf00122b3c5b480db01fe05a206dc0db020104f64598d2713e104062cc88431115036e3ed80ff1d05033e311848d0b3e12bc06740a3813213342358301116610843238a4f0c12028c01b8599159e036c5b480fb01ff2aac6538b7f259e2dd207dc48f02d1036e42180da81bf037c077c00101cb01a409840df81be000407780e5159d03be1b8861f15b103960e0812a81bf0c0430587a5099a0864246859f095e1402061c38716a50006000816c81671e1c6ef84eb03a216f4256897900ea02ca05dc60b19c102ce90381e3065101b651c869880cf45ec1e780ee80cb13e419c40538d122d3c7e79676803b22ec54a8c630986548c2e74015915e2fba004c66f0b910006004801d0f1e0054000806500ce18dc029806c80cf014c00e801500021b344bc806d117901960298009003a1e1437d8015115e134480893890066160c2fb93011731014e004801d0f1e0054000805300ca02f40338637152a31f49098b3d06721f6c119849301f6271c9d6828e80cf014c004801d0f1e019405e80011bbe1b34249897904850196004801d0f0a1bec00a8001115e13448088763109a510c03380b300ca07fc8a4839b22e202ba059c8af0df6377c253956480cf002400e8015016602ba029c009003a1e1416d878f002a000402981bb2b5e019c31b8065152a2a4c54f8c7d17a224fc05d80c30fb60542061c009003a1e1437d82330e6612c425381cb004e4a8c5149561162a01e46b040bb892a286a033c001001200740dd80530d9a25e42c440538f0a031439480bb0725007600a800100ce014c00e806d01c5007600a8001003a019c0298a9904d201b654a8c7d0809014e0338001002a014c0cc80ae80a7019c00488af003a000400a862300a605646d689f480cf019c03680150002038c00e80e50186269c48b87ef01bd0396033806d002a000407280e3917a22ec0668921175e183c5a140c3802a1f6c036801d00020ebc0048a9317a202bc20087930e06190c00b838d047e038c3e98183288501b6033801501fe01b205dc0950295019e05d8a990002007400a8066817700243818001003a56bc00a84d10c4637b46268b5100f2057c3b48b292886245c45d813d152a2a4c0eb8c7d17a24a4c42493af15d1019e2b18268803b00540008009003a02ec0618f1101e6269c03340f386020dd43c983a71c9250c44bd8343217250cc1e940c38176007400a8001001203244d388bb152a31f490984348177007400a8001001202ec061817f138e252414783d5074e269c0f340c38176007400a80010012066455c8fc5155625ec49c40bb803a005400080090e06030c06480bb0c6e039654a8c7d02a1037e00a8b8c81930dd408040c3803a0054000800901ae249c4d388bb152a31f421a81dd182601463f78416803b0054000800900a2269c45d8a9518fa10140048015000201444d388bb152a31f400e81a5022607ec3838635153629fc1d780bb065e0f3c2bb8b8d018612dc8ee84e109ce317c2ed40c3860222c4416944310c2) (ReplayFast.packedGroup 6 0x1f8a037c7970d9a1bec14889e7261a48c4013806f060a003c05388412cbd029e37d930d24621e5c14880a72cbd018e01d87970d9a0c0c37e82db0406029c98680db21c24f4401380fd00c5029e40086fd22560b6c964408995aa1dd4599403f8092000400b803b12121b3403480a7007e22d45a78fcf16fe2b9c5948b3d15fe1dd406a860f0e8e20b40978b87008210440448722807f1bec08a803e814f168c32187970d3e213c46f88a1261a5d740134049802e1b34034800100762e8c48480ad00922da459e812b03623ee203ccad90eea2d7a024c38f0d9a0c0c02488010dfa02440f480db014e5bf428393d0809300ec181803f0dfe1c042228a2d2ac24d040748a332e2100fe3cb930d2eba48c4013810500de0c14b2f403b852e4c34557401782da012400b8069015a00041ce803f00762e8c03c8b75138622dc5948b3d03922a5454d85a90cde183c63e89d514be441428483f304f21fe41878b7f11c624cc4ff86e913020e441d9847b028901e6afa8048807700fc0248017015a000401d93cf00f2026c5a78b3d0c1e072204dc37706064bc44598ffd0136163c0a14079996a15dc14683ef051100fe024801700d2000454c8079007e2e8c45e8a9518fa270c5738b29167a2bfc1f98115012f2dd463e8a511e222e1c7848bbb0dd605e427983eb221d00fe03c80011532012400b8069005200ec9e788b9152a2a6c5498a5118c631f452f8cdf16ea2b9c5948b3d1f9e2d3c5bf83f306b21ba4804801f12a6312450689b3007e07a404b86a1059100fe45c8a9514a22dd480486e91536297c5328001073a3c445c38f091a0a52248a881b9007d01e654c80490c86005c03480b917462dd44e18ae7116e2ca459e8aff152a2a6c3078a5118fa297c5a783f306921a7c5bf88e303be1ba480484b905b2586c300856d129a01e43d9872281732a64024802925222cf2024c01700d221640568b7513862b9c45b8b2916fa2a5454d8a9d18fa24ec5248a9916d20bcc27c8b3d0256136c88284c307e60c3c69f8945142210e438981b91f32379201dc78b116206a401d403f84960eaa01dc59b0067109cbb8401782da00fcafa80b9015a005c3d286430b46142c2498033167a19bc0e48c5d01be2d3a019c7a50b46190c00b850b092603742f895f500d200cc024866f20aa318c54a803a807f02e403480ad153200fc5ba8b3d02562d9c0d88904817302e40b6411b966200341204115860607a44f185e90a4a0e8205cc115000202e4afa838d00d2005c3d280dd0c86168c67c850b0972121469a89231e262adc0e1823d03ae2dd45b38e3116fd012606e95f50066037c02441158be202e207fc8bd18fe05a2048c1e9012103be0e182d0817300040348859015a2a6401f8b7509f22bfc59e8b2902562da45b38905152a2a4c54e8c6318fa2f4452484db07e6441447a81690ff20c3c4a783cf03d225d4508807d1b7a063c1e6840702de169c2d68d168077197401d8b1c8123097c885870b246220143eb403f80d22a64596865f01f22cf429980ad11722a546318c7d169e2dd427c8fcf09b6140c3fd83cd1ade0d644a7803f24c101a6000830307ca0244bd68069015e0604048c091000202e4034c27f00d103966318c7d03c902e6057816d000202449a483e5086602b41ce806906fa0b1c13f93cf0bfa22e454a8a5118fa03949ae81e908fe05a470b80b9024103960e48b3c817352e4016d68b024e00b2043c3e506060b4a019cb330eda2cc2010c12125563412000c00100422df40108001029e0084000803316cd011632089cf0eee5eba019c021010e0e9c36680330412021c58a8b3d01fe46645a7860f025900ce01080872bea001a010c0010066008405b40358ee250b2010c03300020c4c0b6803500420c04019800106ba01140df80ff00cf164c3c284cf09620582022c03500420a5c0728033010e03fc6798b7f162a2b9c5a78b3d171a02e49d98a9515362a4c6318c7d14be2e2c0228067024901165bf941b170e41ac8b786f1089d008618084630042596201ac033000202dc0198001062600041ae8033008a03fc04389a701ca0c0467981bf006a05b45a78b75167a2e343f7835f01621862022c0ff0d6e0394019808700022c540228b4f19e60c4a022cb3d134e4ecc2d3860f152a2a6c5498a5118c631f452f8cdf02da2dfc5738b75171a011464f86e920121fbc10a8c4901d61202072c033000202dc01989090c2a3bac1fb8288806700040778087006603fca1c83011162108468381f5019204543c984cf0b2e38dc22487612c861b82019c00101ca05b4019813502362b3402c96c5184e0f3c0438091096225240ed87db0aa204845218211136d00ce180803301fd04d608d907901fd048645c8c7f065d046e07f8209010e2c540488acf02362cf430e8121169e04b60b685a7122a22e454a8c7d18c62944549850316fe2dd45c68c9f0dd20d64161838321b5048618080339166108409e803311c1046e180848d01fe00041ae8f35041503fe05780878002021c07f8b6681bb1e348b180dd1d4e0a6207fc087000203fc189410f908e165444540ff8002021c077c0910261038660c8ef0813307bc6c84087810e000404c80f916f90266043800101320b1c05b409983ea4efc6834087800202640438b6681bf33e43d280e0810f02640008b7d0132)))) (q (q (q (ReplayFast.packedGroup 6 0x1163109103009e0c8c0008303063e153c450857d04be54cc25485230c7a35d4248403b86060dd40778e07116623fc38488a506aa4b0c1dc403980025ac418183e5070e0edc2468891114a2d3425485232cc500ce788952f005300040098303022a5ac416e81e92462123401383c700ea065200bc30305ba07a4918967b02e1004e0b68069002e02b40008303002600ec01480390ed202740398033008a1becbb28661152a31f415083390efa372a022c03300e6027401c8029002601a400b8921008a19bc0718c7f067100ce01c87690076012400b806900020c0c1bb81a91162018403191492e9200cc3cd85550e5e05842c380671c7a03da039c0390ed200ec02480010fb602e437d87310e6612c425381d3039648c4b7e80270312003c09b406380721da401d8049002e01a400081a900c2394c557406186ee08144d3403daaae2a5463e832f07b62a4c5e88a9b14fe29441b18ed707c244c488c90f525b100e601c80290026027459e835f169d00e601d804900d200043ed80e9007a02e437d89c9174622ec54a8c7d13aa00e40348ba30052004c5a785af0fee1fd43ef8b3d2426183c030917a807301cc1818845007100f63ed803b002e00040d488b10066552ca978e59155d00a6014803d206a03a201ec029009257d400986b700d2005c05680631746198454a8a9b15262a7c63e8a7f19be24fc074803d0a120cbc093809508ba2ca45738aff169e3f3c1ed9277059e183c499894d1fca263c3d9844102f656ec0a0909c812b049c58b8ad50a860f6c342403d81d200f400980492bea005c034802900c6198454a8a9f127e31f45d1800100761adc05687db0fea1fdc59e8b2915ce552c1f982cf00360a6c49992310272042c4c78dbd02f637c2038c42b12b100f600980492bea005c034802900c6198454a8a9f127e2a4c66f8bd1153629fc63e8a5100761cec35b80e901720254038832f08ba2dd45948ae715fe2d3c7e7868307b61c8470680970c1e34fc7f2803d0f562e22031c03b1bf2000401d88b1006600a402495f500261adc034801700de03a404a8b7516522b9c5be8b4f1f9e22dc167860f152a12043d38c7d07a100a601d800106060e345a980291c0a03a2014c06300760004181838d16a6082402495f5002601a401480e9012a2dd45948b6715fe2d3c7e793b30a12183c54a8a9b15261a04341812107e21e9c5288a7f17a22c344a7934f09320f043d14095809257d459e406380760e340248069040900ee04e8b3d00c6026c01d8095002601a4337835f27a61422031c09d002601a4053800100c6027401d809500260c0c1bb8297155e2cf45a7860f2766048454983cf19be0c8c19281cb2dfa12ac29084910f82059a031c09d013600ec04a801300921adc0348b4f167a4ecc54a8a9b18fa29fc52f80e916ea2ca45bf806315cd026e36680492bea004c034809b01d22d3c59e8b29066a2dfa04dc0e9009257d4104803b012a004c35b8069169e2cf430793b302422a5454d8c6314fe297c899809b16ea2ca45bf8fb507b610dc0758868813701a401d8013169e4ecc54a8c7d08ba0254307812118c644cc54f893f1526337c52885a700020e743d38b7516522dfc08c86e9193e1aeca7d83f48077005c01d8914812b004c04a80690136029e0748b2916fe2bfc59e8335169d026e04a80290172000455785370136029c3ef87f7002602f40348b3d0cde2df45a793b30986183c06f40a78026005c05680cd0359026e00080b9155e012400b801b2a95025648480b880531b3405c401380020c0c01487290052005c009803b8d9a00d2009c001002e0124014809b002600ec03480a71746142445d8a9518fa0cbc1e792130c5a0c0c34f8095124602841d786df0aa20414ba4802701a2074c1944013802600a406ec00106061ca2009c017014e004c01ac0350205004e0008069002e012401487db01360254056803b014e2e8c06e84c311762a6c49d827b01d21fd457f80fd07ba253c4a3801316fe360457340fd80d22ca2074c017171903760348ba300921adc00b80ad0cde19cc33a84bb11de2cdc5768ad5136e555c3fb82cf153e24cc49f898f027d029e3668028812b0ebc34f862d0606248c0508aa10dbe1b6c082854d0ae248c4ba48027006e03440e9824f2d120a4a014c09d0052029c0748095242601c204ac09501b903a606e8049002e00043ed8f9f236e0b3206ec029013a029c05c8017122a01a459e866f01b9037e54a89d500c102e600b952e814f012404d80008053012431680010d3e19640008069002e01240538029122a02e406ecb670a1102e600b804900522bfc04e8b3d122a01a41d7869f000218b4181868312462a8436f86db031215342b89231004e00dc12783c529360abc5949557152a02e406e809715cd03760ab80d5838e1e7205cc38d039a4d5a053c3030fb63e7c5c2825707da00fc2be409dabea0122038c069002e2e8c04e405180a252e2037c7db05363e7a030c0ad18de048c00f894f141a25b43c4806080c73ed427f4049802e02ba01fc70b1671005e00b816c807718b403993b700e212d4b2a4017802e01a40568001073a1b34484803b1746012432185a3007e01bc5738b29167a2bfc5bf81df0b5219bc3ba80d5098614240e48a9515360f743ed860f13aa297c5a78063170e45fca73829f0f5a) (ReplayFast.packedGroup 6 0x13e45b494b118de28848828359140a1bbc62486568057002c01180130056053c59e88bb152a31f403e800b002600ac0a788bb152a31f45678023167a187400083032a5e048419c83cf0cf205c45b4825d0d3e00fc487815680fb19bc034d52f067100ae2ee87ab0016008c0098859005601a4a898a951536318c63e89d514be2cf433785a922f60ce413d8073150600ec8bc905507e6016c2a487fd1216253c1e687110932068450082f707221d2457a4073967a004c1f140698056008c000830306ea014c45c8a9518c631f459e917922f60164a1940678a2e0512029c00106ea22cc98d83030b1e004c470896a80572164000800b00460824009830303d204544b588b9152a2a4c54f8a5118c631f45e8893f00a609d459e8b7516fe2b3c59484f916d22bfc88286e92c360fcc27d8177129e254c1e7807d137a0f1c39e84070055014e18183751166163c67a82cb006d002e011801308662cf4005894900a6018e70b8f1100020e7445c8121152a294463e81690d061a0403040538002012400980230016252459e843311722a4c66f803b007217a4057403b91722a5463e866f00760ce201cc001002625241f281e90abe4d74029400b80163c440118b3d002600e433783391556329c1f188b8807310cc0008023167a002c031838707ca004c1818039026222cc20d81af10f60c241d240398002385c7888023002600e492b80bf00ce0ce45558a531b2a329c38a88b90926182c15e896a80cf000459e838707ca004c181867901462464b60869f12462a84b1c818b014200dcb82851d13b5018e70b8f1100020e7445d8509152a1a0c3408a5118fa0cbc030c3df05862dd201cc38707ca22cc20d854b043a4c6c96a96c904c5002e000800b00462cf4009803900ae19bc098850880af00040b88049883a09742f7403980462cf4219801300720f8c01dc5a90cde00041ce88b909f6379454a827b0a92039201cc001010e54ba005c38707ca0c0c459858f0836491cb69935d2636002c0b8402f8cea19cc38b82c321b606740cd83c30b5e19341d58b46804700e401780230412004c00083030076385c0248375159e2d3c5ba86170041012670b85bb002609d4a898509152a2a4c5288c7d065e049c5ba968b05861c5c86d819d0786012435b808d048101260099513152a294463e82750a12385c5b4867d16ea00f6284832f024e16ec1618b0d0e2e253c86d89f7000a127201dc039005e008c104801300762b3c5a7814f0c2e14240908127079e012459485af0cd219cc1ed8b69129e34fc4cd89a300ae2bfc5c6803d16e9015e00080ef022501260008303009222d477c8da5015e28b4319404986060dd40779691064a22940ab8075169a3aac01384a91e2e044c359403b807200bc0118209002600a4594803b04ea544c2848a950ce619d45288c7d16fe0cbc1ed8b75169e2bfc4a786e90b5e266c76b83b2807700a400096b1005e008c1818375007602ec09083cf064a01d45a68ea7004e12a429184608077000418185fd00764aac0904039807200041c383b7060612340118e1700020c0c3e7860b00c500ee2fe803a8073000418183e5070e0edc0198b4d005e3be401c88b4807722e454a8a5118fa3a0c1868c2d16bd00e60008303070e3cd406383e50026106c9ae91af238a088423384651cca1b5c027402f8046004c01c803b1c2e01240a78b7500ba182c310802e80930004181865080772dd40008023002600ec098850911762a5463e832f079e01240938a510b76082402b8c7d065e0f3c00085dd04120c0c0b880692cf609743738b830fb2243c32d815680930c0c1c383b7091a031c01988a52a661f3c18c85d10a4617cc24840398046004c01c80611c2e019c5ba807304ea142402e8669009101ce1ba801300020c0c010860b029e017645d8a9500ba174a033ce170072177401185bb0412004c033951304ea2a542848b7500d331f4197812714a21c5c161968b21b624cc2dc819d0765019e000830306ea22cc2c7931b149e517c01b406380422dd2030c0390046082400980010076005ca898275152a294463e832f16ea142433a80578ce619a402acb0d0926174c024c62116d100e6011801300020c0c1f2838705ce0edc24680c7006606dc5a680391c2e012402a805724ae341430587ce80af22ec54a87cf14a231f43108717061901560008cab060612341db83e500260aec290965f1cca059c66886a91f0d01261f2841b00ae220a011d323004500ce6558890804754bc7888013004600cc024814e8067004c0008039007609d2011c033002622ec5498bd119be008c0248b7f00aa2ca457f8b4f159e373404186170b5e1a5434b828122b60bdc17c833e80ab00cc45d8a9b14be2a4c66f802300920cb45948a9514a231f478880010f5616ec1048013073a2d3c5ba8acf0c2e16bc3fd87f90dd2015461f83c314ea046422a842b129e3e3c0de40499e220004b5887db00260c0c1f2838705ce0edc24680c7112222945a683190952148c31e8491116a38f49ae82d5008b399466840239e2200cc01c8b7f00023c4445d8a9d14922a6c52f96b10fb6004c1818b2916ea2b3c3fc86e90092008c03084c3079e0f741878063008a2da2031ca110c3e1b2a030c0230cd2011c5b440498ff2004c5678027022e01d4187910314222da430f86690d95)) (q (ReplayFast.packedGroup 6 0x19cc33a83db14a2299452f894f0e2a27dc5738b7f170e06e4a4482a70006127202ec053007e10cc02bc0171c2e3c44000839d1172048454a8a5118fa05a4339867500c1014e30580171c2e3c44005801316ea02dc02e403f802e385c788800b002600fc02980570ea600b445f831102420f6c54d8a93153a049c52f8cdf12fa018c59e8ae716fe2b3c46d8b871f9e2d3c34094890b8a31244a691cd1781018e00580171e2200fc00980570ea60c4427c801303c1015e00b803f00a610cc0318b3c80a7004c4b581e1129100fe00080171c2e3c44005801306060e742dd803f00a61d4c45f831102422a540938a5118fa00b41ed8b750e2a1c5c010968b0736253c4a9832d13ee00f40dc849d0006259c23b402d8016004c3a9802d1639014e01f8001002e002c009843300d23cc45ba802d917e2a545288c7d1c2e3c440058001073a0c440168120807f005c70b8f110016004c30580530ea600fc02e81e10769014e3058001002e385c788800b002601a4798803f123233849088047105e02c4129841d0bdd00fe305801300ba26fa00bc0130f562b3c01f8017167a18740114017807e004c00b8acf0016014c3a98b292f262a5454d8a93153e294453f8cdf127e015c5a7861718122b9c5ba8b7f2a5e2e34167900924ee0a8c4c990cf1299015e00b800b00a600fc00080070c4233840488203022603540234053807e004c00b8acf0002002c1ce843300d23cc457f979315262f4466f8053169e2e3430b8c0915ce2dfc3a381df1cfa07e2029c0170016004c00080691e625e4c54a8a51015e18845ba8b7f03d62e3201fc013002e2b3c0058053169e185c45c8a95153629446318c7d14fe00fc59e85a70a06015c3a98b29000e1adc5738b7516fe54bc5c690090566383202bc013002e2b3c0298b4f0c2e002c45c8a9518c631f401f8b3d0a06169c5288001073a10cc5738b7516fe54bc804835907be0cba01fc0170016004c5678053169e185c45c8a9514a231f400085bb007e1d4c00386b716ea2dfca9786e9065e0904188403f86060f9403488b52c76153c96f803e80a7005c000830300ae001c5c2869f07da095c01f857d02e2248c5ee8156802f005c029809b002625240058b3d15ce2dd45bf8acf016e2d3c337940519d646c4374849b0932017c02d8a9515362a4c8e38a511276297c66f8717239e441c61f830f1781026e0008115013600040f4801300a6002c1f2935d17923cc4203979315262bfc5738b7f159e2d3c5e881df03f1014e00b87ab00a601cc04a409d80260442029c00103d2014c5c283ed04ae4392029c0530137002c00987532f262a5454e8a4918fa005c42c896b167a2b9c5ba8b7f159e2da459484f9121a3c640bb969307e61b242b0908280a7000404380170f56002c04d805300265e4c1ae80cf1e61014e00083e500161eac00b80870136091c48c80530092004c1818a9518fa0ce42c685a30c524f4401b82b90dc615ec2c8845f1999026e009896b012b008c59e40538002484c04340178002004c005801900a6005c03e8b7f012a02741cd809b014f201447b409d8002014c00b800b00fa004c5bf8095003218d42d1882f0136097c4028ea7246204cc11188770dc9026e31a85a3105e23149e888710b01025600580130ea65e4c54e8a49041a0c4411b8b7516d21ba43fc811e80fb0c0c16e81e9246243941e392df12820c8c1a2854e802f014c000800b0606005c03e862119c23a9c0488203220620bc385879d04be44ac1908fec812322cc81486b080fb000400b805300fa0834005801307361d4c00083030622130c3ed83cf114a3a2c7f692df128101f60008017060622cc81488ff1df254ccab0800f0d61014e009800b000201a4798804907ca0c0c02988b51df202349e8803700fa0c443ed88c52a66153c544889125be0f9c3ea8571295d01f60008069116a01f43348b69123214fa046c3e5030e107c522407d80020c0c77c83e5002607a4048855f258603b2029c62300a501a61f2854b25be09aa029c0010baa01d44178f2504be061c9e8402b9e2205a401785c2804716a43378001073a22e401d84fb1bca2a541ee83db18c631f44ea91790672152400f8933141a26041fd84750c19002e0158e171e22008c10480130016014c4a488b902422a5463e8169167a049c031868107b6019e00989491f9e019c5ba400b8056385c788800b0046082400982752a26142454a8a5118c631f41978b7500e62cf40938bbb06b20b0c033cd0529f61312029c02b1e22008c009800106060dd4459858f00a64c6c01b88b902422a541e78c7d02d22cf43378a4f02ce028429397052baa28b2015c00b00460824009802b129222e454a8a9314a2318c63e8bd119be019c5678b4f029e2cf42d3850300d219bc340807d15fe020c3bc91d1165254bc09083db129e34fc4cd90cd07823b5c25f8b6a80d322e454a8c7d00d101f600080ef06ea19e40ab8b690d1217a484c842503e23942033c00b004600ac3d58859167a01f4009894911722a5454d8a5f13aa31f46318001073a2ca405e866f22f245ec5bf814907e60f6c2e3833900b615241a387fd003e24cc00284df079a28344c080f50ad6019a03ec0230016004c015894911722a5442c8b3d153a29245498cdf1536297c63e8c63000204547e78b7516fe2b3c5a7814f1652) (ReplayFast.packedGroup 6 0x484c0098003002a25ec45c8a9518fa00ba016c02d002600544bd87ab012a000c009814a805f05a406b84f8805b000c4578013002a002c00083031da60dd40fa931b0b1e00dc4f08f11029e03ca00ac00b0006004c000839d002a3c44019802f006200b4219803d1e6222ec28481e716ea2e1c54a86750ce61bac1ef8a5118fa0b0a01ec8b1007900b6018802f00660054788800b002600041ce8753117614240f38a9515362a4c33a867314a229fc66f802d07b625345738acf169e2e1c5c68d7b0b5e185c604876a807b004c00083e506e609ac20d8c9525be0f22018c00b0006000418180af02b2440a017c033002a3c440058003002608240188043007a09d41348509152a2a4c5288c7d14ca2dd45c386eb005d00f60008303070e32ac79a80470079010e009800106060dd4458943128720534213936d2a6655f419283cf07de0484305804e8063082401980151e22002c00180130002010c01882752a2614240f38a950cea19a43398a5100aa2dd2018c8af06060f941c383b7091a031c31f83252a6612a426b84910462089c28d8f8710a61f3c23280310c42034a021c003115e002c000830306ea4c6c2c7803709b202ba019c01500260004181803300863cc445d8a9500960e6c32a404b802a002c0018353015e000431a811319c21c1c02381c705ae55bc66980b12299010e0008065000500ce00180150042002c78885bb00260004032803304ea09a428481e7152a049c5288b291296001c1ed85470bbd00ce18183e5070e0edc2468033169a00a629082be8043000400988af0aa658ec0738c4d21561c14918804a802b002c001873b00260004181839d0f56005401480530086017479888bb0a122b9c5ba8acf169e2e3457f8a9515362a4c33a86730c2e16bc63e8a7f12762f4466f81210f4e302403383df051610cc1cd802080cf09dc464827280bb000418180150e06004c458806b04be07ec04581ab0f3a0c6c06c4053805200041818003002a002c00982090086014c476826904ea2a5454d8a930a12294463e8a7f17a2337c33a8673065e2e3459483db16ea2b3c5a78aff0c2e16bc3d38c09269d014e381830307ca0e1c1db848d050600cc03587cf169a1744291863d0eae1242021c00b2a5d00a600080030e06002c00981bb0052010c79888bb152a31f419783cf00a614ec05740538002004c181839b12824b7c5c1857d0fb2149447b4043800606ec0008303002a1c0c009803d154217a4a2180a904ba243c138953314d900f600580ae80531c0cb1d81bb0fb601bc59f91b7021604a44f18ca10a4a37f2005c013005200f44bd88b9152a31f40b4921300ce00a47888013000600f44bd88b9152a294463e81690242017435b811b0d02049c000839d0016014c01683db1a7e1d4c00c8ae716ea2d3c5c38f091f9e025c27b9263092606744c291d300861452033c00301ae01760098029007a0172029c0290026000c01e897b11722a5463e81691e220484528820909f21adc08d8681024e035c02983db16ea2e1c3758066805b2b4c58e802d164100f603480290016004c01e875311762a545288019000602d403b406980523c440058013007a1d4c284820d0052002c01e80030002019414280010606000c0148f110016004c01e875311762a5463e832f079e01941cd832502b2016454e897d0ca61c92032c8b10ae61694a118705145a03c2031c329253201d4023403d841200a4788800b0006004c07c82752a262a545288c7d16ea2e1c2848f030dd6151c01e405380162ca2014c0130f56014c4bd80950051018633a83dd098500a601480130006014c4bd88b9152a31f4000800b022a0e3c14a806480a70004001800b0026008c014801900a6210431a81130bf62d62029c38f0e060004009878b010a15bc1cd80a68053027c0014023800200a403e400b802600041ce8433001625ec45c8a9514a231f40118f1102d20484093805300c200ec3398b31166a00b456a40618026002c01180530032000c00080611542087a030c00b0046004c02ec97b03aa22e2029c013000625ec788812111722a5463e8169024e00041f28433073a1e341c38b3d013200ec34083df04ce597cb82810b145a08b460c87051de21e543af84d5196e17ba022cbc90bf63e1a011c7ab0026002c4bd88b91526337c0008b3d004600e604380388017000c06080030016005c788843300020e7402985fd1172048454a8a5118fa05a409380450006005c009801900020f94181806900ba3e1c20e878b277e17ec2cc84cf03fe14142e8832880bb0004001801700d22f242f792df0402015e085878b277e18acad584cb1459014e12d8002808b3a0c3398ae716ea2d84016c17907bd005e00083e500260c0c3c6848d05ce0a0c08781531f0e246402283c6801700041f2800300261c0c420932f043601a479888bb152a31f400587db100a3a9c47b807511220bfc73b8b591d0611442bd8b6880174cbc15488c51f0e224403a829c8007002c000839d002e3c4470b800316ea00b40f383112f26049c54a8a9b14a231f453f82c32d160f7c01fcae716fe2e348438b86805b004c05b4003802e3c440058013007e000c01681f724260c42016c02d00ae00fa016c073000700fc00b8e171e22002c0098001073a16ec029805d0ea62dd401688bf06220f4c6828a951536))) (q (q (ReplayFast.packedGroup 6 0x22ec54a8c7d18c6000c00980010606006c015803b00a22cf2015c005171a0004001800d015e006c1518aff16fe22ec54d893b152a31f4631839d086639b45738f8503be2cf4039846903c9006e37e83030bea2e141f682571706413a006c00511762a6c53f8a9518fa318c009802b001a55d400d8b4f0a06169caa580af171a508486e87a70d6e09cc0754031a4620c0c019401b8056001445d8a9319be2a6c53f800300260004018800716522dfc5678b4f171a1adc00d8617187e30241f88061054647cc4a689930e8900ce6de83c5020a5a1a00dc01b246200ca018c0011cda00c2015c00511762a6c53f8a9518fa000c062800d0b7600ac594954b007e019c197402b802600041f28e6d06e6491c12692f7021900360018005032e2cf2002c8bb153e24fc54e897d0006004c006802b0b760014aba804300b62dfc5678b87169e3f3c5948aff00a6010202dc0430056004c002957511762a542dd800d153e24fc54e897d1526337c54d8a5f18fa000c5bf8acf170e2d3c7e78b29259630c40348055220e016a034d489120e2b9c033c3cf2d89016e0008013159e000c181816b0102051c8e6843d2132456402c83cf0d2612e4566830506522da43cb85a3032205842538a2c8087000c3d5802b00260014aba88bb152a318c2dd800d10b231f40008acf16524b2c02181150cde1e5c21f90548087004c56788bb153e24fc54a8c6300061c3c5b484f9296205dc28485490a221ff2002c02b0b76003445d8a9f127e2a744be8a9b14be2a545328c7d0006004c0218b7f159e01cc5c38b290de24b2c0028aff142e0fac02980551072316c73f8565097a41d4199405592ae2f0414f850907a61a04274405380260004181816b0822216c02a843c800b00ac45d8a9518fa003400180431652004c56792cb170e2dfc2dd80730bba2a6c52f89d518c600041ce832d00a619bc2d491790a1245fc02d829f2f76260c4fe80050722137a02ac3cf00b22a02029c8b30606381c97a86ff2cf228b4ab0843108ae0c7412840438b762a5463e8c630026000418180c5008601468bd83cf1502016403991788087200437e912b02e100ae59e8043005622ec5498cdf17a22a6c52f80030026000400e8051169e2dfc5678ae7170e2bfc30b948903be29e4ad1833105550146196800100060074021802b001a21640098b7f159e2b9c5c38b4f1652067c45d8a9b14be30c430b9489153e24fc000839d02ee1fac28880510d2610640384051953a292465383b11ad9009601281d3246500760e8879914de0ff4411801180ea5372006c8bb1526337c5e88003000239b400885bb001a005430e801d00962dfc5738b87169e2bfc7e781df06620102025c00107ca004c3e3824c803b10cc00880150c3a012c2ba8b690026000c0008e6d002216ec42c84331176003400a861d00a22a745248a9b14be1c3c1ce86790a12130c13d8b7f15ce2e1c57f81df0fd6539cad193c7003a20e4239817306961b22028c37301f50036008800107ca10cc001800d009607a4043889f26ba22d2025c8bb152a31f46318001073a19bc2d4917b0392142482a8a21008f15249e340118006000459e8043002222d4b1d834d05d9010e59e803b9f0a000a015c02b167900c6000804907ca004c135837308364d740d391af06a100ae4638002802b004c567400d8026231c4b5858b1291002e1f283030f1a0e1c08e80990e0a334c5168190800705b4009801512f622e454a8c7d005605a49098013000600544bd88b9152a31f4015800b08060f3c00680010076013400a8433167a004c005801512f622e454a802b18fa05a4201812714a200041ce803080770424000802d1162004c18180af154200f48d7803b016207f4212835a8077543c1d7816700761b7c2a6857109fa4c64298403d860659ec05880a080770ebc03d402b802600544bd87ab012a00340098003002a25ec005802b00760e6c01e8121079e00041818043015e17a412e967b0cb624aa021c0010026028409481672e0a46dc29293a106cd00f6006802b0026002c00a87530006000418187db00de46dc085804309860f3c755910b02ad00ee00088ed000500ce571876f0bd100ae0158013000600544bd88b91526337c54a8c7d005a00bc59e402d80020f9400988b106e64fca015c0030ece0002006c013002a25ec45c8a9514ca31f45288a93041200b401e8169006600ac337800c8067004c001801512f622e454a8c7d001600f42018169024e00cc016803b15262dd4788827504122a744be8cdf17a22a6c53f8a5109f21adc08d868117762c342e28acf169e2e3457f8b29239a1e9c1ed934e807b004c00a897b0f5602540008003007a1c0c0058015002625ec181804702420f3c0ab8eab288602bc2f4825d2cf6196c3ec40478002000c01e80330026002c00a897b11722a5463e802d007609d418187db00de46dc02184c3079e3aac0ab40438bd2014201ec7030606070c0f78f228077004c000830306ea22c4a189439029a46bc213936d2a7a032420183cf03220caa019c02d0016004c001801512f622e454a8a511526337c63e8001073a10cc59e8ed3007600bc2018169024e00c634083df04ee2dd49318b86805f00040098049167e1f6c19c8679025217a462c86892a32122c76c8ac0805b004c00a897b11722a5463e802d02d2) (ReplayFast.packedGroup 6 0x5d8c2498557152a537463180590022037413240118f1e001a005c00b0c5e000a005c001001639b400389c900261e6c4bc9763152a318c0e8881529ba016437d80030ed2307c6ef8493003a129c95189d104c9002e00380110016005401080f9002625ec13a921301fd00560108f110016004c003801112f62164104873b000603e413a976301fe0f4c54a83cf024e294400a8b3d0d02005c1ed801f14c21dfc5c38aff1f9e1bac27983eb21b6443c38d4017802609d407f86812ec62a545328f1107a6049c003873b00020e7458e8abb15d62c6459083df0106169c375826d09e6456c1f58f530755005600380f900061da400088af13a2134400b810b01c228b2005c001000e3b4c0088b3d002625ec005866f004204c407f400b80020f9400381d9070e004410b800b06722aac513801500020f94009830319a6298c192401580720002005c013000e000410b8ed3167a10cc4bd873b073a19e434086832972590456080a3117a0f4c54a8a9307be299466f826d002a002c21d8b4118b21bac1d5808309e617ac1f58f52802b2a4c66f8a9518fa001c0008087005d00460088015000e004c07c8275004203fc305801b0046001c0008303105e1c1c0e181ef00c5008e00a80070026000491883ed07de12bc6c9804f0bb6032c130831d03de21d4bbc401b800e000c3b480930bf9004600d8669002a001c00187690026000412d802116d218d42d1811304c243ac38381c303de211c29a929902b621acb4f8011004d008604f8006803700540008007004601947888021002a004c13a800700061da4000830304760e3c2fe83d3079e005c0858c190036175419283290bb213c4117888e8037001c000942300ea58ec00d81cd0386009c0148a2c8037001c000810b1832000c3b483030646015c3ad82290155005e181967b1b7a32840504015802e001e0b680070006009400a801b006a26dc0e8802d005616a43378033006e2aacaa58338806f004c50e8ca722f25d8c02c8acc8067000c3b4801300021bf4768876507165372015c0250036001c0018035005600040e88013006e48c401994dc806f0004001876909622e940e281db0dfe28b42a889e2805b000c0038013013a1dc42f2402b815e006e015801b0005003e00187690026000437e82db10024c3406d912b0e660ba49188027039604040078513006e36f4213839a805700b400381d1002a00940098001060610c401582750652016401d803d0b5201cc637403d804a2cf201dc02d004a484a019d705007900b60038025000233540e880030ed2004c181802b065201fc250402b80061da400083ed07de16fa00dc3bf16fd005600980250006001c0008e6d006a00ac016858b1292022433785a9003610cc1ce88bd18de2a5400a805f18c631f482a88f50063011c19c402d80020f940098aa1005a208c52d8031145a00f2016c18b02c500ae0038025009600ac00180011cda022401a801b0866004c1ce807912d622f433c8a9518c631f447a833904f61f6c018802d20aa15240f2402d80020f94181802d060a0ca451681d32cbd00b600083e500260c0cb82802d0322334a018c6ff01b500b6001876900020c0c02c831f0b9e124c40b402b8006001c0008e6d006a0f943b486fd00920b6c1018801261a438406d80270a2602340078037179211340804025800e000c0128adf0069009600380030ed212cc2ec8075243e208c64740078a66000e001816c800b0fa40004003800e00140018013029e006e00980011cda012c7984007800a000c00980070ea609bc13a4007800a000c00980011cda02da002c8bb152a31f40038025003600145c38b3d24ba2e32002c01b004a004c45d8003000a25e454a8c63167a19bc28490550fb60922012c007002622ec54e897d000600144bc8a9f127e2a4c66f8a9b14fe2a5463e800106061ca40128acf170e2d3c594801b167a3f3c1f9802b171a552c74c88d50f4e0f3c02a816b028e47342208059059e2a045668ae68057009459488bb152a31f400d8b3d07e60014001800106061ca47e78b4f000e2e1c0098acf153a25f44bc86fb153e24fc5498cdf17a229943c08df908a62bfc0299677010645648e892890d3242c42078a3d1472226c1e09293053e11ec1528332804b0014001800106061ca40038013117625e454d893b14fe2a5463e8c63073a10cc061802d159e2e1c5a78ae715fe020c00d8b3d0a06456425c8025171a3a6422e83df207a11a44168afa804b2cf400083030e522d3c37d878108a606145b4401b800a1e3c0014007802622ec001800512f22a5463180dd169e001c3c78b3d0cde0d7c82a87db011d001e001800501ba2d3c0098acf11762a744be8979153e24fc5498cdf152a31f4000801b005600946fc8b29000e2e3459e8fcf15fe59dc1f880530d6e0fcc22e80831a7e4744036402580021bec009830300ba58ec018839b004a00cc1f78075150100ce37d91010b7a009c3a78106806302cc3ed89c880571bec3c08cd5100204541c7856e803700040018b3f1016440401881050615003618180c30df605f43c08801108208044618b3f0fa21d847568bb911510016006800511762a6c52f8a7f152a299463e8001073a2dfcaa58b87171a5084284832f17b6116c21782730a790036006800300020c0c00d88b519ad006e00280af001a)) (q (ReplayFast.packedGroup 3 0x121c0014001800a003400880070df64c340009231002e005400580130099001600187690022001c14886fb261a009c08b8017086600140048607002a02f4009800b1e6200444bc8001073a22f454a8c6318fa2cf433785c7006245ea004c0130016005c7988015000e00444bc80a5001222f43ed8a95167a375c6319056800b000c3b48011000e0a4437d930d004e0054009800b003200041818729000a04143248044801b005c008800b000e0004006800e802f0044003800100061da414886fb06064c342cd9231004e109c2d04015800e1e3c008c00b1386000a005c0070026000400589791cda1e6c0e889c91bbe) (ReplayFast.packedGroup 0 0x23640b680010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h58 h59 h63 h64 h90 h100 h105 h110 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u67 67),Z3645,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u90 Z1525 90),(R Z2218 u105 105)⟩,⟨⟨Z481,Z2902,Z481,Z481⟩,⟨(R u70 Z1089 70),Z3830,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),Z2346⟩,⟨⟨Z612,(R (R (R Z3207 u110 110) u122 122) u125 125),Z612,Z612⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4079,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u100 Z1846 100),(R u121 Z2523 121)⟩,⟨⟨Z771,Z3446,Z771,Z771⟩,⟨Z1409,Z4158,Z1409,Z1409⟩,(R u71 Z2003 71),Z2674⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2800,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3713,Z978,Z978⟩,Z1565,Z2250⟩,⟨⟨Z516,(R u121 Z2936 121),Z516,Z516⟩,⟨(R u7 Z1124 7),Z3866,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1719 u2 2) u36 36),Z2410⟩,⟨⟨(R u6 Z648 6),(R Z3314 u127 127),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u90 Z1312 90),Z4097,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1883,Z2570⟩,⟨⟨(R u1 Z806 1),Z3500,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1431,Z2051,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2833,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3757,Z1003,Z1003⟩,(R Z1612 u64 64),(R u100 Z2266 100)⟩,⟨⟨Z554,(R (R Z3078 u58 58) u64 64),Z554,Z554⟩,⟨Z1163,Z4024,Z1163,Z1163⟩,Z1763,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3341,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1348 u59 59),Z4124,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1918 6),Z2610⟩,⟨⟨Z872,Z3557,Z872,Z872⟩,Z1468,Z2126,Z2729⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),(R Z2880 u64 64),(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨(R Z1051 u69 69),Z3800,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z577,(R u57 Z3111 57),Z577,Z577⟩,⟨Z1200,Z4044,Z1200,Z1200⟩,(R u100 Z1828 100),(R Z2485 u110 110)⟩,⟨⟨(R u71 Z732 71),Z3390,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1381,Z4142,Z1381,Z1381⟩,(R u7 Z1967 7),Z2643⟩,⟨⟨Z911,Z3614,Z911,Z911⟩,(R Z1506 u26 26),Z2185,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3663,Z951,Z951⟩,Z1535,(R Z2222 u105 105)⟩,⟨⟨Z493,Z2907,Z493,Z493⟩,⟨(R u70 Z1097 70),Z3837,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨Z619,Z3302,Z619,Z619⟩,⟨(R u121 Z1255 121),Z4083,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1850 100),(R u121 Z2531 121)⟩,⟨⟨Z778,Z3469,Z778,Z778⟩,⟨(R u90 Z1413 90),Z4162,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2019,Z2678⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2804,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3721,Z982,Z982⟩,(R Z1582 u127 127),(R u100 Z2254 100)⟩,⟨⟨(R Z525 u67 67),(R u121 Z3027 121),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1132,Z3875,Z1132,Z1132⟩,Z1724,Z2419⟩,⟨⟨Z656,Z3319,Z656,Z656⟩,⟨(R (R u90 Z1320 90) u122 122),(R (R Z4101 u63 63) u127 127),(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1890,Z2579⟩,⟨⟨(R u65 Z824 65),Z3512,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1442,(R u57 Z2070 57),Z2695⟩⟩,⟨⟨⟨Z391,Z2839,Z391,Z391⟩,⟨Z1022,Z3762,Z1022,Z1022⟩,Z1616,Z2272⟩,⟨⟨Z558,Z3087,Z558,Z558⟩,⟨Z1174,Z4028,Z1174,Z1174⟩,(R u100 Z1774 100),(R Z2461 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3359,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1360,Z4128,Z1360,Z1360⟩,(R u6 Z1924 6),(R Z2618 u59 59)⟩,⟨⟨Z878,Z3574,Z878,Z878⟩,(R Z1478 u125 125),(R Z2140 u58 58),Z2736⟩⟩,⟨⟨⟨(R u90 Z453 90),(R Z2885 u64 64),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u6 Z1060 6),Z3806,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2332⟩,⟨⟨Z581,(R u57 Z3124 57),Z581,Z581⟩,⟨(R Z1210 u72 72),Z4063,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u100 Z1832 100),(R u57 Z2490 57)⟩,⟨⟨Z743,Z3412,Z743,Z743⟩,⟨Z1385,(R (R Z4146 u63 63) u127 127),Z1385,Z1385⟩,(R u7 Z1974 7),Z2647⟩,⟨⟨(R Z921 u3 3),Z3619,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1510,(R Z2193 u59 59),Z2760⟩⟩⟩,⟨⟨⟨⟨Z141,Z2788,Z141,Z141⟩,⟨Z957,Z3690,Z957,Z957⟩,Z1540,Z2227⟩,⟨⟨Z501,Z2911,Z501,Z501⟩,⟨(R u70 Z1103 70),Z3854,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1687 u105 105),Z2387⟩,⟨⟨(R Z628 u69 69),Z3306,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2547⟩,⟨⟨(R Z787 u72 72),Z3479,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨(R u90 Z1417 90),(R (R Z4166 u63 63) u127 127),(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u100 Z2038 100),Z2682⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2809,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3735,Z990,Z990⟩,(R Z1586 u127 127),(R u100 Z2258 100)⟩,⟨⟨Z529,(R u121 Z3040 121),Z529,Z529⟩,⟨(R u71 Z1146 71),Z3879,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1731 100),(R Z2432 u127 127)⟩,⟨⟨(R u70 Z670 70),Z3325,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1325,Z4116,Z1325,Z1325⟩,(R Z1901 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3522,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1452,(R u57 Z2078 57),Z2712⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z2854 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z3776,Z1034,Z1034⟩,Z1620,Z2289⟩,⟨⟨Z565,Z3097,Z565,Z565⟩,⟨(R Z1184 u8 8),Z4033,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1780 100),Z2469⟩,⟨⟨(R u71 Z717 71),Z3376,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1369,Z4132,Z1369,Z1369⟩,(R u70 Z1941 70),Z2627⟩,⟨⟨(R u90 Z886 90),Z3579,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1483,Z2158,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z460,Z2891,Z460,Z460⟩,⟨(R u6 Z1069 6),Z3820,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2336⟩,⟨⟨Z590,(R (R Z3179 u58 58) u64 64),Z590,Z590⟩,⟨(R Z1215 u72 72),Z4069,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u100 Z1836 100),(R u57 Z2499 57)⟩,⟨⟨Z751,Z3420,Z751,Z751⟩,⟨Z1395,Z4150,Z1395,Z1395⟩,(R u71 Z1988 71),Z2652⟩,⟨⟨Z929,Z3629,Z929,Z929⟩,(R u90 Z1514 90),Z2203,Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2793,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z973,Z3707,Z973,Z973⟩,(R Z1560 u63 63),Z2235⟩,⟨⟨Z507,(R u57 Z2926 57),Z507,Z507⟩,⟨(R u7 Z1116 7),Z3861,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R Z2406 u63 63)⟩,⟨⟨(R u6 Z638 6),Z3310,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u90 Z1303 90),Z4092,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R Z1876 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3489,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1421,(R u100 Z2043 100),Z2686⟩⟩,⟨⟨⟨Z368,Z2818,Z368,Z368⟩,⟨Z999,Z3750,Z999,Z999⟩,Z1601,Z2262⟩,⟨⟨Z550,(R (R (R Z3073 u58 58) u59 59) u64 64),Z550,Z550⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2437⟩,⟨⟨Z686,Z3333,Z686,Z686⟩,⟨(R Z1344 u59 59),Z4120,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨Z849,Z3545,Z849,Z849⟩,Z1457,Z2086,Z2723⟩⟩,⟨⟨⟨Z421,Z2859,Z421,Z421⟩,⟨Z1041,Z3784,Z1041,Z1041⟩,Z1627,Z2302⟩,⟨⟨Z570,(R Z3101 u122 122),Z570,Z570⟩,⟨Z1193,Z4040,Z1193,Z1193⟩,Z1789,Z2481⟩,⟨⟨(R u71 Z726 71),Z3384,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1373,Z4138,Z1373,Z1373⟩,(R Z1952 u110 110),Z2638⟩,⟨⟨Z900,Z3602,Z900,Z900⟩,Z1491,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z474,Z2897,Z474,Z474⟩,⟨(R u6 Z1076 6),Z3826,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨(R Z604 u5 5),(R (R Z3184 u58 58) u64 64),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1232 57),Z4073,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1840 100),(R u57 Z2506 57)⟩,⟨⟨(R Z760 u8 8),Z3433,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨(R u90 Z1405 90),Z4154,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z1997 71),Z2660⟩,⟨⟨Z937,Z3639,Z937,Z937⟩,(R u90 Z1519 90),Z2214,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2781,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z948 u67 67),Z3649,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u90 Z1526 90),(R Z2219 u105 105)⟩,⟨⟨Z484,Z2903,Z484,Z484⟩,⟨(R u70 Z1091 70),Z3831,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1661,Z2348⟩,⟨⟨Z613,(R (R (R Z3209 u110 110) u122 122) u125 125),Z613,Z613⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4080,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u100 Z1847 100),(R u121 Z2525 121)⟩,⟨⟨Z772,Z3454,Z772,Z772⟩,⟨Z1410,Z4159,Z1410,Z1410⟩,(R u71 Z2004 71),Z2675⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2801,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3716,Z979,Z979⟩,Z1566,(R u100 Z2251 100)⟩,⟨⟨Z519,(R u121 Z2938 121),Z519,Z519⟩,⟨(R u7 Z1127 7),Z3868,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1720 100),Z2412⟩,⟨⟨(R u6 Z650 6),(R Z3315 u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u90 Z1317 90) u122 122),Z4098,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1884,Z2571⟩,⟨⟨(R u1 Z811 1),Z3501,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1433,(R u100 Z2054 100),Z2691⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2835,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z3758,Z1004,Z1004⟩,(R Z1613 u64 64),(R u100 Z2267 100)⟩,⟨⟨Z555,Z3083,Z555,Z555⟩,⟨Z1168,Z4025,Z1168,Z1168⟩,(R (R Z1768 u3 3) u36 36),(R Z2458 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3351,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1354,Z4125,Z1354,Z1354⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨(R u90 Z873 90),Z3559,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1475,Z2128,Z2730⟩⟩,⟨⟨⟨Z448,(R Z2881 u64 64),Z448,Z448⟩,⟨(R Z1053 u69 69),Z3801,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z578,(R u57 Z3112 57),Z578,Z578⟩,⟨Z1202,Z4045,Z1202,Z1202⟩,(R u100 Z1829 100),Z2486⟩,⟨⟨Z735,Z3401,Z735,Z735⟩,⟨Z1382,Z4143,Z1382,Z1382⟩,(R u7 Z1968 7),Z2644⟩,⟨⟨Z913,Z3615,Z913,Z913⟩,(R Z1507 u26 26),Z2188,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3665,Z952,Z952⟩,Z1536,Z2223⟩,⟨⟨(R Z495 u3 3),Z2908,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1099 70),Z3839,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨Z622,Z3303,Z622,Z622⟩,⟨(R u121 Z1257 121),Z4084,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1851 100),(R u121 Z2532 121)⟩,⟨⟨Z781,Z3470,Z781,Z781⟩,⟨(R u90 Z1414 90),Z4163,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2025,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2805,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,Z3722,Z983,Z983⟩,(R Z1583 u127 127),Z2255⟩,⟨⟨(R Z526 u67 67),(R u121 Z3028 121),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1139 71),Z3876,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2421⟩,⟨⟨(R u70 Z661 70),Z3320,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u90 Z1321 90) u122 122),Z4113,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1892,Z2580⟩,⟨⟨(R u65 Z828 65),Z3517,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1449,(R u57 Z2072 57),Z2700⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2844,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z3763,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,Z2276⟩,⟨⟨Z560,Z3088,Z560,Z560⟩,⟨Z1176,Z4029,Z1176,Z1176⟩,(R u100 Z1775 100),Z2466⟩,⟨⟨(R u7 Z706 7),Z3372,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1365,Z4129,Z1365,Z1365⟩,(R u6 Z1925 6),(R Z2619 u59 59)⟩,⟨⟨(R u90 Z880 90),Z3575,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1479 u125 125),(R Z2141 u58 58),Z2738⟩⟩,⟨⟨⟨Z454,Z2887,Z454,Z454⟩,⟨(R u6 Z1063 6),Z3810,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,Z2333⟩,⟨⟨Z583,Z3158,Z583,Z583⟩,⟨(R Z1212 u72 72),Z4064,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1833 100),(R u57 Z2493 57)⟩,⟨⟨Z745,Z3413,Z745,Z745⟩,⟨Z1392,Z4147,Z1392,Z1392⟩,(R u7 Z1976 7),Z2648⟩,⟨⟨Z925,Z3620,Z925,Z925⟩,Z1511,(R Z2194 u59 59),Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2790,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z958,Z3691,Z958,Z958⟩,Z1545,Z2229⟩,⟨⟨Z503,(R u57 Z2923 57),Z503,Z503⟩,⟨Z1105,Z3858,Z1105,Z1105⟩,Z1693,Z2389⟩,⟨⟨(R Z630 u69 69),Z3307,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u90 Z1297 90),Z4088,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1869,Z2560⟩,⟨⟨(R Z789 u72 72),Z3483,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1418,(R (R Z4167 u63 63) u127 127),Z1418,Z1418⟩,Z2039,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2810,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z3737,Z993,Z993⟩,Z1587,Z2259⟩,⟨⟨Z532,(R u121 Z3041 121),Z532,Z532⟩,⟨(R u71 Z1148 71),Z3881,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1733 100),(R Z2433 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3327,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1334,Z4117,Z1334,Z1334⟩,(R Z1902 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3524,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1453,(R u57 Z2080 57),Z2713⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z2856 u127 127),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1035,Z3778,Z1035,Z1035⟩,Z1622,Z2297⟩,⟨⟨Z566,Z3098,Z566,Z566⟩,⟨(R Z1186 u8 8),Z4035,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1783,Z2470⟩,⟨⟨(R u71 Z720 71),Z3378,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1370,Z4133,Z1370,Z1370⟩,(R u70 Z1944 70),Z2629⟩,⟨⟨(R u90 Z889 90),Z3589,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1484,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u90 Z463 90),Z2892,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u6 Z1071 6),Z3823,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨Z599,(R (R Z3180 u58 58) u64 64),Z599,Z599⟩,⟨Z1216,Z4070,Z1216,Z1216⟩,(R u100 Z1837 100),(R u57 Z2502 57)⟩,⟨⟨Z752,Z3422,Z752,Z752⟩,⟨(R u90 Z1402 90),Z4151,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1991 71),Z2654⟩,⟨⟨Z931,Z3632,Z931,Z931⟩,Z1516,Z2204,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2794,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3708,Z975,Z975⟩,Z1561,Z2236⟩,⟨⟨Z510,(R u57 Z2927 57),Z510,Z510⟩,⟨(R u7 Z1118 7),Z3862,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R Z2407 u63 63)⟩,⟨⟨(R u6 Z642 6),(R Z3311 u127 127),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u90 Z1306 90),Z4094,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1879,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3491,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1426,Z2045,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2819,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3752,Z1000,Z1000⟩,(R Z1609 u64 64),(R u100 Z2263 100)⟩,⟨⟨Z551,(R (R (R Z3074 u58 58) u59 59) u64 64),Z551,Z551⟩,⟨(R u71 Z1155 71),Z4019,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,Z2439⟩,⟨⟨(R u7 Z688 7),Z3335,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),Z4121,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z852,Z3546,Z852,Z852⟩,Z1460,Z2117,Z2724⟩⟩,⟨⟨⟨Z425,Z2862,Z425,Z425⟩,⟨Z1043,Z3786,Z1043,Z1043⟩,Z1628,Z2317⟩,⟨⟨Z574,(R Z3102 u122 122),Z574,Z574⟩,⟨Z1194,Z4041,Z1194,Z1194⟩,(R Z1798 u67 67),(R Z2482 u110 110)⟩,⟨⟨(R u71 Z727 71),Z3385,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1374,(R (R Z4139 u63 63) u127 127),Z1374,Z1374⟩,Z1958,Z2640⟩,⟨⟨Z902,Z3603,Z902,Z902⟩,Z1496,(R (R Z2169 u110 110) u122 122),Z2753⟩⟩,⟨⟨⟨Z477,Z2899,Z477,Z477⟩,⟨(R u6 Z1077 6),Z3827,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨Z607,Z3199,Z607,Z607⟩,⟨(R u57 Z1234 57),Z4074,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1841 100),(R u121 Z2516 121)⟩,⟨⟨(R Z761 u8 8),Z3434,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1406,Z4155,Z1406,Z1406⟩,(R u71 Z1999 71),Z2662⟩,⟨⟨Z939,Z3641,Z939,Z939⟩,(R u90 Z1520 90),Z2215,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z949 u67 67),Z3651,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1531,(R Z2220 u105 105)⟩,⟨⟨Z486,Z2905,Z486,Z486⟩,⟨(R u70 Z1093 70),Z3833,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2351⟩,⟨⟨Z616,(R (R Z3210 u110 110) u122 122),Z616,Z616⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4081,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u100 Z1848 100),(R u121 Z2528 121)⟩,⟨⟨Z775,Z3456,Z775,Z775⟩,⟨Z1411,Z4160,Z1411,Z1411⟩,Z2005,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2802,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3718,Z980,Z980⟩,Z1571,Z2252⟩,⟨⟨(R Z521 u67 67),(R u121 Z2943 121),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1129 7),Z3873,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1721 100),Z2413⟩,⟨⟨(R u6 Z651 6),Z3317,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u90 Z1318 90) u122 122),Z4099,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1886,Z2574⟩,⟨⟨Z814,Z3509,Z814,Z814⟩,Z1434,(R Z2061 u72 72),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2836,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1013,Z3759,Z1013,Z1013⟩,Z1614,Z2268⟩,⟨⟨Z556,Z3084,Z556,Z556⟩,⟨Z1170,Z4026,Z1170,Z1170⟩,(R (R Z1769 u3 3) u36 36),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3352,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1355,Z4126,Z1355,Z1355⟩,(R u6 Z1921 6),(R Z2615 u59 59)⟩,⟨⟨Z875,Z3560,Z875,Z875⟩,(R Z1476 u125 125),Z2135,Z2732⟩⟩,⟨⟨⟨(R u90 Z450 90),Z2882,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R Z1055 u69 69),Z3803,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z579,(R u57 Z3122 57),Z579,Z579⟩,⟨Z1204,Z4046,Z1204,Z1204⟩,(R u100 Z1830 100),(R Z2487 u110 110)⟩,⟨⟨Z739,Z3403,Z739,Z739⟩,⟨Z1383,Z4144,Z1383,Z1383⟩,(R u7 Z1971 7),Z2645⟩,⟨⟨Z916,Z3616,Z916,Z916⟩,(R u90 Z1508 90),(R Z2191 u59 59),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3670,Z954,Z954⟩,Z1537,Z2224⟩,⟨⟨(R Z496 u3 3),Z2909,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1100 70),Z3840,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2384⟩,⟨⟨Z625,Z3304,Z625,Z625⟩,⟨(R u121 Z1258 121),Z4085,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,Z2537⟩,⟨⟨Z784,Z3471,Z784,Z784⟩,⟨(R u90 Z1415 90),(R (R Z4164 u63 63) u127 127),(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R (R Z2033 u8 8) u36 36),Z2680⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2806,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3724,Z986,Z986⟩,(R Z1584 u127 127),Z2256⟩,⟨⟨Z527,(R u121 Z3029 121),Z527,Z527⟩,⟨(R u71 Z1142 71),Z3877,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,(R Z2429 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3321,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,Z1895,Z2583⟩,⟨⟨(R u65 Z830 65),Z3519,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1450,(R u57 Z2074 57),Z2703⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2845,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z3764,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,Z2281⟩,⟨⟨Z561,Z3095,Z561,Z561⟩,⟨Z1178,Z4030,Z1178,Z1178⟩,(R u100 Z1777 100),Z2467⟩,⟨⟨Z709,Z3373,Z709,Z709⟩,⟨Z1366,Z4130,Z1366,Z1366⟩,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨(R u90 Z882 90),Z3577,(R u90 Z882 90),(R u90 Z882 90)⟩,(R Z1480 u125 125),(R Z2142 u58 58),Z2742⟩⟩,⟨⟨⟨(R u90 Z457 90),Z2889,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u6 Z1065 6),Z3817,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1638,Z2334⟩,⟨⟨Z584,Z3166,Z584,Z584⟩,⟨(R Z1213 u72 72),Z4066,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u100 Z1834 100),(R u57 Z2496 57)⟩,⟨⟨Z746,Z3415,Z746,Z746⟩,⟨Z1393,Z4148,Z1393,Z1393⟩,(R u7 Z1977 7),Z2649⟩,⟨⟨Z926,Z3623,Z926,Z926⟩,(R u90 Z1512 90),(R Z2195 u59 59),Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2791,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z962,Z3696,Z962,Z962⟩,Z1546,Z2230⟩,⟨⟨Z504,(R u57 Z2924 57),Z504,Z504⟩,⟨Z1110,Z3859,Z1110,Z1110⟩,Z1698,Z2393⟩,⟨⟨(R Z631 u69 69),Z3308,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u90 Z1298 90),(R (R Z4089 u63 63) u127 127),(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R Z790 u72 72),Z3486,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1419,Z2040,Z2684⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2812,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3746,Z995,Z995⟩,Z1595,(R u100 Z2260 100)⟩,⟨⟨Z538,(R Z3050 u127 127),Z538,Z538⟩,⟨(R u71 Z1150 71),Z4015,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3328,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1336,Z4118,Z1336,Z1336⟩,(R Z1904 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z840,Z3531,Z840,Z840⟩,Z1454,(R u57 Z2081 57),Z2721⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z2857 u127 127),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1037,Z3780,Z1037,Z1037⟩,Z1623,Z2299⟩,⟨⟨Z567,(R Z3099 u122 122),Z567,Z567⟩,⟨(R Z1187 u8 8),Z4037,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1784,Z2471⟩,⟨⟨(R u71 Z721 71),Z3380,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1371,Z4136,Z1371,Z1371⟩,(R u70 Z1947 70),Z2632⟩,⟨⟨(R Z894 u66 66),Z3591,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1485,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u90 Z466 90),Z2894,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u6 Z1073 6),Z3824,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨(R Z601 u5 5),(R (R Z3181 u58 58) u64 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1229 57),Z4071,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1838 100),(R u57 Z2503 57)⟩,⟨⟨Z755,Z3424,Z755,Z755⟩,⟨(R u90 Z1403 90),(R (R Z4152 u63 63) u127 127),(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1993 71),Z2656⟩,⟨⟨Z933,Z3633,Z933,Z933⟩,Z1517,Z2206,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2796,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z976,Z3710,Z976,Z976⟩,Z1562,Z2239⟩,⟨⟨Z512,(R u57 Z2928 57),Z512,Z512⟩,⟨(R u7 Z1120 7),Z3863,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1715 u2 2) u36 36),(R Z2408 u63 63)⟩,⟨⟨(R u6 Z644 6),(R Z3312 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u90 Z1307 90),Z4095,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1880,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z800 1),Z3495,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1428,(R u100 Z2048 100),Z2688⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2830 u63 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3753,Z1001,Z1001⟩,(R Z1610 u64 64),(R u100 Z2264 100)⟩,⟨⟨Z552,(R (R (R Z3075 u58 58) u59 59) u64 64),Z552,Z552⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1758,Z2444⟩,⟨⟨(R u7 Z691 7),Z3337,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),(R (R Z4122 u63 63) u127 127),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1914 6),Z2604⟩,⟨⟨Z858,Z3550,Z858,Z858⟩,Z1462,Z2119,Z2725⟩⟩,⟨⟨⟨Z428,Z2863,Z428,Z428⟩,⟨Z1045,Z3787,Z1045,Z1045⟩,Z1629,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z575,(R Z3104 u122 122),Z575,Z575⟩,⟨Z1196,Z4042,Z1196,Z1196⟩,(R u100 Z1826 100),(R Z2483 u110 110)⟩,⟨⟨(R u71 Z729 71),Z3386,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1375,Z4140,Z1375,Z1375⟩,(R u7 Z1962 7),Z2641⟩,⟨⟨Z905,Z3610,Z905,Z905⟩,Z1497,Z2170,Z2754⟩⟩,⟨⟨⟨Z478,Z2900,Z478,Z478⟩,⟨Z1079,Z3828,Z1079,Z1079⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨Z609,(R (R (R Z3205 u110 110) u122 122) u125 125),Z609,Z609⟩,⟨(R u57 Z1235 57),Z4075,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1842 100),(R u121 Z2519 121)⟩,⟨⟨Z768,Z3437,Z768,Z768⟩,⟨Z1407,Z4156,Z1407,Z1407⟩,(R u71 Z2000 71),Z2665⟩,⟨⟨Z942,Z3642,Z942,Z942⟩,Z1522,Z2216,Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2783,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z950 u67 67),Z3661,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1534,Z2221⟩,⟨⟨Z490,Z2906,Z490,Z490⟩,⟨(R u70 Z1095 70),Z3835,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2353⟩,⟨⟨Z618,Z3301,Z618,Z618⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4082,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u100 Z1849 100),(R u121 Z2529 121)⟩,⟨⟨Z777,Z3465,Z777,Z777⟩,⟨(R u90 Z1412 90),(R (R Z4161 u63 63) u127 127),(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2011,Z2677⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2803,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z981,Z3719,Z981,Z981⟩,Z1572,Z2253⟩,⟨⟨(R Z522 u67 67),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1130 7),Z3874,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1722 100),Z2415⟩,⟨⟨(R u6 Z653 6),Z3318,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u90 Z1319 90) u122 122),Z4100,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1889,Z2577⟩,⟨⟨(R u65 Z821 65),Z3510,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1440,(R u57 Z2067 57),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2838,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,Z3760,Z1019,Z1019⟩,Z1615,(R u100 Z2269 100)⟩,⟨⟨Z557,Z3085,Z557,Z557⟩,⟨Z1172,Z4027,Z1172,Z1172⟩,(R u100 Z1773 100),(R Z2460 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3353,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1356,Z4127,Z1356,Z1356⟩,(R u6 Z1923 6),(R Z2616 u59 59)⟩,⟨⟨(R u90 Z876 90),Z3572,(R u90 Z876 90),(R u90 Z876 90)⟩,(R Z1477 u125 125),(R Z2138 u58 58),Z2733⟩⟩,⟨⟨⟨Z451,(R Z2884 u64 64),Z451,Z451⟩,⟨Z1057,Z3805,Z1057,Z1057⟩,Z1635,Z2330⟩,⟨⟨Z580,(R u57 Z3123 57),Z580,Z580⟩,⟨Z1207,(R (R Z4047 u63 63) u127 127),Z1207,Z1207⟩,(R u100 Z1831 100),Z2488⟩,⟨⟨Z742,Z3410,Z742,Z742⟩,⟨Z1384,Z4145,Z1384,Z1384⟩,(R u7 Z1973 7),Z2646⟩,⟨⟨(R Z919 u3 3),Z3617,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1509,Z2192,Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2787,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z956,Z3689,Z956,Z956⟩,Z1539,Z2226⟩,⟨⟨(R Z500 u3 3),Z2910,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1102 70),Z3841,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1685 65),Z2386⟩,⟨⟨(R Z627 u69 69),Z3305,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1260 121),Z4086,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,Z2541⟩,⟨⟨(R Z786 u72 72),Z3472,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u90 Z1416 90),Z4165,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R (R Z2034 u8 8) u36 36),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2807,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z988,Z3733,Z988,Z988⟩,(R Z1585 u127 127),(R u100 Z2257 100)⟩,⟨⟨Z528,(R u121 Z3039 121),Z528,Z528⟩,⟨(R u71 Z1144 71),Z3878,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1730 100),(R Z2431 u127 127)⟩,⟨⟨(R u70 Z667 70),Z3323,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1324,Z4115,Z1324,Z1324⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨(R u65 Z832 65),Z3521,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1451,(R u57 Z2076 57),Z2707⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2853 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z3775,Z1032,Z1032⟩,Z1619,Z2283⟩,⟨⟨Z564,Z3096,Z564,Z564⟩,⟨Z1181,(R (R Z4031 u63 63) u127 127),Z1181,Z1181⟩,(R u100 Z1778 100),Z2468⟩,⟨⟨(R u71 Z714 71),Z3375,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1368,(R (R Z4131 u63 63) u127 127),Z1368,Z1368⟩,(R u70 Z1938 70),Z2625⟩,⟨⟨Z884,Z3578,Z884,Z884⟩,Z1481,(R Z2143 u58 58),Z2745⟩⟩,⟨⟨⟨(R u90 Z459 90),Z2890,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u6 Z1067 6),Z3818,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1639,Z2335⟩,⟨⟨Z587,Z3178,Z587,Z587⟩,⟨(R Z1214 u72 72),Z4067,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u100 Z1835 100),(R u57 Z2497 57)⟩,⟨⟨Z749,Z3417,Z749,Z749⟩,⟨Z1394,Z4149,Z1394,Z1394⟩,(R u7 Z1978 7),Z2651⟩,⟨⟨Z928,Z3627,Z928,Z928⟩,(R u90 Z1513 90),Z2201,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2792,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z963,Z3703,Z963,Z963⟩,(R Z1558 u63 63),Z2233⟩,⟨⟨Z506,(R u57 Z2925 57),Z506,Z506⟩,⟨(R u7 Z1113 7),Z3860,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,Z2395⟩,⟨⟨Z633,Z3309,Z633,Z633⟩,⟨(R u90 Z1300 90),Z4091,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R Z1875 u5 5),(R Z2563 u58 58)⟩,⟨⟨Z792,Z3488,Z792,Z792⟩,Z1420,(R u100 Z2042 100),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2813,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z998,Z3749,Z998,Z998⟩,Z1598,Z2261⟩,⟨⟨Z539,Z3052,Z539,Z539⟩,⟨(R u71 Z1152 71),Z4017,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1744 u66 66),Z2435⟩,⟨⟨(R Z682 u110 110),Z3331,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1339,Z4119,Z1339,Z1339⟩,Z1905,(R Z2592 u122 122)⟩,⟨⟨Z845,Z3539,Z845,Z845⟩,Z1456,(R u57 Z2083 57),Z2722⟩⟩,⟨⟨⟨(R Z417 u105 105),(R Z2858 u127 127),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1039,Z3782,Z1039,Z1039⟩,Z1626,Z2301⟩,⟨⟨Z569,(R Z3100 u122 122),Z569,Z569⟩,⟨Z1191,Z4038,Z1191,Z1191⟩,Z1786,Z2480⟩,⟨⟨(R u71 Z723 71),Z3382,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1372,Z4137,Z1372,Z1372⟩,(R u70 Z1950 70),Z2637⟩,⟨⟨Z898,Z3596,Z898,Z898⟩,Z1490,(R (R Z2167 u105 105) u122 122),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z2896,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1074 6),Z3825,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨(R Z602 u5 5),(R Z3183 u58 58),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1231 57),Z4072,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1839 100),(R u57 Z2505 57)⟩,⟨⟨Z758,Z3427,Z758,Z758⟩,⟨(R u90 Z1404 90),Z4153,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z1994 71),Z2658⟩,⟨⟨Z935,Z3635,Z935,Z935⟩,(R u90 Z1518 90),Z2213,Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2797,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z977,Z3712,Z977,Z977⟩,Z1563,Z2242⟩,⟨⟨Z513,(R (R (R u57 Z2929 57) u58 58) u59 59),Z513,Z513⟩,⟨(R u7 Z1122 7),Z3864,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1716 u2 2) u36 36),Z2409⟩,⟨⟨(R u6 Z647 6),(R Z3313 u127 127),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u90 Z1309 90),Z4096,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1881,Z2568⟩,⟨⟨(R u1 Z804 1),Z3498,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1430,(R u100 Z2049 100),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z2832 u63 63),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3756,Z1002,Z1002⟩,(R Z1611 u64 64),Z2265⟩,⟨⟨Z553,(R (R Z3076 u58 58) u59 59),Z553,Z553⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,Z1760,Z2450⟩,⟨⟨(R u7 Z694 7),Z3339,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),Z4123,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3553,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1466,Z2122,Z2726⟩⟩,⟨⟨⟨Z434,Z2871,Z434,Z434⟩,⟨Z1048,Z3789,Z1048,Z1048⟩,Z1630,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z576,(R u57 Z3110 57),Z576,Z576⟩,⟨Z1198,Z4043,Z1198,Z1198⟩,(R u100 Z1827 100),(R Z2484 u110 110)⟩,⟨⟨(R u71 Z730 71),Z3388,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1380,Z4141,Z1380,Z1380⟩,(R u7 Z1965 7),Z2642⟩,⟨⟨Z907,Z3613,Z907,Z907⟩,(R Z1502 u26 26),Z2179,Z2755⟩⟩,⟨⟨⟨Z480,Z2901,Z480,Z480⟩,⟨(R u70 Z1086 70),Z3829,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨Z610,(R (R Z3206 u122 122) u125 125),Z610,Z610⟩,⟨(R Z1237 u26 26),(R (R Z4076 u63 63) u127 127),(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R u100 Z1844 100),(R u121 Z2522 121)⟩,⟨⟨Z769,Z3441,Z769,Z769⟩,⟨Z1408,(R (R Z4157 u63 63) u127 127),Z1408,Z1408⟩,(R u71 Z2002 71),(R Z2670 u36 36)⟩,⟨⟨(R Z945 u67 67),Z3644,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1523,(R Z2217 u105 105),Z2777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
