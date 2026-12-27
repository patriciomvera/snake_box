import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2476676 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14630469639) (lf 548869) (lf 548869)) (lf 8707709976289488486564) (lf 14832738501) (lf 69826438291535)) (node (node (lf 1319057) (lf 12080300084) (lf 1319057) (lf 1319057)) (lf 4228276263) (lf 15101272217) (lf 141304358756543)) (node (lf 14832345237) (lf 139101174472861) (lf 140202699612367) (lf 3424565)) (node (lf 6641602578041397330052) (lf 13758931139) (lf 131407277777123) (lf 3506547))) (node (node (node (lf 565253) (lf 11274616849) (lf 565253) (lf 565253)) (lf 16040452263) (lf 16040730831) (lf 2023651)) (node (node (lf 12147925139) (lf 139650460008506) (lf 12147925139) (lf 12147925139)) (lf 8120606745) (lf 122610245001371) (lf 141304224751809)) (node (lf 12819095703) (lf 8523341855) (lf 141302345490649) (lf 3162443)) (node (lf 1035923583082487942) (lf 15503843527) (lf 66527500738601) (lf 3506557))) (node (node (node (lf 6198790635083801870468) (lf 15436226662) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 864788446912512144) (lf 5839151171) (lf 1153058410315186392)) (node (node (lf 2214797335) (lf 123159932829786) (lf 2214797335) (lf 2214797335)) (lf 105015911276699) (lf 14832853197) (lf 3416479)) (node (lf 1335331) (lf 106115691323553) (lf 6913024035) (lf 3277149)) (node (lf 1044928033423917192) (lf 1044949476048404616) (lf 1630362445313294378) (lf 12080021509))) (node (node (node (lf 9961593105864873607174) (lf 136349643374616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094074931) (lf 118761350267028) (lf 140754468831420)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 53332690034719) (lf 3522835)) (node (lf 55528894275619) (lf 5570601027) (lf 128108474425509) (lf 3359083)) (node (lf 3020251173) (lf 1679437) (lf 138554371768524) (lf 16912523388)))) (node (node (node (node (lf 1335429) (lf 15301640199) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 5436465227) (lf 139654017630414)) (node (node (lf 82814444134824463330082835) (lf 126455917625396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 434201) (lf 16711950553) (lf 1153061708850118878)) (node (lf 2080595991) (lf 9298023808194401632412) (lf 1144037465621381278) (lf 3522875)) (node (lf 8412526040113757855876) (lf 15369543875) (lf 8781695141208057757862) (lf 3424633))) (node (node (node (lf 1613957) (lf 12483436602) (lf 1613957) (lf 1613957)) (lf 3288719401) (lf 14966972615) (lf 1859763)) (node (node (lf 12147990677) (lf 125357211287616) (lf 12147990677) (lf 12147990677)) (lf 8120508441) (lf 990912328639266970) (lf 1157564759124410560)) (node (lf 1318945) (lf 140200686117039) (lf 8302034753247350751392) (lf 3178833)) (node (lf 2751782949) (lf 15637995717) (lf 128108608659625) (lf 3408255))) (node (node (node (lf 630829) (lf 16912621692) (lf 630829) (lf 630829)) (lf 3959857203) (lf 1794259) (lf 140754200363224)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844221082) (lf 139103053766813) (lf 3211529)) (node (lf 2886000675) (lf 141300197728433) (lf 15369789603) (lf 3473761)) (node (lf 3959791659) (lf 1663051) (lf 892973) (lf 12885991488))) (node (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 103915996995733) (lf 12617996333166656897094) (lf 2089087)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 69825498701855) (lf 3227941)) (node (lf 88253503491431971867082756) (lf 5570650179) (lf 130307497435301) (lf 3506539)) (node (lf 4094009381) (lf 7315497035) (lf 1135037413527748780) (lf 1187975)))) (node (node (node (node (lf 1597575) (lf 16643981319) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 5302214727) (lf 1657385143260479568)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 991297) (lf 1794139) (lf 1148553160883421374)) (node (lf 86441664369572614550798358) (lf 35738356244511) (lf 53332690018385) (lf 3178821)) (node (lf 6912532515) (lf 15369609413) (lf 1908841) (lf 3539321))) (node (node (node (lf 319495) (lf 1187926) (lf 319495) (lf 319495)) (lf 4362477609) (lf 6510223439) (lf 16712130791)) (node (node (lf 5838675991) (lf 139650862661696) (lf 5838675991) (lf 5838675991)) (lf 11584834534455804051482) (lf 53332555816989) (lf 3162371)) (node (lf 87045020344130017658339344) (lf 864796144299262110) (lf 9445746396616225063072) (lf 3424599)) (node (lf 92919941079177) (lf 14564253833) (lf 16712016101) (lf 3539327))) (node (node (node (lf 1679505) (lf 98966247473176) (lf 1679505) (lf 1679505)) (lf 417811) (lf 14698569875) (lf 208915598639164)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 139103322218701) (lf 3260685)) (node (lf 15235063971) (lf 1153027620231151792) (lf 1876069) (lf 3391845)) (node (lf 102816082665643) (lf 12175256455500821782594) (lf 8389500973) (lf 15033475168))) (node (node (node (lf 1695903) (lf 123156577386536) (lf 1695903) (lf 1695903)) (lf 103366241173668) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (lf 10805813403) (lf 103916399665309) (lf 69825364451359) (lf 3162411)) (node (lf 125905424130211) (lf 13624729795) (lf 1062975421309026468) (lf 3408241)) (node (lf 12684992683) (lf 7315497029) (lf 909391) (lf 11275395112)))) (node (node (node (node (lf 873787397950718084) (lf 17046683655) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 7449862223) (lf 1657384043480219696)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (lf 4362510377) (lf 12765570287955625000986) (lf 141304358969569)) (node (lf 14966595743) (lf 4228341807) (lf 12986944728738600517664) (lf 3342661)) (node (lf 127005338443943) (lf 12027664488512300269574) (lf 8121032807) (lf 3391869))) (node (node (node (lf 1368199) (lf 15033573472) (lf 1368199) (lf 1368199)) (lf 106114751783081) (lf 15101206733) (lf 206716307046488)) (node (node (lf 83573018345606) (lf 15435874390) (lf 83573018345606) (lf 83573018345606)) (lf 105016045559963) (lf 68725987057693) (lf 3227907)) (node (lf 123708011454617) (lf 35738356260913) (lf 6778806339) (lf 3391835)) (node (lf 128104984289445) (lf 15637979273) (lf 1117020816129425576) (lf 1187973))) (node (node (node (lf 918828892453732484) (lf 119856968712216) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550824099) (lf 14832672917) (lf 141304224653501)) (node (node (lf 50031738707987) (lf 136354743648356) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860061) (lf 9298167940976811278492) (lf 3211535)) (node (lf 15235113123) (lf 1153027620096835744) (lf 13134568224772871192612) (lf 3408231)) (node (lf 102266125508770) (lf 120410416439491) (lf 68726792429645) (lf 15436128358))) (node (node (node (lf 270353) (lf 138549740404776) (lf 270353) (lf 270353)) (lf 103366241058964) (lf 66526426882073) (lf 141304358953183)) (node (lf 10805813397) (lf 106115557138605) (lf 140202833862875) (lf 3211569)) (node (lf 99517413531813) (lf 8338874188302428700867) (lf 13208364209916567371814) (lf 3359091)) (node (lf 15906250925) (lf 14832738507) (lf 7449927727) (lf 12885426183))))) (node (node (node (node (node (lf 548899) (lf 14630838362) (lf 548899) (lf 548899)) (lf 1433647) (lf 15906480325) (lf 69826438291503)) (node (node (lf 1450129) (lf 119858847760436) (lf 1450129) (lf 1450129)) (lf 1396149972701069334) (lf 2040025) (lf 140204310388959)) (node (lf 14832607389) (lf 139100905971885) (lf 140202699612319) (lf 3424567)) (node (lf 8412490009117514285188) (lf 1614019) (lf 135805324288167) (lf 3252619))) (node (node (node (lf 1122437) (lf 11275477032) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 13893198023) (lf 2023635)) (node (node (lf 99516339658901) (lf 12885606464) (lf 99516339658901) (lf 99516339658901)) (lf 4362412057) (lf 999920078253867210) (lf 141304224555201)) (node (lf 14966579351) (lf 106115691405487) (lf 141302345490641) (lf 3244363)) (node (lf 1035923583015338118) (lf 127007486173379) (lf 8121032745) (lf 3539325))) (node (node (node (lf 237585) (lf 16643981329) (lf 237585) (lf 237585)) (lf 864788446778294416) (lf 5839151123) (lf 140754200477928)) (node (node (lf 88520954912905) (lf 125358956118106) (lf 88520954912905) (lf 88520954912905)) (lf 105015911211163) (lf 16980353243) (lf 3449251)) (node (lf 2617548835) (lf 141300197744817) (lf 811043) (lf 3318163)) (node (lf 1044931881915957384) (lf 1044953874094915720) (lf 1941613) (lf 12080685108))) (node (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 33538661834789) (lf 120960373522580) (lf 140754468700348)) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810909) (lf 69825498701911) (lf 3162395)) (node (lf 55528357437477) (lf 6644342851) (lf 130307766132933) (lf 3391851)) (node (lf 4094009387) (lf 5436448843) (lf 138554371768492) (lf 17046683653)))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 5436465223) (lf 139654017630382)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 991285) (lf 15101272217) (lf 1153061708850118846)) (node (lf 6375596059) (lf 9298023808193998979228) (lf 1144036915530023070) (lf 3277117)) (node (lf 1368103) (lf 1679557) (lf 9076843046387410583718) (lf 3449251))) (node (node (node (lf 1105927) (lf 12885426193) (lf 1105927) (lf 1105927)) (lf 4362477615) (lf 16040714439) (lf 1728691)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1531963) (lf 999919527894007962) (lf 1157564759124213952)) (node (lf 53328528793625) (lf 140200686117023) (lf 9445746397716005191840) (lf 3342673)) (node (lf 3288670247) (lf 13356277897) (lf 16712016103) (lf 3441023))) (node (node (node (lf 9887797121271134814212) (lf 17046683665) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557187603) (lf 1728707) (lf 2072701)) (node (node (lf 972861642219094152) (lf 139652607492186) (lf 972861642219094152) (lf 972861642219094152)) (lf 855787295844155546) (lf 15101305037) (lf 3178765)) (node (lf 11208532131) (lf 141300197728417) (lf 15504007363) (lf 3490145)) (node (lf 3959808043) (lf 6107537483) (lf 8389501029) (lf 704517))) (node (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 99517816152213) (lf 12617996333166656897046) (lf 210015244632158)) (node (lf 1286173) (lf 106115557187741) (lf 52232909938767) (lf 3309861)) (node (lf 88255274414894044026257412) (lf 13356277955) (lf 1062977070778040516) (lf 3539307)) (node (lf 7315365933) (lf 5436448837) (lf 1957999) (lf 10200743943)))) (node (node (node (node (lf 1335443) (lf 16644104312) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 6375989323) (lf 1657385143260479536)) (node (node (lf 12013756563) (lf 12482953274) (lf 12013756563) (lf 12013756563)) (lf 335897) (lf 52233044189259) (lf 141304359002361)) (node (lf 10805829787) (lf 69823350956091) (lf 53332555800657) (lf 3195205)) (node (lf 6912598055) (lf 1630279) (lf 7047274597) (lf 3187075))) (node (node (node (lf 581639) (lf 14630469649) (lf 581639) (lf 581639)) (lf 91880723694654925561987088) (lf 6510223437) (lf 17114783975)) (node (node (lf 47830836371475) (lf 14630469718) (lf 47830836371475) (lf 47830836371475)) (lf 11584825526706189451290) (lf 68725718605901) (lf 3187075)) (node (lf 106113677910169) (lf 1144019871287591070) (lf 1859683) (lf 3473751)) (node (lf 97318121824393) (lf 15637995657) (lf 136904835899561) (lf 1105925))) (node (node (node (lf 1417373) (lf 102264782405656) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 14832787605) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311931) (lf 139103322218653) (lf 3293453)) (node (lf 11476983971) (lf 1153027620231151776) (lf 13134568226422340206660) (lf 3424613)) (node (lf 102815948431523) (lf 113813212455107) (lf 8389501029) (lf 15301640197))) (node (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (lf 103366241173652) (lf 1777753) (lf 1720444884026638398)) (node (lf 10537361557) (lf 139100906021045) (lf 69825364418639) (lf 3195179)) (node (lf 99517413499043) (lf 14161600707) (lf 1062977070777794724) (lf 3441009)) (node (lf 15906218155) (lf 7315628109) (lf 909359) (lf 12080021511)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 12819226795) (lf 14027448523) (lf 811091)) (node (node (lf 99516071190675) (lf 126456320278586) (lf 99516071190675) (lf 99516071190675)) (lf 4362510361) (lf 122610379350219) (lf 141304358969537)) (node (lf 10671579287) (lf 4228341791) (lf 12986944728738600452128) (lf 3162439)) (node (lf 127005338427555) (lf 12027736546106338197510) (lf 7047274537) (lf 3416479))) (node (node (node (lf 1630343) (lf 15301640209) (lf 1630343) (lf 1630343)) (lf 106114751766697) (lf 1008921229322190992) (lf 141303956300009)) (node (node (lf 86871620378758) (lf 16643981398) (lf 86871620378758) (lf 86871620378758)) (lf 103916399648923) (lf 12839366271999406604316) (lf 3293443)) (node (lf 7084274890716363292816) (lf 4362575921) (lf 6778806307) (lf 3440987)) (node (lf 792726454291169416) (lf 15638143185) (lf 1630363545496207434) (lf 10201636888))) (node (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 12550824083) (lf 120960776290500) (lf 141304224522429)) (node (node (lf 10404369013426501156891) (lf 138553766936676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311925) (lf 1826911) (lf 3244303)) (node (lf 8338730055520019054755) (lf 1597507) (lf 13134568226422339960868) (lf 3424615)) (node (lf 102266259726498) (lf 113263389532354) (lf 68726792429613) (lf 16643981317))) (node (node (node (lf 401425) (lf 139649252048936) (lf 401425) (lf 401425)) (lf 516135) (lf 66526963769369) (lf 141304358953151)) (node (lf 12684894365) (lf 106115557138589) (lf 123710025195679) (lf 3244337)) (node (lf 125905692598437) (lf 1613893) (lf 13208337187768711561254) (lf 3391859)) (node (lf 12684992677) (lf 15906480331) (lf 8523735119) (lf 12886007872))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 15906611405) (lf 140203773452495)) (node (node (lf 1712273) (lf 123157382692916) (lf 1712273) (lf 1712273)) (lf 532533) (lf 1777817) (lf 140204310257855)) (node (lf 1302559) (lf 139100905971869) (lf 1008928926708908190) (lf 3359035)) (node (lf 8412526037914533249156) (lf 15369543875) (lf 9076870068535266394310) (lf 3375481))) (node (node (node (lf 1220741) (lf 12080021521) (lf 1220741) (lf 1220741)) (lf 8781505959783715651750) (lf 14966972619) (lf 2023603)) (node (node (lf 10537345173) (lf 119859653066816) (lf 10537345173) (lf 10537345173)) (lf 8120705065) (lf 999920078253867162) (lf 141303956119745)) (node (lf 14966841503) (lf 106115691405471) (lf 141302345490593) (lf 3293515)) (node (lf 1384489) (lf 1035941177349128326) (lf 136904835916005) (lf 3359103))) (node (node (node (lf 368657) (lf 16644186232) (lf 368657) (lf 368657)) (lf 1466419) (lf 6107586627) (lf 140754200477912)) (node (node (lf 119307817394325) (lf 126458467762266) (lf 119307817394325) (lf 119307817394325)) (lf 102816351084699) (lf 14832853149) (lf 3482023)) (node (lf 2885984291) (lf 141300197744801) (lf 15504023779) (lf 3375457)) (node (lf 1044931881915941000) (lf 1044953874766020744) (lf 893029) (lf 12483338298))) (node (node (node (lf 1433745) (lf 139648178307096) (lf 1433745) (lf 1433745)) (lf 4094074917) (lf 120960776175764) (lf 139104060407996)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 95507501207548606221221916) (lf 53332690001951) (lf 3490079)) (node (lf 55528894308389) (lf 5033746499) (lf 130307766132901) (lf 3441003)) (node (lf 3288703013) (lf 5167996997) (lf 130307430383788) (lf 17046741118)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 4228243499) (lf 6376005711) (lf 131407076245678)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 532521) (lf 136904298930329) (lf 1153061708849987774)) (node (lf 4228112407) (lf 1564735) (lf 1843297) (lf 3350935)) (node (lf 56627600613411) (lf 15369609413) (lf 9076870068535266164902) (lf 3473785))) (node (node (node (lf 73735) (lf 12886089792) (lf 73735) (lf 73735)) (lf 3288703017) (lf 16040845519) (lf 135255098540210)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 33539064487979) (lf 1810525) (lf 1157564758855778496)) (node (lf 53328528777241) (lf 140200551866543) (lf 9445746397716005126304) (lf 3359063)) (node (lf 3288670245) (lf 14027382921) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 1286289) (lf 17046839422) (lf 1286289) (lf 1286289)) (lf 483379) (lf 1728659) (lf 208915598770268)) (node (node (lf 972865490711134344) (lf 125359358771296) (lf 972865490711134344) (lf 972865490711134344)) (lf 846779546229620890) (lf 16980386013) (lf 3195149)) (node (lf 11476967587) (lf 141300197630113) (lf 15504007331) (lf 3514795)) (node (lf 3959775267) (lf 6107553867) (lf 7315693613) (lf 1089622))) (node (node (node (lf 1695879) (lf 11274993704) (lf 1695879) (lf 1695879)) (lf 103915996881045) (lf 12617969311018801217558) (lf 210015244632126)) (node (lf 4093878299) (lf 139101174472891) (lf 69825364451415) (lf 3326245)) (node (lf 95119098552483) (lf 13624713411) (lf 1062977070778040484) (lf 3285391)) (node (lf 11879686315) (lf 6241787981) (lf 909415) (lf 10201653272)))) (node (node (node (node (lf 1597587) (lf 16912449543) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 7449731147) (lf 1657385143260282928)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 991273) (lf 51133398278219) (lf 141304359002337)) (node (lf 10805829783) (lf 8523358271) (lf 53332555735073) (lf 3227973)) (node (lf 96218610196643) (lf 56630687883331) (lf 66527500755045) (lf 3219847))) (node (node (node (lf 1122439) (lf 14630920282) (lf 1122439) (lf 1122439)) (lf 97318524526761) (lf 12396644407632502292496) (lf 139654621749478)) (node (node (lf 5838659603) (lf 15033172054) (lf 5838659603) (lf 5838659603)) (lf 105016045559987) (lf 68725718605853) (lf 3195139)) (node (lf 123705863954585) (lf 1144019321196232862) (lf 6913040483) (lf 3490135)) (node (lf 128104984289447) (lf 15638077637) (lf 15638241449) (lf 1089543))) (node (node (node (lf 1679517) (lf 105563317338136) (lf 1679517) (lf 1679517)) (lf 12148170915) (lf 14832836805) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 16980353229) (lf 3326221)) (node (lf 12013854883) (lf 9445602264933595480224) (lf 13134568226422340206628) (lf 3457381)) (node (lf 102816082649251) (lf 120410416455883) (lf 7315693645) (lf 15301910628))) (node (node (node (lf 927837191354318982) (lf 126455112319016) (lf 927837191354318982) (lf 927837191354318982)) (lf 99517749035156) (lf 66526963769431) (lf 1720444884026638398)) (node (lf 12684861595) (lf 139100906021037) (lf 69825364418591) (lf 3309867)) (node (lf 125905692565667) (lf 15235342531) (lf 1892455) (lf 3457393)) (node (lf 11879686309) (lf 14027432139) (lf 8523735143) (lf 12080701492)))) (node (node (node (node (lf 73733) (lf 10200743953) (lf 73733) (lf 73733)) (lf 16040452267) (lf 14027448519) (lf 811059)) (node (node (lf 10268876947) (lf 136351925076026) (lf 10268876947) (lf 10268876947)) (lf 8120705077) (lf 122610379350171) (lf 141304358772929)) (node (lf 12819095707) (lf 8523341883) (lf 12986944728738332016672) (lf 3211591)) (node (lf 783718705347707014) (lf 13893165251) (lf 8121032805) (lf 3441021))) (node (node (node (lf 9739988966106397196292) (lf 15302008932) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 797232803100295312) (lf 1728595) (lf 141303956299993)) (node (node (lf 86871553228934) (lf 16912449622) (lf 86871553228934) (lf 86871553228934)) (lf 103916399583387) (lf 15101305051) (lf 3326211)) (node (lf 8264866511433774596240) (lf 106115691421857) (lf 843875) (lf 3490139)) (node (lf 1044931881915957412) (lf 1044953874766020804) (lf 1630363545496207402) (lf 11274616837))) (node (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (lf 837768498751226002) (lf 990910679371776148) (lf 139104127525053)) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311917) (lf 53332690034775) (lf 3293455)) (node (lf 1351717) (lf 4765294659) (lf 130307766132963) (lf 3457383)) (node (lf 1417261) (lf 119860593524939) (lf 139104127590605) (lf 16644087928))) (node (node (node (lf 663569) (lf 102266661453876) (lf 663569) (lf 663569)) (lf 516119) (lf 1843417) (lf 141304358887647)) (node (lf 14832378013) (lf 139101174472885) (lf 140202833862863) (lf 3309873)) (node (lf 125906229469349) (lf 55530505150531) (lf 13208364209916567142438) (lf 3424627)) (node (lf 15906218149) (lf 14027432133) (lf 8523735087) (lf 704519))))) (node (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 8707854109071898132676) (lf 140203773452463)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 434217) (lf 16711884953) (lf 140203773386943)) (node (lf 4228128799) (lf 7084401006900703232156) (lf 9371954918371161129118) (lf 3391803)) (node (lf 8412526040113556504708) (lf 13758931139) (lf 9076870068535266394278) (lf 3408249))) (node (node (node (lf 1351813) (lf 12080783412) (lf 1351813) (lf 1351813)) (lf 1450033) (lf 16040714443) (lf 1859795)) (node (node (lf 12147957909) (lf 123158187999296) (lf 12147957909) (lf 12147957909)) (lf 8120705049) (lf 999920078253801626) (lf 1157564759124410592)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 9445746397716005191888) (lf 3342667)) (node (lf 26940786663461) (lf 14564253893) (lf 15638257893) (lf 3383707))) (node (node (node (lf 630801) (lf 16912449553) (lf 630801) (lf 630801)) (lf 434227) (lf 6107586579) (lf 136905708339416)) (node (node (lf 720660063086346376) (lf 136354072559706) (lf 720660063086346376) (lf 720660063086346376)) (lf 855787295844221098) (lf 139103053766861) (lf 3383707)) (node (lf 3422855203) (lf 106115557105825) (lf 15369789635) (lf 3408225)) (node (lf 1400875) (lf 1044953874766004360) (lf 1024109) (lf 12885426181))) (node (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (lf 11363464594523139899412) (lf 52232641470535) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 139654620758136) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 69825498701903) (lf 3277089)) (node (lf 55528894341157) (lf 6644359235) (lf 128108474179749) (lf 3457387)) (node (lf 4094042157) (lf 6241755211) (lf 138554371571884) (lf 1105937)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 7449747535) (lf 139654017433774)) (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (lf 532505) (lf 16711884953) (lf 1153061708313116862)) (node (lf 6375858207) (lf 4362592315) (lf 53332690051153) (lf 3547567)) (node (lf 6912548903) (lf 1876165) (lf 9076870067985174806694) (lf 3506553))) (node (node (node (lf 188423) (lf 704529) (lf 188423) (lf 188423)) (lf 4362477613) (lf 1712209) (lf 17114800375)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 11584834534455804051498) (lf 68725987057755) (lf 1157563659344150720)) (node (lf 53330676293657) (lf 140200551866527) (lf 9445746397715736690848) (lf 3408215)) (node (lf 89464347790445215167578120) (lf 15638143175) (lf 15638257833) (lf 3506559))) (node (node (node (lf 1417361) (lf 92369177608216) (lf 1417361) (lf 1417361)) (lf 417827) (lf 14698569923) (lf 208915598770236)) (node (node (lf 972865490711117960) (lf 126458870415456) (lf 972865490711117960) (lf 972865490711117960)) (lf 855786745484361882) (lf 15101304989) (lf 3244301)) (node (lf 12013838499) (lf 869299194305052832) (lf 1035953273856082082) (lf 3375461)) (node (lf 10994520702001000833058) (lf 6107521091) (lf 8389501005) (lf 14630821978))) (node (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (lf 846776247694688404) (lf 12617996333166656798742) (lf 210015244501054)) (node (lf 6241624093) (lf 103916399665325) (lf 52232909938719) (lf 3424553)) (node (lf 99517145063587) (lf 15235326147) (lf 1044961022799544484) (lf 3375473)) (node (lf 11611234469) (lf 6241755205) (lf 1040495) (lf 11274616839)))) (node (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 6375989319) (lf 1657385142991847472)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 991257) (lf 12765570287955625001034) (lf 141304359002305)) (node (lf 12819112095) (lf 69823350956063) (lf 12986944728738600517712) (lf 3293509)) (node (lf 127004935774371) (lf 56630687948871) (lf 57731273498665) (lf 3375485))) (node (node (node (lf 1237127) (lf 15033171985) (lf 1237127) (lf 1237127)) (lf 106114751783085) (lf 15101206735) (lf 2039929)) (node (node (lf 5838725143) (lf 15301640278) (lf 5838725143) (lf 5838725143)) (lf 105016045559979) (lf 68725987057741) (lf 3219847)) (node (lf 106113677893785) (lf 1581121) (lf 827491) (lf 3359067)) (node (lf 97318121808009) (lf 15638143173) (lf 16712016041) (lf 1089553))) (node (node (node (lf 1679533) (lf 10201251864) (lf 1679533) (lf 1679533)) (lf 12148170899) (lf 14832836757) (lf 141304224653533)) (node (node (lf 50031738740763) (lf 126459138850916) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860077) (lf 16980353181) (lf 3162383)) (node (lf 15235080355) (lf 1153027620231053472) (lf 13134550210374361710628) (lf 3359079)) (node (lf 95669055742114) (lf 120410282221763) (lf 8389500973) (lf 15435874309))) (node (node (node (lf 139273) (lf 136350717116456) (lf 139273) (lf 139273)) (lf 846776247694688404) (lf 53332287348761) (lf 141304358953199)) (node (lf 14832345243) (lf 139100906021021) (lf 123710025195727) (lf 3178801)) (node (lf 125906229436579) (lf 15235375299) (lf 13208364209916567371846) (lf 3482023)) (node (lf 12685025453) (lf 13758980293) (lf 7449927759) (lf 12483354682)))) (node (node (node (node (lf 303109) (lf 10201735192) (lf 303109) (lf 303109)) (lf 12819226791) (lf 14966989007) (lf 203416228479026)) (node (node (lf 10537312403) (lf 138550948364346) (lf 10537312403) (lf 10537312403)) (lf 8120606761) (lf 121510733373595) (lf 141304224751841)) (node (lf 14966579355) (lf 8523341871) (lf 141302345490653) (lf 3342663)) (node (lf 1035920284480454790) (lf 15503777987) (lf 7047258153) (lf 3473789))) (node (node (node (lf 11342651529) (lf 15435874321) (lf 11342651529) (lf 11342651529)) (lf 864788446912544912) (lf 6107619411) (lf 141303956185305)) (node (node (lf 1253401) (lf 17046683734) (lf 1253401) (lf 1253401)) (lf 105015911276715) (lf 139103322218715) (lf 3350935)) (node (lf 8265006124671624773776) (lf 141300197744829) (lf 6913024067) (lf 3178845)) (node (lf 8560081976655523119240) (lf 972891882010476680) (lf 1630363545496010794) (lf 11275378728))) (node (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (lf 1482805) (lf 120960776290452) (lf 140754468831452)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 69825498701915) (lf 3326223)) (node (lf 55528088969251) (lf 5033730115) (lf 128108474425541) (lf 3506535)) (node (lf 3288703019) (lf 119860593516738) (lf 139104127590573) (lf 16912449541))) (node (node (node (lf 1187977) (lf 105565196386356) (lf 1187977) (lf 1187977)) (lf 319511) (lf 16711950553) (lf 141304358887615)) (node (lf 12684861589) (lf 139101174472877) (lf 140202833862815) (lf 3326257)) (node (lf 125906229502117) (lf 1459208065340948484) (lf 13208364209366475784230) (lf 3473779)) (node (lf 15906349229) (lf 15906513101) (lf 8523735143) (lf 1106006))))))
set_option maxRecDepth 524288 in
private def p2476676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e963d28a6f8f4e1dba363c84d0d8e21224d3c64d134e1e5a536c253059129ae12c81d694d3029c0674a67938e1942532c64d138e19aa363c9a50f4a1b1c3cb8a638b8e1932530c96b0e8d141e0338063098613342834a5f8bda297629e857694b717b42bb4a59814209da52bc2a51045295622c83be94a7290c3164a5182ca2502527c5c30aa529362c885b10b6e20f44118a4b8a6a27ea4b3c18f0c3e15e44b3877a8e071e2c3814a498f56291e3c5875a948b020c0408291128e20b23bcc6c70ef2187a521c013002a153a520c72f0f361dea51fc5b70546208a51dc291105924b63f487b90a9624b251bc845146e28ec51ec297103d28ee040807f019928e6058812f08d61cb436387450a3128de040807f00c61fa451b80cf017528de03187e9011602f251ac393077d28ce11886129463179432f49ab8a6e17142f789ab0aa928be4ce8554945b02c42354a2b9456207c24789fd908a27f423987518b3a14dc31c87870d821d442e2855494570a5c5124a2993aa1552513c297108928962418844944712fc3314a218b220f0250fc3db095528762ff8576942b17bc508c4e30cd527f64fe86c10eb216844228a151421286e151881e942314dc0ae8a11105a28661468822942f23fc5034a158b4221144fe86c10eb2057429b8a111046167c0ae853713fa1b043ac85a1108a28444118165104e1b7c3d48a15142e1a9434d8839109a17bc33584e31061285e041808100ca018c32183570c5e0cd250ac15d0a6e27f436087590b422114508882302ca209c04180810c7e0d6417e88490b5627f436087710eb221042e588230a6e17b42bc8a13834e184a508c08300fe06ec0e2818b0b2216b448c884091ff23fc3a945a188e627f436087870b41283e2ca8638941b0c3418e835505da20a24ffc5ff0af116860ae808300fe168441189ff0c7116862d08638941711043584a0989b6128a4fec483108a27f44118165104e0574504808100fe018c3f480a704ea031c12b80bc94130aa440f4a078b96193a502c24d0c3d280e29b85c50b3a154a4fec9fd14051ad63ca86b4940721040ae808300fe280a36cc6d900c1280e2d781c493fb14dc2e285ed0b261d440ae8473010601fc2a989fd108a18e43c286c70eae15e4500c18b037527f61bd8575010a020c03f806700ca1fa42db81bf13fa0f024ffc591038927f60d18017074927ee0c7857893f316bc2c246cb8d96012a4fbc28b108927d6145882693e7171c4f8c9010f1127be19383548d6719b418682c68d631acc35849ed8b96193248bc2db0ca103660e481cd0932125c06a80d9079e0f2c48b4671862619c2390c7930e4127ae22484a493d319443cb86c70f4a243a4afc30112bd279e0cd858693c7278c4f2c4d10bba197a4f1c9710cbe1984269895e925f1a24346832b125d278645b85931171277648d85dd0bbe27724efc5450add277626480590602198a48dc65f0cc20bfc264c4c91235276e17e827293b30e842c249d7870a15ba4eac9230c71274e3d589d18d8618e24e7c03f0199273618e899093970c5433649c98c9a271e4ac8796938b16c432349c389c6270618a866e937f253c23449bd8f161cc24ddc48f0c9126e63d3872c936f123c32249b5891e191a4d9c1fb04e926c64a1874e935f0b4c4d6c5c70c9d103e206840e8dbf094c17382708d7f018435f86de9357267433549a9887e137424c49a78d8e1e944d2c5ef0cd5268e07282ce93430bf4331499f8c0219aa377c78b0ddd26764ac874e8aaf008400f855693370e3c2b549998bea14d42bb49978a6a15ea4cac53d0af1264e29a85f50b2615e24c8c4e30cdd263e3028688931b25643a2498b843e01d2207c40f0cd526263cd8750930f2534336457f8bfe15fa4c2c4cb13070e2c22d46c38d861e22371c7930dc52606241864692ff174c2c9894092fb138c4bdc5ff0cd525e6136857092ef1224322497585a619424b9c38708b525c62ef805892df16b4321496d8d8e1e94335496b8f361e624b4c3271221259e360875892cb16dc3234961889225824b1c5b70c85258625e84a492bf0bfc02c495d8d4219124adc78512b31e9c3d249578f121e2c3b949558c5209c24a9c4af0ca1155e29a85568e0b1b1c38249518d2e197a4a7c731129b1e2c3d5494b8bfe19b24a4c3930aed251e17e8358928b1a5c17e866092871e9c3ab49418a6a155249fc2f900b124a61fc8928927b08140e7493b8e421e4c388492f885624ba49cc607085601d249bc5370b8a16f249ac6310c5924ce29b85cb0b7524c63cb87618f4e1d82497c22300e924b62a68018925717b4467492987f6197a493c62b05761292492c1d10595248e3a8879b0f0d248605b80b512411d763bb875c924306440c98905920a001248fc2c9024a12923aac0e509491b163628754923b0b24312868a9237131c02c46d98db21b3602586b78d6e1b3248cc5ed0af11ac63588004922f001402586b10f261b2a48ac59d0aa9244e39686c70f0a18e2488c25305ce0b22487c31d0cd924362e9890b85b6193a484c39d120f0f641bc490580c21ad43ca86d892071b6403049018c9a23fe361879c91fb05bc13a48fb814e118247cc5990c7123de0be856e91eb166444448f388e623c61c7845a91df0a2c148887e91db23b446c859311bd23b62ce859911ad23ae45b84751199) (q (ReplayFast.packedGroup 6 0x21421d40ab804a02aa11ec0830479090604182408487020c121413b810204ea020c035008124f60ef893c827b020409e40bb806e02ea05cc0370171068601c81a0833b00e40ce40bd806e02f211fc083047d06260138188827f020409f419f8072067a0d1c0390345061e01381868307009c0c14185804e06120c0c02703012b9e0408ae6957f0fdc55f4b2d8b66191a595c47914592ca630e824f02d21552593c1ed047d2c963d2866c8eef00fc1e247678eee1d9a591c1b107812c8601f80ce963f18c44b747018f161c023b1c79b0ec52c76319868a963718bc34546d78dae018258cc1f303ad0b8e25c82e30ca11dd619084e90cdd1b4e02587430da51d263ba87770e912c5e4b5872e95b32b6430846b58d6a001238bc7430e2d2c562578a628d6f08cc02586b70df12c4e025837f0d9e1c563c187148e271e543894b1185da1982587c5b713752c362db89b4961705340c340c7807e031a584c1ef03ad2c1e01f848f01992c16257864c9607062c0de4b018ba62a524a7c94f14592bfe4d28afd938e193a57dc1ef058d2be60c885410af12bde21c852895eb05740e24af389be2aa2578c4db15512bbe12982c695db05f436f4aeb8aaa184c2bc815d044e2802574c39315c12b9e08980f102792b9601f813909160332571c37b15c310bc1df4adf8c26057456ec227037529be2e98ada8eaf29bc3ab4adb8c262b663278a5392d61dc22f1c38d0ad517862f080570bc5025604a8a528e371e4c38d4ad78aaa156c29c837e95ab167c5194ad380aa014c2f24ad18892130c3318acf93d6128c0ff80f512520162538c3a10b15261e538890e8eb7261c3ad4acd843a075a565c4d709aa0162564c4d109a60162563c05500ae0c1a562c0290add1dee3bd861e958705c42b6498b8072262a560c02500521182520c81300e928165028a4114591b5e3c986d6957f0db41ed4abd8906231a4d8c5771362154a55dc0250052118a55cc6910d120c9c3574a7394e618e23ccc72d0f312406349862f0d111e6655a88410bda12b455a88411092120c55d8a9f107a14d42e9879915720dec3a9c55312021d4a52ec79d0c991e6655a88410a6a120c55d85770eb21e6c3cc8a5c957716445554ab9810a01fc51a4ab78b26154a52ec4ad1092120c32685d314b92ad62d5863113012ace3c587528f5f1cd43a687af0cd51cb6261872c95631a6c3224aaf851e20b2548c1510a9d297652e883c8d8f174c4cc86c70c99295629e85ff13f5291605082728b4316742d04a2582fa06ea4a3c063009a24b604980e68e6314cc4968a1d10811cb6522883d144a20d4042808100fe1cc42668839128e21142ce8831087e137423a863915221e1440f87a70e5a11a42358393015a2952556c75d0e652aae042807f0fd2019c1e283c707060e92554c63912b7256c3354a1b84ba18b24a3ca251436251c4268aa78c5e19124a3c731099a20e450d8a45144a20d426f883d154e20b44a38644941b020c0408a0c928f251c413863110622104123843f0a6a25362fa861f0cd625343be4aa7906a137c4e087ab0f161d6c32286490c6221042fa8a4c953b208c2db83c494371cc42668839106a1a4c42684df0d4220b45228a25153a0214040807f077e0f1422c85b7019e286c4114a9d907a0e4c54e88410b2617d44cc8aa5949219aa54ec6310f1316ac3234731948a289441a8507010a02040268051095a13642978731153a2112398c831148a20f4512804d00a213642838085010214bc2ce8849095a20d42e9864d0f3a1e2c3c4873100fe10fc31c8479103e033406780ad08b2029c1df882707260a74238882d09da1a744264a9d9062212441e8699109a174c27689a694ff065c2c34a578bde19b2522c507010a2894040804d00a2291426c852f14ae213434c869d14f1295e5128835106210fc276808500fe0e3c54e8a57077e16c42da866b0726211441187ab0f161cc42348a7f053e209a52ec5b11539295e54e85a70bea2102522ca45153e211452b86a31475295e52b884d144a20d441c8a9d0b22169c52e884094af291454f8845144a1a5c4168a9d0b6a295a522ca9f148a211252ec5f5010a01fc26f866b0f561e2c3ad838f077e0e4c52e4a9f8b622a7a551c7ad0c2e2a863bb8774953f289454ec38f010a01fc1e34a9b8a8a05f42d4856e95330c4c3364a978b8a2a524a3c0830102251a2d0c5c50b422a5629b85548db71b6c0304a9393e218e2522c28b148a209a512c485147a2892548c7850f4e1cb421f84dd14591d2e3a6874a8d831b043cc8a62951f0e0c2304a8d926216f2544c39f06f129d62e985528a3f00540728a1e8a0f2a2441689f5108a29d4283883109b612b40338063151a147c34088390a0a12745488477103e29a45474a91905a21245488a930e8e1b043cc89750ca220a41688a6c94d3020403f8a689527020403f8519025e207c534c48314d12a464168a8f850a209a546c50713ea2a144224a8b8b8e184a544c50713ea2114543c69b150b18bc241864493eb27d451e4a83810602041a7868106b127d64fa808100fe2a060538485019d29fe040807f08e611e4534881e94ab29540644a7d85aa194253dc4ad14c529e651d884494ef0a44422474593721d1253ac06700c6130c266850494e7174c4f846c792861e5a283c50709b612b43634a718c22) (ReplayFast.packedGroup 6 0x2cde261865f0cc6112459b8ace923722344338b5f11160c745dc8887177a2e5c41387c31236170c2f7866d0f561eb45598aa1170e2efe0d68612977b16442cb86430c6222225ddc5f511112ee63e1882713ba2e5a5dbc6630cc2177c2644b87904e1f0c4ee88871236170c54a404d8dce0aac02688d3107221c45688b8697171de43a785549357138c436404d8dce01344d58b8a976b04641aa4b778022003401c4b6b871e118a4d5c9ab16ed17562ea84330c2126ae22484c315762dac14f8299108a22b456789dd09b623640b2880f13552ece0b2855a96d7130c331865f08922aec155882310ee2b3c5b08b378602257c494840309522ecc231404d8dce2dac155804d109a2b42567c663159e197a026c2490556013456847b1884a2afa026c4c30cc6197c0ff82d1055601344188b37060e27ac50680d113221ec41584ad18986198c32f81ff08922aec5688bb101fe016449484a91767023459d4bb18892130c5d7c48308bd2eb62f7890e8f631b943d84bab8bea233a5d4c14b03392e9e41f880d0db12e962228734974704ac36b871097432d9c5cc4b9f8ade15ac0fe8180973b1c6c3884b9b888e111406b89049733219c14a888a95e710fc4a646e78dce2e445794b97851a21fa5cac28710d52e4e142886a929f253c594494d8a7a25325c8c5b1171f120c3244b8d911a2e2e4728b89853e21e2579cb67111e219c442888b11061f842d185ef15e52d9e1438b66970f0a7c4684b8588960e241bc4b6796be21da3a4c54513351b9e46086e7119a221c46e88b71186092421f8b6711b22ca43d589bd0daa14f446b8631136e1d2442e4b7791ce2da614f887a8dcf2304373886d050e2202373cb77087e1b9c21f8b69111e14dc18e89910f56093436a4b69887e09241438b6910f52e0e03e80790a391b9e46a86e711092e064af866096ff233445b84dd11852df61438870906b20d4008800d001e1cda5bdc53d11ad2de6002871896ef21bc143888296eb18c43224b738a6e1b525b8c28710f52dbe317868c96db22345b5c28710f12da65b58b688dcf2db45b4413182621af43734b6d84922dae29b873496d31ea45944b67853e21ca5b2c53d0e691c8e35c872296c7220c26e888096c32d84152829d10cd2d86435829f10fd2d7e14a828b10cd23065af8b61118213b445a4b6189be138c4594b5f91aa22fc26e88ca96bb234425788c6883f107c21483c496b721c423a886c96b310cc21886d896af02a417d827296ab02c42374b53852e0a544274b518c4611641b684a8969f235425788ca969b046409e4b4b872215c25a4c21d0442056a5a3c19b0b1d2d16034806d0a092d0e09180ba968310a41d249ff8a7a27fa59ccb390b96237259fc8e3167b17b42dd4b3b823e039a59ccb3111b92cde03380630a112cd629b8a7496671d0c598c5370aa52b160138ac496530c743374b2780de1422585c027004a09d2528c2550c59278e03680690a1126661c583be90370e0c1df47e78fea1f9a40bc1230179204e2a58584901f167c2d188d890170954316815104e1201e139827904aa060a401c28d0fef0a3c42747f58fea22d423c885a8f4f1e9c3fb864c8fff1184080845a8ff7095c226862c8fef193c16a8885095e220a3fac47508f6215a3f8c78108ea00623f6c737095e1e023dcc01304ae1ee23f4c587075e163a3f3c8d1117611dc43047e1910a220423a888a8fb3009c01282788f9f00ec01c858e8f6705343d947cd8b2621d23dcc0a104ea09cc0fd81828f4f1e9c32647b789061e223dac48313891ece0f781808f4f225c25788948e9311dc516451b8a361d2430c479b848e2ca23cac6a313c51e4e2c9899880331f3400c478b8f921e523c1c7e10f251e063e8878a8eff1f743c1477d8fca1e023bdc7c30efd1db63dd877c8e9b1f643bd47438faa1db239ec7bf0e991ce63e287428e6f1f3c39e470d8f721ce203bc7b70e6d00d6011803480571ed4015401b80361c3203ac027161501061088b26805b008c020401d80ee00b400e4011802201d2007c00f00e90036006807480331ffc00c47958ff600623c9c81700311e2e40380188f07204c00c4781903600623bfc7f500311df63f680188ef7203c00c476d901600623a6c7f100311d0e3fb80188e7b200c00c47398fd2006239bc7e7003101ae035801880d301a400c403b8076006201cc039003100d601a8018805700ac00c470d8f660062036c06d003100de01b801880971c3402540058e1a001237fc70d0dfd1bb638686ec80c31d0c03046bb8e861aea392c7430e491af63b686bc8d731e0c35c46e98f061ba2379c7950de51bc63c986f08dab1e2c36a47358f361dea387c79b0e711c1e3cd87068e131e9c39b40898e1e0222372c70f0e1104463a681108dc31d3439e46dd8e9a1cd230fc7810c3d1b563be861e8da31dfc30f41118dca0442044c6e10111018636e806080971b5402546cf8d9e012a35ec6d10095001635e80048d771aec00246b98d720012363c5930d8d26c629a89b0924300bc49040958126025228fc4510a3d24be01d892e8aff14f42bf49398b2e294221ac03b127104c603c8130846701ec119416b803e05aa0b4c01f02d10e660198398873700cc1cd437f80420dfa01ec07d0869007600e803c961707bc5854b2f8d422c42593c083164d0e9601d83a48877))) (q (q (ReplayFast.packedGroup 6 0xa2c3dd87dd091a3012272c4e50fca1f1418e800b0012001c3e88b0b0ef626ac39b8abb14fa1e5c4ac899100312aee2248aba882b1054539c35f07a113962728009000e002c5858a730ef52b06311868894e70a2c14387dd0f7e258e317896289cb0024003800b0d362b02083c4e5020d1c2e2ce8a728d7b2c2c3e142e58d7a1c2c1724c4d890a0322258c59f09612c2e0148b0a985701bc61547d98b361f62625c7790f0930e661c877a95832b043bf4c4385da0b1a60fc029004a009c17e8276958300a41458b0b0f85259e17382c68fb317b429e89668bf717ec273866a805300a40058009000e2b043bf8c4305161e2c3e18c1f0fb100a6003800b001200a43c14c49833230fe11c8224958b04e4245852a8fab13e434640298052002c004800715821dfc3ea8c3f158a2a4a623c9d10f3931165b2874c984f1a8c33147d5801600240038ac10efe18a42c8859d0fa900a63148029004e309a621c00b0012001c56082910efd3106145877a987f18ac014802508e61182562c62b157712b455d47d5958a1f5261ec29d0ef530ee09c835698730a2c3bf4c378a7214ec3584c358d4a25da619c20f0e9930c634f8976985f033c0658115027d2f6e1e18bdb078d30b61118331185701c43064ac18c56120c5604c298d361e2a613c5c30ba615c43ea4c258ef21e5a611c425095130861298738983f00240038c1d85fa0bb412e4c1b83fa09c254ac167152930660538272955b11b4556857a982f0dcc20e83a4920b0e541cb8904982b0c0c182805898270bd417b8acb00b2100c32f4c1195a2130c331865f05ea0bdc201805886d70dac1d24c0f919610fc36a4c038c4a0b2416781f10615284e16481f1059d25c6458828d10f51c7e53682cd04362c6238ec17d0ad91c4e29986271806154a37cc59f0a6e17bc2a986c795aa26243b844b18a6e25c425846718ce21e9456a455787ca0dfa233c9710aa5103e41c800f001a1e02140c2e10bb6193a107c5d30a6a164c2fa85570cd6083c2bb89b10d8e1d64523802107de26244b587731282193c364861101de07a4025840f0a1e1cac01e420f8bea155c336866b0b2614d42e98417041e1dcc3b88ab3148e25ac2a989930c9a0d7437c871d0732119c14046f987de1c4c1bf428185021b52107c5f50aae19ac20b80330cda083c08785930a6a174c36486110dae1afc394871f0df2154c362879f0c9a0fb4287803c8df3105c1ae83eb0732138c01e45578bea164c29a85d30f561ea43d68ab3148e25ac55089410aa6155c4c98a130c9a193c364861303d2050c1f7820701de1b3436986f90dd608cc4858168841f17d42c985d3041e08244c98c0d8eae184a605c4171813043c481493f96ae24fa603c5b5007e0f0a48cc53d1231301609c80ce98070dec22d4beb89da22da5b3cbeb16cd30062ce887297ff1e5c38484968f471b943d14b67803a2d9c143887917fe12245c984db0d3e0a24427813910da14ac27684bf10dd2ffe23f8249055621b434f88230c8a18c443a894d087e2b44437430783fe0c1a5fec6a50c892fee22484bd08bd2f362cf84b089a7134c3314b7194062a5e4ce89a492e31b1436846ef95421842364c07d00f6185a2bec5fd0cd915062ee89708a0f150404080850a0e14c22a0c081010a14ba258c165152d0d9e3d489a4835f17142a9418d853e12c20b5c78512b22eb205bc47d097a1124478401d96e2223c4428bcd0039013625c82d90ca100760268b710a82223c00e8866816b0b5c2eb864e803b20943f987c1063a19bc3d587ad15661bbc3818a47154217bc5fd8be3049a2ad4444818d031e284c2be857905060d9c1498881016e02d41cb86bb0d6a1bac364890302d6007411481ae9427264c2e98a1312812fee2cd8ab511112fe616b864e809b2dc4026888d0a821a845cbcb9710cd15065b88b98831b15040c685788b93172430947498b4e1d225b8cbdf16e12fde5e08a7c87e310cc1f8861097eb14d44714bf38892130c22f4bf18892130c4784bef891e27125efcbdf17d70c7452b82d517d52fb6119861897d71ea45f4c96b13592f9e22488c097cb11042344be3845a175c3094a6194fa298428b4be185aa26b25acc07d16b12f7e143804d16ce21e43508b9297bb062c4c94789891e1e225edc41d08752f6624188f097a72f4c25144b1853222b206ac4b101a92f5e29b88d881ab035424c4bd58bfe23825e9c11f09512f4655f84a8979f03cc04680aa979703cc04680e717930db41fb807107b50136026888f10ce2f2c5e487ab148e0a4c42884870c8a1924318859114aa22225e4c04d1792223a5e6c4e311012f2e0268b989793221418e899111012f16413800d0022003c3bd404d809a2dc2383c475117d0136383804d050e21c4437831d13552df61c789de96a303f406749ab895e137c53e89c70cdd1c1e5b8870716f91d0625d86bd0e811c1e124804d05aa0c7414389ab0cde1eac3d4870112d61c1c53e82b1055e12b406881c716be21dc5a88289109d2d4622484870c8a117c22d86210c4a18c45a88099013a27ac254873d178a099a5e3c00f0e792f16212815d0a12056c03781a09787003c3bf4bc18f421d2c28c4bbd91fe193a5dcc48710ad2e1e1c78572937f0e3c230499f8712116a083c1070a31246e3ae86d08dcf13cc4df899e809b1b9c026891b111d) (ReplayFast.packedGroup 6 0x2e062a4857096ef1014081805896eb0bd43304b4586561a3258fc69b163d2cde010801f0ab52cae2248c2313d51db640f800f002200343b64acf878e305c1e14acb81fe02aa564c35d17c9001e0038c109577001c609493f800e24fa53ec00718291506003854093c7001c56749dd800e2eda4afc00716ed1f3e0038b3680d7001c03547c9800e278a034c00700d100de003803680db001c0364039800e00e201dc00700751e5600387ce8e1b001c56546ef800e2b22359c00713b9148e00387948a43001c4af44c9800e132202cc00700b1142e08180f7059504a64b587350c9a0b8c1b084b71625032629184830a1604a4064852116e919c6377878c8a43001c291877f0a161d0c3e4852113c61a5c3c584851575148e003850b0e8604a406485c30c5600ec01a845f08b60dec201870d1656198c29183c50b2219c43bf86b314061df436286950f1a1e063f886388ce3001c31280190c5201a401b80350d421a4c34f85b70f1604fc3be87810e7a033453e84e30ce23084055470d800e0324315812908b6100c285837b0032117c3a185c3007600d405280a901fe1db43bd86630a460f142c8870d0d8a1e345a2877f0d4216dc3c582a30e792d1623c86388e1b16442a98bb30a6a1cf42d7874c8a47001c285874300da10ec34f85230f921dfa285c1290c56142c5ec877e8a17001c03680c90bba0f6c3868541025218ac5c0850b071e11f42318b4501e612a2285c00700da03242ee83db0e1a1504094862b00d2117c07980ff0952198c5a286950a152e0600381290192177403683db0c56128c00c8737087e001c60282450c5600ec01a806d11e20e3c239847d08760f0431c85a7188a1e1a3e4c0070c56006409480c900da1f2421f87371702128a60ec4ed0cd52e061fd83da8f933014064824517021acc29b877d0d2a1f22604c48501552e062a8812901922dd63318b2b83fe18ac2f28ad30716116c231848504d202aa094c007019209143868acb098613342ef87370e8614dc00c843f02521dfc60287c98fe2312c31c4129800e13343c080c90cae1c342618625168a1cdc00c84dd087e2b2c2ef87430b860914035806d090619045ba85b70e9a183439e85ed120212c43be877b134a03143d687c90f15032600c800701921dfc6028b2b099a1e043f886390f1e1d2c3c289b900da135421d84c30e6e12b401b803b006a10fc26e8519025230246268a2d0ed903260038b2b09ae01a4266870d09aa2e0409f878b00da10ec01b803b006a302424183c50b6e1cf406482a30ed92e0600386a117012cae32f8665183a2cac349869f000e1df43158069006e1c34241845f08b603fc134838b00b204fc3bd80ab05ea2c1c5ef87389657199460e878b0c561dfc60f84731656118c1bd8c050c721e1c4c48a03071e1d0a602c0070c4a18a401c803b0b2216646024c1f8c56117c595c26918792aee153876c84ff03d407341018ba62502062c007018a1a5c3be86a10efe1a8c3c082fd00d201ac03681010e720cd455d86650c1e17bc48787ab137a291c261873709be09fc3148273003210fc59580a70ed909fe003877d0efe00e401d827f04e6307c31a85890b5e30ce14a873c983f114c316427f800e1e0401c803b0c4a163c00c87f10e9a13942cc827e9813116422b83be94fb001c53e4c058b161d3255dc0c50d2e1df4350877f05fa2aec602827084ff09fc4ff4c05800e031434b877d0d421dfc17e806b0e1a2aec0fe82730d661d0c0be8541047a2fb607c834e8203001c06286970efa1a843bf82fd0e1a094c36f82730202199438f80f30a822fb2080c00704a601a43868101098603a416681ef1595031600380c505fa01ac38689a10cc207e4202823d00b21794080817d04f12fb63598742818b0bf4331800705fa0d643868bed00d200e401a86610a8210142f281fd037609c413c873d0c4a30140628645052a1dfa602c4cd02792fb617e835905fa03f43314b1981f20d52585c0fd02792b8607b80e895bb103460446b38bde170c2a885370bc22b742f7866d063a0c5414587390f161dec12982ed0d652b76003859d007600d43d587ad15661b0c55085530c7218441bd847315c12aee0038669007601ac01a806d0e1a18a431282530e720c7456e854115761d0c30783ff0bde1f3c336874d0f561b0c507847313312b7600382530e720c7431286290cd2170c01c806b006a01b43078ad30bde1f3c336874d0f5a166414a8aa10e7a184c0be8adc9577001c01c80350e1a01640fe81f9052a06ec39e4a7d8bd617d43e7874c8d67001c0358b190d6526ae34a865e9323176c16e864e8fbb13b44d247c995422b523e2c5ff15311f0e21f84ed08d51af623f86990c89139621f84dd08d5009e21383da804b08c416d8ada804716d42b940078d7a001c14287c880170cb416340098b5a191a003c4e5000e002400580250fba009c36f877b0f86008c144876c8f870024003800b004e1b7c3bd82890f8909be2d58c3280530a1c39e402589ca00a4012802705161f0c173826e8fcb06742c747d187da2fb23dfc44908c51eee26f866f09320c3406882c889cb13943dd800b0012001c3bf8783183e31023ddc0070012002c2728783183e1dec3508289050e1eec58787be804700940118007019e032c09980bc8f8b123c3dd44e589ca1af401280230512)) (q (ReplayFast.packedGroup 6 0x31c65248c5e98df13042544739809e003c00680110e7131ae558888f0012222463586210c4616dc32486a1111a083c4438c6d809e0e3c478856b0ade1ffc20281fd00b131ae00488891562223c3228b2d0d42316a004c63100112ac63178ab098d3096c12c877a98cf181c3484a8382362a0a632c0f90275318e092811d0949318601f8c3c98b7221c107888c98a70a5c4284c47839a1c8a61fc6bb0dd514be09c852e982b23bc4454c0b86560ca45e24bdf8f52243a5dec31d049a0a0a4e3c64d138e27025d3c1c70b792e160cb81c096e70c745b3c7350f5219d25a3c5ef111d052e0a58c3f03112c7e5b9879c95bb17fc3ad4ab7849a21f2557cc250c992aae1438868953f12ac25180f701cd2a561b883a4950702440734a79851e2142534c535156d0eb61d583ad080d296e1fc83da949b07541634a3f88360fd421d491b9236297a51dc2230c1928c6027800f002200343c14a2b807e071241cc04f1071289e14c88748df3171437c4a1d8cd228724fbc25f13ed182e2e68a948b1b013c07980588b1316342c446098c1201cc30549058066241250ec25f16cd27de3348bde93eb1f5c5d349ef8a6e30524ecc53d1439262e0198c0a8f1318c43c4496d8a9a2d1a35ec62f0d79155e1af855692bf151c5c2484d809e003c00680110e992126027800f001a00443c5484593b22106027800d0022003c3ca483d809e262a41cc00f12bd20b6176866290531e142fa896c904f14f42bd482384b218b240fc013015501963668adc809f013c41e89f500c91e6605382748e6312b4326467385aa193a03fc17d04e1019e319862c80cb2a7c42240638c5e1a6c4db404f80ca018c0338673109a01fc40f804f0e621a6c4168a69178a1e640278673109a28ac31789648f6f1b143cf89ec8f330a6441147318ce62134027862f00fe26dc40f4051829a060a027c673109a013c028869714f1141e1798664820325241df405180ce0194031805113ee2f12028c04f0a0e1abc42485d318a62114339884d1072019403180670f3218e43c3896b0e16193c02884ad095e04041688625106a2a0c3984083890a117a040c48508b9013e422859d108a020c040804f1092172c3cc8a3b06b20b44623864e8f33141c41388388e5b029c13b405180fe207c32782d11831013e2a8872d009e014451845a1890a029c590407f8b421edc42485cb0a0e20e4526884100fe1b143c68085108a1e7c339884d00ca018c03389ef05a219342578101106a1e645e282db05aa20a441647998c5e1e641478731150620b24f7c7b71092172c5de807e8f6f19cc426872d0b4201fc362878d149a21042838839010a28fc42245a180fe1b143c68a4d108219cc426850710720214422869b155d0406283883900ca018c03384af18b5021623d8a0e80ff2934420853514b621242e985930aa60dec080815d0a0e021403f85a113de20b4357828d10461edc2db83c68f6f020c03f87b693df1684339884d0d36289a414c9ef105116865268841155616844224aab8ce62a144264a5b94b62114339884d0e5a1a4c51fc6630d2618bc3218aab147e20b2555c06500c6019c17e828917892a0634b89a094b7293442085a18b2614d4042807f14b617142a9837b0b41296e2838839149a210423d8a0f0f1a1d742c9853514b516862d083be828714ec0a18554949b19cc426828f05260a5c4168823163e2112339c06700ca018c5268bc50ce627da526c673108a020403f82971502207a50cc37b0aa5283638b86fc906300540554673943220b455a8841041e17d442486a1141a21042418507107220c455584e3149a29243394a6794ce19b262fc5350af1317626f866a98b7112441a4c4b8b9614dc53bca070aaa0b440ae8270943329dc50c475b862a14d42cb818f0eb615e2592c5ef164a2b52622c1c50386052c0c34a77862a141c41c808300fe29dc2f78291108a18c4418884109c619cc3d58a471326062c2db81c294ef29dc51ec48312c928de24985ba8a0f141c2458a370a0e123462545d78bae08bc3094507903e289c283881f147a21143528aae8eab11443aa494782ee09da398c731094a18b4129894688330b4c327440d881a106430849fd82ba2502283c4890a0d1cc6622873113fa20f262cc3750749315e34a866294b70e4c52d4a2581ca0b32413c47510611cc62a48731108a1514041807f00ca068c14a828b104628944134c558b9628a2629c59d108931462e5859d1451313633587ab0d8623e2622c731146d27f639889fc953b174c3a947b78c7e0712398c4830c421edc628883d1082164c313879908b60dec6268621148617142f68731109a1a6c349882d10922cd44c4877115aa259441147318bda314441e85c50b261e64626808500fe311410789a510921eac3d686a1148e2a84416873115aa0e4c54e4c518c4e1e645ec4c45988a20c2627c0e509513136310864493df020c04089ee9897020403f806318791636310858c988b021404084db09c614a441c4c3d819a033c04580bc940328044c94c23814e117a610c4ad13d9307e1e2836b078d305e1798aee982b17142dd4c1394aa2282602c27504e203fc6024c1184a609c4178c2ef05e20162602c1ff00b115f62ce8638841308242be4be58c4a0b24167810303e201625dbc02d07812ece111833500e2183a4abc9570c25) (ReplayFast.packedGroup 6 0x2acc2ad88d710e6342e0c78aa499ff09640da8449126a2cac15c866501be0b0c15b807300e2004c25183c907aa01641db83b90b6e117c1a0815102e618b4055863b06662db45628cf316f6171c5c689a50f521d8c2f785ba99e733cc67ec8e9117a138c4694cf3971a2e641078cef99fa22da5ccc8cf09c622e25c6c87b050e223a1a0c07300e2080412083410dbe30f405549358a9a24d25bdc53716f5205e0d0815a8d5323a455288e0836b0e3c0da458382b616d40d041b5856e2cac40b84a108360edc0da85270a520d1435441b5856e112459582c30572205c1ea80df00b20edc1dc866504b20dec2c885830b7233cc0b68201044e08ec0da8cef02b62e34678888c971b345c2e387871a26262459c871319fa2e622c1c5af19f6160c5c64b89971222322c1c30d0b22171c2c187e70e0e33fc0ae8d0f16be341645d84e311a133fe0398071040209041a08c3c8b07171c2a6830d0b22342c2c1815b02ba341467f8b988b0715342c1481796560ae433280df0586112415b807306f6128c26d84f7076e0ee41c58059197a136c2c888170b7205b41008227047630446778d131a2f18e43f0870711d60a7468ac20f1155344e3c38785131234464ac89a51671205e2e384db061a16442d78d0b0fce205c0ae87071a1f19bc3d58ab30ab6343647588d88e0f235438388e6902f004c10082410682205c0664d0b9a1605746828b390ab623644e9c9d30cdd342e10082271a0a2ce43378d098f5a2a842f7861299f715340b98cfa9a0f19bc4ce85529a0b1d3c36289590f1a18e452b88e69a07199432f82ed0d5934063a888da99ff2ce42ad8cfd89c6233231ac6350c5933ee0ad85838b0618b265ec8e918cb23945b888da973322ec50188b6856f14045cc82b70b6214045cc82b70c5e0c9c12c8b2b08920b0c15c80df094618b41ea81510b6e32f25cccb9907aa328a5ccc4a70572199215bcc650ace1524280825900e60adc4c785b50342056c16184a7094a109c56042b78ace1524280832704b201cc357867b0c5a10f41db83b50b4e16d41c685290342056c15b81d300b203e413b8b9916c2237c43b8cf9848e1f62632cc6505722caa632c50118ca263c2dc850104b22cac224838b0586037c2518059084e05b434482010c4206d40ad4cf78f0e18e467ac28910c133ce0b7825904e1263e319898e98cb14042c88c650892128a632c67b064e1abc280825900e20f5420d8b2b089211f45fd82c30c5a14a4632858d014e15340a88201044e23bc6774cf1853a22ba677c88b11be236447288ad05b617b453746a987aa096422484a505860ae406f86650d5218ec2d885b70c5a054465e4ced8c9a18441f68740999f083c3a14523843e0cca08dc11b012202f2269c6a309a6148a5e8c00f199d246e29e891a87eb11245958bd087030e041e083f506f133ae20082fa99d310fc26e847508d1339e23e8ce099cb18a413a4ce382f209e2670c5450b4e31b2363cbcd0b8a1b1a66fc2d50ce61e8e3d182b099bb254466dc6630602150266cc38308b5335e0b086b099ab11843ff80aa99a716bc6494cd18b5e06f2649c60519252d365a68354999f0034008877c999b10841df4ccb8dd21b3a00cc011001a003c00c423f838607040fa823e999301641c8845a998f25ac5824cc583ea08f2661c48118e6117a660c8e310f6223c54d88dc94d7095c12a877c8a171a841a8840503f2016407b850b059208445354cbf852222a265ec07300b209042f0820085f70bec17c80589977100c02c4c57899a315a65cc2970522215265bc6610cbe135453e4cb585fa18941388661134207f420285e4996705c42b74aa58bfe2a944ff4cb182de09c2657c1770ae10ab63d587a90ec61b5415685bc91fb113422580190c560a2c14b82951102215c43680a711f926ae26689aa995b0a8c42b4cab85162202654c6070d152d2e6548303060a2d2a654c62b04ee329422985410cc9329e166811d01d11eee25787ba994b18ac054827685d70bac174805899471994650c2f705ea016264fc6630cbe0bdc2a04c9d87961b625a5c62700b215045a54c9b8a6e281c2e58a8c993321b415288a2992f074c1634c9584ea2d7a5bbc09d0105013e0278b7697cb013c5f24c05809e3012608c04f18212ede0278bb6800f013c0034abb809e2aea53ec04f14f91506027854093c7013c4f149dd809e2772568c04f15a11f3e02787ce801f013c007400d809e0032008c04f00211c36027870c8ddf013c37746b3809e1aca291c04f0a4524be027892e8a43013c29044c9809e132221ac04f086900b6027802c80b3013c02c41eb83d60b92570c2cd058e04745704b118d2e2c42649c3a10b1132460278839001a0044007803b0b11165629a85950aa5323e02784c509820162646c62b0896113413a816f006d03ee05380fb01fa3064315845e927f029c49f4c8b83f6061a644c54d0a961dfa643c5470a921dfa642c04f14fa1984641c1fd04ed2f0e02780111785290602785010a062902640c04f0e1a179a63fc04f02fa1c742b78403180931f6310862318d90bc602782f0927f013c60c8275127e0c260fd8103061131ee0ff81fd04f131e6027844f00b213241eb84a2978f013c0088bc698ef0a444554a5394a6184263ac0f71505088631286290b16204c110819c98e7013c26584cf00b1)))) (q (q (ReplayFast.packedGroup 6 0x18bc12082b5030a2a44316418584a6061215ac2b50c5a153c0e98d410402140415c84aa842b086c10a82008fcb0e0c3f24d7791b214dc6bb4923865a140400847e5871e06d425e87e50986366c186837b0b2216bc4914a7591ba29d44744d9b871e0cd46cd81b5191e0ba42618459097a12b41bd85911b0636845af8bd69b3706d4200833508b2323c3f28d5d04a60bc46b881ef02e60b3407180e500d60cca6bec1251af9061612c81848fcb0e3c0da84bd066a323c2618459089212b41bd85911b36368c6cf85b90fca061412c80669b4707ec6d0c25304e5366e6cd87e58a661f926cdc5911b36367e2d78d9d96f6360a6cdc327065a16e412082b500cd35c61298d709b330c345af8d2f91ce21dc69788de9b2f343c5af82bf90ee237c456888b0b8e17b401242b5857e0ad41004335871e0cd26cac2fb04e1364e12a87949b23224c05888529b1f088c34446b38d2e1aca297c69d0a5d363612687d89b1733d44454d7b84ae09d26b3c77f0e861e0c691c7f10e152a0e16a82d310fd1a0629a8a9c866b06d425e8681066a0494691481785f609ca19ac6810892205c6be8334902f06d425e8073157e01bc22484c508aa1a042618459095a0dec1dc88170b6e16ac25580e715061ee40658d211ac9205e03784490b22205c3f28b7b0b5e359c255801d0f72039a3f2c5911b051a060da84c308aa12f4256837b0b221f9409286810d0e1a1428083a9107a35ec3228d829b1322bc14688789b0f353c326879d1566154c6c2c8a9051a21ca6bfca3114822756008800f001a1d0c3f885cb13aa2cc26bdc5330b1e2dea3f2c4491afa06d426184c5097a0dec1d48d7b1afe1f9431785ab06621a6c34484270956025407347e5895a16446c1853316f618142d787e49b07353c6bb8d750f0e18e447585530d8a1e7c32688d31b0311d445e4d759a9e35d23f2c6331a261f926bfcd7d157e00346b984aa9afb01c408e8abf095535ee0da83b9191e130c26284bd089201cc0378223043e08541948abf0956039c6bd8689012a16ac3574d7b8c6618bc2dc8d5d1af305e40dd4d7791b22a744724d239a461422161cb7b0c9a1e743cb8ab312b224342a982c29aeb26244b5864d035d35ce07b811d01cd35c617882769abf11246af84a49adf236447388e5041e237a6b6c29710b935ae524894a9ad31d5469584a2989f114462741b5871e06d25f0c89d11ca2f844454d6385f6296612b8a589ab70cfc1004a5591c2295443c4c139136304c4344d47913a222c12485c719bd1e064678d5710e113de0398330836b06d418685910892351c6ad83f501ca0ae43328d2b09461e04191832709ed341e0bc827089ef136c1bd84f71ad11e066ad81b507ea039469582b90cca0b046a3837b0f02358c19947818892128c2c8832d1a7613e43428011146221243a185370b96154c362878d0f3e242c5e2862d0a9e1e045208c190b5a1db41518bc689ef13dc5e880111a0d35a61c187c89a572afc1b6806c92472dec49188171a561eac55986c3035e18e42e3855311d5359e44c8893113a225c2718b709acb223414488629a0f28c43a185370b96341a6b1c38300d5351e0388d469ac31e343cf8639083222b26afcb391a3135766aa8c149ab70fd408e8b3908923462137c7830efa09bc3a14d59852a2f1a152c2a5178d355e0c789189aab23bc6a9c285115934f631d862c9a7714042518d1f889e11440364d1b91ba280c4734b39811a347a0d7c1af11b526761458886921b2ce447441b5836a351c0078d1b121a15242b38d44921b346c0da8d47001e0cb41fa82b90cca112455f84a309b6037c12c8323042a086c186837b133a24d469e8b7b0b22243446d8d3b11d124362e3890d0cde1eac3d48ab312d6154c3278d5191520b6c443490d91ba223c4588b3911fe243269ec38b00b205cc1004c658c76202a4cecd1b07ea0ae43328449036a2afc25184db01be351c007832d042a086c186837b0b22267469e838b00b205b4100499d9a3606d46a3800f065a0fd415c86650646112455f84a309b6037c12c821b061a0dec2c8854d1a8a05741c585af00b234cc67d8c6516be2364473866f133a2c0268dc1b51a8e346c0074d47824a04746a34d4f8b8e171446d4d4d8c9e226416a88869a97239c6a4c28b111d346e03784490026346c1fa4d47957e129a6a2c259043e350e0ea815a9a830cb4197800e9a7f136c69ecb7b1a5a34c469dc66f1a731eac55981ae9a6f32e469ac8ad051e2182699c8e7052222c237cc8d910ee1be44564d3190e6235c697c94b14922952696c87b11d2238c59c818f0e9e250c48c4d2b8cde19b42fa8b989a5321ec47488dd11c6228445882310bda0b4c53749239246239a693c87b11620a944734d2580e2348e03983349a3b3474690c01d11422264107889a9a3f03cc0734d1d803a227a0dac449036a01c40098b2b1a37039c0798d19876e117a68bca0311b5344e319858f02aa18b214cc87511560a644444d0f91ca33fe14a88789247236446f88e51296267459a481791ce23a4383863912462ce2161c66d0bfe235a15bc173182106d612c8073036a2cac22482c3126a0adc2a48567068316cc40b42b784b206d4224893516560ae433280df05860adc009837b0b2233fc26d83b7077216dc1c5845f00b20d040ae817316da171c5c689a50f56) (q (ReplayFast.packedGroup 6 0x1640fb822516da17ac4d6879d1566291c2a982b5856a27ec43943a98c5e09bc2d58d3d169207ec2db818884df157c31641af8116169416885ab09b60dec2c885b116f60ea42f7866b0f561ea4559896b135a06ba012c7b1189e0dec2c8877b00da1e0c1378025135a171c47f8b328b4b022c22481f106de06d433285a51ad20fdc12c8c968b4b0dec3d88c4f09522f4c62087d50a02169412c8a4d001d16962c8877b0f06171c0128b330d8a1e7c485878b0d36018c5738352804b171c03585910b4a16cc3a6860d0e7a17b458d8025185131063d884a901be09bc12c8c4084df1ec462784db04de313c3be85910b4a16cc3a68d0b0e7930e60ca8224875323743f288e8856b238459a88d681170e3c04581f1075211241b781b50b220ad43d884a901be30e433281f1089206d41b7838f0752022c15a87b10952037c2c88dcb1873136c12c837b197a30e44d682d118830b1c0e9838b00b130e63ce87971566344215ac25907ee074c16382e91ab9022e0f8844907520e3c045836f036a16442dc83b91afe038c15a8501001e065406f838b00b205b411a81ba982b23943f288d8856b09641bd84a319f60fdc1e4862103a605b46eb82c703160b4417a82e91a9e305415a8cf10df3368c4d643f7894612941fb80df00b10ad615a88e4875307c42248d690f62313c3bf836f1881022e2d3844903e20dbc0da83f501c6039404583a90b5e1be25b8cd0913491be612c83f501be0dec1c5805903a60b1c1748d2716be1be21d4c37b1ad2136c5b8408b8c6633ec28083a91872153400786070115066e12c854d1a86066c0074b718efe1d0c5b8877c9baf074c0ad4dd58f521d8c49b4dcd99f221ea546c5c7151a26b25a4c68d163614045a4860c9b970bb46ae4dc7862a22aa57dc7630b79159e16d89ac86df07c40da825306de100422c8c8f05e22bec6b8436f876e0dbc2d5844908be07c41b78507036a159a698c8a9062a34c22b3c0a10152159c129838b1b8e0bc402c862f058e18b40e9854e9b8f094c1c582f100b2325c6e9436f876e0dba4eac25305ce30621b7c1f10a0e11240da859108be02a4050836f0ace094c1bd838b05e201641638a6d03a60744071877f0f0601b44ea436f836a07c4224845f0ace02840548c2304a60dec1c582f100b20b1c0e9877f0e8635a426d84f916e20dba6c3c44908be159c05080a90892094c1c582f100b20b1c0e98dd309f235a22b3c567072230426a1cd43001d0ad64d6879d148e246463b88de83e307c46c384c30cbe18fc15a42c3858634c26c3c1f10b56361a593c073164d361e6e58dc70d0207c42db8d1d1b0e0e2c0f885b71b8e1a0417d87b91b9a1164647827902e6374e035806d00d22fd26c3c68103e216dc6e3837b0b2225c46e684ad1ba22dec6c34dd191c2236c43c8add115d373e10788989b9b0edc2248bcb08bd372e0f8847f17f612f45e54d3f93f6219a5e5c449156e2f2c1fa468183e234fc2d586809a7f07c43498ad08d0307c41db8ab10d012aae555887c8d0307c46e385b70d02362215ac44905691a062db837b0b2234fc25686811b9321d414688aa8d031a046c24d3f876e112469f4241848208026e3c5b103e1371631584a917a624b23eac62f0d321f526e1c29510d1370631282708f8b233c44b87c5114d36fe2408c22862719bc2ff83129b7b227418e8d2e8627226c18988aa9b7734144734db9914223a44d788b09b5736ac3354db7846e08026dac8971b67138c4494db1911e0a744584daf81ea24b26bfc4a50952140455f4ccb90be1f6442741f1871e07c25c1c29110912c6607f8b1892db2e0c41b4841851a22b23cacccb02d107c622481f0811721044b68794806f022c01b41f183e2130c6bf4dad921e22626d5c5f5199f2ca444d4bf5801a333a53ac8dd17ea29d2667ca31109a003c6678bd09b5305b40ad4da7857203840344d9f847605b40aa81ba8ce7174c33941f1889207c26a6cd4f0c721e1c4c4896b1a2e154c6a64cfb8d22369425141f186f616440f88cfb1aff0edc15a4d678ce6221267dc4ad097a367a0f8c37b0b220edc6bf82b5095a116464784bd03e200745b688990a6e2a720f8c5b903e21ee46b341f184aa33ec0b981f0856b0ad41fa892308bd36962138abe83e307c413b4119823203326bfc3a9076e16e41bd85910c6634fc25684c5097a35dc6c185330c5a35fc303860505822afc255892d012601a412a8b5e9aff18cc6bb8d830a6618b4689879504ae2d7a69fc2b507ea117c2818b389a5b0c5444842b385aa0aca55bc4a3124612a2548cb3904ed29561238ab6942f0fd45f98923823e2ce2486c8e7052a21ea3f2ca1716691ede3cf8a06876b237447487b712190dbe473836d852e219219ac3b7076a149a161c899062622a2160c5010a0635fa15cc00d01cd0ad62518bc91abd06d615a8385066a0ad42278d7d06de0db43f281b508020dec2db85ab0b22113c15c82c1095a0c344918d2d1a9e2dec1618d750eb22952491cb2f05ea0ccc3308215030a34f2160c30d0992016406f8d3f09550ae622789230c5e12ac160862c856b1f942d881b508021f9419a84ad06f6164422484590986323c2db85ab1a9e2a4415c82b516da0f243268da396f61e743cf8ab30ece366e2a98b3d11ad2a4612982f104e50ae66a7830d05862db215ac32d064e) (ReplayFast.packedGroup 6 0x31062098a7298672fa4315822c97d326244b58c4a974f1efc2428bce921b0594580422d8ec625ac4f6822d12650ab63d482ad17d105260a485b51219255605087be8a5b0a9c43243e387920c162968786829305242c883050b6a36f2182c5b50f920f8c30489550a8215941828adb95b62d4a4aac9550cca0bf40454955898e132453e817f12aa15c20a4c3e3029217742b28c110b6a2e9a614c3c90b752e9e1f181490a82037c2f785dd0b8616445af8ba697871d9c3d64ba791be14f443b8d2f1aae0c340ab875912161d8c5d349c986262a643e284e311450f8e2da890d0b6a27242c883e31b792d2624288fa963711cc47d87e693931f241f186090b2216d44e44adb814609e2512c53f0aed27266e1816b0c7211cc5a988fb889223ea20bc40d082e1dcc52389d88f9316d45af478b889202a456d4635889212f46df46098ac600a22aec66f0cd617d46e343e387c605242ae863487c705242b1855d0b220f8c2da86088efb0ba40f982c68c1318244868d990efa179c1fd84050f16128c26d89a50f56291c5af88df1aae21da3c5c43d16be237c43b8cf911151df602b82e903f207cc15282c7121618ac12c80e31212067c5af8225152d1c8e1e4852d8ec616ea1f1c5b50b22365a0abc15711cd08a664789ea831b0cbc196800d065a0cbc0c641f18f9234ea0c6cd59178505260a4859103e218a41148c870b6a03941f184bf0a0e06321f1cd03099214b4509418d9116063443b42298b6a07c42b081490452340c26482f513ba1ab436f8b5e845312fc32f85070e4507c62da83e3029200942b882290c121ecc3be8d03099207ec0ba89dd054a1ab40f8877e8efb21dc114888b031b12fc32f86a303190f8e2da8149004a15c411483e302ea132432f8d030e471a8c5b043e38ae208a43d98609030207ec33289dd054a12fc3568c3303e31ecc0c081fb054a113c48481f1064a0c8c00842bd81c6003a152c25b144908a6283817f099107c60c081f50f660af40718b488293052447381f1111e094c11485470a9215843be80a104e908a647381f1111e00942b8817d121907c614f85b510f505262c884910bde08a458d8533054a136c4d287ab0f521eb4523876315421e2c3ed881111be239464381f1154a171c04385bb0b7a184420483e306ca0f440a487228f17158436f85b501150a9612985ef054a239464385c7057e1d5418684ad076b272433642a58ac215242a386270dbe304402b83b500da01a4035878b0b6a0a9258dc2290c6b1124129863495b7323c23143b584a603941da8754845316d4114498b889e129425180df07ae0162116c4ad0792128a114c5ef0b22366411485330c5208b407282cf0592071c1688b5f151a2392116c22d190d0afe07289270ea908b62a48547186508a62c88d99004a08a407185710f660af412c82ce84532c6c2c88025057e060412c81410f6617bc15582c705a22d7c42188df10ee23944d685c70a7a1e743cb8adb151a291c4ac822d0452073c0f889a50cda1bcc4c54b8d8892323c2318c0908b50afe3d9860900ae07d40fd817516be239415f852d12160b1c072862b0efe24245a4c19f044a0042484c90900d92c6e01285708a5b0c3469743bb8a5a0eec29542bd8f660af40c04a97801a2f0a536c4bd08b529361298449002603943aa80a1076a13040bf8d70924f284c64747c987b201b2340c3d900210ed625583f905e20b1653682cd0436075a161c1fb06150af60fd82ca83e3276446f4025805216ac01241b5889e004407184aa804b009426181f10052009420082c3036a323c22c82bd095a0dec2c88d770b5e2d7a161c5a700510aee16188dc856b0bac477424190da22e40c78994830b094c1384029876a1a0449387c9004a100452683b5036a18bc34885eb16de1a6c2618c8f08b21124256837b0b220af41c185b7005203946a781851a7a153c0e982c705a22dec5b686550f3a2acc5238b35056906160c2825905760b14035824080531f545098c6904b600a2548c17904e90ed61da81f1870607c21dac927004a100452684bd0986323c22c84ad036a0dec2c882bd16f60ed46ba85b70f5233cc4d24a4d8b62249a15ecd7104a607bc15e4927804a12f426184ad06f616441c78d9c924b34e44d2490b85d60b2a3e4c90b004a323c3e481b5093a2494340c3830d01249650982530faa096c1c185b7005231a2485c0250986242c3e4802509b612b41bd85910b560ed45bd89a51aea1ea2485c5b10f9123fe17a89248f930e0c01281b503e2130c24e837b0b22323c25e87d51426096c1c787c88fab09640e982ce8f9301ac16087c88ef7121c61146f982f236522d2c20f1ba10ea6163821106a106be17581af00b10dbe13f8a90868318cc6544313862619aa137c8d90b8a09ba15ec2f1058d09be46c8a97166106be0e88db6804b0e0c0124157862a22b2045c291052a21aa012c08b089207c41b7837b0b2216941688025094612946b483f7124e0f2455f82bd0b560bd40fd807302ae353c2db86f916d9055e2af8340804b1694045844903e20dbc26d87b109520aec0128b2f0cbe1a4c31d8d3d04de14cc2d5837b0b2216dc5c685ef1a6234e4335402583e2169422487b109520af415d80df17a60b44045836f036a00942d581af0c5e1404007826f0752055c5bd8d4f05a20dec2c885b70716))) (q (q (ReplayFast.packedGroup 6 0x239c6a48049010a16440a485b911c60d6c46a83a5098623742e2853511ce0bf43e2866510ca2b4c23d85fd0c7209c436f87871b8a1d8c1e48b3e89e71d7455085f918be081c30943a5810a0d6c47380490d5a04346d8435b8292021447380490b7212fc1ad84f30d46268443282a1111d0d6e04288e7009236c445884bf11ce1124697852c84df20b43e7410d89861124331865f05e629f420183fb02032adc3df40858b22052404288d711b216e4024810d0202217413782a1110d09be13782fd074909be15388a8820313cc45486351a85021602481490b220214080835b11be17d427d84c308923414137897b06f61ea43df8763179e27bc1e484a889f704040428049097e13ea37eca730e4a1bf2391c88b0537218414d88ac86b7164402480850202130c2f7828b06b613ee23e8bfb14da2f3c1fa435b86b618e422484fa86b7221423d8850820301240a485b90b2200fc08084f306b6237c6dd85c5134a2a945b887ab0316089c55989fd03750d6e042835b1afd13ee3c387850ec625644f789a5079228221adc1490b7200fc2c884fb0b861c8c23983b70c721e34550875d17ba0d6a391c1490b72040427d8535007e1c8c5fc838b149e17943a7823b03fa250c50044fb829216e401f8591004a13ec23986390f1a2a843ae8993031617141ad44fb804a1c8c5fc435b8bea2b7c1ad44f3807e12fc351813909160eec27d8c3c8203121427985c511be17bc0a485b9007e04040ab894a8203164408047d1890a116a080c7ab0f5a2acc5238aa10201020e224808286b714d43e8835a89e7021447741018c2210bc2c885350bea293c080435b8a6a17d44a0874f1312250c3b8857715d21842042c049029216441ad88df0bea13cc17e84c3010913ce1ad84f31a691f5e14788ac89e70d6c46f85f5009205242dc8591007e1f5c17e84f3010b0e943328ad310521b7c138889d1b8a02145d648298b86237c29a815d0aaa1d3c4ac8dbb13491f5e0a485b9007e0d6c46f85f50a6a01242c888ad0b8a1c8c3eb82f3113a2a643d587ad1566291c5508aea8faf198c31a86ac8e47130c024435b809205242dc859106b60bf41d28b7b0bde1f1426186650b862b4c3fa85fd0c721b7c13887870e4637123e8c47314511f165bd82fd074a00fc279866515a617f439fc0a704f117f62e1815d02f228a402c8403163513ce17e84c902f208ec6bc827104aa068c10f821906a2195c10043a58d46288a1adc0490b220d6c35685ef0986197c33182f314fa100c58d86390f0a256418989c91b661f121adc6351971098e1ea83d7074902161e487a90ec627ba032c43b077d012602485910292019427980851a9504a64b5864f04c604a2042c8d511ba23a42e988e30a6a1f8c4258d6f089217f4432847b010a31543c3815d131225ac36f8a751142013405a870b0c9e12dc16886cf04e21c54535835b06fd17f669787070bf712b438544f3809205246b788b109e60a7444744f3809205246b7852d009201940a488dd11c614d46b785910e0e18e43c38989149e2d22274cc7b191d01960248d4b029235bc02480650b2218e431a886508f222fa032c04911d2052446e88e30f0e26244bf859114ea14342e987e3109612444b5864f0c9a07a407783ef0e8101260a48d6f0b22012403288d7021b17d467788eb1551019602481491ade1644032810d0c7212ec1078d3908ea234a25dc8cf08ea22e2086c7870f0a13a44b589591372083c2e9883f0fae233c4448b99117219ac33785fb0c9a0b8c14084750bfa12dc36589f50e360434235846f08820e6a032c049029235bc2c880650c721fd4014c4491a5e029c5a48029191d01960a485911ade01243c3878512d62564274820f097601944d244e991c233f441444bb8ba6193422484ad1a5d019647088cf10be174c27384e908f618e438587870f1a143c25b84b912d62a8430c86110c9e082c0f389f4809301240a48d6f133a01240a48d6f116e235c2fa85910c6a217423c86390f0a2564336830d189636b2024c50d1a7605246b785b90b2212446ba883f0fae23842e9804900ca22242f7866b0f521eb44b58aa10c9a193c14080ef19d901966ba81491ade22e42c880650c7211e422484bd1a5e217a032c1490b7234ec6ba8d6f00921e144ac866f061a312c667404991c2143419b81a50b22124445c80490c7211e442f86351afd012645c84f509e6174c3eb880d107e1e1c3c6878512d62a844ac864d0c9e03bc03285fd0dae1bdc39f84bb00921f426bfc28b1111019607786130c2219b40f3820907da01926bac20f029235bc2c88d750c72356431a886308f234e26bac5350f0e26245278a6c9ab30a2c4464d3b829235bc65f8c77041e34ea6a1c29d110d34ee14888ae92eb214c42a897510c534e610788bc9a5f1214611402998f600a2693c2591bad2ed60928bb48437086c1644d1984921de2688c1d1058d30a63b08c28881f00442074d0b9486096c3164bf98892116a2ecc4b70bb219320c2c2ef02f206122edc5db17f1342603683da99f304e41ac4cf382f2080215fc25b057d180630083970aed33c6564837e997b323c224878b015234625e3c00d178d32a62058576992f29f433243f387e6154a634c033006215ea536c44908fa29b2527c59106f6293c0144c4b889211f425e845b0706361a028c1ef00a1) (ReplayFast.packedGroup 6 0x19ee2d880c68577031c2d882ba8cef152452842bb818e16dc15d463b80d201b403587c48b4b255412b80a11522323a15dc449018e16442488483057618bc2f0802506b619645a4845b08c200b425684c101422ac42d282d10c7601946328b6f185a1a2231dc3d908760efc62c83710c5a12ac6b9892d18561a422d2cd4f16f63624329879d0f3e291c55087670f02361454e8a5f077617b42ea835f0822155c49d83d080cb00ec03680648577031c24184490b221784012835b0cb22d2422d84c1191e0aec17d86770c4a18ec13881f506a20d6408b813c857734a42d282ba8cef031c22484830bc2009423080a108b613045a4802d0cb20d6c6a78b7b0b22191435582fb1016374c1ec843b077e0e4c1b884ab15ce35cc1a782270bda30342bb4659889212f4304c47f08b517e605d80968acb294c32645619b9e2282158c00d107d092e22484c313c5034e2ee84c70cbd031e06985b5018e092c06986090b220ac2188c4a318ea12aa158c87711be355c3ac896b124e2f82125c0d30b6a031c43b80d300921acc42040d3818e16e4024859101a61f3c46f844911ca0cdc46c85c50bda22740d28491045a1dc43098227049612b425284a3079224cc3b2876715661e7c4bf8be1135a0574168827916720cac089834e849717b446c85c50c2618444728d7714c60fac3ce879f15661d9c4bf83bb126e079437e40d38892031c44e8591115a092c46c85c511be17b406984a5094603441e483bb0ed61d8c37287710c26093419d82b081a712442c880c7113a16e40d288ad0986034a125c30f1159034e46c85c511be17b429a884310221f6c472841905a629bc3ce879f182a2a340cf822f15662a843b381cd12fe18441dd83eb06be102453987270dda012c35f800502d20c44069824b19bd1326194832b152d090e12682d308320c3c3d1419f845617e453741538bbe05d42b840c78892031a07ac4c90cae05fc2b840c782a601243fa80c701ea30ac511819f13c6129433b8561140d07664348a331121067e511804902a61fd4063860901ea30ac35984c9098e177c5b0817f060615c4314854704ee009c59c84aa81eb054c02487f5018e1acc30489eb13c612942518a2316be29ec31086250cf6159432c80f5060629f42b8824318f20f540bb819f03b208946d345658cca15042b28a0892f31efc1ad854112f2199253dc4a50d22318c2b0cb390ac236bc49686650aca2b6a2b0c62d0ac2325253ac05507b5288e02481530fea16d40634a0981e609da503c04902a61fd43e480c68feb1a5425f87f518562824311845114461a3413f8a071475282625f869513c5031e22480c6940f109c25340c782a6012406387cf8d2e1f3a37ec40903961bf411940c7940e30ac2dc89eb094a2ce408d8cb9018e03c409f4a0782a601245038a0913d628366978cb894131a5c65a868893a322dc4e888b8940f054c02489eb13c61a5c47749eb8986054a27bc07109ed0f66038801507b2039c25549d18bda27ba3fac4bf0d2a2b044f144fb974e2fe21f9c3ef07e50cd644385351111054e0a980b7066912ee34e8b44866b054c19a85b51a1d0cd60a986090b2216d419a878712d616d42248a7b11e212145a943bb8a7a2cf219ac63916362d7a0a9c153097612f44b083350776044c50344bb8976234c2c884fb1b0218e227dc8e111b614d43c38989149e0a2c14b888d1692218a25dc4fb0fea183425d806f14111fd602484fb02a61a3c3fa8cb9005223ba3fac3290656283227dc07109f512ee2c885e11a9e19340128a82869730f4066c117024203320dcc00d001e174c3a141538bc2009453685e1004a2dec2c8815311c206e444f430593a21d920dcc5ed102a1f7c6a788bd14ea09343c3878d13121d8c39a875d1a2e16ec1b0844315f22de42ab41538bc200946a78b7b0892054c2dc8591037217ac306806f069627ac2518b390792117423983050c710d2e2f080251a9e2dec2c884ad0982193421d879d148e1b0c31c847309761fd41a5857683731abc2f080251a9e11242dc80490b2213ec19586910c4a29d43c3896b135a193416884ad13d61efc22d8113090a2f3c1a781b904e113ee2f080251a9e164427d84ad0c9a2a0e3ce86c314eb18e458d8a4385161f8251ac23b069d2836008800d001e1d0c3f8870b141312b427d48eb8ec62cf21a5c03f1469054e2f080250b7201242c885e100e2281c3578a0916f60e94256815311ae238425d870a82a71abc19b8d4f0bc206942568c8f1b0607740a987650ee61e7432688db113e17b42de861313de072c1198a0d0aad054e11d844900e22acc361863908e623ac3fa8461128200fc50f809d02ba06ec1a5890902a6080250fc47318c21fd2504c44900e601c43108a4314121a442138a9e9413290c2248343067e27246b98c8f09561a042a7815902a20802503c449097a258423e8b3908b9280619782bf00d127f6146886687f30fe425549c993d61efc08e8b3893430b9c4ea8b4c882b26244b587630829252e0b98270924f2d241498860907f003c0088742882b27b459a8a070b962c0401083ef05a203bc0f482c70d96071c39085bd082a1702414c49d124d1f1615c8011143d1e2e34083da8bfb22a420c88988a5b2a0c32744fb9abe0e9622484a51672118a1adc0530f15052665e8058810b18941394049810a)) (q (ReplayFast.packedGroup 6 0x32543168a991316096c49a41f19aa215340f84d858e2618cc55c86051af21abc5fa8b83152d352e22484c308c51c4e55a871297b311241fc8bd9070600d401d83fc97b3112422d84c100ca10ec1cf83bc950b023c12e4a7584b620a2500c2531ae20bbc0f782cc90271a4408e8a5b09560dc440949dd8c0a277205dc449002a096c0728a0101761d5422b80969467366461e436b86d60ff23fbc5010a060042389ca850d261fdc3898699150e18bc22484831466120c4b28a748e271fdc542869908921c4c2418a338b620e3c6368bd90a02344c07284ab147e352a389c7f7150e18bc2248a33115222ac2418d850ba6164c2418253147a18b45b087130eb128ce3178483146613a44b289fc946728f440147578eae28ca610cab312fd1c4e4c4896b18421c4a6cec00d002200d26ccc13f01f203f422f4d978bda2b624c0c161141523ee2cf8a9c8fef1fdc063862f13011fde543862f0fee121c27488fb1b0b21fc4b28b9498bf112462f48fb89d2121c4b28285172d13a624384491846029c274848711f600943234c5f956e117a3fbc501150a1a643fb8c5f0b662f66224848317b20e3c63684c118b210ec1de47f78c5e2a1c5428693147a1fda62fc02d0892120c2d88bd9183e130421d47f79a9e1fdc5b6c855052621aa53acd4f16f629d447047f796f62db46c285ed168a1fda53acc5f11b502ae2248463156e02ac1bb8a74800f001c53d4d8995960b2a6c3c4490986043433180071596118a6c1c293178d3606194834096332c640554d7f8c0e01ac1cf88129af30cb454149299252313a6bbc4a107ae242a512ca25059d324603580690c1e16ac6484d75910e0a2442e4d3990f62b5446e451f91d222bc18a8d3887f303943aa83f90a3d088e111860e9ad717bc2e28537178716ec5e1866c926b00e401d858a920f096449a43a38746241a6afc6a1105935563aa84a31ad200ec01a8a3f0781249e493887e9aa3109c21185849a2b34546a84d4b88460ef26a1cccd10c5272e4e58d149a7714f42de4a338b3628ca69cc8e911b622bc0c388789a530f5c2034d1f8a8e15240354d138a8e152403649a384b6268a57ecafd0cdd343e3118be5094934163aa81d503a2262c0354ced90920a3c3b6448d8272123266fcc950ad60fec02c4ccf9b9a223a5c9cb931171333642f820f10b92de66e3831516f132f65bc88aa992b15bc0fe856a939717bc4e54c85864e1a3262dc88918b6223a3e9c5910c8d1aa64708879031e1aa236cc7d3101220ec36c4c81880a179a285c6a10a15208e2a488228437086c16643fd878a0f0c1fe843a98f32244434875b113131d641c823e94b712ac52d84a498df2a9445549d99ad62762633c87518cb171456a49fd850a27f24c6c51d131a25ea0c4c1fb03113186193869b0a17142c41649c78f5225ea2e5c5cb138d317e2f688af168a21e262ac2510d71312e0f782709883235c46e88730b3634c2619c5b7047d30b62818a00982b015402985e6858b0bc402c80df058930362f6859b13ca1d5c5194bf984a60bc4608827302fe028c02c49bb8b6226ea5eacbd511d1289650981d6872b0e545124363872a0d8c2bb4bf58a060cbc3464bdf850a221a5eec5ed0c2108ae1158612979700cc017803115592e9e2c985350aee17541ca837e972734e445b448d891a30f25bcc20f11512dde51f8a5296db0a3443a4b6193ca21aa5a6c28d10d92d162c98ad50eae27ea59ec5b70c912ce612386d4966f0ffc21d4b2f847605ec5154b2583f615ca575c7670da12b6e09983568253007c09442ad8b8e0ab24bcc03f15b5061e2e28b248297052c0c340d381a625e250bc4c3142d142e2858b2e93cb166c6ab44d38d46134c4f2852095bf171c6d14adb890a032a56bcb3715ad019601a8064829701d40a546e7872e1b9a3cdcb370f3513ee26184fa833f164c0cf44f38b2613ca1d4c32307510b1612982c4942f285c53d4ad180222fd232ec54d1a25142e32e850a8e3f015c64241b984a61c7a07ac0110371034e07a80d29213347c4844ac188b22f2a110c017044112ee27f84ba856709241594aab84aa32c2554c44d16ed2a662028c80952311246374a838c66319a497c337125d054e2a4815294f7130c5fc43e587ca310253cc25f1aa929ce1f28a72809f07fc0274a6b87f61792529c4230789288e14288a2943b0a1445846438d26190a505c443141528260be8c7f0ade0e145354a078512215a420c62f108124be4978a7893d70a3c45349e3851e214a4eec4f70d2124e63528648925f0a14493c28910a9210634d8642907f22ac147885e8feb234c46688cf041e23523d1c8650512223a3b5c28511091bf6431863f851e22ba15dc28f10ad031e06382bb08922b44261863f08be2f2c22d467b812a14b600a8451004e12aa069c9dd01a629f215dc0c705761bf415d80c70a5a16dc43a8483156222ac151802910bd14b633d82bb11c6226c063876b0a5a22223b5c2bb11c2235c471889b0b2217bc6198bde8dfb16dc444828710e914b62db8a1c8577031c2d880c7057616dc5b682bb018e16dc37e8d1d0c5e120c2968d850d3624bc0318b6f0d12178451d802d004a3332296c2bb018e16dc37e8d1d0906174c555876b0a5a2e5a3b5cab1018d1bf653685e1004914b6296879d156624e45c946ed8bea23a2372c4050bd1) (ReplayFast.packedGroup 6 0x24fc5a141a79a9e069a0acc02b00720864647815907062b04035825502e609d20d3c98912d6193468b41598056130c10182190e26353c64781dd093612b426d844916362d240ac88ed0c721e1c3c6878f131225ac550875d0e9619346eb896d1a021f7c46988631a2e17b448c851907d60a9c309812d034e1ada0acc633171a05646c9862c843300ac26185e10a02130421d8c8f095a140c26d87130432004c00a800d14ea0d841bd8455004a11a45af8235033216241d581c286c303241b08214819311cc06487e686c318cc0438a5516be16bc0cc85870a662b1c1b042198056130c25685030a0208643fb8377801e0ac46918a30843300ac26185e10a02130421d84ad09b61c4c01c821906f60e0c22a802500d60ddc234cb7b11da085460f83e18fce343401f8a9d17110dde3198b8d13cd086625684db04321f9c10a826b16bd0856476821484d718cc3394219890a032210acd4f0c721e1c4b5864d113e223412483e082b32e3454440c99486032206ec78d0eba297a064ca551a9e2d7c01f83c70b2216bc31c89f107c100e624e84c10e260cb46d18be50d1500ae281850109b6112406480390fee103c006800f00321ce4158801b00561fc42e2859d0a6e18e43c387850f1e26243b189b90e96154c1bd8ac907d60dfc388871b0f7e2adc1e485c10b760eec0e685f114160e6c234408f8a6e260468c40398e2611240478d2f0072095c4aa80a116320dec1c583f508be03741d383b700b205246a787e702b223b431c87871312154c40b8cbe82b316240cc8b528293325c53e8c8280730324047850300720e0c56083f500d609fc12a8272807328346a785e10e2611240478d2f0fce0324281845b0f7e0d6c55b813d079228fc01c88ed0c721e1c3b1821506522cec3a88239029219e41ab4149865211240a4823900d630e412a81590c5908561dd8c7682931c4c224837707ae18b402c826904d608d410a834f11fd00e62248633171a18b43f4825504d209ac1098219007235fc10083d702912836224808f01921f3c5064b3b86e22d021f5c3ef07d6145a339c5af033235fc2a6858686c318e43c7874b0f0e25ac6a6836107de0fac531851711a50f865bd86390f0e1cd446988bd1a16110c219836085eb19cc4704093877a0efc01f85b8811f0324389844905ea2aa43f3808f06f60fd404983e116322cce5638d4c963314cc0338b7a87c31f3c65c408f8e262aa43f38087002a140426d84490f7e2adc04783db07c20fec4758b3316f62c62599c6330c5a14cc58cca5506c22b1e14589118b3a221a1b0cd4f0c7235343c3878f004225ac39a874b06c225b41bf87110e2a244453189ad1ace12e436782d705c221f2488cd01102a236c66b888c91d71f3c563866485eb0324281871308920bd41bd838315820fd4035808308be2cec13f87e7074e2b4c32e866516f623b46a642f58a02052c21d80c90e26112422d87bf181211cc2428ab701fe2b4c05583c907b60dc433280171a9e0bd45bd88ed0c721e1c3a8825d0c5a19e434288eb04722c62475c8eb18ed23fe357868a8ea316e45db42f58c66286a0a5c05507163022064c5030a0211240a587f7081e003400782b10fe216742e287510c721e1c4c48b33019234bc14b876c81930dec4c485030a02003c00687f70a6e01dc2248bc50c1604a451880c91a96302402a8dcc8297140c280832d0296094c17a82f11b960b1c0e882c485eb1c4c2248d2f0fce094c17a8d4f11fe0cb426d8491071625546688b7b11da18e43c3878f0e9625b465c891105ce12841638407038e10bc3b18d0b082a16f42f688d69a17238446d85ed0ce133460338b8d8a961534035414b85ea0cb4389814b11da23bc6688679171a0bac6ef80e512392e36224805500ae0e2c5c6845b01ca11cc48e863905a23772668c8ef029611246688d0b1bbf140428182eb1b9601ac1c1871311da2dec17a8d4f065a112422d8c0908e6037c31c84a912161e1c1e481c70ec61702668c14b19a137763c38ddb92d60a2c6bbc9ad1119020604e808099a30e2c02b80550892342c5c64c098892116c60487be82970bd419685030a021c4c3198b1d0d5e0bdc0a583db05d6376a0a5c6af00ae052c0cd806b134608641088cd116bd0bde2248383073e152c2c78379043235da17ac8ff12a2141c3328ca105ea0bdc1c58b8d155232e247fc4490bc22b4c47f8d2f150232e247fc32d0a06140447f84fb07b632846edcc4f1b9601aa27dc44907160fec27d84a891ff00541c18b8d09f623fa339c889113619cc46b4dd9889212945e787be9baf19344704dd185a2372a6e7ca590c7515b62a481750ad9092e34b824a9b9b140406f80ff0952086c3fb83da9b97096400781d51a820b1a6e3c88905aa2382183cad3060d2aee55d86629b8b2dec31c87870f1a26243ae85531232235a6e1c5451aa22afc2b58c1519bd204e3198071102536f62ce88da9b6f152c2a680688c7f298c31f89748ac7158c0124db38c9a3402541c6330c0e2a0c34483290d5d17f66a7896b0ec636c449985fc9b6327bc46d4d679ace225a338c5c50ce218e26d7cd4711c936b60508a008747152c1d1801094eb0cb453a806a819309640644da785d208dc1a74da3991e1304261849d03a2242c357430585622a5c5188305126507c631981f09b3311242a288230ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x23c4242838f06b604f44aa850104a6034c19382e715da0b1c086812d852a2f1a086cd1f042218b433c835481a7112401588f1090a32e2055c54500cd020622488f1090a0e3c4aa85030a021acc0698d1f19d900e6015838f0f7e1124478848511e62f3c25483c90102037401c8149015623e43c387630776171c6ac40ab9b8e226a029c449071e1efc4788485179e12a4604814b0156014c60a83db133615c400b85b5030100e60158449071e1efc4788485179e12a4096808101ba23cc196810d0072096c10d82d10293376c3c38639051623d201cc38f007208443df844911e212146048acb17d9043638986af021904b628185010fee00340a583da821b0e3c3df844911e212145e7832d00720874345891d01fe300a06ec6330b4e370a047c5dd11d5020601586b311dd013642f8d57109d00e64d1810c80571c4c0158a4111b214dc01c804d06f602042568c8f098623942f08a9d004a23ec47688770c0e06640bc8235011e1622040c04d0f620e2c1c1837b00721c4c01588d90b8a29042818501089234bc1fa87e710c22b9c040889d1582317c1d383b7012e239409688ed11be2cd406e87e50bda1b144c486790d0a0b446b0877106aa089c545412d8c0e16240cc812b852621da04bcc9715a617944968148809b00e4389802b1482080c46c88d110221f6c26d8b1b1692218402684ad191e130c0ee88e513da1e843a580918a2e1464041c12d02562d62026c50300720d6c5a4813d00561c4c43088d90b8a290410188d110861f6c280844912aa116c3df808311da237c2f68091113a2adc1e48a3f16760eec3a887670ec606943cf87710baa184c04b88e50832013405a86b6812f1c4c3e787d681231c4c46f85ed11da2d244aa886106b623642e285371482210c248832d04a6024447285e1082a1dc4308842f012e0b3c16384a1080e0bc204bc1d103aa0164694877e81231c4c54087d6810718cc3038c890fd218b441e821304d20d3c3eb40398e2600ac46c85c50a6e290401c837b010612b464784c311ca178454e864d004a23ec476879d10ee181c5598235033215642c4815d011f0eac0df408380721ec41c5838306f61c4c01588d91116171429b88bb11a220443ed849107ea020444e8249010623b446f855308ce17b44d8874f1312110c22083970ec21dc41dd8d3b0baa311c1e840838e2600ac01c837b07060e2c3d883f501022274068888b11b22904303808311ca2f846d7879d0f2e0c34559870506822f3415986af10ee071c62440838e262b043e780830e45020646c85030a02313c06f877f00b2372c1688ca103f623940cd88ed0fc900e6389802b11b2222c29b88d11482140426d8081095a323c26188e513da1e743cf8797156626f45238aa1179a21dc01c889d011e02442648d528123181c2d781990b120e4c11a88bb044a07bc51587e716aa218201cc49b0e262904224832d007220a40ac85eb0c0e18a41bc88ed1292237a040c7130056236444588d11482024444e809711ca2f843ce879f0f2e2acc4de8a4715422f3443b808f0c0e0202047c2d511b2171429b88bb10221f6c47688df0fca15542f683f106c60dfc047871081031c4c45d8a4109b6112413585af033202042c487e710c20e4c5aa40978e26285c3e7848505350246389802b11b21714520832d012223940a88097043a043204bc71311b21714520832d11ca0544224809711da0624239845a83131c4c46f88d914820cb42f685c502a2222c224845b021a12140e38d3b0ec633da04bc71314820cb428185010c662c7404b82f70d5d054629b89a3189e096c07281c707920b242e082d10ece1eda04bc77f04d6372c0c4819a81231c4c4458a7b012e121434b829a8057140c2808713092200ac2f5867d012e02443fb840f001a003c15887f10b3a19c418282c1086203262ab893b14e50246389802b0cfa025c34386830a061404224860711da0244064837b07060e2c3d880dd095212b410a81a70f0e18e43f3893f04ae09543f840dd812a01ac12a862d02a20dbc1788dca81930244389802b0c0e23b45bd82030cfa025c6a785eb09b62c6c5a486390f0e1e343c7896b15421d743a5896d019212b46eb864d034e037463488d3117a236c4318ba70a320e5c5d1421584a620a2064c0910e262c6c015867d012e181c47686390f0e140c1ad8b49027a085c34385eb08921efc0648ab707920d5c2fe40c9934232e2048c7130056181c4768b7b043a19f404b85e10a021a1c2f584db0922024425684c1087603241bd838308aa00941b5815907c208520acc49d191e1f5453a40c9895a025c26d849102b2032410a4159893a130448588ee812300ac10e86070cfa025c34385eb09b61c4c224849102b2268c10a87e7013a02041fa809112f22d7a0acc7130056181c33e80970bd6140c28084db092205641c1838b0f6201ac10c821508e6317a10cc2b51b95056601586070cfa025c2f584db0e2611242488159042a11cc3f3845d156e28fc59d8092842b23b45bd82150c7235343c3878d07de25ac3ae82f50aee0d741bf87110e4208642088a7284331d8c6a785ba82b300ac10e8687021b112422d87bf090a2f3c6c440978986043432f866309f607fc2f2402b8a06140401584ad0986025c3fb800d06ed025e10c802b0986127426084490072056412b80a1012e) (q (ReplayFast.packedGroup 6 0xbbc0a48053095a1c4c095802b01762d240a8890900da18841ba8ab9084206143a841519462103c3b682b108f61c2a0a4c32d1a21002e0958713005600e405d88ed04a6112425184a512aa038c58d86390f0e1d8c0a4805705de002c34082b71a11002e682800a8293112425280e3094628fc1e487bf12aa353c5a482530e2616341ea82630ea205246a0800f1b9606540b78d0505ce056c35786210d1905264c583bb0e9904ae01580391692034e1258cb88177094c38984490c6635e40338b1b0a9a152c05d8ab9185a18142c082b1146217ec6aa40bb8892130c28384a312aa0fec684403980561c4c2248039071e034c2568c8f0986023c05d88e511be171c531853d0bda1e743cf8a470ece27942dd8877079216d42558c9501ca321a05dc02b0072023c1c780d3191e112405d84610256052c072809d095628fc21183bd077e16d4016412b817600e409587c918f904ae224802b07f202ec01c838f01a61304647882300ca151c3e48c94817700ac01c808f071e034c2618c8f098a1c4c24280bb029604ac0a485c30c4218944cd85710b6a1ecc0fd818d058d02ee24280130175052e039838f1a26242464a817503a609642c1412b890a11cc0158039071e034c38984c30256023c64784c5095a05243108c950b222a4a0a4cab91856183451d813d0d1a369c357412b8986323c1c78cff02f616d464a85730a92151c02781f3054a1e0a047c38f0c66169c6cc403980561c4c22484910072234446c85370b8a023c472809311da237c2f6822d0ee21844218810d095a128c25287550792037c499876515662864604410d8a6e298c54e879f0ece032449940d3889212943aa80df1811024e38988e5089218cc6bc8ab90bd6181454b80e3094a12ac25683c914c624c4499408f8e26222c1258a7880a70cbc0718a12807300e426185e1095a00ac389805306f61154012809111da023c3f38639034e1e1a047c713005600e4261805308aa1784012809111da2dec22c83831a9e130426284ad08923564047809316be00fc4bc811b16ee12aa049c02b08920fe4069408f80e601bc04783f90f3a01ac6e8865481231c4c22486331af22ae46d2860509560af45ec40538e26014c04888ed0072130c6a784ad005611246ac809319aa0afc1938cb8812711cc54940918072130c6a784ad0e261f9c0488ac71525024601587130072130c3198ab90c0a17ac6bc8d4f098211246de8a310c720cbc07187871b0a12ac3b1890b0792071c2df4053807200ac224848508c2027402980910e2600ac01c84c3090a356464780d301262ae4310890903a6043419388ee821b2ae4312868f058e0ba435740938856108404940d38e2623b401c84c31a9e1304256802b0892183455c8a9301a612ac6878a5b065e1a02069c49f01c606d400787f0812300ac01c8053007212b426284c109861c4c4768b7b1a9e17846ac8a5d011f2acc4ce88ef0aaa05740d74053890a130c2608c8f0e2618cc55c86050876014c19780e317ea1abc48582eb026607b41a740818b7624c44d640539af210d40078d9d077d00e6224802b094a037c2518a3f0eaa1c4c604837b1ad20fdc55f8da503a60964211865d11da00e455c85e11a9e18840128b5f1b52062c6e284730eee1f9a01cc24b11dd00ae38984db00560e3c01c88d10122014c58d8b4910c202042568c8f0982130c0bf88e50b8e023c6438d6314b222b4168812f1782194a047cc950b6a04aa040c38f06b61c4c22487bf12aa020455b8c8711ca03741e48cdf0b8e237c041c5b5077621dc3b28a4713c9014e389803901222274520820311a220443ed802b09b61124445824900a612b464784c303ba23945f082d50f3a1c04523808f0fce2184530808317ed023e1c7848519c2118446f8099013a17b41338c87192a16442da8995035221da029c713071e140422487bf156e0f24029801507b60fec047874911ca2f8446f85c70f3e1d9c1dd405388921c4c478848510c2140402986b30fad02463898039148200ac1c7850308920cb40488b4906b6052c1298861027a255414788ad05ce043416340918e2600e4520832d00560e3c2248091191e130424e882903a2096c485814901a63352048c0390056112447884850e26362a01cc02b071e140c2808713007212b464784c10986024458d8b4902fe052c0ac81811ac6296402785730b2218e43c3896b14c605444ba41818a8e15242a28d1f109a1e0c4f988f882b305fc64a85710b2216d42e186390f0e25ac3268cfe829712742608c8f04a628046d682ef0436115c0a540918072323c0ee84c3095a00ac1c785030a02136c38988ef03021f9c5858159001a080c1948237012218e42c8834f009e2c92048c7870f1e25ac3a58a630fbe2054469809110c50566281850102b22f14150876c82b30e3c68f8c950b2216d40ac863883031c4c01c84c3098212b4015838f08921214230809d0296347c63685910b6a056431c87e1053e2d6a0acc78712d6298c67f4151854e22ba0a5c5030a021fdc00780648293126c647838f065a347c0ac8c95075e257a069c38f08921214230809d0936140c1968d1f02b231b44af83b3146500e6015838f0a06140422488f10f7e121401c835b12aa02040698ab7147e037459d81490782337c2a48d1f1b3905262da8b5281a700ac22480390a06) (ReplayFast.packedGroup 6 0xe45a487131a9e01944768093095a13040478625163618e43c3896b0c9a340431f815d1b29023e0328093098212b438988ed010e002c01c835b0056112406985eb185619ec54f83c9011e1e1c58d863881a71c4c22486890d221abc19f83290656202c3e283d900da153c3fd40938e2623b40438d4f001600e45a4802b0892128c2528955074a27243df83c9147e01c40408c2b0d1e2c6c31286af0c721e1c4b58763017226b41688093152a1d42049c09304e205bc02940b987762382049c6f90b19019638980870bc2002c01c835b169200ac22486331506024c64784c1016618143e2806505f20cac34680d1093e009c29681db0172049c5a9834d19e5034625580e11b6e2a2431682550c750196032803881671c4c541863306b6112434486910d5e0cac19f83a3101618ec2d287b8812718cc0438d4f001600e41ad8b4900561c4c22484a3094a25541d289c90f7e116c51f8ae71b6e1a34348862d0d5e17ac12a826900a618ec1a7858d073e089c11d8221012616444ab408780722d2401580d280cb2d2465c40398e26021c0158039071e2364445837b0b8a14dc005806517c21e74559855311da22ec5418633179a21dc2ac816702ba1e5c382879f1542178401288e5113a0924468838b0706112436a8443088202cc06884a5095608a40888a5b08aa28fc6d28027078a16244c789dd0d22076c0d98d5a810f00e41c7837b0e26019404384ad020e2dec4768d4f1ab21d4c4ce410780561c4c0328a830c6600e40438c8f098a0e3c2f0802500160e2c1c1844916be041c30287c514b635f4070868d1b6e18ec357862d032e367c1d5858a820f1c4c01c838f00ca002c0158b5f150618cc2f0802506f6112440988450d221a242998331068a287c59940878016019401c838f1a9e0dec01587130892128c1e48d59010e2dec4768adf1a9a26b46b387e108ea0b544494087889200ac2518039157e108c38980651b4a0e3c2f0802506f6002c319858503e214cc55487e71665019601587130496357201cc00b00561c4c2248065007212b42628c8f0982130c0ee8083018e325429986210a92151c31d80870226237c3ed884311a2222c472889d17c217b42e3824905aa1e743cf87970f422a345238aa10ece1c143a581cb039a16ec1e484ab01a202346a3846108e622ec0838aaf120a0da452f859b0165044e015806500721304647800b0106031c64a8549098a11242a3863b0c52130c38981130956044452d8a3f077a01c424284570bf1044e64a85490c42020c0468461090a2b9c5af817b0ae6013c0fc811311de0d6433f834e82271a2434886af0652068c0de40e782f606f2041c5a70a8a3252032c00b0e26124404184ad0986353c03288d91116239444e8be105aa1e7c3b380e711da237c2f683bb1b2e102408640e78e26019401588bb11b2222c04184c300162f843ce8ab3179a21dc2d786330f2e1c143cf8aa10a6e227447288d11a9e323c0ee84491a32110c22080b301a212ac0888a3f077a121467a40b3913a222c42188110fb6351c1598243061a0c6418d81cd0d221ae42f586fb0db608cc218861480cb1c4c04184c3095a002c015844900ca23b406380e7147e127c08880b307790446211837114b5039e0328083098612b40158713089212ac073808d11da02cc23040e78892002c015831109561c4c03288ed0106130c2568a9f02262d7c05989cf19a902ce239863913e63562032c02b089201942558a3f0e26020c2618a830c66002c2f084c1191e009c0ed80b3002a14b41ed86890d22108c3578b5f06860cfc66985af16460802013c01707b6009c211865c816700ac2248065095618cc0058083098234242a58a1a812711cc2428639005a2882047cd4f12d61d8c3268db080cb1c4c04184c300562a0c319800b1a9e178464784ad0892023c00980e1001a02340ed8605131e118434886af08e60d0c19f806504021e1c0ae896b1b65023e041849f005618cc00584c3191e1c4c2248a9f1b6e35cc316868d04ba1abc0a7815516be16bc11d8d9f0b1628ac1d88cd4810700ac01c4081985604743484065958e18e2029c05507ae01a4073403988921f446ec400b80561c4c224803900160e3c526808f06b6020402984a301260f2464388df11ca171c0418cde80a70e3c1298c8f098205fc17780530292052c6b88dcb0022115c03240938056002c01c838f011e29341298449094612943df80e30126015c177814902961e2a049c0e30b1a0f541fd809302ee2e02049c98b00d635542da812c8103130c2a08506801700e4129802b0e26112458c800b11b202041bd80b311ca04ac04984ad11da2a72059c7130892130c1258d2f1a690206389800b11b21714468884310221f6c224803904a62c6412f82ab0056124405d88e5012623b446f85ed045a1d643b886130c221754218810d095a12e42878515094612941e480d111760eec040839512321d943b481e7040e2acc3678b5905ca050c35c80b30672044205dc71316922184048c24b0fad002e224803904a62c64015871300160e0c1c580bb0bc2353c012812b191e115422c8091140235c447680e502ba05cc3a187f1145104ae1c584491ad20adc1fb40bb8072002c1c582f104a600ac22484c30a0e306c1fb400b8072002c64784c1056e02ec0728dac817700e4129800b191e))) (q (q (ReplayFast.packedGroup 6 0x31042f6897102b21eb455085c517b900d601a825305e62912069c03509861d5462787b112a9031623b8a38806b031428382f3006a1774069403581ea031428384830bca100c53d80348373120c53d414d88b6117c201858c81eb031428382f300ae034a062c25305e6130c5708c4b0e190036036806b00d2003203bc21b00a705345844035806a094c179827104e61ee402880a9194e305a01ac25305e62aac6838273014202a40dc80e900de04740eb8c16803726f40a540198ba62c12007c00f178e003414a8a96802318cc2d485450b15003e0078849001a014a007c00d03d62a5a006c00f001a004400c840f0036212403b8bd1062a03143c1869f01ea1d0c01a863112de061c5e340358022003c00680f50e8601dc5e8801b109200d441c884d0bea1d6c619873c81eb0064207800f0022003406287830d3e006c424828f13761db2062c01b1092192c109807700360044007800d006a31d42d985ad1ba501de00c840f091200642078699154d00ee3e184ed0f5d006e00c840f001e00340088035091a1db40da8d828033003c008800d007600d42868019109a16ac00d40198a1a003c008800d007600d400c801b89060ff200cc4830022003c00685b10e8614d42c885ed0aea0064005850d0226006c3c1860d1201006e008800f001a1d0c01d80350fda03d42b28ae315390066007800d00222f44648884d0bea14345e8800d001e0044648884d0032138c062803b006a006c33585910f560ff455989bd091e01dc10b401b80322f44271850d0aea19ac3d58ab300ee291c00d40778032003c008800d007600d430d843f0e6e120c1fe85b10e862b445278a7a803700641ca84e3001e003400880c500ee006c33586e70f5626f42358221124215e2110c50d003203140078011001a00ec01a8535056216c41fe848f042f28b43b641ef89ba28e2062c1ef08e60044007800d156a08543a18225042e16dc4248bc715622b4435080c5000e2f1441a8019048e086621f84b0842f0044007800d03de08543a18ab5109a0cdc1108bc7043218bc10b422583de085455a8473001e0044006803b006a191c32483fd0c5e1a7c56842218022003c00680350b6e31d210cc1ef08e6191c2db8212842f2b745e8421581e21ed2109c28d178d07be0f78a9683e3133422f41ef9706003c008800d052a1cf40f5c29705161db40498bc483cf13b42fa8aa30cd5076e23e84cd11e107562658af683a333ac23041cb8bea31320dac6a509122cf20d9c44b0712118c0278570835f20cc005884a8353100c29041a78ac619620d1c40109b1067623f8bfa833723a426f88c8832b2d3c474418d916a22f425788b28313200c5b6418191d21bb433540ed8c9a19441f480ed03d505d644c8793113505664878d2d0cd905561ba8d3c82a3341c02c414b816211dc2724149919e25ec46a41438a861cd209dcc191846013c65b41379832029c32d8a7d07161192096c123022504ae1cf83850781049e02c85410bc5024e2428093007e029c06541138a0a002c2844111826e2c82049c4850b42029c646813308c234bc05e8401012501260058048821b066411c81c2820f2e4c45f40fb802a02f2078c5b1090631f2067c0a9090e03ec06740e18d3e198432f84d114f903762db8a0881a7094c1398c11015207f402c40d18906116a05cc0c90171031e14b885e81771a8c25f826e816730fc3cd40978a6e249204ac1c71a75024601e82330dfe1caa047c22f0b91021e2a6819714e102064078c0110ed019633183070cbd014e1488a968073013c641402b8b6a32ca013c28b18a5002e3898449001612f427c847d12c2128c0138abf00e210dc29385290d3a03c409d86351ab9009e536800b8e261124015800b00720194029837b071e0e2c01388d916f623b404388df0b8a23942f68a9d166a12b43a78c290945014e389806500a6237c2f6800b0056031c01c8b4910c2112424880bb11ca023c6a788d911da08b43ac8771051e297c48c89e50c22184c456840b031621dc113810d095a06f425289c90f7e09b4573834e80a700e4389802b00ca18cc5a4886106b6002c224808111ca023c6a78a8311b214dc02984ad0982298c059879f0bd618143b38a970b760f2406840538e262d24430808111ca18cc22484a3094a25544e487bf15ce322434686910c5a1abc2f5825504d208b43bf8053069e1dc41cf858d044e08ec545859104410206389809080cb00e4005802b00ca02043898065071e00ac0058039004e23b41c5808706f6189404a84ad034e1e1c31c893f0fcd02564768b7b1a9e11242518d2f07921f9c31c878713121d8c6cd4081804e0e3c1c580870892020426280d31b4a30ac33d8a9e81030e3c22484a3094a020404a8d2b04fe202a013c713071e0e2c0438a830bc2009456083830892025c262845501ba28fc24f8abf004e04446498d2b078a35ec0d8819c81bb18cc22484ab01ba03846db8a5100d1037622484ab0c660ae4496881713b9025e31984a319f62afc6be833103e2024e17d825704e5021e5608449098612942518bc9012d019601c800b0056021c032808f86b6112404780c70126188466f8c95191e128a049c0c706b6112433b8093191e13040bf8c950ae6151c0278dce8127112425280810749023e31980dd0b4e151433b8a890ff624d2032c00b010e) (ReplayFast.packedGroup 6 0x116c331865f01fe07fc65d43539142226c2b0889f0bea0d6c44b836306a6224c6c8803a86d70d8c34f847f06d619021a9c89b06a631e21b5c89b0b6e0d621b1c47f12ba06a634f84cd08fe188c22d86630352197a1adc8a11136158444f85f51132164c26f866b0f56291c1ad86a109060d8659e8c1286b722444f1889b114217d40ba8c7886b322442f688990b8a066c4344357891e25721aac62f161905d610a889b11420d5444a8353112e0c4c3d58a47113205d44c9839303160d4c01f848f0b6e0f0c1b58073047d0d4e44d8353113e1a7c58743538d7a0d4a1aac89b001602f444f8353842a1582189c4df06250d3624584370a5d0d1612b827686832d2c0bb80a0867f0a5c429433985621a32199c06b0e390cbe23b832e853714d414d419b8a6a2d12080c44902010556224815481d3112c4cf40a1889603a2034c0a100d1027604e80688137026c03440e581ca01a2074c44d00d102360468068802b00540744013802603a20c0c19b03010a9e45c859b10d907be23b81ee84b3096415340fd880a0d4c1a880fd03f20162198c2fd00d61982162c0a7150232dc63d870c84bb12bc12e425b8e221c6437886d70d62012c49e84e1088e03520dcc449191e116c22f83f5071616320b6c0a7185d00262db8009058a02f40dc80b90016041c3fa8d4f16f6124424186490d5605b4256864d0f3a1e7c3cb8ab3148e2a843b38959142a238c12d88dc817302f405c416d8892116c22f838b07ea0e0c2c6808d179e01a411d803f02da07120dccb8f0372002c05e82c50d5628f455584490c4a18f40428151014213044b98068858b06e423f819d0cb212f432486470c4a2b041fa808d0662341c55582c5070e01a2198c659097a0fd408d819d08fe11245e782c309461494583424b96f2092c57e42c3957e106c01f8a52837306e432c819d15820b0c185c38b05e10b0e0dc847f017a178432c8025033a12f41fa893901fe2f3c161830b03ee28aa0dcc2d10016002405e8d4f09221fd40dc864f0f2e25646a78b7b020e0cc450a88dc8663193c3ce879f0f2e2acc5238aa10ece256450a88e304b72cfc534829b019106e605e80090173353c5bd88db017a002c474849119fa23842c989a5012e1eac3d487ad148e1d8c550829b01710026241800881a718a452280d2822f07e41ac8351022e2c2a09fc2d104e5037e44788dd096221ea069c54b0a9a01a205ec0bd03722b045d840bd8372130c6af80bd06621a7c453800b1162228c50a87ab1566034c224837b07ea037c19988a90b8a29a44558907070601a2069c4c30026096a05ec48317e6034c261844908b60fd45e783310d3e0ce407280e31abe037c09f8333050a221c16080bd10cd0ce606984c30892002c447848308b60fd406f80e506662374134887b0d8e17b41c188e3120e01a205ec0bd160d0cce1c885411945096e224800b01ca096c3aa8b2b164e14246318a248663130c0038663090e32844948d86865f14743a28a2c865b1a4c4b1421f993e1c342ef8b748343087c0d0432b997a22ba192cd4310c90c6e497892686330f3464e42498492187a188c4d10a410c1e45f843f11950c1629b8886824b1a2c092868885ef18c4123888885eb0a1c43942db917213b446242cf97d6230a160c315030d018620981cf0dea1c9403084f107c903de202804f01ed0afe09c848b0a610af62f78986857322045b184e30016223a15bc0a316a1095e12a825700d10ac627e82b0856b1a4c131cb6f04c61a2a159c42d02250ac627f800e854f096c03442a597fe193214dc5930bee32a4308427f850a2292137c6b506fa1b32136c253059909ae200846082070294081845e84d3120c2db8269111e19243508a1c84d316dc5c7869f156a28f424180f111c6188c312800d0cb6260c53e411d859a0b1c08e833284cf17d460e4263885a30ac089425d89be299207bc2c90efa03dc02c409f813e01a2125c2db1a2906060c088e0847b12bc5ff8b04846f14fc5d24235889a112c034862700570e3c015422f98e6332208ac1150a5108b605484cf08bd08a6226844b00d205dc5be42278bde21920c1c1fd0305089619282c684430c94007419988a2113c034406d8afa35b2035c06d02a2100c1fd84050442066417e806b04e10666036815108060662110c0a1089a118a035c16f00d2152c2258a8880d301a4035415196ae0bec0a8419995361782036c5af0c4a095c12a8629126a18ac1c18a9b033217940fe806c833318ac31483fb151101b62f2823b037a06641cf8a890b0a3544307800b07b901ae036806b001d085e4738861118e227445d84ed087e253a109c40308c507b6461859f10dd07ae34e8d8082b307b411e4155991e34ba09ec8b100162292080cc8f020103d6266866280e316d44cd400d983215d401a800d0c5e1a4c5588a3d0cc2198c01684050e1a1c7c22984590c5a013421d8c59077d013627b868b085a1a32006c00d0c4628f45f38623183200d44ae857512e2310418987ab148e2d842c9828f0099003660c827301520034038813d01e900362ba82730152056402b80a1183210ec4a5800d04e2341c0fe802d0cc2307c0aa881a81eb09cc0548159014203d44a5800c82b31c3402c86650806116a07ac0351a4a01cc2ba8c1907060e7422d870d04e2341c662802d069e0f0c40d8591085e)) (q (ReplayFast.packedGroup 6 0x1c2c32784ad097212dc697886502ce156c56b837b0e221c6423186e3186e012c04c80af05ae0224235810b01b5059e0f482a90f2904a645f85d3160a232c2ce833710961f8c628855306f62d24432870b0c9e12e40f482a903b1040669980c101ce1e34550878711ce2354447812902022da2094c8e90ba625ac447898911ce167442587e3032a059c09441d9896e1b3c0ec87150a1e33c20caca290ab619343278539097212dc1708b128253262447485d311ce16742a8884b1a362c0429b81288203069447485d312d6223c4c488e70b3a0cdc42587e30c9a0b8c58084b70a260762073c8e70b3a1c1c31c40c191d2171c38388d511ce23a407388cb160a1e7436187a10e9626f446e8101071e23e431c88e30b461d24041887b1982030402c8235054206543ff40c19196239c46a83ff117e23043838ce909ca146431c8393018216441de8195890a2192073c8dd02020e3c47488e70892065407384c10c9a116c3ce8473090a1b0c43282a911f20e1a0cac38f11d2239c1b0864d13361d242b9879d0f3e14cc1ba88e3148e2a841cd85990af2184c64781ab02f621ea073c38f11d2239c2f3864d06c2020c64a81f90f3a1e7c47183710a66291c55085990af2184c0c581ab01ce21ea080c8dd071e239c256819508921efc22d8361072e0e6c080837d0bce18a42a3854903fe07cc153808d05990e6e224845b08e61efc2b587490a66151c2a488e3011a23e41f184a88203015c46e838f095a0654224845b090a0d843df8d3307f60ffc548810109460e6c5e7842915da2eda1cbc8dd071e12b40ca844908b6121443288e70bda0aa41cb439b97a6044c251439790ca0e1e1508cc086fb15ac64a85e686eb15141b843618b4e0122185c0a90a810c1e1cd8b9d06fd0b6e29b86d30d9e1bd435c835f13de17042f981ce859f027423042a78142115c55b808d16560f6a13bc107059e0b6c276820f119106b60d6801884d3029c60c830b08c107c60aa80a7136630620d6cc210f39037e1b0861681bb0a9c12040b38166223c06f879701ba21ec10a88dd0012091c29b83070ef10376059888f01be1e745598bcd042a2372059c0df0f3e2a843ce8ab303de02cc43d821511ba167c13b88e9160206b454540b3947a037c3cf87670f3a291c55987e3103207bc310863111c622fc29e89e510f609a406e88e91a9e237400489331a7625fc2c988cb181e0f3c0f0814504a202ca06fc1ef06ea11fc10a88dd0a6e0df447485e101be0e7431888e30b2607c443d839713f624e43ac835913120c1c5808d8d02ba1b7c0ba41f186ea06d41ba847f01be0e74311822d042a0df447488dd0b8a36e432689ad030a12b4168805903e2117c555838700d10e761ba847f17fa28f41cbc37d11d222c410a89ad05ba23742e2864d01de14dc1ba850d10961f8c40c81ef10f634e42cf87730ee22acc3b18b0107e624cc0af86cb0e820f3c24a86b104a21b5206fc21506fa17841ba847f111e23a42b388b10d4a19241ac8247060e16dc06f437d842a0dd41be8c3100cb133434f81a903e22aec032437d86ea0df4070c4cd0d3e07c407a80e1080629f21becc3106eb085413b88e90b8e235442587e303de237400c89ed119612b425c84b70892002443d859f0906116c1bd8b310e9e26243b08771126624dc5f18a8b0c220f24369804b08621bd439383d1000624f41558c5e84ef2ad413b826910f509de47180bd060e069443d8ccf1b1a00d40ba4267872611c20f7cab50bde0dc40f7862f04ee190c13341ef8bde0dc413b85ed10820dd42f783710d7a24ac005837d118a0e5c42f81ef11710e5e2f783710c5e09dc4da437d925612bc2f688c486f31b043a343778a96153403443758bda22aa08bc70d009e045a067c487019e05b21b8c5ed11c50ce62af846084ef16ac2f785b70bda238c5438dc884cf17b4470421b84ce086c25284a9084a003a133c0e3123d082e2f789ee83ef18cc34e8d81067106ce13a81b304f10766308861903ca082c35b413d89ba138c09e41bd89d613bc36d413f84ce29244c940d1827e1eac06888a2827f002c2ae88b081a3002c4588703027e03445a48c8f10aa02c40c48a3d0b6e05e40c28dc1112207dc5818bbc827f002c45881bd095a116425e84c3114e22bc271838304ae15743d4896b027e19420dec4490ef609dc3818449001622c442a80b10716120c1c1805908be095c03481d902e622445de8271180a06240c581f7004a06f213bc449015213145d741d98716094c1788c1915560622068c44901a102ae12c80aa836718a40d9825682a71c34181815282ff15240ec415389ae1c342a0817f02a609dc3148257071215c20a9c70d02fe135c2a084590ae2054c0ec436f841e289a1b5c43f16710b5616882d5058e05d21b1c5d308310d863d28c1c86b71c442ab4359804a19621a9c2b119090c4e6398ac48287093c0a141f18c4618220f7c43f03dd05d655a821502e907662a3806882eb07640ba862f147907660ec835911350766434817500c60a4c42941759136158444f8175017a22520bac89b0ac2227c45085f51132164c1a9847303e2225c26f81750cd61a843d58a4706c105d6450889b0ac2227c1a9847303e2225c2fa88990b260c4c3d68aa106b605d40ec435b912e214c23b889283b317140ec41f1899a1a7c1b5862303e2) (ReplayFast.packedGroup 6 0x38c003814d03fe07f40f982c70186069c0748939011a148c0ad40c38cb200240d08d2707060392003c0850cb212f41fa847f033a0d6449c800701e6188c074822f0ada0232003c631010a12f4003862f01660024195851f18820dbc0618c5a81a302e40684135852603ee43a820f10e5030e24181b900ae188c22d845f07ea0e0c560808d05e2074c0b980c28173229c09e88a2810b18c407880b90c5e02cc31880bd01e21fd408384e3134a1ea44b587ab156617846a7800903de120c0dc805716f61894311808518b634741258a650c9e0bac256845b08be086c1bd8025070602340e9864905aa0d0c100815d0ab20bd2042c62f016618c405e80f1020e138c6a784830372015c312862303e20c94147832b05f629940428271095a05cc22d838300d100360068483060629f43868982801b120c00640c38c5e1894310811d1a8a2bba05dc24d113902de12b809b04e501f6108815880f70fb401e4079890a01260248c18805f0a54017403384ae18ac2428032805f1214017804984ae18ac019c0a7151d00be0498485014e275460c886d13b609d443482d103f60bec43c824d02aa0e2c437846108ca10fc05084ad02ee194458f8872805300bc0148ab5101900a601487fc805f204405b828b05220a543f987f901261fba014c029005e2064019862f0b3628f43f74033805216644084031970e05ec386402f8092200421f8031005e00cc276807b08e100a60248801087e00c401780330052204403c84710e661d74413407989da137405986bd100900a60248801087e00a42ba802f006601f4239847508f220143f580bb0eb21d7c4c486dd08e2136c276881900f2202429a80fb0b2a0dec061881512d6193c39a82d104c2091460c87f281871a54266852b08b611940618ace81f7170c2e389ab102901e623980290aa20e3c03c80df18d902ee2398029006200cc4cb857b101214cc1c7807918d901f60248801087e00bc019891308d90126024881100fa201423a800b103200cc01784e308de00c403d40b7852e1faa03ec049102201f440a80bb05221fe203ec00b1032083c05b8808800f11fc34f800680f71ccc3ae857e8093002c40c80bd042a20541078808805300cc018859101f620244cb875f0dba0124408802f0052201435e8819041e205405e807c805300cc018859101f620244cb875d0f5a1d7c36e807b0fe614d42ba802f026a2f2c238847709ba1fac0148800826b10fc400800b12fa206207dc0490b62204203dc049102216dc03d407d900210fc276847080f70a1c3f740498b2215d4018802f006618dc0248801087e01f43f9819508e611d423c88050fd601ec40489970ebe1b7423884ed103218dc2ba85b9053a1fe434e82a680f701f403d87f280fb06542ba863708e611d423c88050fd601f42dc8099814e16840b3803f026a095c07d80ca80fb11e43f58475100a11cc2da838f00fa02620cac5750c6e0124400843f0b2200c401780330a7a2ab203dc5b500f5037e2a48547059d02660538461013211943158571007231ca03ec07b0fe605dc05380a108c101ee14f87ee80f3189c404856f0142188c239880902ee05c43f987ef053e2714408405f849e315202ec5ff13b20d945e1405b85722212023c06f023901161a481c3038a065c6454043808a010c023805b00ba017c0d189f500f6211c0ec8833035e01e405b833880f3068c0ec81af01be20bc02d805d008a017c021804713ea01e403e8837032a11dc4c641d981be20bc03c807d087e0cbc0ec88430d7a079c42540df903a076442180df1042079c1aa884a83cf0764421807b108e016c02e804500be010c02381a303ee27d203dc1d9108601ec05e883280f7076442180df104201ec196884a80f70764421805b00ba011402f8043008e068c4fa80df104201ec2c88593090620ec63e8b2c80f720bc02d805d008a017c0218047034627d403d807d03cd0cbe41b8195065d0ce610786d8834707640d142e182a6118c1c8838914fa0d1216bc23511e10b362da817d04e218a4154c9d704ad0a9e01f813915ca30f40918121062608ec56d40f785da189441680f70cc1065626e84e3035d059e0ca816683b30a2c14b8291104a207441580df012620820cac79902de02820b3c0a70f3205e466140df832a07bc0ec884701be212c349805b00ba011402f8043008e059c4fa859b0d921dcc5238b9114961b6206fc0df106e016c02e804500be010c023816713ea0764423859b0bea1b243b78959054e20ec2418bf11066137c4d242a780b60174022805f0086011c0b389f50bea166c3648773148e292a06fc489105e1af442581d9108e1a7c0b380071066016c02e804500be010c02389f50bea166c03d807d01bd076602d805d008a017c021804702ce27d42cd882f03b21af40fb884a83b3016c02e804500be010c02389f5106e07640d781f7841e085441d41d980f601e403e84af09ba171c28d4167832a1e240b341a3956a210a0cac2951085059e149881c82531514093410b88fa188c4c2410380b231cc4c141018e9e1e5c53b40e788c2040c0d140db8c661a740fb80af0c0a1322057c68b0d120ca415840998c4e0ce2044c8e90182174c46a8d3301ce1e1c4b58b05119611243c289b90f1a2a844c4879111ce167442587e31032040412f8707117e04a430d861d0a76)))) (q (q (ReplayFast.packedGroup 6 0x6a61c783c3078e107462c8acf18d906660038262831b021469d4137800e120c4db8033026d04963498b9081c7001c35e82b50d26038c51d8124806316d426b85410061060612a854d0c590536034845e81df0bf461340e3800e044c0078d8f16dd032e0538485007e34bc64680ca8187152c54440918b3e1f3203dc0a702fa06ca032c627195e028202ec17d0b6a2e1a01ec9510cc2135429040018b32000429e85f5082e19ac3d587a9148e1d8c2bb8411077500062cc85f500ba00f44d280010eca1d9c3b186c30f3e1dc431c864d0c22144403d40018b320194048810f01c61c9c09e85f5077634ec000879d148e09ec4ff40018c9e193407781e307ce124c061800107a100f62cc87ab0f521eb4361896b0ec62a8431c864d077618441f3851300790176048859900ca17d4394872b00ba03cc37f866b154a2dc418b87a9035625ac3b182330c9e078c69d40918b32019429e85f50cda0ed44ec8bc30f561ea43d683e70822291c361896b0ec62a844ff86390c9e34ec30986110a26078c19d81ab0121017629e871b01e6043c27a89d900ba0e62032c53d0bea05343d68a57041208340328a8a829b17d4550875d0c26081c4ff4149846a2daa09fc16f0dbd04ee5078d6c81ef0ba41a740f1890a1192076c19901ca12a2073c0bb0ef103862e885cf011902c646888bb1b76137400588c680cb2bec3b8405f82ee1b7a006c697064e03da003c00d01c218c402f88d30292001c31780b3027e22bc4e187ab01620192070c13f00be038445380b10ed5038609f80e1016221fc123814c81c3052431780b313861ea44b580b101c212bc48b813a81c302c400380e0816302c4243800d00be001c312862301cd02c602f862f027e003437e8149000e2304059863101e203b4058828f115606f443f40f180be18bc09f800d0dfa052400380b310b2215442d89c3095e1ea44b580f113da2172058c1490c5e001c02f813f01da097c46080b301e202c425789ea81db0a3c45240b18162229c2e588cc816310fc058828f08ee13943e389bd01d9052609f88a30576003445e862f000e04fc451805f031a230405989c10f5225ac48b88810c4a188c05f8bb901cf306405380e70ef504fe003800d00be04fc0c688bd0d8218bc0598007027e017c31888b91182271a09fc05f001a0524469813f04be18bc003863103021eac032c0f100c9052609f81a9029106f61238af2829318bc059805f0c62233c0a484af000e230407888d70ba6269a0d4c62f0166001c02f8149087e091c460894c827f04fc0a4c00d000e232431888c50c5e02cc1078215118504fe006805f0c5e02cc318843f027604fc5ea81491756052c0de85f5090e217a0a4c05f0c5e001c46080b30c62189439789bd0e1e1eac6d5814905ce1eea09fc05f001a18bc00388c1016619ac3d589bd027e234c0a58863091e06a209fc62f000e0034059805f118219ac3d589bd0c6204fc23981bd0296074610a87f4837b003431780b30c6206a40788ccc835318943118c2313aa029c135893e827f18bc00380b300be230433587ab137a10fc3128623027e3064053848703a21dea09fc62f000e017c4608a2d016618c410a8ccc827718bc0068631012f085462d400d8c5e001c02f88c1016618c4006861d048e09340ba803505ee22044428bbb110619ac3d589bd148e052c428848f012e1a8463586490b2234fa04bc00d049a05d401a82470c5e001c02f88c105ee221444080b30c622eec33587ab137a2e5c2db88830296214401f848f0c4603c4519888700de04fc0c5823e801b025c31881a90276003441f413b8c4a188c09d400d80be189431180f1001904ee2418137027506a604b814d8c5e001c02f88c1016618c42ae87ab029a1ea436a81bd0c6206a20dec63101e20cd20d4c28516ca22aa0a6c1f1144610fc13f40978c5e001c02f88c1016618c435081d3037a06a40f381ef0cea1eac3d48ab3148e1d8c0ec87cb116622e445b89e1046e111c57c809713a205341ad41d983de186c0ec843f118a164c2e28b3113de180406441f1910210fc44141e78d4206a465a41d991ae35d424389e50c9216dc43941bd83a607bc0de41d38d4218bc059830d063a03dc0ba41bd8c5e001c02f88c101662d9c3188b7b0d4206a60d481b589aa1c3429085df0cc106a666d865e81db1cec3ce87ab0932125c59480ec8263053404640e1850a220a032c8e111b62324446853506d5017e31780b30c62017c0788065065603841428c5a81c3017c31780650c6202cc078832b0c4604c43bd80e08263017c31780650c6202cc078832b01c2132c23f86250c4609a449f40e1851e0c92032c0f101c2019202fc6310c5e02cc00381a901e209dc5bd81ef08fe1a9432485910c4a26943d587a91566291c0da86a901f627ec46b8be9121a316a014c02900bd010e02181308373010c01482da835f00a402181bc834f00a4021825a8347010c014831880c300a402180608343010c014826e81db010c076419d80861e520cac029141505ee02182e482e700a45ac415980521aea002c0290009055601480431735053601486b0827b00a4021890281e7010c01486d681c700a402186be81b3010c369404b8086012a061c0430d99023602186ca810b00a402180d8800f18c431786250c46188404284bd033a196423f83f51582) (q (ReplayFast.packedGroup 6 0x331c11e84af03e21e7c3cb8771079a0f3c54e824f0ece13cc38485d70259040606b802b033621b43de80bd006a020c433843f048e07c2015c0d7156a07bc2e28101119e061c015818d10ea319c36387711112331c0d84187956a035c0038315051e061c0d5885e8203035c55a85c50a6e154419b80070d7a11fc0fa8c3103f602cc4e58c5b12b2094c3e9810081af0cdc55a8637036a05cc0de80d711ad06f631b81b502e6002c04186bd037a07b410a81c283d7120c2d881a88387001c2e388cd198e1d644f2848312ca21ca0dec0350d26087c5ef41b5866e06d455a8007042a28f469841b5890616440f941ad83de07b42e38ab5035a02ca0d8c03503d906b612e87f483572c3443a41a382ea22720bbc17f025505ce05988e682630f3c1e5813082e31bc439081cf14e616fa0b2c5f3045504ae23182e1072215a464b404382e6010c28e41198d2e06d407fc69719b903e61738da081c7028466c80e2801f10b400740ed88721482065c323044102be319869d03d612ec0578605001d030605381670c56330c17c8ce2815702844b980e28107068c4638083052a21ba041c0830346231c1488297114a024c42c40a9812612140e180ca8107020c441409f890204e401f85af014a075408c80588107068c14588c68057238c00588c4802302a4015838f1536169c2a2816518da12142418ce70106266c2e18551153205245e780f90022027c12c80ab19be049c0d580c101da0b241688aff02e103b62d3854502ca31b4241838f01522a6c041899b153205240158011013e049c07c8cdf01da154467380ab018212145e781ab0b860c3433787a912d63594326802716b9004607c85a70a8a05946368485071e02a454d899b01062a640a48bcf0056277c1cf8a89106204ac0d680ff03622b3421382cb0022088a07cc0f9061a02a41c78a9b0056169c2a2899b01062a640a48a8502ca31b42428bcf19ce170c3168633176606b404f805919be049c54881ab02ee1e9c6b241ad8152169c1c789df073e04ac0d8858881f302a41c78a9b0056169c2a2899b01062a640a48a8501f105c601388e481f3169c2a2816518da12141c780a91536266c0418a9902922f3c24184730c5a18cc07c805919be2a440b840f98152169c2a2899b071e020c54c814900560594636848319ce277c60a80ff013e03e4331812b0d5a06dc1a741778f2e256433787a282e3009c10b40ff81fe013c0a440a98b4e15140b28c6d0906266c0b88541071e020c386846301522e820b8c17702e104ae0b28ce7071e169c2a2899b02562a2420d8b3682ef169c1c789df02ee0594041854513362a6460a846319be2a2403441718b4e15140b28c6d090a0e3c041899b173e2a6460a81bc82cb08d42d38229156a2e82015c549005505360b885a917090456091811481c702840a6407b8a8a0ccc03d8cb8809b0134071412f90de002c43d412582fa0aa463f40d79156035c42f81250d7a233c00588c511c212bc35e88cf11c204bc23b88b8825f1af4467812f06f202e428c40e983f6229c07488b10016068c10a88a9035a05940c6886a83f70a1435e80b301d3192c10a832a81cb11fc00384bd0cb211241fa80e9104603920d6c8a9035a22aa0fcc28701f507de1668a9b071a0bea0fac1ed0d3e001c4bb41ed890607b40f9c0070c8d07c62c985350e6a1b4448d861f08ce1d643b8876709e60d743708af90536023c09641ed8b2216c46a785ab11c2236c29a85b710f227943ac89890aaa07bc5238773177d074612a8946817302e4059821503a102e654380b883a333bc1078ab5173106ce379813c817307440c681e3034602e40f785c703662dfc56a85370ee225ac3b18a370c9906ce05c818d03c6001c0d981d917de32b20d9c00717de074445a818d03c602e415181b283a30744325800b0d55079e07980e083c721c40ec886c83a307445c741d989c61374059800b034507460e881d90166138c32582150b56041a0ecc0b903a2002c0d184dd0b6e2d320e8c0b90c9616ac0e885ab0b22001c26d86890bd6171c2db8111919e21c43ab8780814b029408841d385fa01ac33240df8c4e037a0b6c6371486074c23a86370fce11cc0ec8871007e024c0b680ca83b3069431b87e7005e022a0e9c6370fce11cc47e828b0fc2308c0178c99038700fc0b6c2b702d900160028718825b17b41dd8d3b0baa184c0d38556823307040fa81c28227107c09681190225068e10a88c3034621bc0e988a503de07642e282310c261dcc52389e5118a0a8c3c4885883a7074c55886371579076610a81a303d9074e05982151186074c464820f156a23120e9c0070c6e074c3508abd0c89074e0d180b310de229410a82c11185068e0038637157a25920c6c007147903f60038b0c81b731c433640d7800e2fba06ac25312cd021634b86610cc6021426b8540810b1a5c07e818d01b618cc3318661080a2f5c2f281dd03f22ed4159868b064e227405d869701b6002c46388bb087e02c446884ad0b86021416288610fce2812042c7db1116092436886e10ece125c06a8085093216f406b85f303450636319898f09921a3207ec6970cc619842e180fd18ae0c9c05d889d11be17b429e800b118e12b43ed80b1117610fc36886d50ece1cec0c640fd8d2e03f20dec81f08c506ce42c84dd10b506ae26d84a71181) (ReplayFast.packedGroup 6 0x1d8c5508a0306d224dc30980c90aae07340d340ff801a223c4e68188806f00fc59089cf029a00dc1cf813a81f70a2c0068b468197032c1a840df847607fc67c40cf806204ba03bc6a30dde14c202ec08105160a5c0c680a90afa217201cc59b0b320392018c011001200e401885b5071e017447b823503b603a403b800701fe033c444888f00b6072a067c0e9140e0a84432885f10b6138c0e54077801216d41c7805d11ee040202ec039006208d40048177004d00e60048039004f009c08040398b6a08d41c7805d11ee18a40bf846300723202004c5b5002200fc004407185da1a8c330401d8526018a007c00f003a170c2e380b9099a076c32f86270d4601c4068401d8b8601dc01a801d02e6171c05c811901a20e3c03880cf090a037a038c0710385033e1478062803b00740f540918136018a03fc549158501be106809080bf151c1c4856a803b01bc03b803501ba170c00e82ed0cca06cc26f8011134a1eac523803100922794072401d80ee00d403f801d00de170c02f81ab0cca0bf429080fb0512025a02fc05f01ba137c4a680b7887e02ca00ec1a300ee00d40a9866900620072037c0770b8e02e401a866900de068c067821e80df02e401a806f02a6025c01889f680df02e433485c300dd01fe008804880df033c32f405f8b8e017c0688077006a02e4037824501760bcc03f81c280bf02ec0f1824500ee00d42e18247012e1b7c173805f17f202dc02a81eb1622199402381ad00a507ae2e380b883c7018c03b80350176091c04b8aed01370a4c07240778aa2003a037c247012d004e00a80130135014e03b826c808f01bc0298046835b00540d641d98cc2197c0d68520823f02ec5b94083836a248c04140fb80c600b62428982801f171401a400d800e00b407d8097001a23e4444863900220632006c78712d600b4026800d001d00b604b802d0562009c08f8097005a0ac409780270d3a076411d8312823f0d34605402d825e1a7419481e2801f22340168a62801b04640f58697048a07b452a800d18860bb4164868b0d1a087408f800e83db0c9c52a811903d71e1c02683050e6a10fc44041e38472076661d802683ab0a440e1c28d01c9069e10281a680f716a403d4117899a045a095c341025500062e3800081330264054403d8d2e00f2009c491002500562488014837b12441ef40838952020a0dac4a3010506ce261808283630f5c04141ad898e020a0d5c4490105069e0ef81a68343121415341178cae045a081c47d020504ae0a9812a8133122c04c419d86ba0c1a023c225008d008601081a0803f007c0ce40a5890a02920d4c6970589066623e81d4831f16d4597418d9222025a0c4ccab0165061e4ce803482eb35240b9415791ea025a09dc385180d04de2f78049006a37544bd41358276031a003c0071ab904be0038ba08103001c04040b1800e02c2042c0070109039e00380e68113001c04440bb800e02ea096c00717ad04460038156820f001c6b74101800e362a07ec0071a0503ee00387e081d3001c3f340e5800e21da06ec00711a1035e00387da81a3001c45640cf800e1ab205ec0070d4d02e600388e48167001c45d4097800e222a031c00710c1012600388de806b001c46c4033800e23b2016c88d095e2212015c43f155d00960038d368037001c45d889d140a2182005c00711ca326c46c4009890a06a2003c007156a0024241800b042a041a005c025001500262418ab10015001e0048ab50906002c00389c5156219144ae86a50fe900260ec800b001205d400d806301660c7433787a912d6002c00389b506ae07b424380630a1a00243c485b717de348402484e905a2254c041401b8016001c0c6848312ba120c005802d156a07ac55881ed016604d4192400b80660c6c07e802b00360044004800b010600cc52a803510fe228c43582191151006e00d80330531006e0198575003607b45cb803501d1006e2ba801a806b00cc4fe402b801205d4015801d006700d409b8032809b002c0414035800e28f40c44033814e121c00389b50056033c00480330772306413a830908c900ae0c681f50c961af40598215156a0cac14680fa8037002400386930099002610a803503da2ad400d802b020202cc004818d03f100d6015818d003600241238ab5000e02f43508c610a1607bc04180b311820c3433a87ab148e037421f8289136e332a015c18d001200ac5ca4025800e257200dc009156a001c0fa8c3503f50026012800903ea00ac00d847f0c961af40598ab5000e2cb419540258056006c0048ab51156228c35e80b310d6063c012808309da31bc2cb82151151009600481f50056006c32586bd01662ad4072832a803700240038c34801300ac55a8007001222ac43f88a7006a07b42e38a3d01a22d8406b8082801307bc00381010166002405e8035010622044428c1d06ae1eac00d88508013040404b86df004a05f40d680090105009600384830c8e2ad40f680b9020216440f780b3134a1eac52382410f02120c3d68aa1137a275401682150b8e06b42f083250c22020c012847715d22d5204bcab5012d040655a869b064e066206bccc70eb100ae0c6802a812306cc0e7402b8056035c08085c50121040635e81f5041e02ca048cab501ae02440f781110056035c29b819b03c621b43de810103da083c097843f0032))) (q (q (ReplayFast.packedGroup 6 0x2c4059805b025a00b40b9804d010a10fc29082ed001a03a400d402d802a00d4056800f025a16bc06e80b300b628543d58ab3137a00b401f800d090a02945ed805906f608ec57a8558805b0374059805b00c6052c0d9802c80af0274266843f09da20b402b4015802a01b6000806b80b6251454081a9022d017639f8c19029e060a00ac00100b601b401d801516a5014e0a9805b05fa01ac3324015802a016c00082fd0599005600a803b8186016a00acb53013e05b402d8015007606cc02987ab0d8600040e9813480a7027c4d28bad1b6900ee00a803a808f017431c4015813e016c1768001030a1b7c09f8253006e276c386807500a6011c0348b5703a6005401985ef15e206d2061c02f000102b6000805b0d460cc2036c02f06d900ee01d816b00d9027e000805b099a03ba01dc8a1112636442f7803a813b016c35184cd105a06ac0ec84d301ea07fc53585210106084a04bcaeb0b790246606804880ff14dc2e681630aa901de088866c80df269452b85ef081a043c037407594d603f202dc05b000101be037893680e315542a981690dd61c5c2ab8497088e11140ac406b861604aa030c0ab00b1017e053838b01e1016e012809903aa022c068402d80020bf4016866480af047c0d1405584be0002006c00d09aa015c00882fd014e074c40340458706030a021c257196201a201ecc190c5636fa01bc62b19620282016c06b005a039431586250526060403181830e7d00b60358c190121009e18f86030326036a003c54d14fd0006000802d02e6009c0978007006200dc34e81a0806f00040168173001a02e404b8247030e174c02680b901ba12bc096802a805b000400680b9012e091c06b8027025e001c334800f0bde033c0c38107025a02cc01680dd142203243d4402d890a02942d7803f02720114572400d800e010c01685210cca0004003812f004e010c00680dd007a05d40d984df019e02cc21f805e805b015c02a812f00b616bc094802700021354097802d000e010c00680b1006e1a5c0ba805f8002037a02dc007000204bc0138043001a02c400084d5000e00dc34b8175004e012404b8247129a00b621e802c806f1354021865e801b1a8c02f831101da0afa000c28b00c221f4097800100b60b440138007007e16bc086800d110a04e4572803700e2046c51a82cb00ea07040cb81d6801b00041458881001a223c15c84750022061c5a3895b0af901c601f848b069500de09c848b006d0186145800d111e0c740308b470cd901863d58703004e0a2c03088850902001c09c824d025e0034447831d000200fc5728c3d015a048c141818b013d018614580010a1a01843d586c3002206340b6863880c30a2c07f405f8d4633e4333823b0ddd0006145800d111e2eec0ab88890002017c03b888c80bf1e343c2875d12b2265413d866c80b703ec02d4045987a048c090819900b206840228a3480b70a2c0218027025e001c038859100b60634240813900be01fc06680a1013a223407b845e80b701c42c8812f0516010c0138061111a016c4b58651095a2b1c02f807f013a052202dc28b001a223c3d4805b0cd5018603885910202135c03041018b22010c003866506020182038c113000e04043c289590f0e25ac145800d111e010c487887d00e235da089c1010f0a2564145800d111e010c0038885121e21f4089888d05da199462e81b282270a2c080878512b2003444788850f0e25ac3e0864f0ca219b4335877509720c7c27381e6820318e40b68077025e0a2c446863908e6009c003813901ee00fc57282d7030e174c56c8c3d085e045207bc00d111e31cc11d84ad18e627a4533887d061a03da066c6a3099a197a03bc12f004e001c31c816d0d460682030c28b004e04bc0038157031a15140c781268087010c013402b805602ca021c061009a010c067812d0bc2001c0978077012e091c05980b1087e1cd439780cd0d2e00fc24280850a420bfc027833d068e0ffc4cc802d188a188c1b985af16821a32066c04d087e00fc2428085139e148405683ff04ce2662030c12f019e001c0308077891604e403b85e080c305d40218097019e061c2e1812f000e178406685ef15a604b403080b7087a00fc2e18485036600b422d805906f608ec0fe8b31038a06ec3a785af0316250c4c9804880c3091c39a87790da2119c3b887a90e9e1d9c30989a5121e155430585bd041608240b08060819b04bc06780430bc2164406680cf016205d406fc097048e0d9c0968734819b02cc01f843d087e06cc242845b02260b0c0da40c9931225ac39a82810c9e176417184410096099438c80bf86fe1562021c0bf019e061c2e18007066e04bc145800d031a223c3e080c9111a316c44080cd110a05b402d857d0e16274c3c387850f1e12e425b827d063e0c844c4896b13721d2c021846b0c9e07a430d8914819b00fc09c848b15ca30f4066812301be013c51a86e481bf16bc2958529008a10e451a85e88193033c145818d025e00340038b47060a03244428139091601de35180df0bca0ffc03b40c98516003444787c1019e061c2e1850d01920aac080805b134904063d587a90f5a2acc38787631542280c48a820b126e184c30885d506be07942ab8205028a10c438881a702e103263e08a5510fa0c745d682bd1ad61eac3d487ad086210cc55986d50e1e) (ReplayFast.packedGroup 6 0x400e80150046000c0138009002603442f985f10bd600d41b189ed135a068c25684b505a20b74035805d001a153407981051b9601cc1d089f90b1e2ea403c402d8002003c00a802d004602cc21f85f30be204b401a80dd01622c542578cc7047a1e5c54e872f0796155c384819d0e2226a4238810901e5004e0008003001204b40578012804f000c319800880470134001c009002200040078015003a000c0b985ef006a04b401380d1022201dc1da80231ad5009e0008015001e00bc0d1803502e617bc001825d01ba11f402a80e50102009c3ce879f0f2e2acc550876712b201fc580815f00dd009e00a801d0002003c01781a302e617bc001825d01ba11f402a8081066e04b401a89ed135a12d42598093016607a451787dc800700240088001002a007400781730bde00d4096802f034601ac01380d1022201dc1da8d6b0f561ea41f38ab312d61d8c4c889ad126e0b4416f81c701b2012c08e86f50e32080c0e78003028a02fa013c009000200bc0d1808b004e018a017c015003a003c000812d006a05cc2f78bad063a1ea415683b51ad625ac3b183e7135a176c49b82d9011a07340ca80b2805b15d4004c001005a00c401780e500120092017c0150002171c018809101a100b600a8001006200cc03580350ba6034402485ed0336039401680a5004900161288004805b0054000802d009a02cc21f803101a20374058802f095e031403140338002005400e802d009a00d42e980330062034402481a301760d8c169830f0486014c3ce879f0f2e067c5598a4715421c144a0829b055e05140aa40318002012401d8043002a00042e3804d0062039401c80b70089010e00a80010092171c01d804d006602cc21f804500860392022c0010bda14f43ec89fb01761d6419380a70ec60252021c0010076012429e80130d3a0694021804500d601441d48352808b000400a803b009a02cc21f8033006a01242f6853d0b8e068c05d80e70daa025c5c587970eca07340e4806107760f2c00f4013800202cc01a804d01ba004c00c806d00c5004e00a8001016600d42e9804d01ba12bc00c802b00c6004c05d40438c4a042c04e4019802a006458b814a80770004016804f00c60a4c01880e4801f000400740298002005409681a3017630944d740278086026a011c7ab0f5212d424a86d512d6050c12889910261007600080d6802b009c000c0c1002a0074011803b000232e200ac071002a00742c8802300d6014404c80b500f6027404180b90142028c081806900520e7c022838107a606dc065401d80e200740198015802a01c400ec023007601f45a940158076005400e405580d602d404e84cb01550006028806b0002028c0334015818200ec012802300d6014404c80830002040c02a85c7004601ac0b686390f0e25ac02b801480ab00ec5a980550076008c0128043835601ac028809d0172010c0d8804480ab0154060c03b16a5015602a8071807632e202ac5c70076008c03580b5013a01ec0ae8b7b1ada28a42aa84730d8a02ac3cf8730806f01540384001806e0002021c043000102f63968000815702ac00040b981f2000205ac13f000102b61bb80008153060400040a781aa0002052c167000101a603480008147034c000409f845a000204ec151000102660c28000803f015400f409380aa05ea045c9d5000102266b88000810b3294000408396ae000203ecaed000101ee36f800080f309c4000407580aa05a2035c25300010196177800080a30b9c000404782f2000201fc16f0001004e00082e7009a25a419380d500a201f413c834f014604cc009402380460094011803d011500be0548000804700bc0188023008e01b46b680af007d011e0d2803300da031c00e833f1ada14d401f80550ba6008c0268297049a215c21f877917162abc3cb84ad096a12cc05a805d0282007a01fc01d00460134035816d095e1c2a011c0230116008c012803d81320002011c023005f030c5a940238002008c017801d007a01ec6b685d3008e1e5c4ac803e808f0004326864f095a0b44555805c807f008c017836d067e0c7414b82270cd900f6011802f006200f2017c0c10001008e000802303ee0004017816d007e011c3c28959134a00fc0328db4804700fc036801d00d600f4000817d0b6a0b3409282fb0c4e33941c685ef0046170c1fd840504ba020a01ec2970079019614b8064803b0a5c00e406d81260002035c29710b5018625a806080bf0004639805f00b10196432885b139a215a027c001071e029c24289bf08ca0284032804f03a1018616c8652804700040be802280bb000423e80e280b700040bc816f18e6018202bcbe90001014e29a8c2506c50036070808d09661932005c00d001500fe0068088807b0034192402d801a041a014c00d0179009e00680b8803b0034431401b801a178200ac00d11b62c14466400d80b6006c006800105fa005407284cd007a007200dc00100a60004035805b05fa003400d81b3002a199402e8063001a026a00dc01501ba016c00082fd02e6137c4d280790f56018c4de814b016500360188015001a01b40b9400d802a003402485ed001e00cc01a80b301ae069402d8337003603740588a15154a009c5b881370f5606440ef8a4704660e5437b86fb032a00a44a6401b802a17b429a805b0d46015a006c015015a)) (q (ReplayFast.packedGroup 4 0x8c0008005016610fc01a8081007a018c00c80dd015e0344014806b0b22001c00d805d002e153400580a8800b00040078023002a02cc21f8007025a00d400980d1000a025c36a8aaf171607843b984b509660514632801e800b000400a801d001e008c00980d10166001c0968035049e0014531879d0f3e1e5c5598aa10e122c04632808f02ca00dc03a86e9035d00160138009004600040178005002601ac003801b095a017400b854d0152003407285af0017065c01f808702b6162c69381bd038e010400581bf05a20eb40428058801b00040118015001e007425984b504a2093c00980d10556001c01a8ad504621dcc3b88a6f15661d8c16e81b916610016000800f002a008c00e80b3087e04b401a80dd016212bc11e8a9d00560f3c2ab824f0009001e01380230006000400485eb006a004c068800d0b22020400380a1016600f421f806300520064035806701ba02b423e805d013e132c02d8088801b008c00a80010012009c00985eb025a00d4059843f005a00343ce879f15661b543b38b01048a05740a3802f05560944012802103ba058c63980e500ba16bc003402581d6009405e806500bd0086000801d002a003c0118035166210fc2f985f1025a04c401081b9027a0fcc27782a4805f000401180b3087e004c01480d0801b) (ReplayFast.packedGroup 1 0x48011004600040048003000a0204059843f006a00f4031801901ba02bc068802900d6001c63984cb008e0224056845300cd001e00180270012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476676 : (runProg 6 (evenMask 217) (s2476676,get4 s2476676 0) p2476676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h53 h56 h58 h59 h61 h64 h91 h100 h106 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476676 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3961,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1105,(R u70 Z1949 70),Z2823⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4053 u107 107),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1333 27),(R u106 Z2262 106),Z3247⟩,⟨(R u70 Z677 70),Z1523,Z2422,Z3566⟩,⟨Z892,(R u100 Z1720 100),Z2621,Z3840⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3981,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),(R u71 Z1994 71),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z457 106),Z4089,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u28 Z1391 28),Z2317,Z3303⟩,⟨(R u71 Z729 71),(R u27 Z1553 27),Z2467,Z3661⟩,⟨(R Z949 u91 91),(R u100 Z1778 100),Z2662,Z3878⟩⟩,⟨⟨⟨Z188,Z4004,Z188,Z188⟩,(R Z1214 u120 120),(R u57 Z2078 57),(R Z3099 u122 122)⟩,⟨⟨(R u28 Z533 28),Z4132,(R u28 Z533 28),(R u28 Z533 28)⟩,Z1466,(R u106 Z2360 106),Z3331⟩,⟨Z792,Z1621,(R u57 Z2503 57),Z3746⟩,⟨(R Z1001 u92 92),(R u100 Z1848 100),(R (R u53 Z2725 53) u61 61),Z3907⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4029,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1270 28),(R (R u106 Z2167 106) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,Z1499,Z2386,Z3410⟩,⟨Z854,(R u1 Z1649 1),Z2571,Z3801⟩,⟨(R u6 Z1063 6),Z1905,(R (R Z2800 u117 117) u120 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1118 7),(R u7 Z1962 7),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z391,Z4057,Z391,Z391⟩,(R u28 (R u27 Z1378 27) 28),(R u100 Z2266 100),(R Z3258 u125 125)⟩,⟨(R u7 Z697 7),Z1531,(R Z2433 u107 107),Z3596⟩,⟨Z897,(R u106 Z1727 106),Z2643,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3988,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u56 Z1170 56),(R u71 Z2002 71),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z466 106),Z4095,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u28 Z1395 28),(R Z2327 u125 125),(R Z3312 u120 120)⟩,⟨Z739,Z1569,Z2483,Z3689⟩,⟨(R u28 Z953 28),(R u100 Z1828 100),Z2677,Z3882⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4012,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1223 57),(R u121 (R u106 Z2096 106) 121),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,(R Z1477 u125 125),Z2365,Z3352⟩,⟨(R u1 Z804 1),Z1628,(R u121 Z2523 121),Z3761⟩,⟨(R u53 Z1013 53),Z1852,(R u56 (R u53 Z2757 53) 56),Z3914⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4034,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1301,(R Z2191 u59 59),Z3211⟩,⟨⟨(R Z628 u69 69),Z4167,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1509,Z2392,Z3491⟩,⟨Z866,(R u1 Z1658 1),Z2586,Z3808⟩,⟨(R u6 Z1074 6),(R u6 Z1915 6),(R Z2805 u120 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3973,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1139 71),(R u7 Z1971 7),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4077,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 (R u27 Z1382 27) 28),Z2276,(R Z3263 u125 125)⟩,⟨Z709,Z1537,Z2440,Z3632⟩,⟨(R u27 Z913 27),(R u106 Z1736 106),Z2647,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 Z1181 56),(R u56 Z2019 56),(R u121 Z3027 121)⟩,⟨⟨(R u27 Z484 27),Z4101,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1451 u61 61),Z2333,Z3317⟩,⟨Z760,(R Z1581 u91 91),Z2487,Z3719⟩,⟨Z980,(R u100 Z1834 100),(R u100 Z2687 100),Z3886⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4016,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,Z4144,Z580,Z580⟩,Z1481,Z2369,Z3376⟩,⟨(R u65 Z828 65),(R Z1635 u92 92),Z2541,Z3776⟩,⟨Z1032,(R Z1874 u5 5),(R u53 Z2762 53),Z3924⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4040,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1317 u92 92) u122 122),(R Z2196 u59 59),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u70 Z661 70),Z1513,Z2398,Z3517⟩,⟨Z875,(R u65 Z1679 65),(R Z2592 u122 122),Z3827⟩,⟨(R u70 Z1091 70),(R u6 Z1924 6),(R u56 (R u53 Z2809 53) 56),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3977,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1148 71),(R u7 Z1978 7),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z421,Z4083,Z421,Z421⟩,(R u28 Z1386 28),(R Z2299 u61 61),Z3296⟩,⟨(R u71 Z721 71),(R u27 Z1545 27),(R Z2458 u64 64),Z3641⟩,⟨Z931,(R Z1768 u36 36),(R u56 Z2652 56),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1194,(R u100 Z2048 100),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z4126 u107 107),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1457,Z2345,Z3321⟩,⟨Z784,Z1589,(R u57 Z2496 57),Z3735⟩,⟨Z990,(R u100 Z1841 100),(R Z2695 u120 120),Z3902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4023,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1260 121),(R u106 Z2161 106),Z3199⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,Z1491,Z2379,Z3384⟩,⟨(R u65 Z837 65),(R Z1639 u92 92),(R Z2566 u58 58),Z3786⟩,⟨(R (R Z1055 u69 69) u117 117),Z1889,Z2770,Z3928⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4046,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1321 u92 92) u122 122),Z2233,Z3243⟩,⟨(R u70 Z670 70),Z1518,Z2411,Z3546⟩,⟨Z882,Z1687,(R Z2616 u59 59),Z3833⟩,⟨(R u70 Z1099 70),(R u70 Z1940 70),(R u56 Z2813 56),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3962,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1110,(R u70 Z1950 70),Z2824⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4054,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u27 Z1348 27) u59 59),(R u106 (R u100 Z2263 100) 106),Z3254⟩,⟨(R u70 Z679 70),Z1525,Z2424,Z3575⟩,⟨Z894,(R u106 (R u100 Z1721 100) 106),Z2629,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3982,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R u121 Z2937 121)⟩,⟨⟨Z459,(R Z4092 u107 107),Z459,Z459⟩,(R u28 Z1392 28),(R Z2323 u125 125),Z3306⟩,⟨(R u71 Z730 71),Z1562,Z2469,Z3665⟩,⟨(R Z950 u91 91),Z1784,(R u56 Z2665 56),Z3879⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4009,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1215 u120 120),(R u57 Z2080 57),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z564,Z4133,Z564,Z564⟩,Z1468,(R u106 Z2361 106),Z3333⟩,⟨(R u1 Z795 1),Z1622,(R u57 (R u53 Z2506 53) 57),Z3756⟩,⟨(R Z1002 u92 92),(R u100 Z1849 100),Z2753,Z3908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4030,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1274,(R (R u106 Z2168 106) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z622,Z4157,Z622,Z622⟩,Z1500,Z2388,Z3441⟩,⟨Z858,(R u1 Z1650 1),Z2579,Z3803⟩,⟨(R u6 Z1065 6),(R u6 Z1909 6),(R (R Z2801 u117 117) u120 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1120 7),(R u7 Z1965 7),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u65 Z396 65),Z4060,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 (R u27 Z1379 27) 28),(R u100 Z2267 100),(R Z3259 u125 125)⟩,⟨(R u7 Z701 7),Z1533,(R Z2434 u107 107),Z3602⟩,⟨Z898,(R u106 (R u100 Z1730 100) 106),Z2644,Z3861⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,(R u56 Z1172 56),(R u71 Z2003 71),(R u121 Z2944 121)⟩,⟨⟨Z468,Z4096,Z468,Z468⟩,Z1428,(R Z2328 u125 125),(R Z3314 u120 120)⟩,⟨Z746,Z1570,Z2484,Z3696⟩,⟨(R u28 Z956 28),(R u100 Z1829 100),(R u100 Z2681 100),Z3883⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4013,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1226 57),(R u121 (R u106 Z2098 106) 121),Z3158⟩,⟨⟨(R Z577 u92 92),Z4139,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1478 u125 125),(R u106 Z2366 106),Z3372⟩,⟨(R u65 Z821 65),Z1629,(R u121 Z2528 121),Z3762⟩,⟨(R u53 Z1019 53),(R u53 Z1860 53),(R u53 Z2758 53),(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4035,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1303,(R Z2193 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z633,Z1510,Z2393,Z3495⟩,⟨Z870,(R u65 Z1670 65),(R Z2588 u122 122),Z3809⟩,⟨(R u6 Z1077 6),(R u6 Z1918 6),Z2806,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),(R u7 Z1973 7),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z411 65),(R Z4080 u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 (R u27 Z1383 27) 28),Z2278,Z3291⟩,⟨(R u71 Z714 71),Z1538,Z2446,Z3633⟩,⟨(R u27 Z916 27),Z1746,(R u56 Z2648 56),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,(R u56 Z2025 56),(R u121 Z3036 121)⟩,⟨⟨Z487,(R Z4123 u107 107),Z487,Z487⟩,(R Z1453 u61 61),Z2337,Z3318⟩,⟨Z771,(R Z1585 u91 91),Z2488,Z3721⟩,⟨Z983,(R u100 Z1835 100),Z2688,Z3896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4018,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),(R u106 Z2150 106),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z583,Z4145,Z583,Z583⟩,Z1485,Z2371,Z3378⟩,⟨(R u65 Z830 65),(R Z1636 u92 92),(R Z2562 u58 58),Z3778⟩,⟨Z1035,Z1879,(R u56 Z2764 56),Z3925⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4041,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1318 u92 92) u122 122),Z2223,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u70 Z664 70),Z1514,Z2399,Z3519⟩,⟨Z876,(R u65 Z1681 65),(R Z2593 u122 122),Z3828⟩,⟨(R u70 Z1093 70),(R u6 Z1925 6),(R u56 (R u53 Z2810 53) 56),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,(R u71 Z1150 71),(R u71 Z1988 71),(R u57 Z2926 57)⟩,⟨⟨Z450,Z4084,Z450,Z450⟩,(R u28 Z1387 28),Z2304,Z3297⟩,⟨(R u71 Z723 71),(R u27 Z1546 27),(R Z2459 u64 64),Z3642⟩,⟨Z937,(R Z1769 u36 36),(R u56 Z2654 56),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R Z2061 u120 120),Z3083⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4129 u107 107),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1460,(R Z2351 u42 42),Z3325⟩,⟨Z786,(R u28 Z1598 28),(R u57 Z2497 57),Z3737⟩,⟨(R Z998 u92 92),(R u100 Z1842 100),(R (R u53 Z2721 53) u61 61),Z3904⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4024,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1261 121),(R (R u106 Z2164 106) u122 122),Z3200⟩,⟨⟨(R Z604 u5 5),Z4151,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1494,Z2382,Z3385⟩,⟨Z840,Z1640,(R Z2567 u58 58),Z3787⟩,⟨(R (R Z1056 u69 69) u117 117),(R (R Z1901 u69 69) u117 117),Z2771,Z3933⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4047,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 (R u27 Z1327 27) 28),Z2242,Z3244⟩,⟨(R u70 Z673 70),Z1519,Z2412,Z3547⟩,⟨Z884,Z1693,(R Z2618 u59 59),Z3835⟩,⟨(R u70 Z1100 70),(R u70 Z1941 70),(R u56 Z2814 56),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z2849⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4055,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 (R u27 Z1376 27) 28),(R u106 (R u100 Z2264 100) 106),Z3256⟩,⟨Z686,Z1526,(R Z2430 u107 107),Z3589⟩,⟨Z895,(R u100 Z1722 100),Z2641,Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3983,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1158,(R u71 Z1999 71),(R u121 Z2938 121)⟩,⟨⟨(R u106 Z460 106),Z4093,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u28 Z1393 28),(R Z2325 u125 125),Z3309⟩,⟨(R u71 Z732 71),Z1563,Z2471,Z3668⟩,⟨Z951,(R Z1798 u107 107),Z2675,Z3880⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4010,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1216,(R u57 Z2081 57),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z566,Z4134,Z566,Z566⟩,Z1471,(R u106 Z2362 106),Z3335⟩,⟨(R u1 Z798 1),Z1623,(R u121 Z2516 121),Z3758⟩,⟨(R Z1003 u92 92),(R u100 Z1850 100),(R u56 (R u53 Z2754 53) 56),Z3912⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4031,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u28 Z1280 28),(R (R u106 Z2169 106) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z625,Z4165,Z625,Z625⟩,Z1502,Z2389,Z3465⟩,⟨Z860,(R u1 Z1653 1),Z2580,Z3805⟩,⟨(R u6 Z1069 6),(R u6 Z1912 6),(R (R Z2802 u117 117) u120 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1124 7),(R u7 Z1967 7),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u65 Z399 65),Z4061,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 (R u27 Z1380 27) 28),Z2268,(R Z3260 u125 125)⟩,⟨(R u7 Z703 7),Z1534,Z2435,Z3613⟩,⟨Z902,(R u100 Z1731 100),Z2645,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 Z1176 56),(R u71 Z2004 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z474,Z4099,Z474,Z474⟩,Z1433,Z2329,(R Z3315 u120 120)⟩,⟨Z752,Z1575,Z2485,Z3716⟩,⟨(R u28 Z962 28),(R u100 Z1832 100),Z2682,Z3884⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4014,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u27 Z1229 27) 57),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z578 u92 92),Z4140,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1479 u125 125),(R u106 Z2367 106),Z3373⟩,⟨(R u65 Z824 65),Z1633,(R u121 Z2529 121),Z3763⟩,⟨(R u53 Z1022 53),(R u53 Z1866 53),(R u53 Z2760 53),(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4038 u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1312,(R Z2194 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z641 6),Z1511,Z2394,Z3496⟩,⟨Z872,(R u65 Z1673 65),(R Z2589 u122 122),Z3823⟩,⟨(R u70 Z1086 70),(R u6 Z1920 6),(R u56 (R u53 Z2807 53) 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4081,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 (R u27 Z1384 27) 28),Z2281,Z3293⟩,⟨(R u71 Z717 71),(R u27 Z1541 27),Z2450,Z3635⟩,⟨Z925,Z1760,Z2649,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1190,(R Z2033 u36 36),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨(R u27 Z490 27),(R Z4124 u107 107),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1455,Z2339,Z3319⟩,⟨Z772,(R Z1586 u91 91),(R u57 Z2490 57),Z3722⟩,⟨Z984,(R u100 Z1837 100),(R u100 Z2689 100),Z3897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4019,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1251 121),(R u106 Z2154 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1488,(R u106 Z2372 106),Z3380⟩,⟨(R u65 Z832 65),Z1637,(R Z2563 u58 58),Z3780⟩,⟨Z1041,Z1880,(R u56 Z2765 56),Z3926⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4042,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1319 u92 92) u122 122),Z2229,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u70 Z667 70),Z1516,Z2401,Z3524⟩,⟨Z878,(R u65 Z1682 65),Z2594,Z3829⟩,⟨(R u70 Z1095 70),(R u70 Z1935 70),(R u56 Z2811 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3979,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1152 71),(R u71 Z1991 71),(R u57 Z2927 57)⟩,⟨⟨(R u106 Z451 106),Z4087,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u28 Z1388 28),Z2306,Z3300⟩,⟨(R u71 Z726 71),(R u27 Z1547 27),(R Z2460 u64 64),Z3644⟩,⟨(R Z945 u91 91),(R u100 Z1773 100),(R u56 Z2658 56),Z3876⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4002,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1212 u120 120),Z2064,Z3084⟩,⟨⟨(R (R Z526 u91 91) u107 107),(R Z4130 u107 107),(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1462,(R u106 Z2356 106),Z3327⟩,⟨Z787,Z1616,(R u57 (R u53 Z2499 53) 57),Z3739⟩,⟨(R Z999 u92 92),(R u100 Z1846 100),(R (R u53 Z2722 53) u61 61),Z3905⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4025,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1263 u91 91),(R u106 Z2165 106),Z3204⟩,⟨⟨Z613,Z4152,Z613,Z613⟩,Z1496,Z2383,Z3388⟩,⟨Z845,(R u1 Z1644 1),Z2568,Z3789⟩,⟨Z1057,(R (R Z1902 u69 69) u117 117),Z2796,Z3934⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4049,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 (R u27 Z1328 27) 28),(R u106 (R u100 Z2260 100) 106),Z3245⟩,⟨(R u70 Z674 70),Z1520,Z2416,Z3550⟩,⟨Z886,Z1699,(R Z2619 u59 59),Z3837⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),(R u56 Z2815 56),(R Z3959 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1116 7),Z1952,Z2850⟩,⟨⟨Z368,Z4056,Z368,Z368⟩,(R u28 (R u27 Z1377 27) 28),(R u106 Z2265 106),Z3257⟩,⟨(R u7 Z694 7),Z1528,Z2432,Z3591⟩,⟨Z896,(R u106 Z1724 106),Z2642,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3984,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1163,(R u71 Z2000 71),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z463 106),Z4094,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u28 Z1394 28),(R Z2326 u125 125),(R Z3311 u120 120)⟩,⟨Z735,Z1564,Z2482,Z3670⟩,⟨Z952,(R u100 Z1827 100),(R u100 Z2676 100),Z3881⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4011,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2083 57),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z574 u92 92),Z4137,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1476 u125 125),Z2363,Z3341⟩,⟨(R u1 Z800 1),Z1627,(R u121 Z2522 121),Z3759⟩,⟨Z1004,(R u100 Z1851 100),(R u56 (R u53 Z2755 53) 56),Z3913⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4032,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1294 u58 58),Z2181,(R Z3210 u122 122)⟩,⟨⟨(R Z627 u69 69),Z4166,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1508,Z2390,Z3472⟩,⟨Z863,(R u1 Z1656 1),Z2583,Z3806⟩,⟨(R u6 Z1071 6),(R u6 Z1914 6),(R (R Z2803 u117 117) u120 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),(R u7 Z1968 7),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u65 Z402 65),Z4062,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u28 (R u27 Z1381 27) 28),(R u100 Z2269 100),(R Z3261 u125 125)⟩,⟨(R u7 Z706 7),(R u27 Z1535 27),Z2437,Z3620⟩,⟨(R u27 Z907 27),(R u106 (R u100 Z1733 100) 106),Z2646,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3995 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 Z1178 56),Z2011,(R u121 Z3026 121)⟩,⟨⟨Z478,Z4100,Z478,Z478⟩,(R Z1450 u61 61),Z2332,(R Z3316 u120 120)⟩,⟨Z758,Z1576,Z2486,Z3718⟩,⟨Z974,(R u100 Z1833 100),(R u100 Z2683 100),Z3885⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4015,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2107 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z579 u92 92),Z4141,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1480 u125 125),(R u106 Z2368 106),Z3375⟩,⟨(R u65 Z826 65),(R Z1634 u92 92),(R Z2537 u117 117),Z3775⟩,⟨(R Z1025 u5 5),(R u53 Z1869 53),(R u53 Z2761 53),Z3922⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4039,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1316 u92 92),(R Z2195 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z653 6),Z1512,Z2395,Z3510⟩,⟨Z873,(R u65 Z1676 65),(R Z2591 u122 122),Z3826⟩,⟨(R u70 Z1089 70),(R u6 Z1923 6),(R u56 (R u53 Z2808 53) 56),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z417,Z4082,Z417,Z417⟩,(R u28 (R u27 Z1385 27) 28),(R Z2297 u61 61),Z3294⟩,⟨(R u71 Z720 71),Z1544,(R Z2456 u64 64),Z3639⟩,⟨Z928,Z1763,Z2651,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1191,(R u100 Z2042 100),Z3052⟩,⟨⟨(R u27 Z493 27),(R Z4125 u107 107),(R u27 Z493 27),(R u27 Z493 27)⟩,Z1456,Z2343,Z3320⟩,⟨Z777,Z1587,(R u57 (R u53 Z2493 53) 57),Z3733⟩,⟨Z989,(R u100 Z1839 100),(R u100 Z2693 100),Z3901⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4022 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1252 121),(R u106 Z2156 106),Z3198⟩,⟨⟨Z596,Z4147,Z596,Z596⟩,Z1490,(R u106 Z2374 106),Z3382⟩,⟨(R u65 Z834 65),(R Z1638 u92 92),(R Z2565 u58 58),Z3784⟩,⟨(R (R Z1053 u69 69) u117 117),Z1883,(R u56 Z2768 56),Z3927⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4045,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1320 u122 122),Z2230,Z3242⟩,⟨(R u70 Z668 70),Z1517,Z2410,Z3545⟩,⟨Z880,(R u65 Z1685 65),(R Z2615 u59 59),Z3830⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),(R u56 Z2812 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3980,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u106 Z454 106),Z4088,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u28 Z1390 28),Z2311,Z3302⟩,⟨(R u71 Z727 71),(R u27 Z1552 27),Z2464,Z3651⟩,⟨(R Z948 u91 91),(R u100 Z1775 100),(R u56 Z2660 56),Z3877⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4003,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1213 u120 120),(R u57 Z2076 57),Z3095⟩,⟨⟨Z527,(R Z4131 u107 107),Z527,Z527⟩,Z1465,Z2358,Z3328⟩,⟨Z789,Z1617,(R u57 Z2502 57),Z3742⟩,⟨Z1000,(R u100 Z1847 100),(R (R u53 Z2724 53) u61 61),Z3906⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4026,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R (R u106 Z2166 106) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1497,Z2385,Z3390⟩,⟨Z849,(R u1 Z1647 1),Z2570,Z3791⟩,⟨(R u6 Z1060 6),(R (R Z1904 u69 69) u117 117),Z2797,Z3935⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4050,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 (R u27 Z1330 27) 28),(R u106 Z2261 106),Z3246⟩,⟨(R u70 Z676 70),Z1522,Z2418,Z3551⟩,⟨Z889,(R (R Z1715 u36 36) u42 42),(R Z2620 u59 59),Z3839⟩,⟨(R u70 Z1103 70),(R u70 Z1947 70),(R u53 Z2817 53),(R Z3960 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476676 ok2476676)
