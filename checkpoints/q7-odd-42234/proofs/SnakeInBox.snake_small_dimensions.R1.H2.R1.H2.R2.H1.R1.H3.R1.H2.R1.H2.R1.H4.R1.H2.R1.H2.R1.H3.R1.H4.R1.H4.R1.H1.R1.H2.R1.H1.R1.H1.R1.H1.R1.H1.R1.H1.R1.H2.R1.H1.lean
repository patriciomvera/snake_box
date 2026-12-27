import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1941713) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 3219847) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 990912328639266970)) (node (node (lf 401425) (lf 2089209) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 14228185172) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 8265145767599913156766)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 116559507521576) (lf 3691405347) (lf 3691405347)) (lf 15906480331) (lf 1892455)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 15435874376) (lf 136901614280857) (lf 136901614280857)) (lf 119311307530389) (lf 129207851638955))) (node (node (node (lf 873787397950718084) (lf 17114800375) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 1089553) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689374) (lf 68725718556701)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 17046683655) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 15101321377)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 119858847760436) (lf 33538930286613) (lf 33538930286613)) (lf 7449731143) (lf 131407143526567)) (node (node (lf 14966841503) (lf 3473751) (lf 14966841503) (lf 14966841503)) (node (lf 11584834533905444192282) (lf 125358687682646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1540282755446358038) (lf 15906726093))) (node (node (node (lf 1368199) (lf 136905775456473) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 14362001413) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 8265136760400524181660)) (node (node (lf 83417800140907063963435012) (lf 3244301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 14362001425) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 15369789635)) (node (node (lf 120407194820755) (lf 3277113) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 15435874358) (lf 846777897163571348) (lf 846777897163571348)) (lf 12396644407632502292496) (lf 66527500738601)) (node (node (lf 8265006124671624741008) (lf 3375461) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 9076798001593970114710) (lf 69826438324327))) (node (node (node (lf 253959) (lf 2089087) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 1105937) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 69825364418591)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783085) (lf 10201137176) (lf 106114751783085) (lf 106114751783085)) (lf 981897982156300482) (lf 13134550210374361710628)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 1572936) (lf 31339772813337) (lf 31339772813337)) (lf 14430150867) (lf 61030211084387)) (node (node (lf 15235080355) (lf 3441003) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (lf 1794139) (lf 140203773485287)))) (node (node (node (node (lf 548883) (lf 1071986469257216176) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 53332555817037)) (node (node (lf 1450129) (lf 2089153) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 15033171975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276964839556) (lf 9371950412022486253726)) (node (node (lf 10330428900450345598984) (lf 3227943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550840499) (lf 125355600674856) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 61029808365607)) (node (node (lf 4228112407) (lf 3227987) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 17046683720) (lf 136901614182553) (lf 136901614182553)) (lf 119311307415701) (lf 1062978719843958954))) (node (node (node (lf 303109) (lf 17114783959) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 12080021509) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421881) (lf 139103322218715)) (node (node (lf 14161207443) (lf 3260675) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 11274616849) (lf 15906218155) (lf 15906218155)) (lf 1035941177349128326) (lf 1859683)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 128654940913716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 8781695141208057757862)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648939) (lf 138552827412566) (lf 103916399648939) (lf 103916399648939)) (lf 119311441748167) (lf 130307900350637))) (node (node (node (lf 79790579942186610048679940) (lf 16711884985) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 15033475168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570650179) (lf 9298167940976408625308)) (node (node (lf 117108257235091) (lf 3162383) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 15302008932) (lf 11879702699) (lf 11879702699)) (lf 12175256455500821782594) (lf 15504007331)) (node (node (lf 981871590655615122) (lf 3440955) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930791) (lf 17046683702) (lf 34638441930791) (lf 34638441930791)) (lf 1008921229322190992) (lf 15638257893)) (node (node (lf 2885984291) (lf 3506533) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 136354743648356) (lf 68723570860077) (lf 68723570860077)) (lf 136904298930391) (lf 69826438291535))) (node (node (node (lf 1302673) (lf 210015244501054) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 11275395112) (lf 58827026554915) (lf 58827026554915)) (lf 55531042021443) (lf 140202833862875)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460911) (lf 123155503644696) (lf 12953460911) (lf 12953460911)) (lf 5436448843) (lf 128108474425509)) (node (node (lf 14832345243) (lf 3375433) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136281) (lf 15033958496) (lf 66524279136281) (lf 66524279136281)) (lf 14698602707) (lf 59930565173291)) (node (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 12765570287955624935450) (lf 140203773485231)))) (node (node (node (node (lf 1335429) (lf 203416228479026) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 3359103) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 51133398294557)) (node (node (lf 3422724115) (lf 2072769) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 15435874311) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 1585320401457348640)) (node (node (lf 119309428007063) (lf 3457321) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 138549740404776) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 13208364209916567142438)) (node (node (lf 10805829783) (lf 3391829) (lf 10805829783) (lf 10805829783)) (node (lf 1116994424494424216) (lf 125358553464916) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 990910679573217428) (lf 59930565189677))) (node (node (node (lf 1351813) (lf 991336) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 12482723845) (lf 96218610196643) (lf 96218610196643)) (lf 12953575585) (lf 121510733455517)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 442385) (lf 15906218149) (lf 15906218149)) (lf 57729259987013) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3408183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996995749) (lf 12482723894) (lf 103915996995749) (lf 103915996995749)) (lf 14966972615) (lf 1908841)) (node (node (lf 123705863954589) (lf 3277151) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911276699) (lf 128657491050586) (lf 105015911276699) (lf 105015911276699)) (lf 119311441649815) (lf 15906676941))) (node (node (node (lf 630813) (lf 208915598770268) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 15436128358) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 1876069)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 117660227125306) (lf 34638307680279) (lf 34638307680279)) (lf 5704933443) (lf 15638257833)) (node (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (node (lf 11658617006051033448476) (lf 136354877866086) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 123709622493337) (lf 17114718443))) (node (node (node (lf 1433735) (lf 17114587327) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 1105974) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460905) (lf 136349643374616) (lf 12953460905) (lf 12953460905)) (lf 7315529805) (lf 130307766132901)) (node (node (lf 12684861589) (lf 3490121) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 16644571256) (lf 66524279021593) (lf 66524279021593)) (lf 14698569875) (lf 13355938164705535475754)) (node (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 122610379350219) (lf 16040960233)))) (node (node (node (node (lf 1597575) (lf 1859795) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 3473791) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 53332555767837)) (node (node (lf 3422773267) (lf 16711950529) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 16643981319) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 123710025212113)) (node (node (lf 119309428007061) (lf 3244331) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834789) (lf 12886376500) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 135805726957799)) (node (node (lf 12819095707) (lf 3539285) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051498) (lf 138552693194836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1761367) (lf 68726792429613))) (node (node (node (lf 319495) (lf 8121024568) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 589829) (lf 783718705347707014) (lf 783718705347707014)) (lf 7121298999747529801888) (lf 123709890928797)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 1573009) (lf 4228259887) (lf 4228259887)) (lf 12101424440460528091144) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3522871) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 14362001462) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 66527500755017)) (node (node (lf 123708011454621) (lf 3408225) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844221082) (lf 125359358771296) (lf 855787295844221082) (lf 855787295844221082)) (lf 8191327264458147414166) (lf 139104127590605))) (node (node (node (lf 1417373) (lf 16980484317) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 98966247473176) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 11437233557518980268054) (lf 128655343566906) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5839151123) (lf 136904835899561)) (node (node (lf 12013838499) (lf 3211625) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187741) (lf 138554169589866) (lf 106115557187741) (lf 106115557187741)) (lf 1008925627905638552) (lf 16040911055))) (node (node (node (lf 1695919) (lf 1148553160883421374) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 1572999) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 711652314142883974) (lf 3424547) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 11274731560) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 1062977070778040484)) (node (node (lf 1302559) (lf 3293515) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 14362001480) (lf 106115288703129) (lf 106115288703129)) (lf 1531274456545771588) (lf 130307900334251)) (node (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 122610245001371) (lf 16040927409))))) (node (node (node (node (node (lf 286727) (lf 1941681) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 3375485) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 999919527894007962)) (node (node (lf 663569) (lf 17114800353) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 14362001415) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878448541828) (lf 9371954918371161194654)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405331) (lf 117659019165736) (lf 3691405331) (lf 3691405331)) (lf 14027432133) (lf 61029942616135)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (node (lf 106115288604825) (lf 15704342600) (lf 106115288604825) (lf 106115288604825)) (lf 121510330785941) (lf 1071986469458690250))) (node (node (node (lf 1089541) (lf 16712130791) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 10200743941) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 105180088500219139439820828)) (node (node (lf 14161191059) (lf 3195139) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 17046757502) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 15101305049)) (node (node (lf 7969822186296669536392) (lf 3375413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3490135) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (lf 1540278906820018198) (lf 15906726061))) (node (node (node (lf 1630343) (lf 136905775456441) (lf 1630343) (lf 1630343)) (node (lf 57728185999397) (lf 14362386518) (lf 57728185999397) (lf 57728185999397)) (lf 6644342851) (lf 9298167940976811344028)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 15033171985) (lf 4228243495) (lf 4228243495)) (lf 58829979623499) (lf 15369789603)) (node (node (lf 120409073901723) (lf 3309881) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 15704342582) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448525) (lf 57731139051561)) (node (node (lf 8265006124671490523280) (lf 3391845) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 33539064504365) (lf 139653010145376) (lf 33539064504365) (lf 33539064504365)) (lf 123709622509781) (lf 61030076833839))) (node (node (node (lf 385055) (lf 69826438225983) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 10200743943) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 105784551419033653416149022)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 116558433779736) (lf 11879702701) (lf 11879702701)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 14228652116) (lf 66524279136309) (lf 66524279136309)) (lf 14698586323) (lf 61030211084363)) (node (node (lf 12013887651) (lf 3457387) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 51133398278171) (lf 131407411994831)))) (node (node (node (node (lf 548899) (lf 811091) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 68725987057755)) (node (node (lf 1712273) (lf 2072825) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 15033491552) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 1843297)) (node (node (lf 10330428900450345582600) (lf 3375401) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170915) (lf 126455112319016) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 13208364209916567371846)) (node (node (lf 6375596055) (lf 3277139) (lf 6375596055) (lf 6375596055)) (node (lf 864792845361676440) (lf 117661971955796) (lf 864792845361676440) (lf 864792845361676440)) (lf 121510330671253) (lf 1071985919098699946))) (node (node (node (lf 565253) (lf 16577781975) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 12080685108) (lf 56628540203047) (lf 56628540203047)) (lf 12953575613) (lf 123709890977949)) (node (node (lf 12013756563) (lf 3326211) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 11275477032) (lf 11879686309) (lf 11879686309)) (lf 1035945575395639430) (lf 6913040483)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893198023) (lf 9076843046387410583718)) (node (node (lf 10625473221738958618640) (lf 3440987) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399648923) (lf 139652339056726) (lf 103916399648923) (lf 103916399648923)) (lf 122610110881991) (lf 139104127639757))) (node (node (node (lf 684626317392527492) (lf 136904835801273) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97322144410151951708749891) (lf 1826911)) (node (node (lf 99516339626131) (lf 3211535) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 15435874321) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 15772442819)) (node (node (lf 981886983952629915) (lf 3506491) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638441930775) (lf 12886425658) (lf 34638441930775) (lf 34638441930775)) (lf 1728595) (lf 136904835916005)) (node (node (lf 3422855203) (lf 3539301) (lf 3422855203) (lf 3422855203)) (node (lf 68723570860061) (lf 138553766936676) (lf 68723570860061) (lf 68723570860061)) (lf 123709622509721) (lf 69826438291503))) (node (node (node (lf 1433745) (lf 1720444884026638398) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 12080021511) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 125354526933016) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 130307497681093)) (node (node (lf 10805813397) (lf 3408201) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 15302393956) (lf 31339638497305) (lf 31339638497305)) (lf 14430134467) (lf 61030076801099)) (node (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 12765561280206010400794) (lf 140203773452495)))) (node (node (node (node (lf 1597573) (lf 2023651) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 68725718605853)) (node (node (lf 5570207763) (lf 16980385985) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 15436144742) (lf 4094009387) (lf 4094009387)) (lf 56630151028807) (lf 12986944728738600452128)) (node (node (lf 88520954912905) (lf 3522857) (lf 88520954912905) (lf 88520954912905)) (node (lf 837768498751226002) (lf 139649252048936) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436465223) (lf 13208364209366475784230)) (node (node (lf 12819112095) (lf 3424597) (lf 12819112095) (lf 12819112095)) (node (lf 1116998273120665752) (lf 126458065109076) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 972894631594852500) (lf 68726792478797))) (node (node (node (lf 1613957) (lf 8121024568) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 12483338298) (lf 127004935774371) (lf 127004935774371)) (lf 12953559225) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 1187894) (lf 15906349229) (lf 15906349229)) (lf 57729796874311) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3424567) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996995733) (lf 1572918) (lf 103915996995733) (lf 103915996995733)) (lf 16040714439) (lf 66527500755045)) (node (node (lf 106113677910169) (lf 3318163) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 122609976533143) (lf 15906676909))) (node (node (node (lf 9887797121271134814212) (lf 208915598770236) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 15704342533) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 57731139264581)) (node (node (lf 1946378261) (lf 3162431) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (lf 5704933395) (lf 136904835915945)) (node (node (lf 87650737709102135901454371) (lf 3457383) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11658900734477227884572) (lf 138553901154406) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 136903762026649) (lf 16040943823))) (node (node (node (lf 1695879) (lf 140204310388927) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 12482723847) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 7084346957107568115856) (lf 138548666662936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (node (lf 11511308765289750265880) (lf 16913006716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1744981) (lf 13355929156955920744490)) (node (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 122610379350171) (lf 1958125)))) (node (node (node (node (lf 1335443) (lf 1859763) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 5570256915) (lf 1843393) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 16644104312) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 15101321437)) (node (node (lf 119307817394313) (lf 3260715) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661834773) (lf 12080185396) (lf 33538661834773) (lf 33538661834773)) (lf 6375989323) (lf 131407277777095)) (node (node (lf 14966579355) (lf 3359063) (lf 14966579355) (lf 14966579355)) (node (lf 11584834534455804051482) (lf 139652204838996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232641470487) (lf 13429720636300764741676))) (node (node (node (lf 581639) (lf 16712130793) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 1089608) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1597507) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 589841) (lf 7449485359) (lf 7449485359)) (lf 12101532526851584983048) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3178809) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 14630469686) (lf 101716973625493) (lf 101716973625493)) (lf 53331750412361) (lf 66527500754985)) (node (node (lf 123708011454617) (lf 3440993) (lf 123708011454617) (lf 123708011454617)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (lf 9076798002144061571222) (lf 139104127590573))) (node (node (node (lf 1679517) (lf 16980484285) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 16912523388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 69825364451415)) (node (node (lf 7822122132367603810436) (lf 3211543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 10200989720) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 59930430971941)) (node (node (lf 4093911069) (lf 3359043) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579116744491030) (lf 136351925076026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107586627) (lf 16712016041)) (node (node (lf 15235063971) (lf 3228009) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 139653681234026) (lf 139101174472891) (lf 139101174472891)) (lf 1117012018962530456) (lf 16040911023))) (node (node (node (lf 927837191354318982) (lf 17114833145) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 589831) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 963853893275631750) (lf 3457315) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187619) (lf 102265856147496) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 14630469704) (lf 136902151184565) (lf 136902151184565)) (lf 1531274456545771540) (lf 130307900137643)) (node (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 999920078253867210) (lf 1958097))))) (node (node (node (node (node (lf 548871) (lf 1908945) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 3391869) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 1810525)) (node (node (lf 1187977) (lf 17114800321) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 14362402902) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276495052932) (lf 9371954918371161129118)) (node (node (lf 31338296188951) (lf 3309861) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840803) (lf 119858042454056) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 61029942616103)) (node (node (lf 4228112411) (lf 3162451) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 16643981384) (lf 136902151184553) (lf 136902151184553)) (lf 121510599237829) (lf 1071986469458690218))) (node (node (node (lf 73733) (lf 16712130775) (lf 73733) (lf 73733)) (node (lf 30239724199971) (lf 10201636888) (lf 30239724199971) (lf 30239724199971)) (lf 1144019871287591070) (lf 123709890978005)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 10200743953) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 15101304993)) (node (node (lf 7969822190145161576584) (lf 3391797) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 125356405981236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 9076870068535266394310)) (node (node (lf 1318945) (lf 3539287) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 128657222615126) (lf 105016045559979) (lf 105016045559979)) (lf 1540282755446259734) (lf 139104127639781))) (node (node (node (lf 1122313) (lf 16712016089) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 14630821978) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570617411) (lf 9298167940976811278492)) (node (node (lf 86321931657363) (lf 3293453) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 15033573472) (lf 7449468967) (lf 7449468967)) (lf 58829979639883) (lf 15772475619)) (node (node (lf 120409073868947) (lf 3359035) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 16643981366) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101206735) (lf 66527500509225)) (node (node (lf 1335331) (lf 3424613) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 126459138850916) (lf 33539064504349) (lf 33539064504349)) (lf 136903762043093) (lf 69826438324303))) (node (node (node (lf 647199) (lf 210015244632158) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 10201653272) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 117657945423896) (lf 106114751783081) (lf 106114751783081)) (lf 1053962173398221003) (lf 13134568226422339960868)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 14362869846) (lf 31339772715033) (lf 31339772715033)) (lf 14295916739) (lf 61030211084331)) (node (node (lf 15235113123) (lf 3309933) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 12765570287955625001034) (lf 131407411994799)))) (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 3506557) (lf 125906229469349) (lf 125906229469349)) (lf 11732412989545260630046) (lf 53332555816989)) (node (node (lf 1204243) (lf 16980582593) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 15301640199) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47833655337027) (lf 53332555735073)) (node (node (lf 84122774184073) (lf 3408169) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170899) (lf 128654135607336) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 13208364209916567371814)) (node (node (lf 6375858207) (lf 3342675) (lf 6375858207) (lf 6375858207)) (node (lf 1116998273120764072) (lf 119860995244116) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 990910679573217476) (lf 1941613))) (node (node (node (lf 1122437) (lf 1144050661371723990) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 442373) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953575609) (lf 121510733455565)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 12080021521) (lf 12685025453) (lf 12685025453)) (lf 1035945575865442438) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3522869) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966972619) (lf 9076870068535266164902)) (node (node (lf 88521357631641) (lf 3490139) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399583387) (lf 123159932829786) (lf 103916399583387) (lf 103916399583387)) (lf 135804653084887) (lf 139104127639725))) (node (node (node (lf 756683911430455428) (lf 1121531562716496056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335525) (lf 15301910628) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 117108525670547) (lf 3244303) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 15704342545) (lf 12819243183) (lf 12819243183)) (lf 12175328519692063703115) (lf 15772442787)) (node (node (lf 981886983818403986) (lf 3522875) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772698647) (lf 12482838586) (lf 31339772698647) (lf 31339772698647)) (lf 5839167571) (lf 128108608659625)) (node (node (lf 6644080675) (lf 3359079) (lf 6644080675) (lf 6644080675)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (lf 136903762043033) (lf 13503516619794991923246))) (node (node (node (lf 1695889) (lf 17114783967) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 12080701492) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686313) (lf 126454038577176) (lf 11879686313) (lf 11879686313)) (lf 7315497035) (lf 125909316706469)) (node (node (lf 12684894365) (lf 3424585) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 15436611686) (lf 66524279119913) (lf 66524279119913)) (lf 14430134419) (lf 61030076801067)) (node (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 12765570287405265141786) (lf 140203773452463)))) (node (node (node (node (lf 1204359) (lf 2023635) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 3408255) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117039) (lf 53332555767885)) (node (node (lf 1812127763) (lf 2040033) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 15704342535) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 1585320401457250336)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 12080037940) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 128108608643271)) (node (node (lf 14966595743) (lf 3473749) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 128657088397396) (lf 1531963) (lf 1531963)) (lf 990909030104334484) (lf 68726792478765))) (node (node (node (lf 73735) (lf 991288) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 1572869) (lf 127005338443943) (lf 127005338443943)) (lf 12953559217) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 12482723857) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 57729796874309) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3473719) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 589878) (lf 99517816152213) (lf 99517816152213)) (lf 16040845519) (lf 57731273498697)) (node (node (lf 106113677893785) (lf 3342687) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (lf 135804653068439) (lf 16980484301))) (node (node (node (lf 1286289) (lf 208915598639164) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 15704563818) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 17046683665) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 57731139264549)) (node (node (lf 4093878299) (lf 3277119) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 125356808634426) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6107619411) (lf 16712016101)) (node (node (lf 11208532131) (lf 3506535) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187765) (lf 139653412798566) (lf 106115557187765) (lf 106115557187765)) (lf 136904298930329) (lf 16040943791))) (node (node (node (lf 1433759) (lf 140204310257855) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 12483354682) (lf 102816082665643) (lf 102816082665643)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3359011) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (node (lf 11511308765289616048152) (lf 17047224446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 51132995624981) (lf 13355938164155175485482)) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 121510733373595) (lf 1958121)))) (node (node (node (node (lf 1597587) (lf 1728691) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 3539327) (lf 30239321546787) (lf 30239321546787)) (lf 864796144299262110) (lf 68725987057693)) (node (node (lf 10134659219) (lf 1144052860462039232) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 16912449543) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 116560312827956) (lf 29140480991253) (lf 29140480991253)) (lf 7449731147) (lf 135805324288167)) (node (node (lf 12819095703) (lf 3408215) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455803985946) (lf 119861129461846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 47834326425623) (lf 15906726117))) (node (node (node (lf 1122439) (lf 16712130777) (lf 1122439) (lf 1122439)) (node (lf 1035923583082487942) (lf 14227767301) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 1187912) (lf 3154468903) (lf 3154468903)) (lf 12101532530700077023240) (lf 15504023779)) (node (node (lf 120409073885339) (lf 3211577) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 15033172022) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395977) (lf 57731273269289)) (node (node (lf 8264866511433774596240) (lf 3490145) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 846779546229620890) (lf 128657893703776) (lf 846779546229620890) (lf 846779546229620890)) (lf 9076770979996205891734) (lf 9298226494919463764140))) (node (node (node (lf 1679533) (lf 16980353213) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 17046683653) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 69825364451359)) (node (node (lf 7822230220957683957892) (lf 3227927) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 102264782405656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 13134568226422340206660)) (node (node (lf 4093878293) (lf 3391811) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (lf 6107586579) (lf 1117020816129425576)) (node (node (lf 11476983971) (lf 3359083) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 138555109113976) (lf 103916399665325) (lf 103916399665325)) (lf 1117015867454570648) (lf 17114718415))) (node (node (node (lf 139273) (lf 2089213) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 1105992) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 963857191877664902) (lf 3506467) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187603) (lf 12886278184) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 2214846487) (lf 3490125) (lf 2214846487) (lf 2214846487)) (node (lf 101716973658265) (lf 15033172040) (lf 101716973658265) (lf 101716973658265)) (lf 1531270608053633044) (lf 131407411962027)) (node (node (lf 95119098552483) (lf 3449251) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 999920078253867162) (lf 1958065))))) (node (node (node (node (node (lf 286739) (lf 1908913) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 3416479) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 53332555817045)) (node (node (lf 1319057) (lf 2089185) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 9371954918370892693662)) (node (node (lf 10330428896601853558792) (lf 3162407) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840787) (lf 123156577386536) (lf 3959840787) (lf 3959840787)) (lf 15906513101) (lf 61029808365639)) (node (node (lf 6375596059) (lf 3195219) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 16912449608) (lf 136902151184537) (lf 136902151184537)) (lf 121510599237781) (lf 1071986469458493610))) (node (node (node (lf 172037) (lf 17114783975) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 11275378728) (lf 56628003266595) (lf 56628003266595)) (lf 1144019321196232862) (lf 123709890977997)) (node (node (lf 12013723795) (lf 3227907) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 10201735192) (lf 12684992683) (lf 12684992683)) (lf 963883583311200390) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3424565) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 126455917625396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 9076870068535266394278)) (node (node (lf 53328528793625) (lf 3359067) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 136353804124246) (lf 105016045559963) (lf 105016045559963)) (lf 12617996332616565440534) (lf 130307900350669))) (node (node (node (lf 40134926082057) (lf 16712016057) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 15033171973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644359235) (lf 9298154428528259072156)) (node (node (lf 99516071190675) (lf 3326221) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 58829979607107) (lf 15504007363)) (node (node (lf 837756402579759250) (lf 3391803) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 16912449590) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101206733) (lf 13282196222757233557544)) (node (node (lf 2617548835) (lf 3457381) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 128658162139236) (lf 68723570860085) (lf 68723570860085)) (lf 119311441764505) (lf 69826438324271))) (node (node (node (lf 9961593105864873607174) (lf 210015244632126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 11274616839) (lf 58827831877675) (lf 58827831877675)) (lf 55530505150531) (lf 123710025195727)) (node (node (lf 47832447000599) (lf 3522841) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702697) (lf 119856968712216) (lf 11879702697) (lf 11879702697)) (lf 1679437) (lf 128108474425541)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136297) (lf 14631305306) (lf 66524279136297) (lf 66524279136297)) (lf 14295916691) (lf 59930565173323)) (node (node (lf 8338730055520019054755) (lf 3342701) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 12765570287955625000986) (lf 140203773485263)))) (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 3539325) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 68725718605909)) (node (node (lf 1812111379) (lf 2072801) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 1585320401457348688)) (node (node (lf 101715094462613) (lf 3424553) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824099) (lf 136350717116456) (lf 12550824099) (lf 12550824099)) (lf 8707854109071898132676) (lf 13208337187768711561254)) (node (node (lf 10805829787) (lf 3375445) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120764056) (lf 123159530176596) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 8117540287063797563540) (lf 68726792478821))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 1089590) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12953575601) (lf 139103053766869)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (lf 16040714443) (lf 9076870067985174806694)) (node (node (lf 106113677910173) (lf 3277149) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276715) (lf 125358956118106) (lf 105015911276715) (lf 105015911276715)) (lf 122610110881943) (lf 16980484325))) (node (node (node (lf 368669) (lf 2072701) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 15435874309) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 117110136283283) (lf 3260687) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 16643981329) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 8634112179769926238370)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (node (lf 34638307680295) (lf 116560715481146) (lf 34638307680295) (lf 34638307680295)) (lf 6107603027) (lf 16712016103)) (node (node (lf 2886000675) (lf 3408231) (lf 2886000675) (lf 2886000675)) (node (lf 68723570810909) (lf 128658296356966) (lf 68723570810909) (lf 68723570810909)) (lf 136904298930389) (lf 16040943847))) (node (node (node (lf 1302663) (lf 17114783935) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 442375) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 84023517438318590189256710) (lf 3277083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 128653061865496) (lf 12953460909) (lf 12953460909)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 14832378013) (lf 3457353) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 15705047146) (lf 66524279119897) (lf 66524279119897)) (lf 14698569923) (lf 13355938164705535475786)) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 122610379350227) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335431) (lf 2023603) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 68725987057749)) (node (node (lf 5570224147) (lf 2040001) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 15704580202) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 1585320401323032608)) (node (node (lf 119307280490633) (lf 3195179) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286643) (lf 102266661453876) (lf 33538930286643) (lf 33538930286643)) (lf 7449747535) (lf 128108608643239)) (node (node (lf 10671579287) (lf 3490133) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487963) (lf 136353669906516) (lf 33539064487963) (lf 33539064487963)) (lf 990910679573102740) (lf 68726792429645))) (node (node (node (lf 188423) (lf 8121024568) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 1572997) (lf 127005338427555) (lf 127005338427555)) (lf 12953559201) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 1572881) (lf 1433647) (lf 1433647)) (lf 44535120437257) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3506487) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 14227767350) (lf 103916265447589) (lf 103916265447589)) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 3375457) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844221098) (lf 139652607492186) (lf 855787295844221098) (lf 855787295844221098)) (lf 9076798002144061571270) (lf 16980484269))) (node (node (node (lf 1679505) (lf 1711436585126035516) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 16643981317) (lf 128104447385737) (lf 128104447385737)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 92369177608216) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 59930162520133)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947542) (lf 126456320278586) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5839151171) (lf 15638241449)) (node (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187757) (lf 136355146301546) (lf 106115557187757) (lf 106115557187757)) (lf 1117015867454570708) (lf 17114718439))) (node (node (node (lf 1695903) (lf 140203773386943) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 1572871) (lf 129204361732267) (lf 129204361732267)) (lf 97926681115943859833552900) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3391779) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 98967321215016) (lf 3691421747) (lf 3691421747)) (lf 7315628109) (lf 1062977070778040516)) (node (node (lf 8117414157133615939732) (lf 3260747) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703145) (lf 14227767368) (lf 106115288703145) (lf 106115288703145)) (lf 46734814781461) (lf 131407546245291)) (node (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 122610245066907) (lf 16040927441)))) (node (node (node (node (lf 1597603) (lf 135255098540210) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 1105925) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287689390) (lf 68725718556749)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 16912539772) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 15101321433)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286629) (lf 117659824472116) (lf 33538930286629) (lf 33538930286629)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 14966579351) (lf 3424599) (lf 14966579351) (lf 14966579351)) (node (lf 11584825526706189451290) (lf 123159664394326) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1540282755446358086) (lf 16980484331))) (node (node (node (lf 1237127) (lf 16712130745) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 14228168788) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033730115) (lf 9298167940976811344076)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 14227767313) (lf 4228243499) (lf 4228243499)) (lf 12101532530700077006856) (lf 15772459235)) (node (node (lf 102815008776339) (lf 3227961) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 15301640246) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396576851988690042896) (lf 66527500738633)) (node (node (lf 8265006124671624773776) (lf 3514795) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855786745484361882) (lf 136354475212896) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076798002144061472918) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 17046741118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 69825364418639)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 1369121227842879504) (lf 12886147096) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129207314768067) (lf 13134568226422340206628)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 139650460008506) (lf 31339772813353) (lf 31339772813353)) (lf 102157552558725185994768402) (lf 1925227)) (node (node (lf 12013854883) (lf 3391851) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665309) (lf 139654620758136) (lf 103916399665309) (lf 103916399665309)) (lf 1117015867454554264) (lf 17114718383))) (node (node (node (lf 270353) (lf 17114833089) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 14227767303) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 9371954918371161194702)) (node (node (lf 963857191810515078) (lf 3522851) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959873587) (lf 11274879016) (lf 3959873587) (lf 3959873587)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 15301640264) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456545656852) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 3187075) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 999920078253801626) (lf 1941737))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35926c5c0b11b15363e06783449b1b0e3406a83929b17117c2c94d899aee207a69ac1f518b9015669a80549b0f1df41df4d858f1a1b726c1c0bd06513606111870c915f088c408870d115e27ca6bfc3551afb285c499c9fd126535ee50b89d193fa274255cc1f5064a321462f4647943632342bc40578d8a1e0a02acab900ae015432486650c8d35e64d189bf126d35de00d801d0d9d35d64ce8a0713e535ce2a6849508de167c6118578957301b4034805700aa1a6c343864910fe2ae26b8c381024d35be1b88d6d8e8a20da6b5c0e70b41358e6b183269ad31efc4044d678a9a15e26b2c7bf0e15358e4cd89229ac31cfc4184d5f95a2357644b8ab89ab715342bd4d5989c6180a63dc82918f5355e3e0870a9aab194c4324d538a9a185c2bd8cd910ad354617f8356916322c44e24d4f8e6620c26a6c7311061352e3e0870c9a930d7441a4d4788da1b726a2c557113d350e3c788529a83088c3874d3f86e220e269ec5510aa6301a69dc2ff1021228e50088a2981b30340334d3986ba20e269bc0e70b4534d64488ab89a671dd43b884ed099134c64448ab89a5f02e41934cb3817a32ca45ec8bd00a534b61b788349a571534694c0bd0af5228639f846f0db9227e450889e9a4f12542cf4cb18ad232c24f6c0670f9a23444d989ec92e727fc4b943f5889e13f424343f387ea01641f94d258ac617f2508c6ab0d5a2f443e78bd69173215450188b914222fea691c0a701f1348628385030ded347e3ed82370e4d34262528d089a3b14242404d1b9056007c25187250e561f6c11c4d198a12121a68bcb890e862f3268ac6bd0df5042e1b580470215344e5d585c5173534466878b810e862c2a687c7350e6e2bfa686c64f1765305631a8c149947171c6514d0b85d6098a4b7c9ef12dd34263ec87249a0f1e3437b4d058806334a681c8511a0332045014cff8ca6334c67ecc6d0b3d267e4fe899e9337284c4cd4cfb939a2702601c7310e9e1d545278c0314952556033840d119e27ac4aa4cf9841a1d5c37c4cf7892a1c2a67ac6bf103d33ce0678145015d31a66348a2c99e308343ab85178d7e1e7437c45158a2a145a677c02b004e32aa676c30907aa0cfa634cc6914ae32a61b48834936b0ddc65448d3936a22b603388ad11a533ae1e3839a99d3206c3c24cc98ad233224c8c991140e26e2673c44d095133963e4886499c705141df49138f62017a45bc8b71225243e4fe890e99c332044e04cdf8eb6213266eccdb10a931ce4e38c5e980700ac0148c728f6b1ed46014cdb9162249a66cc8b11325335e355870a99ab1aac3874cd38ca621a2668cc81136d333e16b807a916b265c42a88b51419306660c8a10999b182c34845178a2e21924a7c94f07a52496503892499971ce441b4cc98cca16ea4e1ca071385331e497890a91cb26fc4724cc5904a3152661c7c10e2523a64ff88e8998306842124cbf90d2148c4334cbd80ce04c446588eb940223aa65dc59f0a42219265cc8b9142221a265bc3e1077132d623f805e996715342be49119252091c459c8b3122132c633884dd0c0532be23c858c995b1eec02f4cab8c2e15fa654c2f10871329e5038a04994b17144264c658056009c6324ca38ac216f2650c92f1245327e2098bfc993b1d6c64348af915e273a64dc64f10d1326632585ba992f19d42e04c958f7e1c9a648c5631921324e26f8602992318942fe4c8f865224b645b892c991b22d44cb49c78afa26564e389ef1329322e4cb89bf125525ae4b58c89940e2642643c37f1099321661589289907083412d4c819426284263fc2f104b531f640d833e98f719cc2e04c798c16215263bc2f104c131d6249870a98e71aac370490993f62422638c399128b22e44a24c6f8052009c1944971916a25c2636c99f13fa285a635ca5718d3225c51a496793f6259a633c6b3102131962a7857c923f019c46488a1123e0b7a48dc9eb1235318e17c83c70649318617b835f04460ca43878923139b284c4e64c5f88de1b8262ec6ab0dbd316e0ba864509fe14343c44c5988fe16241a283e907ce017a62bc54f102131562b085c50b75314e4b989ff12bd314637d86f90a161ecc02f4c4f8df61be42858480987b14cc61e4c4d8fda14cc03d4c4b850a1e2a624c2330ea61caa623c7cf0f15311641584550a56129a621c823103d3106356878f0edd30fe50189dd9426277261ec2db00f530ee13f83be987320741d585fc986f24d44e9c9ef13a530d6114822b17eb2fd40064c33816215ea618c829083619f443c4c2f877206842fe4c2d828a17f2615c8b3138d30a60738356984f11bc2bc4c2584460d52611cc19133530862868782983f1e7c3c14c1d915e24941934c1b904e1b1440f4c199172263a60bc6fd0dee1d641084c05801a07dc6024c158c66017a609c3e5180130463c2878b0566140402f4c0f8fa21e12606c8cb114b014c45288be913f227c0064c0b8d96137c3c44c09817e301e0068c0580a6227c4ff88bc925f284c4974c038f6e017a600c7ad0f56017a5ffc4dd0cee17ea5fec30907aa0ee25fdc40310cd2fe62378b7c97ef136422e4bf580ce228c50088ca97e7232c03348b1916228225f8c453089e1e0a5f7c2330e552fb60ff834297d703542c94be9841a1bea5f3cbe516662f9c1b3820d15f92f9e1ae833f17cb2ccc5f1c3631631) (q (ReplayFast.packedGroup 6 0x23d650388f49317281c4d44947940e251a4beca1312f923e650988f8918f284c46349599426269a467c959119d25364ac894c91cf256447344f9937e13e24c4c9bf1359261e4df89a291ef27bc47b481193f220424c2c9f5102125f64f8881092bb27dc408455f9316157a4adc9870abd23fe4c2855e91fb26342af48fb9312157a27cc97d09f1112e4ae844a91f3256c22541d391fa074a47bc8fb03a523d647b81d291a323e40e948cf91fe074a463c8f503a5019e46880669187233c0334053918e014a460c8c100a522ae4618052801b22ac00648a991520032453c8a70019312e3668c4a806700cc62c4ab98e862ae238dc6c70e3533ee3558cfa9a37006468d4c458086311261ac0391869386e0218e1a9b1302ac6c44dd5803237526acc5711ab1330e3598cc2996f0c2465b4d1f8d92347a626c043189903be01b80ee85bf020416f4c478d8a311a0d5c07f0355030e01380c283f300a40fc41fb805207ea076c03701d908b601c822c845f00e4117449b8076126a24ec03b093911d6015847488e700ac2394477805611da624c6c91891012601280488a83020c2a0453f810614fa060c027018138b61528e40884320942104d2386f633b268ec3771c59339e0218ce69a3300cc68e454980663462256c03f1a45129e02184a68957010c25544a9808612b2242c04309510bce0198484809b00f4026408b8116152206cc02f01b1036e01780da81bb00bc06e41c181120bca043c0870381070e04381c2809700f402541bd810e06f261ec043187903e601f80f881fb00fc07e40fb807e03ea11ec041047908e6020823881ff00fc07f44818066120210cc031043106fe04381be8477010411d423f808208fa243c033090d120e0198482891300cc24442178062085a109c031042508560188214842300c41084e29810e38a2721c02f1c8537e627e8df887eb00cc1fa4e858eb22132741c1750c923a0602e83fa9cff13742fd4e7d89ba1e22633c4a50e5d27ce50389f318cd39ee26e87829cef137436287e30f0539961b08c2899a3334434a49e393de278a684c82b1a11397e4b984c8924f27f44934d499056207a4efca0713bd232e44b8b971a92399245fce630f8a019c4658a01117e39dc72f4e659cca225c5cb8b770e7e2e4459b8e2d163a39e61b188349cef1e543c980529ceb09d416e4e7383360ee2738c555171539be3d087a300bd39b613e83b6919323240334e6b89a21e0a734c2a90511399e28486fc9b2312546c84e65912e20c45cb4e638c3a39861e788549cbf214c42883cf079a186c0294e5d858e0b141aa4e5b8816396632c88689caf02e41e783269cab10246064e5382be0c9a728c1d7076d231602989b31189393e32d85550b3d39363058b8c9c970bdc073836106b235e42d24e49994e2672723c0df06b1228e451800c99d333a41db496193f62582722c0b1064d390e04f816501b939060eb82169c7f077c0ee83b69c7b206c35f86c305120eda71dc60b10a138e615283b69c6f0eec18782889c6b08a435b870c9c671f044324e31850a0eda2dcc8150b7138be412884c9c5b08346764e2b8ce621e2714c18f02c606f2713c4db08b938962aa8b8c9c470efc1db81671821244e3d989129b1302b46c44e2186c62cda4b2c9ff12c9387e17f8403073531565fd8b32884306740d08c54883f108403a841e9bc328244dd861d1bc2215270ec40b0cc221a270dc4a70a4e14cc404463b8c7a18ec02f43f180b601741f84e1986860cfc0b880da989f313c70bc0330df538564f988109c271d545b54ccf84021be24b5c57912d612ea62bc041199d265e2a78579132e315c4df89f89c2311bc5b04e0f80820b5c11c4e0d96c2382e2a78c269c131d5437f4e0794f201ea702c2f905ee2cc2701c35f166538062b085c50b2134d60fa8c851a6937fe54d807a9bfb06742e04dfb803a007c6e544598bfa17fc22c84e29aeb1aac3568bce9a7734ec6ba8d6a919327fc4644c85990a0c926fcc44f09c533ee3858cfb0db937de4088d750b3d37d603380ed119e27ac46f4df385f20c926f8c5791bdf26543704ded8f1e21426f5c7cf0e4937a666c8578932727f44c94de791621b7a4e2c9fd1389238e4fe88e29bb7376c50c4de58f02180a6f1c755109925b64fe896c9bc3056c3484ddf8d661f046c04ddd819e0d0249cc9591271376e4e9870a9bb31e041df4dd78156051a6eac82b003a128c07c85c09ba70e0c21c4a05940e28126e8c4951b9f167c3858dcd93a626826e5c313103d37266bd88649b8f08cc3934dc5861233d26e1c74b0e4d281650288509b8320a42db4dbf8ac216da6dec6bd041a1d3437d4dbb88be15e26dcc6ad0dbd233646680669b6f1d2437b4db589661a3a6d9c5550c9a35aa6d8c067119e27ac47981aa9b5f0ff421c4dad99a21a426d5c40305fe21a46be8356937b26fc4de4d59803a05146ac4c3f987e1dc238dc47d0dee1c6c22e4da99abe1a426d3c3c110a934c61e3885480ab34c402a4da58e7220c26afc99b136d1a26398883680ab357c02a806d00d21a1c31286889b4335ec3884d418d5635026afcda11abd368e18483b89b4301545598835010e02141ae836306d22abc55385c71b3f03540934d9d9a0221526cdc8511b3334044324d97916e092a6cac69110aa364e65389b89b231acc3854d658916) (ReplayFast.packedGroup 6 0x2dc1954c7187860a5463889229ea702fc19544658cae19642328ead161d11962f086171a622824493899305f20f1c677846506da2a645678bf311d63d4409880bf065615ec0f584be9ea3154c05b857a88cb185c6988a09132633bc50689bd1406320449382f9078e20d46f98f2507860c9c54c8acf03d602dc2324f4f93a6257265dc65f19753d36290859e99fb197c67e8ce49e97185c6988a0d137a280c6408a09124e264c202840705f20f1c6f98f25078631bc19381eb016e20d454c8acf08cb119479bc6571e6d1196464846517e53d26411872e9e8f1ab45944465917a11944514f458d621abc451496f8ca63ca2472c6bd0d7e2eec346c7c1177912fe2a885531145042e49588e5191a24a44b78c2b017a011c2378f3902161a3425f4f438d7e1be27a0c1dd050d3cfe4988a1506ae21a464cc0df19313cf62a68baa9e7722445ba4f3988de1d0c2bc880b18bd0aee15d82c50489110e221898c88cb154423285789d8b0d5c72e8ec501dd3cde28a868e9e6b02dc2be4f33817a3cc6237857e9e5f144c75f86909e5b154435c89849e571b3413d87849e5315342d04ad781ce2b5a793c54d13093c9617c83c5017e0c9a791c019002a0102790c32702a60e6a78cc6bd0f3a3c6278fc6bf0f521bf278ec047097d3c6e35e8f198e921be278bc741106d3c560fa86e4997b0b0465e4ee3811e3b8a789c52d1bf13c464bf853e9e1f253450e4f0d86da0f0e17c83c28aef0ca440585770dc134f60f581f11a793c2e2a88553113d3c263a18c5e9e0f153c3038c269e0b15744534f0391222dc26c5c1f51b153c06257868e9b17270c49286e11b160ca277fc6b91dfb156c4c64efb8442087c5fa4ef98b8e163277bc6091deb14f43474ef38df61bdc15882109de3348404543c3878607c41924eef92e622f224ec54d142e286c4c9899f093a2612776c9bd0d1d3bae54b8b409dd331b44324ee7817a181c2bd4ee58eaa1be2771c1310186235c4764ee188060d5a76fc6b30f82263450a88649dbb14cc2534edb8d7a1d2c41187249db3159423e845c9daf1d243924ed58d7a1bda769c52701153b46203840518193b3e1b68834825b04b46034ecd9146236c0764ecb88062d1a289c08300fe1a5224ec9bd0b3e1a3c223c4470a2615ec2bc80b7095e13bc24e4ec985fe2c52763c2f913193ac6758812e92cb05f404a8151025d127623a895f12ca227c35b849c9d8b23744664ec3952e3b064c68a149d7f06ac45588f29d7b2a5c59c4ebb8af211bc5bc4eb98c2a3ade23885789d6b2c843268b1e9d6723c40d54eb191d62fca757cafd06da2c62756c8351d573aac1b3836d16293aae57b836315f13aa67548eab175a196c5cf4eab8c9e194c5ce4ea997862eac3268bb69d4f0bfc1aa4ea584ee1e1a751c593089a16f2750cbbf0c162eca74fc67b0cfa006274ec2851c453a6e06b83e906813a6607385a486e33a6457c837115b53a661b4836715ad3a5e5a1878f167d3a560ca81bc9d27244c02f8e9188fe1bf2747c2d505b2079a746c2370e5d3a2e1428e6f0f093a2673787829d0f01e42968e418f1628ec1434e2d808600fc2de4e17833e03f26a5c6b31a9538566a08b4a9bab100c5994d41952e2cca62ccc591a6b2f6c3c78bcc9a37066c0a34c5997b62a7c5e64c499aea2a8e3c786dc953f1ab436e4a9b8062385a54bc40310d12a4e5e68b1317aa35045a44a8f80ea1a1a017c031005e0d0a341c6cd0616207a33fc68300ee19fa545c07300de1a1a543c7f50ffe1e0a542c5650d96207a540c19f01fd29f6363872494f30c2c40f81db067d29d61a083470616084a026c085009929c657380e7167529b653486450b1929a62c981730b1929461868567103d015602a862d14a126a64d4860b13f5291600d830d1489299602d814694c3010c020872e94bf16741ac4a5b8dfa28ce0eb8a3294ab07d46314a518be218c451d805e948b033c521c34306820abc1094a3f89be117251dc78305521e2a519c2a5042128960f98c5c94431cdc69a4a1f8d8e346a509c56b1ba900865218020940f28fc5034a01946e28024ffca2f13fd27f652d89fc93f729244fd49f994b227e24fbca5f13ed27d652a89f493e328ec4f849ef945627ba4f5ca2513d5276e52889da937f29344df49b3944e26ca4d6ca33135926a652289a8934f208c62449579442269a01ec02d0079008e011895680f700c4716404d805a0132025c02d0095012603e80350091006600c807a802f005c03d4015802a01ea010ca850041281e5408020940329e401049ff94e200824feca9f004127ee545802093f32a6c01049f7954600824faca97004127c653e802093df29b401049eb94ca00824edca93004126fe5478020936729a401049ad94ea00824d4ca870041269e530802080e301c4010406f80de0082021c043004101060208020807b00f40104957943e0082039c073004100fe01f802080a7255c029400d92ae0032033c9b300cd25e64d98978918727ac46148ab93d622aa454c9eb115125de4f5897691f727ec47d48a793f6229a4d1c9fb13b524fe4fd893e920727ec48148dd93f6237246bc9fb11ad22ee4fd88ba92b728044ad4975940225d248bca01122d23fe4ff88fe92a727fc4a9491593fe2452483c9ff120d26164fe898491a327f4468498d940e3852225ca070895))) (q (ReplayFast.packedGroup 6 0x40361f683ef00bd3b9e2a78ee6a01704f430046518ca23a62804c3b9054e0efa15ec2bd039e09ba734cda3077a0b4c7345007841a1be2802c9c5124e1b7c801c80d0649400627584729fff3f1c36e4ac5958a005c00a89fa9ffb0bec4c24c0583de30126f5c6c51bd53fee1e6879910a53fe635882fb13193fde1bc8cec9feb20a433d87eb10f13fce0cb80f89fe31b1c36489f49fdf0d5c1618358891b155c24685a29fdb02cc17e8326996b16442c9817519691bc637886f30a1d390640d8e409fd7005c00c803e9fd3100c59f4f1786da3c5a7f3c7cf0e4d3f962ab88a29fc7375444d8af69fc316f42988ce69fbf1d5437b4fdd88fe36da7edc54f0bcd3f660e4829104e13f5e0e681fa9fab280c4ac85e4929b25345074fd3991a20427e8c54d16013f3e22684829f973f2c5f94fcd8ac618942c848d391a6198a7e5cf4512f93f264e8899f1f89322e645857c9f8f30ac4ae4cad8f7232b27bdc03b006e168a4c1c05313052bde7bd8af7112e2c627e2c4951f871c2c405859e9f83208c3a7884c9f7f18747dec3cb10a911de23b896111813eee4dd8de11dea22f257bcf7b15ed3ee61e488529f6f20c459542df8492091c14b82de9f6b1e544294fb384463a9a7d8c6b7043e1c327d7c44f1f4f13f42414f7b800a3dea7c8c89716e93dee5898b751d9e225c5ef4e678d7e399c35f86fd0df21fd45f884809eef153c2bc4f6b82520e7a7aac6b9114d3d4e2468fae9e97171c2c840658ac618bc2c84005800a0194701c89716d107460e88f6a80cb0014032889715f901967a583c7000a0be40328e031ece225c5b186171a6228245018933128a32041cd8869197e219c0c38f91156e0be4501894507320b041cd8a09124e3e9c03388c317e624744778f550aa612fc09881eb1ea53b8e66d8d309c07225c6ea410999b60c9a032cf4b078e001417c85731ef63ec432786591baa3de47bb8e03021201945048a03124e25141938ee307353dde327857306d63ddc0324f798ac2158c7544f7785f20dac7bc864f078e28244938fa7156e29dc7bb4fb18ae637547b38869142a329c5b385631c0601926edc7c90926376c6724faf8aae167a7d6cc811f572db47d4ce3316dd3e9e01380290655364e6988d930d1d3e662e68e2e9f1b15342cf4f7b912e00127aec959136d3d2e68680049d6738047cb8d249d5b225c5b94d0d912e222c5b944659f3217ea002cf8d1d5a2c3c002835f16890f0e3ce86f6800b2efc58783c705f200147a58b971a1a185c6988a03128a32041cd839910ce11944344005959e2a6452b8bbf161e0f1c17c800517663a843278f671a62101c2028a09140628344938959190226f46318327078607ac7bd8eb288cb0b0423240059eba04242b98f5d00093e9651987889f472f5c3568bc89f431b3440f4f9f931617b27cec04709753e6e0cd80ae9f33066c3004f9782ca027c06c4f9582ca16521e2c2f907891ede3db885e9f2722445994cbd85f20c9c1cd8399016e061c65e4f8d9f1a3e3a729c7a510bd0f161e28e529f2300dc01c835b14dd34be17c83c51a5d3e3e588889115f93e367678f0317b93e2e1e48853052a0e627c4c407080a2fca7c2c79914493b8617f8ee095ef2cac57b8f8510613e1e4348405080e2154428868f1e6e0f242788c0c9f0b1d1458d4f838e7620ca7c0c4fb01152abe55780150032005c4f74f7f91e605f40d54e4d8c2e3932759c5131e6e1a4446481591d653dee7bc80b31ef53df62b085929ef7193c79b868f17e6229445184e90ab617927b4c83517653d9e305864f1a6234044344d0d8c2e34c45018c81106a34344344f4b9e9620d45cb4f6186be2d2204ac183012a04c2790c53b092212e2638c8eb0261307631188ab135d279600b89b29237005c4fc406582120be41e38d3110a6186c638891b10d2285c50a8a1b11c6249c4a389bd18de0c9c1cd808f0a26229403288c0923734c4302882f05f20f1c3298c6b12362ac456088250b8a380479f80b11839246e32c83c710a631c4698861b02120be44f288ab000200dc53788ef06ae04c449889470735042617c83c71e4100162f082f9078e04245048a03124e25146408c6f1be60f0c193839b0732334c433886903d6023c1608659026223b447788d71236030c138876d130a23ec0028f771a5a2b3a084c5e105f20f1c69888530c3631c47b48f67021101967b0898111ae01927b3cf6714ae39e4516410990d2285c50a8a1b11c6249c4a389bd18de0c9c1cd88a51156023c7b0898111b20196032818302f6030c34a8109008e14fa7b3cf6713c93c867318a091406249c4a28f209ef3398c66d8e569eef195c32c82f9078e27945048a03124e2514640832707360e6443380b31979279632b865905f20f1c69888530c3631c445288c517e627947bb8867142e285449389471ec20e6a7bbc2f9078e1f1c16083990f3625244938a5498e30be46384ef58c363bd2076c5a50b3e025c0764f6d914a3db45f94f7588062cda7b9c7c117a13dc62018b449edf14ec34a4f6d8cae3cdc28a861b1d7e1a527b5c76904e13da641a8ace9ecf20d454c4f659be60f0c7b1c1eb180d3d8617c83c3064e22ac0478f5f91de04c27aec4031eb720d45a24f59800e002c2af4f5782fe1a427aac2f91412280c4938985128a0e6c1cc81d10eda09c402781f10262) (q (ReplayFast.packedGroup 6 0x275a85fc6ab217d441e0eb8212a20b0f8442f510381620d1a880c2850f0931ee2b48c7a8ca3126432850ff85ee0d6287ec6b1038e1b7a87dc75104c135763e58ad190ce0b0c8784abd88be1b72034cd5d15a201a455e4cc786b2331c1234e6585ee399287cc01d01b143de6ce8866a1eb185c42850f38ba63f02502c6530a9a185c502859e9edf195c7b750f18d561c32877c78f0d5a350c36f83c121db07a419f4c2983aa084a564c8410b192ace412881e9557098c13081d5042d022622a8484810b194c6148d791d3101b600d814680d721a40c485a080d30224042806b00d201b441888350e621cfc3a2835d15922aac1318ab3041a0d8c5574a05940a2672875c62110a943a630f846b0af1439e2f2885109821e343c149698dae11d2072c49501ca25a2872c56f103d438e20488669e9b148c7a64cbb9336320465d4c2d8ae230b2870c2070689437e3e58866a1bb285c50a8993194e341c2bc50db99b2413a86cc1e9048d435e06d8344a1ab137c2fd50d3834e1a42868c4570909433e0a283bca19b1e3c36f50cb8f2e21424c1c9830a7d26064c0853ea193183c42850c793a628646aa50c58a9a3742861c453090d43060a28600a17f185c85ec46f0dba30ac5058850a177114c24150b99386267285bc453210542d62aa8ec120bd42ce05480a7103d341e22f8d0710a11cb6409872ca1630494093809d01fd42be06a8590a15b1b84406832894bf203c52f4fa797e23e9a855cb3116be377c5ac50a982e6346400e80daa14f0a143c4509f86860cfc0b8909ea14b0c2419f90a387ba0f7c02f50a186161b0c1a1833f0df21bec0b8850b213f0acc02f509d861e0c444ff509b8ea6321a7e1c81707720efc0ba82a700bd03964e6899b1f86167c2d287c91016155c2ac80e49f8727344cd8fc2a1330f6409e8176a12f262450d50938ac2424a84ac6c30df9424e2e2858c9e0b14340ba805e9d63156c78241578bda17940c281571d6142464e2892720061b82847c7511a8f08d439349538f2e351a206c3c7079a10344a988bca11b3bd434786910a76056c606508b9566005c00a801913fd422618686c5102e0c2c53083091c821154392872f0ea208e2372c02b00521b92843c05313ce1e6a80cc56320323492553caa7002e006400a89ea945f0bdc517500d9f660d541ab822301ce2bb27d9cba31f662d42007c00f20193fae0078fea995b003c65647a7801e1e9a65ac00f19693c8e0078f229d27003c7494e8b801e3a2a74ec00f1d3901c600780709517003c5454e89801e3a2202ac00f00a901be007806e807f003c01f4073801e01ca020c00f008138b60078e2c8087003c0214a61801e298231dc00f0c75244e00789129c47003c7114e6f801e39ba70cc00f1c311ed600787b4982b003c60a4c51801e314260bc00f182d017e007805e9823003c6084c01801e3002609c00f182542160ba81690775420e2858482a103120c2ca507f8cb6219283ec4fd09c1004e1538012a0f7059c0a350798d66261283bc2a5050d41d636288270e5d41ce1a0834506fe084a838c82b0e5d41b6329868e980b11c42348c04944b3174512906c8577088415d870ca0df07cc836c1ed180d41ae0f782fb06513b8e7718c6299171b143f28a9a938f1d0c23789c7191541a624a85550c9a167a14dc0470535419e4038438a0c315548304c8b83ea322c4068c5ea0cb1f04433506388c61abc37050618cb6168214dc48f0975092e14d824aa0bf196c434505d8aaa19342d0505b8c2e359a82cc54d0b45415e2fd85350f0541563f3867710f106060bf818110d128de3fa8878801f003c51b505381ce3ca2828c60f10a9413e2a7860f0af541363eb88789efb171c7be504b8a3e1c2a824c2830f15411e16d84249ec70a0c20c83be83e307c47b1465f8cbe12442cf5045832203fa821c7531099410623488a6821702f40854c8b83ea1d0c645503f8212214a81ec7db05a21c9a81dc2390e5d40e63e288c8a06f1d2468a503586c620ca819c40b06ae062c43440e38816038c1ab4a598ac616524a8c64f10d2179c1fe812907710f4e1e988ab12a128be3558df6801f28bc007889714b1003e007883488530d0c2148344a06310fc264501f92720d627abc6551ead396607585a087a322ac4a883d0945712142e0402f8cf217ea007c00f06ba0d8c0178a2a949b0f541db49a98bf626a2172c4071cb100b60b0815d1ab5004e1d48286802308d417282dc801f004c008800f005a27f44488a36949307dc192402d805a292444d8a36805b213c81880130022003c80f89f90d162274526883106ba00b2818c889146d2a6e14187848daf329c4288c89131a1b5c2bc4a4d80260044007901f106a27e2513c36313fd00c63ec8726805b004c008800f203e27e440d802d00621cc454d8a4d0e82289a817c1a103360eea513d023144d40b6785890103f140ae39290298e561f6c11c502781ea06fa812c6af0d62227a085c1f502160ca2645c46f18be0ca44058c8a990b321478a502385e2098a6b1c54d017a358c6b55021824e048c0c881be81cb1c3c0728efaa03f225c51b501d88e211a4603501b92fa280a611c54d1ad6308c69450198a5a18026dcc195037d1ea60fb8db88f4f1ea43d3805ea02f0e0480ac0d50681404e02d80590f7940462d18dcd0e1d403e24b849917e9) (ReplayFast.packedGroup 6 0x483e2c98a6901b1483626f8782a417128c0215201a3fa4802904d0a70e55481e3a6872aa40b1b2439787d90fb6005a901c4a30e5d48060d0853505b647fe00a801913ed47f629a81a105b6005a8fdc7d90fb63faa8fcc903118147de26f918ca3eb128c2528015008547ce00c8015002e00828f8d1b5227e1c5440c85c0a3df1f9c43c51ed80be11fc2c651eb8d921b1c01f51e9994e38ea8f3c527094d47962e886370b21478e1038342a3c301342eb8122a3bf0abc1fb517f8cd645fa624c30d061627da1e9cc231b06312430b86190c2a07dc1e951dd8a9a37da81cc7c7207136c63e086b31b6116fe06883408b7316e42df51db8c1e17aa8ecc8070ffe0ad21f3c3e907ce017a8ebce01212605c4285805ea3a7474c2fe51d58ac634948e9c5fb027a135c02f51d1904a17146df4e6d87c639b28e7cadf06d22cca182c3a1073a0c1418383cb0792301a6e4c7c11b92352a8e6c1ff067d3b763938edd0e55472e10386fca39320d42b08b3906ba15842b38565004220741b1836906ce2c7c5728b0301aa2fb28e3c281002d3a46253872e8b07160c1f683ef1d21160e40e8345238e160c656885ea38f207406b8344a38b0f641eb805ea3870f948e0c3e300bd130e2618c0c9d23206402f8cad1d2130fe3568d430f1e30fa8dfc279076d46f61ae83431d5546ee3e987d500293c1678286cb0d9a26ca782c7830f120b543e989e480d301a47824fc380d23f0a852c0692149428603490a0801f01a40074cad80d232b23d3c0690f4d32d60348cb49d2701a47494e8b80d23a2a74ec0691d393a260348e88802f01a400b401580d2005200cc06900313a7e0348e9e8c7701a431d491380d2244a711c0691c4539be0348e6e8f6b01a43da4c1580d23052019c069006531360348c4c98a301a4628404b80d2012a61ec0691879017e034805e982301a46084c0180d23002609c069182546e615083d0a36f15442a98c34a36b01a479180150032005c0218642a36701a4318862d00bd46c606a816d02de405440e8590a19b1ab486651af855e085a8d6c6c90d8e27e28d5c6c10d8627e248dc0690032246a6ffc0690cee19e46ff51a98f1e41ba8d3c819234b142c2868594a13f01a410690070df6142c84f51a3939a24bc8c1880d06b1468659e82231775428e03490a2a33f05d41fb519d85660ac41a3519b81a20de453a51998c2e37b24f2c069003227928cbc52f232b15a43018c7b0bf639ce0b49142929f027407c4521834239ca15dc35f04461cdc35581f50dc227044e589cd125e22dc49690f10e1e0d541ac82bb048a0c94194852103120a640ae88c9129d464e40b881b0e5629f416c82388c6f01a431b863900bd46466bd90f0a31f18b4300518d8f121e0c16a8286a31701a400b8015003226b28c4c7830f0e1b348c3c2d3050d46160b98340a087208c821518384461cf43874dcd9b9a16927cdc81b1032067c7cd5181803e136c144517f80d2135c02f862b026e17f28bec8230ea61c9a8bdc7ed10f1450e0cb9142a2f3200435351778d5a350c3c78ded0f8e1b7c4a98161053a22ac45289af17e6196432e8622a2eb04f41de51738f822ca28b8c369162945be10d90f081ef03dc037516d833a02ba4c1c6170ca635cc2a68a17142a286c4c9899f194e26f46b38d5b0b3e214442a906d08e2057424c8799130545ae2928f80a2d328545fd516788060bfc1ad516581e201ba8b1caf7162d026604c812ea2c3264c7bb515f8466097a8aac46f22a94576201898d142a21aa6cccd991bd9456e15783b6a2b312543e08cfa93db32044ac886910ca1794163851d13d92a8e3568aa2a2af12543c78cfaa2ab1cd467d515385fe4532764cec9162d454627f84e2a29f15348a6d01b10a1452e5aa81f515f545260ce841ca28f180c2fd8169028d451602c8648a28702940a34feb80d200547f54e4d9c9a2e3c3078bac981315440f78c08a17f0fd430185fb02d2142432450bd82e20fea85bc069002e006400a89fca14f0b64791c0691e45111e40584469fc70c547f1506f8e6a41ba6b1c735217d042e1b5810a800b0c540024c4985ee358a3d4c75f18911cb63c887a88e5301a40b2805e8c871cb4394463f8c7e016c321440d879e10327f1c2411fc541be35590bc82171d0c085500f805241ba602c02918093bee01d900e9a7b00a469e4e678f3a399a002c8610009374601c8efa9b631ce46e84d6386c2358a03fc07f1b613a8e2b28ea29fbb1ec47ee4e878a6a3a1a6abc6b31aad1c6e2b2871a9f0b1cdc7c2508f8fb6423a746c6c91d1941d636690a6a0031f8483a443f887e40020e8c29503a13b663608ed89e830b447a040898a560222375c6eb216d004e0f18012a0ef075c83b4ff3814a3fca7f8c6c51fe145060348017002a00644ed4e0780d2381a89fc069002a006400b8a60a27b03240574c5780d2315a791c0171e4544ee1fe8866a273100c753513784721caa89ac30f103d44ce41491318ac2207a897c64f0c161a3a896cc891acd44ae6fc85faa25316946368cd2a24f006c06c4911808e24446c15125803a051a891c9931412214281fc3c7207d448623e8594a23f195c672511d81aa446e1be8342a23303542ee5117894e2fba88ac3c710a5444e1bb833ea223209c40f510f86ce20ca886c7490e4d442e0ef823894bf297c6b55109a03e)))) (q (q (ReplayFast.packedGroup 6 0x15c40394a65803200545328486a5c7192c333927d10d228546538831172e2f245eb8bdd23322efa96ad07b10bd49ee1fa8a7925a249ec30052b3813e4aca93dc07524f54b4e438841ea5a315bc2b88070a56f2f345cd8b8917c22f5469a8d6317854a2662c8be0a4f70bcc244801d14c9496e02d805d07ed29e692d928925ae005c96a927b256e29e293dc6c30de64b4253cd2d524b64a2496b8017083248d41d3885f0ac637e42fd864b061e0e5420783fd08be49ec9388a790e621d6c96952e1938a1b72969c2bb16ea21a49648a17138a4a8253cc847107629e293dd2d5251248d41d3885f0ac6496c6fc85fb25ae005c20c840f07fa4b4c3988b7308be192c93d8b74a5a74b5492d928925ae005c36492d1083248d41d3885f0ac637e42fd864b061e103c00f848300ba4b4c34f81e90c96158c1fe87310ea208642c880d525be4a445ee52dfa5964b6e5e48bdf17ae21a467090cca5ab496c94492d7002e0b4c16d856325aa1b0c37987851bf217ec3aa8c57002e0b4c36181e7061621c420f92db25bb226c34352db8e62199496cc75725854b5e0d081991a494b5695b92d4a5074a0c93e52d580ea4a2400f801b0906016c0a39234a5a707a41fe87310ea2086444e842b252a49f44349291142e2f245eb8bdd138a433295bc6cd25814a2692d801f256e4a2436186f325a2005c0a181a10bfe37e426b8480a5a30c3c16b92cf84fe079a966c4190836005a965d1cf10654b265848bc5178e2cfc963d065258b35ec6ef52b7a4b64ada961caf7253a2d6a960c2db05a61e1295fcb1317be2cbc1b68b1317aa3e0c5ef4ceb928e33aa95ed28f17bd4aee4e08c8110d220cc5ef52b7803e0bcc24086c30de6016c27e92b7257306840cc85fea56f006c00b8c57028e0b4c300881d03cd4ace0b28146a4b701dc92d80792566109a95acbe117b237245e952b3a4b64abe03c8077255d4ac617c8cea83bf209c39781df103d4abe444841ca55b1acc38652a78a9a2e9c59c8e79163d46868d08b069b8315a46e0526d96a215345a7526990622f5a92fd25f1721496e03c830f24b640641d992690d861bcc3ab874924d949a600f9269090613f492892a6a55735d44e289d10dc24a7a954cb8916262f6c5f08bcd17562f545a48af5092a1ea411180e706ca468c4e052a7912e4a8a952c9c513a24a8494f52a380f201dc21252a19aea49ba94fcbc717422f145bf929b892a355a937c6e10f522ca40fa8b0ca1732e245f08bab17aa125462c90b90b4949a692d9019074e49a4296873124de49f432583fd10d2285c4e2929aa53b3aac419529b90be1cc422f9075253320c494bcbd717922a8c5ee529586f24052949cbd717922f745d38bbf219a3384669529186e220e2934d25b0ac6007c93485faa51f2f5c5e48bd117ba419467087a8a50735d494188311ee73dcc5eb528d978e1f045e2526f803e4944934c4cf0905496e00f925b0eaa0bca92dc30f003e117c39892890d861bcc3ab8749090213f483a925b24d2192c338866724de4414448885f074a079c10d8b7524f24a2c6e48bd6a5173abc41c526f861e0ff4416881f0a9649f493c926f17ba2e1c5d48db117b149be4348a17132620c45cb8bbf0c2e15e2934d289003e120427e87490eae1bcc361830f00f249bc2ff525b8cee1f74934925aa513007c179528797ae4a166e48bd0a507219c50b89c50dc24a064188bc8a4ff01e493652518cee494293ec83117bd49ee4348a17138a20c45eb87a9179149e64188bd0a4ef088c6e44ad386fe473254ec37f067d0aee5e58a9d15a62f4c5888b47165a0bdc15d527597c22ea43298bc0a4c349845d052739776194c5d152718d92310a937c3b324db08f40f34d759aea2f1c3598bc4a4d72eac5e1905b173549a600f85690bf6133c2405267974e194c5df52658e3a079a931c86919c21b72930c6531771497e30b8bb8a4bb17fc1d3885ea4b71bcc361830f003e120427e85030bfe14dc1d984ab0e3e079a92cc93110622d145788e65174d495e428925596c6494e30b8b68a4a317ec927c56305e549361f2805ea497140c240524986c6422a923c82b0b79255e09e8171077916d600c8015211605cc0ba8835102e0d741b1834113dd008e09e8825102e0e542b485fd0c96199433a85b50b5a0054562891b12ae0ee442f8023216d255e00a803d214605b40b88aaf023e34b45534023a3fe00544ab80232116053c1fe8869142a286c65389bd248e281c2c880d301ae2a9c6968aaea48f185c41a90f510aa1a3c1b184f12371491602f84d71d11490e18487850f4239bc8bad0a322e949060ce8197077d48fe16b8424a47b065c05280fe87f3016c02e83f8a1ab15bc86a43ff87fe10045f9523b841a48e61bb8346a46f206435e85bd0b7614c486851ff802e47fa87dc2f121f5302662f8f510afe30242bc4a5f933a24c452f52358ac640646fc86008b7f017c1f385bea2bf07fc8af523382863492918c3cb10ad48be3ab909e860f0c1c4be522d8fc221e2915c81f06160c3402152298162049a913c81b0685481e35e8233240d489635e87250e5e1d3411c52238d7a1d34910c201189d487e186830b241547268e4921d8b8e42ba90dc209068d486606a8f7ca42f03cc2e0412d8d7a1d34393412b825604b290ad20b0e49484e1e39115129a0e6a908c04b04b1) (q (ReplayFast.packedGroup 6 0x3f3c92391fb217641c2999d189265a158c9999309084d4cd62b18faf14f2120a999c4232312158c03c8df914f24ca2998c079084d4cbe2dc91430c054cb6438932a9bff20c46ff532ba312158c2119329003a113c532532988464c9e2848482a64b329c98fc85516e54c2603b81991bf2180a97bc54d1be14bb60078dcaa5af27246468831172e359c5d35189884639fe284848894f30074532c603090f05a40cc814688471cc453c8423090e39fc37386f32582299423e92d725da4bc40399188a5db4754692827d074e1e14900c7f90569299653281a1090e108c73f86e7258229e4398931925da14d400c918894cb121c211931914c947ce85183449cff4c7c73f848725ee4c942118a790e624b5c978864b0ac60ff47d792ed0c021efc29a9201076600643c489f1230e1aa440986c5228221ac50b89d119ee4c248f9531f890e4bdc2118877263d4c96243842305b64c7e7d792eca5ef49ec73fc487084629e41fa92b92182299473f92ed0a6a4bda976c7830f0e20641d986009cff0b6c5f8807094cb17ec2ff881907661e22243c48714ca11f453c92d708461b9c9608e7f1d0e1cc48c4c755230f00549914e7fa582349473f814700b2461c3c287d1084d299621184870dce4b0453c918903423a1c00c8a64a313108c24386e714f243545324e7f8ae239fc00a4fa7833201bc2b885fc94cb4c649768480890f462453c8423090e4b5c2138a790846121c96b91890ac62ffc00c927b10ee3e9c5328482a313108c16d8fa70d41430e59f836915d5121e1fa92b90d42121c97285fb1d0e14d48618a6580ba4622243c3f514ca0064300848710324bb602e918c8d430b6c75291888847108c3aa86a0a55735ec83246a194f2108c37986a1263e4bb439892ab264a4bc496993230ade11ec30083b3074e04f402f82ef05694c9661693210ade4c8e41889f8a64330b496985faa5574aac9768424a557104c955531f80f20b4c16692d11bf243043008071074e04f423d930ea5e3005429690c18ae24302955d2ed08324aac33b8e06a55710649768c2d25a64bc2350d2ab0d4210ac42f531d87ce363e1868d8e9f3b2e0c5868bcf174a3e7457746a188461d54350531b97b22d1c5e98ddf16214c5617c9212a15717042db85cd1fe51a8635092ab084642ac398875711364b0a855c6a125da109c03c8df914f24b4495584230de610ac21690aa9b6315346d850ab868e4acc300487596ae42ac57d46a1a556108c53c86a10ac611fc91a886f25da4acc95584230de61b9c53c881f01560c4c1f3842d068d1a8620a92ed0dce4c5435088750bf64c6627e844f09013ece59c8fb316054c5e1f38344a62b15c497287550e6242de418891a8d434bb422f86a1103e19dc43b86690ce60bd400c8015216e44fc56291f313ea276c50386170a9a1acc989cfd31acd4aae955841ea6232d6c59582f907354c3e15a805e9f3b12547ce530b8cca2272634cbdf17ae2e145d38bd120ca12546bd8d56944731a451152ab90e24aaa983d26d16a235ac56e52f38ade15c450052ed80ee37e495c4ec18d663b0483252df96de41945b652ab94f24aac2b7857125a201bc20e52ab8bfa17ec0cc8df9156701e420e46a1903e17f42fd80ab25a5108e53c83fd08be1cc4350856325ae108c91a8145074e0ec442f92d30bf62acc2078413202e47fc44c92639516114c97451ff8c964bca80bc64b0ce247fc00c926295671a842b1842314f248d40a292d30bf6192c1d3885f076204f41d992d707fa117c9858425208e48fc03c82cd00e2113423c845300be0ad4559868725be3d240f487310eb6085480b92a92556285c98352df8e624bb432587310d3e1d440f48215215e4b2c96f8bdc9567158c3328ab311394c2e20c92f0a613171471652f388be4a62969cdf9089e01ca211c6a10ac6108c42f842b1f5e4b4c2fd514ba2962c5a8b9c563261617fa895d173164d108e35092d725e6109c8959309084545665e48bd717ba2e145d38bd10f1e4562986cb4906c62cba985d2b30b21498e85b89bf13ea1ab43c79262a60b2f345f08bab171234d45ea92ef892a33ea211c42325e61a8496b83fd08be1cc4213807905b60b5c166912b0d0e10b444b93050b1216ac2e392ef0096206c838875d04b24a0e0f49282a60b4b5c2b193050b214a6693e8869142e271494c530790d62dbc3e08b6c88471a8496b92f3084644ac03c930726131a7c91a92b31f994c1e343889d1c024c169599234a2571a842b1807922554c0e22684a6a60320c45b852ef87fa117c398842d108a10ac1a092ef15ee2d545ad8afb1e2e2c5a97fcbd90f822f4a97ec84511394bce43892f2a5f7016c24152f986fa0d0297ac50301154bce350927b8ac649767d785fa8d4349ec1fa92f324ba21c435092b911221092979ca7924f61a8497983f505e615bc229860107624ba2979d2f307ea4ae41fe873125ea4b8c97bc01905e54bd61fa85fb0ade0bca979c3f52572104c978d2e71c0d1a8693d83f5257229e41fe840f08324b4430085fb028a0e9c1d8807110be1a82975cbe516e11a86229845f0c961cc4974889d0cca1a7c350929725d64bbe3a892ed90624af2975c35d009a42c495dd2cb16e14a5e95d8833252d4ba641d881ea4f70fd495c8a7924f6109c1fa92b925ce299443885fea5cf19dc2fd92e58ade) (ReplayFast.packedGroup 6 0x4d6602f8287019a01c29aac5fb01561802949cfaf0eba1f3c02b525d9e5601ba764c7311c0b222498044299c0a3b22032d24f00c90fc61118b448157066c95940658156152492e864b08521cc47d7848305e6180402d885f112204a468d83c107e2027c03292930ea236242d6882ca52729141ae8b751c2a28544a3883916b6387c5a240ab88524ca4055871708be1cc417993550ea24a4c93e53558c961cc494b935710664d542e88370a6af2d6c5e48bd717ba2d143c78a9719c22a7a9aac83306e242bc755529797be2c4c8878b4881574ca4214864b08be1cc47d7848305e649f402d918f1a36027c05592970ea24a4a94bc01b00ba1cc41099297258629141a2837924b54a4e4189292a2b320c48ac5297a4fa20c45ad8b0f168a2bc42018365252d3b2e7658b5ca08b049c522904502454a265e68bdb17c24a244588deca6a72d745e98bd9168e1f045fd535185160b728a5cb5516b2452c35686e0a69b170c66453299f5e120c28485faa57b108c5b9529396b62d1420192bc8853493c21445498c5e15228c4c015028d1c5e312854883c31b3c0f2801703c21f7c40382dc88530e8c2148faf09060bcc02d8509231e00bc2fd814710da3622214c8270fae3ebc24182f310f2016c02e918f100e19e433b81471bae006c00a828b05ba1c5c40f442396d60fce6f68b6e874710a43aa83f308524ca42b78453084646248d9858b25064b1c00f875b11024d3421283d70746405c10a926386f60d021d1c423231246cc1f98429265215bc2299283258e113c22688810c4a4d3421282ef0b0a496400f801d0746498c949534d8eb60b34974901707454d163338536a65310a421185090a8949662b191d1104a4ca42de5017861249622a2c755090510a621483f30ade4a0c96390170de6108c2a28c1507c64cec448887d08494cee16982cd0569151680b86f307e610a422784230a121514315805f0d364a4e2b7860307660e9c8ec4545a02e1d24211850907e610a4227844d0ade4a0c963847d0a8a1d5c37983fd0e62192409e81730c0639f444e840f003219c494e8c688a8b15bc20c9345003214a42a2860302d21922941c453089e15bc3c492c117e20ecc30181a1267547fe41585b6a3f7106433b8018a02f10a4229844f07e6108c8c491b3269610a48c48423236618bc229844d089e15bc00f801d07e60ff422f8731258e4d348fd875d05da4a4c80b91ff105a180c1d8881ea02f46cc1eb840f07fa18bc80b860307664a0c15a534f967e0d8c59252938846462421483f3089e1134312862f269a22728fdc423231218bc1f98429089e11343128585236615bc963934d003e14241fe87310ea2227420783d705de08e48fd927d23fe180c1d982b503d220c4949534d900a4d129a5c27d0f114d2629b8018a68b106420d80190cee1f7429b442988461424214933f8eae120a996cba50ca62ef2994c6711fd54c2621292c783424c2295fc82b103e0c441878e2c8853108c99684292366162c1f9850907fa1cc499486f30e9239f499f83d705de0ad413e92bf253a2f5c5878bd1258e2d1299fc423265a18bc312842911394b667f985b8a4b30c3c10a4429a65a4ca42b18428a3e72ea45968b471cca2bca214c3f30dce104c2148311061e28026e0c6731b8139f618491f28d430ecc30143a3875e0e8c15a442990de207a1f9c4230d421b9c1f992c11cfa1d542144e7d803e299474381a1003110a621184290ac63462214c423265a189421448778b0a3462214c87707e61a8437392c10de6108c3988d190b16107c21392d92616205c214487787e61a84373842310ee1d5473e48778be221dc3c1514996b634c45954e7d88460fcc5328e7d0d424cb42c585850c5e4cfc3ab83f30d421b9c96084230c0a0ff4398804d111249641c6914902454cfe21183f314ca4cb48d9858b0ac61a8437383f325821bcc3e88785054e0d141a38817085a4c2c20e4a658ade2992998c3671f054c2e40f8683061a01ba73ec3f30d421b9c96084230ad220a440f8a651a3216148d985bb033a029c73e803e94cb007426f8a6487e71a843aa83f2a5bb2bdc5af43f3a6620fcc98581a1083e121c96e530b8d424d141f981a108461bcc338801905a60b349858c1510ba0ad2985c3f30cca4cc4350933f08461a849a2847d0a120fcc332864902ea05cc99886f3068e10b498553478c56017a9a2c6a10eaa4d1299fc757267d4d169988423265a1894317858b0d420fcc379850903421d5c44e933f263a10a41858071084d4cc643883f294f32e549988b9a87e70fcc2b7844f14f2108a9a1cb9716b62f5c5d38bd1165615346b386b305f23f4a9a0ca03190220c44338bdea66341945c9532b82e605d41a2448780ee4cc21f9c3f308464cb42c586a10c4a158c37985090eae1d5499f841f263a10a4243830b26554cfe57b8b5b15f62c5c5a6836d1ad90fce21186a10dce4cb437991b30c5e18c444485632612107403c82d3059a37e415a860310de0fcc5288146a67b375c301532d9a32108a995d2d30c051a86211932d265606842f886a126522fc499dc535003139f613d80170d9a39f292ccb7316964ce442a8831194e49645955339878e2c6299bceaf16e14cd6284933509114cce1f38340a65b4ccc9968897083d4cce999864b265a108c8c4862f07fa117c3989298a3f7))) (q (ReplayFast.packedGroup 6 0x276c4f580210d9e27fc24a8e991342274c8c1875b1e09078683a81e0983722542fb484386121b9c379847f103e210c85245f780ca44141fa856306120e8c2fb8589235a3ebc2419329218201749dd93bf18364f0c0388289076e0f5450053c38ac6441418486c90b5a44442ee889d1cef0c241ea92949837119473b86c5183616b434353bf86121cc43ae93bf03fe4c8a9dfc75d26da446c2ee867311394eee1fa85630bee01942c491ad0d3e4ca295dd3c516d546b63798e2988fe39f22fbc065220a0fd42b183a308be1cc42c890af0162035c06785f71c521d249948e950ea24a4c95d883123594aee3a883090e62444495f889d07aa419c1ae88e790622c3c5ee8b8517922e9c5eb8b4515e2011c356878f01ce1b7408388e7139538a61fa85630b22033c06b806507464eec9df806507ea158c1d19105215e164406b80cf0bee4eec9e184fd231e38a4025875d08ca4f0492892bb136a227295dc73107aa4aea9e2c78f16dd4f0e18490a300be0edc13c93bf93f226fc6a789da8bef0fd42b18591019e42bc03283a30e624efc9e187511f5e4ca423285f713f227ac69f89b28bef199c40385f6a787158c2c893bf019e42bc7d7875d00964ca42328667278227e44f88da513b54f0618481ff002e09fc11882e7076e0ce412c53bf819e035c9ddc3090e621bcc23f90a52146017c1ae83b704f220cc4fc43f59a320fd22d6c5690b5a17ea9dac34502320cfa98dc83117b94bce03c823c87eb0fd417952d78c2e2e522fbc3090d92005c11b827f05ba0efc38c85f7103d4b3e3d488b11a85435e94086e110624b5c5cb8bdd0c2e2efa85bc1430cd617fa1fac75507e93626967801687eb01941d183f50de6120402d90c10e2e30ee39893008e2f0c241ea8ff721ad00be01786e700ca43041d18717103e21b42fd47178e6220549798a370cee17dc61d90b687eb0c2427e83f521461bcc1db8da31cfa0514394827d04f24b4a032c0650e9e1c5c03293b50ac64ecc9dd85451f5e016c02e85092592171442085fb0c02119468d86870036362403c87d326352a3e03c8a8e90eb21d49af8b6f1c2a1f04939531b850e1e1a964c56326aa164243ad31b142e27144e8887516de1ea4964471780ca4ed42e78fcd27661c5c2b18faf26a94b2659f840325914ef62b19355246a37e403b92b2a777220403253b983ea3b8a9dbc8b10db94ed617993b38eaa01929bbd37717514dbe9b78bd2a7630d1419f838101b53e0e40e860108ca375a032cec91f06142403286f30e621d5c68c858b0c4a20c45ad8af716e24c7498b830b13f14ebe4448b70a75b4ea442a53ab90523704715853309094ea699c8b4a9f073e0c9d3cd4d1e054e965b293538a9a2d8a2d6c5ad103d4c6e98d8d7b26a54e8e0738ee09f0701943ab87491f063b24398927d274320c45ad8bd7161e2f445a287c1273b377c6bd8bfaa73315a433285faa6f717448575279a4f220c45eb8b85172e2e9c3e086b321894d6e2988484a2270f9c8895359878202c41a25267814a00fa64bc569192d497640a8464a3132d745a98617169d422e9338bde9e7b3cf45cd4f839d92019437986e70e621d243ab939d0ac611fc82b925d26b227943c293652312349444d856320ae1a1c4f287851f0616b49618563263a4e624f2c7d52376422c00b914113ca4cc44fc5359a4ba0194373939d1d921bcc9ac889ca4bb0194373939d0ac611fc76487490eae1cc49cf87f524ba349433a882d26164b0a9acc56320ae4d6c3c293652312349434f859126b2381a8c4d37b1d2609dc8c4539f8cd634943fa925ca73b01943739319150d4e6e0b18dd6a7331a0c991539781a6479282bc4dd20ad0b8617082b4a72b2d4c3298b50a7272d8c5b98b6920b62d929c8c5fd0c0219dc6fc538f830a04c29c6cbbb19ee2df21c7c04b071e09629c5cba31ad62bb29c4c39f07360afc1385387826e017a017c67900ee0e8c51b8815005e17f427e8df90fa249729c2d29d16e14e0e1c6811ca70312548c1537f966a349c5a0537d97262e2c6938b76a6f7016409d8071050d4de62898ac2a6ef2e7c30b8b8a83f347e40fc537585fe2d129b9d13f1d1a2982983d30716614dc604e803ea6df185c5dd536d86ee0d0a9acc2d509ae4d943c2827726b10b563c182d50f114da61b1836f15b54d8650a8a969dd73bac5ab52fd8f0e01e4143527b83fa079a927cc811a0948b60a0806e9e1f209c9164dbf84120cfa2a4c6651b7d0e7693d92350b2219e4959406580ca493c2a4887d25fa4d8499f805b09fa4ca4300846510be224432581291a360f048dd878704ca2dd45a58dd51a823c3c1ce52fd9032158c1fa8a86a49f493c99392fd1f5e119297ed2fd1d92019422f873126c24cfc178805b00ba13f417993290c024d543258d1b0b22006c8dd869f231a1e1c35482651e820a1c03c86870b8e012c9b481e904b20ddc214883116b62f745a28bdf1656100c54b83c71e1e0e629b5c3c7073d4da693e883116b62f245a286e119c22a5a9b3c3672115462e2de809d1c593e0e2c8935509ba4d949ac8277002a45048c5889b136627e457b90af06e23e0a9b2c6cd238e1e1297ed32725f94d8e366827b0f114bf67649361267e13f4179932926aa164434f92fca4bb04dc0a0925d00bd4d869498064a6bf2dd49aecb651aaa2da29adc7d51c0d) (q (ReplayFast.packedGroup 6 0x1fd41d1845f0e62435c8ab801904a2017c23c927d24ff49fc44e866522b14a4e2a68d26a4ff192c44d88cb24fe2f745eb8b8517a22efc5e4878f1ac549fe419934f24fe2ca48958b23165a1e3c30b8d9aa4ff0d8c8dfcd61166946865928b2d259e2ca2128c27504a20ad28abc45f0e624f0a86bcfe50eb942e60fa8b0e9fcb1cc4379847d08f649e402f801904ea4762647c3d516e2318641a8a5d966627fe1b38afc8e3b0b7438e881e93e320c47f286ad165607bc86b49db8b5a2106975883285e7285c35989d119ed00be2b7846520ae0b5400c4013802600bc949801311160bca3e1c6e7103d0bce4f8806501ca00bc00982f31e26180409e854500ba225c1fd42f393e2004c017806501ca0e8c42f82f326424d1418791be85e7220478984650c960e5422f87310eaa1d6c3a7854505e6139c4ed830f076e09fc0f28017103e14443388667057621042c880b10f862c2c5938bc524fe2d040fa89cb05ee0d7c64747c38f862c945978b1b16522c7c89591568f8727d43e192a513fe285c7198b0c8f872b5452e8aa117b64a2495090b917564c145a4861d079a03ac3e18c0c93ff35d49528a1710ca4a343e081f517062d0c5d2849518c127d65de8bc3234237224edc74f0eb6430439889f513ee276c4d9927713fd27c6009802f13e24a4e2fd84fd0a8938c67168a8a93e30e8c0328e3113e13c161da87889c731e241da881e93e3004c3aa80651f5e43040398071005e11941f2c8971c0d004e1d1806507ca27c471880e50e62004a718d0750bf207826ecc81b0bf23762009c013267e13f49494023861e38c2009ce390eba1d5c37986e713e20f94017806501ca0e8c398801300460c3c1428e3f03cd008e01185f90d3e0ee2011d0c108ca3c144fc8fff13dd004e37389f107ca00bc03280e507461cc40098e8f09fa17e498c81e11d1e17e434f83bf004609f40cf806f00be48060b880ae8d3f0c4494e89f880473a3c2fc905719ea0efc13e828300be4bc4011817115161a7c2c84e8f8c0221b61d68788802700bc373905700ca1f4433c8e8f0f0a4d94038801310da33d20f0c30f03c13a3e33c8311028a3d8c97849f1805e17ec27e933f13e203941f28065005e474c13e85fd028617ec26e83a30e623a3c1db8ce9202e4802747cc2d18720f5c15792850d9a3a747478016a50b4a2c4fc49f180ca0f9401791d304fa1b9c3c286f324020f94032802f0bf613742fe814323a609f43738785214e1bcc6168c3907ae27c450043e58e620f9444893009c871f045b7423184620b721f2c02f00ca4a1478984651c72390c94c830f07ca0e8c22f873127760edc13f8017278719c49dfd15924f94eee1f28e3908be1cc4979c3c1106216b2950cbcd17b64b3c5f0528796d64a2c5eb92cf17b94a161f2802f265149fe5e992a1178949465b582bb259e40d2721d29907ca00bc03283a32722050c7218faf24a2005c3ef827f04620b9c16e4e4387ca38e43ae45ad97ae2f749678bc887cb38e4017806501ca1cc437386f32532006c1878757009a4eec7218891111e217c1f183e51d264d146dc931901ba180423283ad03ce086c979864b061e1a1c1c685ad024e49fc94e9286a4ff4efc5ef4e439c721b9c37992990eae4eec032802f061e207c07283a30e6249fc789860108ca390c13c83b707ae20b49cc889c9c8704f4749864b061e49e46c4821b1c862f5c9428bdea4f3192c33891bda4f249f2721ce43061e46f441953bf965e34b457a53bb80ca00bc187881f10da49fe18785fb268a37e413c927ea68b17ec2fe84fd027a017a94cc02f00ca039439893211e264a4e8608a2793f227bc51388329c7338e43a491aca4cb050c1df51ad8ea24a4a7ffc36d106538e6017806501ca1cc43a4875105e63ebc24192352182017410c9323061e1b2471c885f103e0eb49324e39805e1d2403293291f5e119439880e50ea243048d693230906017410c830f1c7219c428881c50c96117c93e9299206a3f964188a5715322b3c5d38b2b168a2f745e482f7081610243c786ad1ffe2fcc2ac8fe4a4931b2489a503597ae2ca481a8b42a35b3ebc8608731104e49443eb8673260637fc7468070a16f14c429a872e9f3b0c3c71cc6c91b12306e11b801693e309e40f3402f8ac60bcc3aa8563005e0bca128c25105b90fd644d8c3a805f1d2437985710ac60394032873126320fd401790b713e227e44f7807100e6492441b49f180ca158c98c84810a06017402d8569095603941d189f111360fea4f8d0b7103a206471f8d890fea4d12421c9df0ee100be2b88731264615a42b1931900ca1cc483a802f24fa49e42fbc831211500be2b19319103a222401743f580ca217c1ed8c3a83c30a141df40e580ca0e8c18483f501ca14242c591b3214638e473e40e587ea158c03283090bee210c0728589109621042418343103e01740ed875b042503962fb874f07ea158c2c880cf215e306c03285f710860e8c7d784832652463c0f089f101ca2a2a4f8c8250ce212147f985bc81cb17dc22f806507ea44142b18843215e0e8c994864b1f5e078483a875b06121cc495489eb03ca076c1db8d2307822dac5b280e5259e2c445e99277168d03965668a9517062f3c5298aef161a03947ce49eb86124ba20f0c64b0ac611942c880cf215e0c2441093ab0cee207c35481e113e2) (ReplayFast.packedGroup 6 0x471451383b9076e051413c9322944f0c3c84e439d802618bc8d985630a1218141d187310dce1bcc3ab847d00ca03945138c8f1ae24c6c1ce8817076e0f0442a8a0913a24a2c5e88bdf174e2e1494d8bd69ae346cc3c485f5221e1a7c8044c8f85de471415a4a2788fa1d5c8d985630a121cc413c839d1f860514513439d873a0c443e14c3b8eaa1222473c2a70f1121de8e283ba875b364424a8dcc8727211c21c43138726004c2f985f10bde142430283a308be1cc43aa875b0e9e15147e790bb0912013400e801f0b0a18c42c591b30c5e18944408877104a19d492c8ea3103e0b541d68313112e03e46dc8d70875b0e5413a8309202e0aec1dd83ad07822dac42a92cf234228245868b4306be07d4848487780260e4c3aa85090912189431791b30eb61d3c2f983a308be1cc443b88e710eb225c43a48e78c9618141ca900906124a2444b907a90ef004c1c987550a1242ec93c4393a74e004c2848c3b0912323c1c9926f10ee346c0098509187619240ba8059003e17cc1d187310eae1d246e0828b11cd3706339864b1b464a745eb8bdf168a2f4493b8b0e8727004c2848c3b191e19240ba816f02e649bc43b864b0c0a37044448489003a117c39886f30eae1d242eb804d1b96455c1a38a81023e0e4a8abc8312685372e02685d70c9639f4540838d024620c45958b97174e2d146118af09b8312243988749237936c64168dca991f1a6c0094c3b9b62004c317858510ee11f4937844d18763704325845f0e62323c93e4c3ba4de004c3178db110ee1894318850907461cc47028c3a9d2b22c486645ad96562f745ad83c70b5930ee23e8453089a007c325845f0e6230ec980875125860f9c4f881951d2a1a1c94a80790a6a205c81d4db18746004c2f991b30a121894317858510ee11346d88dc11a3609d48ab83ba9b631cc470288770746004c2f985091f8618bc23e926f08a6113400f845f0e6236c403a93bf0ea21d7411c87f50e5d36c600986250c5e14243438db122af471444e4db1802618bc1d185f323664024184863110ee11f493785090e620eec15191570ea236c293cc5f1150d49be43b80130be2114c5434fc996ea38544198a17170a2f447e48ba6a3bb2dcc9d68a03190220c48e0c86517bd21de00983a310ee019284ec311264521de28484810a1217cc7e188770bde46cc312910f20120c44398909ca21f0c3c13c83bea13b01c46ff8e30873b1cc43e1830f213a27e488789b28027004c1ce844f0ade17ea8a5cb5d170e2f4c5d48bc1168e2e6424a865305fe477286bc5d3215d3e0e2e789da93d735d44f54d1b8ce219d400c4ce18612207a551cb3d0c2e2cda4fad2d7177927ae4e289d10dba4a7a1d6d1c505c2017a1cec3ad1116004c2278453005e27ac86b83ad0eb61d3c3aa864b0ade007c00e845f0e62225c1ce848900b6017492d8f831a36084c9c892b727623eac57b8a17138a452a1cec3ad108a0e7243ac87516e90e761d680130ade113c229802f13d6225c3a787550c96117c398839d16ea3eac5b78ce1154527ae1d6888b075a1d548e080130ade113c4408453005e435c3a7875b0c96117c93c839516c627ac3988b6b1aea0aec5b6926f13ea30ac30b8a0b07e549e644b83aca3830eb44228013089e15bc300813d08f2017c22983ad08ca2204017875b0eaa113422f9279112e47045ba5279904a496440f82e304ea0eac80b82b4a3830e543a7875b0eaa192c39889eb20f741ec15d50d7912a0eb283dd2a5142e3eaa7f2c6ad17b10eb6009844f0ade0eb42fd4aa396d62a8c5b949db900a1a9a1d6c013089e15bc00e83ad13b6180423292d4991f20c49ab4c3b88be4efa4edcec908be0e8c00983ad0ade113c2328453005e180400e907b1a36058c4ed8c3b0c9627c6833873106ba49f4419935693b711f400f801d089e15bc3008d1b00b20a2c23287310e9249e400c88e7a6021d5c3a482e90fea435a38ec85f08f247021d6c3ad220a1cc438e83db108321045b8471d90be0eb676483ac8e2f336482d4667a1460eda170c27505c10eb6009844f08a600bc2b784650c020e8c4ed87510e2e323c227856f0c020eac3a488070fea04f4232845308be1cc41d6805d08f20fec93e889b103e40d44158687250214444f892e2875b113c2b78601075a0eac2328453238a2274333871d00311c5e4ed87510e92201c09e801f003a0e8c3988fe506120edc473805d08f2084c19f871706ba20cc5b848e78612117c02f8489054a09d419f80191cfa0d7433880b101aa239a7f2c64b1b62139c23c927d253a295c54c8acf16562f745eb8bc9170a2e5c5878b4503ea0bdc356835f219a4b6c55c89c108160f341e78c81117a40e44324e5fa0a62b7a6d8c01f042a192c21d845f0bc2017c14782b504ca09d400c85110cce20c452b8acf16562f745eb8bc9170a2c3c5df878f0d5a3c544e089c9138a27744de8fbb0ee63bd472f49db900e1fd409e864b0746117c3988fe507820eb494c85ad2542276c85183d508f2227493c866500322dbc16e8db104364b3c95a49db8e62117c1e092a113b6471423c927f0eb94a6640387f5003e1cc423e875724f2006486bc23b05b93f961d1873121ae49f418483b704ca3f946ba845f0e6235345ee8bd717a22f243d4878f0f8227044ee87709b632f145bf8ba11b622e4286bcfe5100e))))) (q (q (q (ReplayFast.packedGroup 6 0x83c1a286fd0b0e204c6d84c3b9082004c14d9219187523ee3168e7c853721042cc82e10ae61d5c39885e11b722a645678bd1161e2e145eb8b2b177e2d14359835f05ee088c6ef8dc9139e27544eb86570cb226344b8893921fe0d5404b8409119a237447d80ef08820a6a6dcc7570e624a726d8c3130b7535c680491b29a7f0abc8d94c69a3561bf410782070e52134c4fc4c3b8eae1cc49484aa78f82373a420c84105c21d5c3988aa724fa0f541848315072a17844188a5715322b3c5e88b97161e2f745eb8bbf168a185c35987c10446377c6e489cf13a6195c32c8c89194e277c50c90f510aa41943c983fd081246e41db8bf302ba09944ba857f20621dd2553c73124fa0b843ab87311a9a295c54c8acf17a22e5c5878bdd17ae2cac5df8b4506be0bdc1118ddf1b92273c4eb86570cb2329c49c8e6321ea0d543c987951ca9136626c8072944f136400c49f180ba45124f7c6c10d8601c471e487590260c4c2e0484185c222723e1c60309fe428c373cda3077a0b4c14442e191360b82314cbd1172e2c3c5c28b2b168a2bc41af82f704462442170c629185a1d5c00987310dce0b843e1830900261fe440f86fd0ade081c50047f98d821b0c50047c396e21a8e398928a85c330b44098815102e1bf42fd85fd027a0b84107820700be134c99142e194661a8c1db83fd05c11b9e3148c2d0eae004c3988569273217f4044813d02861b9c18487c30b820c4c40f47c390261bf4107820700be133c269807113f217dc4d985cb1a7e2a9a373c73110811a8e15783fa8c5705145fe462991361cc43ab86270c56017c9c2820f214a114e1ae83a3906a2dc21cec2af07750c4e36086c3007d0b869458c68842b2f446ab8bd6802703943a780e506260e8c0098827146d01962b780190286180a009c01300ca18bc284862909110196072831300260e8c314821500ca46b42848fcf0ade113c3018169228600740a3823b031e117c39884890c4a1d44961930107ce419c4f8835d1066422a10ac6291f5e0e742b183130c06050c07280130a1218a47e783a32366162c22987310ea24ca400f82152602471417080190fb227ba1cec39d0c531d24072423b9056325a072c0e504760e7673f801285df20942e0423b8476004c28480e5187508ee177887d01ca004c177823b27660e74379801f089e305400e86350ade0c4c301814700ea20b473386f30dce0a3428492ed23b10e7600985090de608ec9d9844f05de007431a856f0626180c0a38891031e450c314844d01ca170499788170bbe0e7406e87570a89199e6ea8b748a8b01349c1439d801e4ed2177c23b2766113c18982ef0ade180c009816901ca1424443864885df08ec9d9844f0ade0c4c00e801301ca113400f86f30dce1cc4733860302d2051c03a850900be0a341ce930105de0ad41f38db0873b14240b4864922861a8c2dc423b81ca0c4c009850907461d543ab839d2632120451b801f089a3f0c513823b02d2050c00c805f0fbe0b8c73a439d8de6039418980130a124c64240801d0ade113430181690286017c2a2839d07c620143fa8d7123b115163798e7d0612429406d81190f86043c2dc882c873b0394009850926320c4c240856f0c0605a432487570e62226c9c243939602088c59b40e586260e8c0728393104228da1c9c0e50626004c28487551f9e47443ad8faf0c4a18bc8d9858b0c6216142b186050746117c3988603072621d40268395028648f444b81bf023e114c1ce92a888a739f418482a50ccd0e765b58b6505764a9483d8a090ca637b45de439381ca1d547d785630626180c00985091f9e474485d85450c4a46cc1d1873117e2302c16a87bf0fa61fe41538019031e0e4c9af8a1713a22d945b08b6d16d609463558cf681cb0e7400980e50c5e46cc2c5831307461cc451b881708a61d741288db91b8208249b693009b83117c39888310b5936e63e88bf084a30e8c189839d002614240728fcf08a6113c51391b30eba0bb451b85630c06204c317845f0e624d2c0a180190fbe4bcc1284a278fba27be402853688a7004c284848301cb004c317847d01ca18941d1839d0b0a4eac03286f30dce46cc2c58631062614243028731146e1d5c40b8fc3009a48f40a28143111206fc08f933708a609e40f383b704360f0494e8bd117ba2e9c5c28b0f168a2bc424a885501ce468c5014453936627e476789ee873b004c8d986310b0a158c189850907461cc41ce84531f9e16dc40b8a27089e180c9978143260247141db88050fea35c613a9348944f0e742b183130026161428484531f9e16dc40b88130c5e46cc1d1845f0e620194072933f072a3f0c0a285f50bee4d2c13c83b7078247149284453873a004c312862f236616142b183130a120e8c379847d00ca114c30181450bee09e4647889c8bef010c01f85b888a717d40448fc30b6d0e76009862f073a18948d9858b0c0a117c3988a271ae21d746dc8453089e2fc4605934b0f7e0a9c15285f7068e0d741be8fc92596422a2fbc5f723b935c651380130c5e0e748d98563062614241d1845f0e620194072933f1ae237040a29285061e09e41db83c1250d3706301910f20120c449694d71a36609f46b8881b0d9a40240a29284944f004c317839d0c0a117c3988a27089e114c5438db9a2b24a22513c013236614241d1873100ca) (q (ReplayFast.packedGroup 6 0x27e20d8c62700be06c445489f891f311bc35590eb03de22f4785897312fa0bf444f848f11f2146c266513b8c964a1c4038bbf2116195c32c85692276135c9208602a523226c5b8517787ba0824184833e9f731e647dc4629994e270c2b185730c961e3c31486e50f821f145658a9122ee2e024edc07309c5176e7d78a58836307fc1859081036204dc4ed85fd0ad2176a7afc80f0aa640b40e381c921e2218c3e583a10732230c0aa8f5ea5173fec45e50818d9a31a48408016a20707a488151f7803e1b2c8fb48a98ae222a22edc5db01a2446a840c7d526c9359636584df08ba359474442b58ac601743128c9121aa4e7c959908084b308246d381fd00e209620fec1fd04f60ad2942c6cb09be28ea12cc06f00e600f4020825906ee381a8b6c4d720e9201e0098627100e226c94245ef862217bc8b68014a50f1b2c26f8c69153601928c2d18500bd49ee09e8602a2eb0c248ba805ea2df3cac93d87bf22dd189e2a38626a5030f741769280a50b0c248c390a32502017c6e0813d21aa0ef414282d31f4e1092940c27d24ff082415a527d82fe1a4a28ccbd117ae1f045678a570a3221946bd8214a41b3a744fc86cb241949e62b48145062217bc65883bf0cea0a0c00a4e9d8d9a0c3c74e526f862217ba92cc7c909321c2a928ca97168947567c2879923a9493620784111235490683a814513f144ee8c3913b159e2a6452b87bf0f962fcc452814f00be19247958c2d13f147763cb911923ab22c487a475d85361d728ded1b323a914fe4d8805e88e31a443478181119225fc29f847109e21b728d6d17f1cda49328d5c00f10bd468e383859ea3433efc7685187a1460c248bfc3b9076e04f48ab515b8f42004c3134a3f8d9628fa110c2210f9643c28acc4f70db9455e13e805e8c4f1e8426b86270a1d00e601d80390e1d451660a91d2a1d70f3c8754d858e62117c6c280e4a20f0a94883511988e21e5c36e4eef8a3640c228cc865142a277c6538a17138a366486687a91a863104279829d02c214647779030a21f433c40e8628a19f270c65390eea13b0d9c59f509185ee263280bc2bd0ee93f3e0fa90cc8c53277c6538ded0c523102729cb570f822d62710c0cf14b136e66dc820f182a394a6dcc2af0f4a1afc103800f09ae463262acc551695331e4f18a1885373534781829a9893180c0b487a697d703441a34b1d8ac62faa52dc1690c05279658d83631669198e7108b1c85370a6c7ff87310eae405c35f879d0cc62d7c5898b8913ca1bf40f4820f040e463426b84df00be31244fb85710276032c40f80af01be2f7c5ea8b49105a0bfc111836701e6331c0238af493cb1d5c5ef87311f9d198e80b879d0d7e1d5c14d8fff0e62198c37e81e9041e081c8c684d709be017c6a68b0f170a2d6c4fc8571061a04ec065881f015e037c5e88b45105a0bfc11180f315e2011c1b28cc69363158c06b8a5a915304ec2fe46638536405c3ce86bf0eae1cc46dc8b8516b62bdc3458b2b05f22f741e38b0f17a22a6452b8c690bc22d14111840306be3a9c4988935126624944a389d3142e318c1939311073207ac047826518161e143df89e50e2221ac0bc84950926123c33188a9136141ee5a38ecb1849419e1e382f907313ece59c84031f65405e3ab8731252e0a6c3ab873127413e264ba8f889fff1bbc0724fcf96263ffc597429b8ffe0a6a7e4d1b31a493ed673a8b869d9f1254693870f0a9a0e4a73fc4e3218139d65bb861716f939569788c2c9a731064209841b1c0d136626c92e68d472e1c24a8ba885370a6c4488b711caa1ba440d829b0e621a8c1f08d39067d395614d88911caa2dc2733cc81197249cc832932c9cab0a6c00986fd1b9e1a8a71ec311219d373e882820f18291a8e14d88910eae1a8a6e6cd5716dd340e85183b8955f340c4334a5ba36616523e1c309028a1f0c61647f78ade1a7e2fe85fb027a134c02f46298c0a13042fd45ef828a30b480483b90c0646cc6e0817509fe192214dc29b0d7e2a6c6348757002618a434f891b0286068433a81e10fee0c246d190090bdd1fde0d086fd073b28cc1ce82108d3f18a414d86bf0eae004c398869f06121bf4107820714b619d429085ef87be428c92284d70fee143c41685ef103d296e35f8a9b18d200648c345bf86f216fa34fc6bf153631a452d8c0b0f1217e455781a103c21a7c1df4aaf802e00545578fff136518a614d86bf153631a43ab80130e62353448d81430c520c2437e820f040e373c2b485fd0c0633d48bf91b309ae137c7e1864913f206746e646298d7e31a454d891b0dfa050c35f81e91466302c3c48e3d09ae084402f8e55061e07844ab91d5248210440c985450c5139565198e3d0422017c1878175077938f61578205077a0c444fc491b802a246a6e7cdcf0ade15c40374dcf905a33d26e6c173015d2a6e3ea8a9a9b9710244644dc18c4e4d1a6d8d15b042128ae00c8feb145531a626e87d30f050a6e14d83f19a9a2f7a179c3cd1f690a6e39887570536192c4188bd1161e2f5c1f88dc885c30f3442a429b8eae1cc494b82e105360bca61dc58d22321652179c7311a9a2f445c28bd7174e2efc3e082f31aa921063e588c8853721042b18013053637046d88d250bf6165461d8c689b830c242b1801b028a30b406787c30c5a083c73e4db18612158c31691b32146) (ReplayFast.packedGroup 6 0x18c43d182ed16e2004c9288a17142a27446538d652292082498e825881cb35341fa8bbf0e621d745c281b117ba2f4414d8bc90d56376c5678a9914ae112c2b180e5142e28544e2899f13a2329c6c2895310c607f42668ba718763f146938f5316561f2c2ac8e631ff6230445e88a7119207140bc89f91caa2a3c61644cd8e62112c6a68bd105362f2435580e5142e27444e28d8510c6133493c89f90fe22522266c75d0536112c6a68bdd01ca2854653873117a22f243558a1713a227146c2886303fa13343e987d51236068491944cd8536112c6a680e50e622f445e486ab142e27444e28d8510c6234c4fc8145196249345b841fd8c0a46cc42a87a305da0f040fe40e587ea3534225856303620a6c43288690f7e0ff44a48145062249bc93c9009151e46cc72a80e5033e44f42ee84cc92933a742b1920d13f21e8c73784df2366402a3f8c1e10fe2050c84048d38d9a0a14625830f1d161e1426e80590f1a46f462e867503d2315c6c448638ac6137c6b2813d0c62180203ec08300fa2b0424a84bc900f2ccc315c4951d3103960728faf201639ba266c5630b19112e3af81b105361d7439885e11a9a295c54c8acf17a22f245c28bdd172e1aac6ed862b1656112c4ce8a1510ca21a43df84cd24a22d6a266c3fd172e2e149498ba724f21ffc906444b88de1aac4e18ca718be44647fd90eb03de22f446089731e1613344c682fd114e123c225462b97ba2e5c3158b5b100e28549284807972e1aac3988b8508de270c6448ca718be07a49488bbf0c2e21542bf8b71078202c491c469f91362efa315cbdd170a18ac4ce8a1510ca21a43df83fd230e1e84906929324f22e9a315c841072a0c543988b850d5611bc5678a571386329c88c86dd0f1a18ac50b8a1b133e26f49498ba70d3e2efc30b88550d22056c8dc469f8cca4a02315c86510d21efc1fe920d0c562dc2314c1ef271116b64a9880b21d10c7618e857c856b3ee48d042818c423ef2118c54722b508564658b6283630a6c3ae87310bc2353454c8acf17a22f245c28bdd0d5606c45eb878f0f8208c45cb828116560ad45ad85ad222a11b42318a091416280c4e889e3190208543b788670a3e3e2426442b597ae14fc5e887c10d562e145678a9914ae0e5431489cf142a08546a588670a3e0b0c0c680671192247415a453f8e5a22c47fd42b58f1e0af461f8771079e278445e89c512a50a065e887c117ba192c1408b5b16e20ddc8878a1517f62d12140c56317a21f045ee8b850c9618a44e78a151b22219c5d383fd24de0a048d98fc90d3e4d142fd8a59028627e490c87290096133c9e0428186120174104911316e108c65e88bd70f822f245ee878f159e2a642378d6322aa4a3c3d492ef0a3e06344e088d3139a0b0c6a541b19a9a2f74325875d0362158c29f8b2b100e2d6c17c82b523663f2486a85fb0252135c26e805f026e04ec48d89f90faa0b9c140823121020ff43c69212856b2d6c595829b17922f443558b85159e2a6452b864b0e620a3c3d182b5177e195c32c8863141227144a98c090c3a2522604ca03128a28244938bbf0cb2195c147875f17a22b3c54c8a5712922d1417c83c7080622e470f90670f96054c033832b123a3f62431c65716562d6c17c8acf1532295c32591490c0a186c69291a10c4e04a46758a14900f192c8de87a305da4a1c89d453f8362158c325829b100e46cc86a85fb2652135c29f48079a9a1d7432581b1100e2d6c2b18bdd05362f245e886ab0e620a3c02c87a3056a08240098bbf10c628244e88d651b821efc6044dc19ee24d02604c05d1e56227498e89f8929322f476888c90f964d02431c86311f3186c86548639f7e196432b8acf1532295c31388bd142e23244e887cb21e208ac5a24807908246f20d8cd4d17ba0a6c5e48bd10d562e143988b9708de201c0d88b2b10c63fec3cc93b690c7295c54c8acf16b60be43558863141227144c9898512a6317c2a9855103de229c4608621017e3cc2431cb5b05f20f1c23786ab10aa187c43186e11382272c4be892d0aea0caa431cacf21d6295c45e891511d20be41e3846f0ebe1aac54c85e111f207bc4c78f0b130a25249c481871e6a04c20d8c7ff1a9a1784398875d04820a6c52b8a99159e2f445e48b8517ba2e5c4038b5b062a0c145df864b10c647dc0d8430588de1aac8ee86171ac61e6460486271412280c4e2899313a225141824c0988de1aac50b8a15138a264c4e88947060b317c18285788363004c6e081b090c735344038b5b172e2f74325875d00b208249488bbf211627c430b85690bfa17ec8a180890b7217042ef8813102e4ed45a283c1054e30443df88b8860b40b42a881c7039243c44318523060a061c7af48079a9a2e5c5ee8b8505362f245e88acf1532295c3258731100e2cac5688bbf0ffe49049404ad188de1aac32b865923ba185c6b18ad10f3228244e2899318112b463558ffb21d622f446487cb252e273c50a8ad0a52f11bc4e18c8918114a069438dc123a630b440c89f9050a1fd43c25241a50e1d74176913b83fa0f5c5b848a985ee3cfa403c7ff06121d746a68b8505362f245cb846f17ba2f44355864b0e62201c5df91dd0c2e358c3cc913b142e28544e28993194e317c2bf885503d24d62420c7a32501189e32b86591f7e468445e884110cd07f613e8e3d03fa))) (q (ReplayFast.packedGroup 6 0x2c0c59c83651f65020e3ad86ab0c4e1cc4041899d1481020e3ad86ab0c4e3efc7dc8731138612f46018953184e2b0425d8af9142e19649bb899f1d9d01f63ad86ab0c4e1cc44e789d513a6270c65384bd12e2261c4de8a191806254c613807d008e020c9bb8aa3092a194c74c40839f7e3ee4041803b157d189e5838b9f171e2cf424a854d253d00e6355875b0e62189c5048a03141a27144b6899f13a232044de8c0312a601f401c82e51fa22c0c5c58b3904423e142018f6d07961d72313c6ab0eb61cc4313899d139e290650a8a4126ee3f463298ece94833efc7dc86ab10a21e5c560802b0052290497b8a3c8c4f1aac3ad8731138612f46018953184e189c9bb8aa3092a31f66828d7b2305189e7df8fb90c4e2be2613cfd116052be65608a1b137a285c4cf89330d5612ec32c86911d9e05f459c822322cd2b0617284bb15f2341458144bb8d5600e411084bb092a124c5608c0c8c4f3efc4ea89d312e226f450c807d05ca22ac47981ab0d22194c5418626897b32244c682ff166e2a8c61343f78ad2209434184bd0112180c2fd816913e239bc1fb821318fa463278ec56925ae16ea6f8d1d50d5647742378ad1252e317c6f88ddb1372273c50a89c5101e1a4411088691bc2042c0bf807e9b9b15a4412837b0d0612f404486030bf605a44f88e6f042647dc8c68043013e489a25ec569104a1a0c85f82ef215628fc73985fd26e2135c4f8864902ea29d225dc03923061c2c55887c91819020e7df8fb9097a12ec041846f14fe2afe3138f86860f44f444b8b6d227a225c5b987ff002644f444a8897108a4aa43aa8731060e158c2c6860516ea2afc2118a03190231665b787c126bd2afe8e8848b084628244e88dcc94f346644588a9e860f44f43aa92a9256e2d8c6ba875b0e6229e42b48b6b16c22dbc23788250f1e1f043d4915513822724615803b0916124c24789cd13ba25c450585b71a9631043b890f50b9a073c5838a4716a60c1c5744a7994f22afc5c18b8916fe39d496581831b312afe6ba8abf179a2e84946926121892afe2378abf18b22e945de89f519f7194c6b94c598f1e1f044f592ef14124ddc4284abfa4d6265462c4a799aea2e3c5c58b4f147a2afc53f8b7717222e6c96186531aaa376c50a825914f125fe50488528a832d845b58b6f08de1e3c3d48cfb13821f044e68a92860f3c7418384e912fe15027c1c01d01f13dd62b186251922173c7c192130b2133267ba8b4e8b9320942e4856919924b5e2db80891ce529e66ba8cf7139e274c4e18a1910ce29e42378c58a5ab44ac59752cb97061f045c4528da51a2f32961cb950f822e6a954c88122794a966208b6aa5430d7c595529f85fe3d3c8c14e738bf639cc301529b81ce0d941ac514f8c2e453a793cf27174d4a663dd82050df94a4610786fc956701dc559528f82ce017a8acc4f322b139ee3f38e7aa32f14cc8cb4c49a1aa27c426f90d5189247da943cab507a14a0631891b30f4e3c7c1528784a4df137451d525183260674092524d86ee4cca610c4d71841490620d806f247315c493752338d7e31a2909c18f2565483610791b3187546863598b6ea33b13fc301516f8fa21e748ad516d9a4a29640cc92b2a2b71afc960878520ee1bf252dc4dd2226296c5ff4ac589ba2b1289ecec901c944ee2ac86551869444e7378c688ebb1aac30b88551412271488c8a03128a264c2378c5f1ac615e42bf8799101e15441cd839902a607243ae4e2b905238aa887c36d14a901f6565807d157535c62f98d70a1e3007427150cb93e21f0a4fac9f517b142065ab8b51169a49b4693502d994e2dcc7dec42324be27d45b1919916d13e2630292bc8b6b005c2da4f5f88323a740384f35a672214a017c6cb09be00ba6f2c819028a379471e4f03a75a2dca4d8c0591361370640b83409b23205c06892f89b131a445b44a3f8ade28fa6c2c0f3007d35de2a68b649acb4d5452c4ceb85a2077411f4c5d828a01ca61fc9d11a95302626b91c2958b28ec8de4949a33a46ca46fc16b02da0d02469c0930185218e91a8e208fe32bd41b48b488ebb0c1c45e457797362eac79e9312860f3c2c183889e87e31e848b640e581ca0fc228cc30f07790b4e16983b8899b0be44be444b86c22d121facf9714b10ad62a68b3685370064562428f9ae62e1a138c9c3124a15dc4c641fd9aee0c4440f41b1922a0af2072cd4d1e0603920c1cb790ca62df2072c29b0e6217840d880e51a9a2f2428c8bdc81cb06c414d87310896158c6a68a5715322b3c5e88bc9170a2f743558ddb07ea2efc0728b5b03fa2e9c24a827124a2285c50a89c5133e2744653894704b236144a98fc50b4a3ee47df8c3b0f9622945958bf303064ac2138c4950c0a46cc1478271142e285450d899f13a2329c4de8fc50b4a215434887cb02fa4232138c4950d56376c4328869152e0b943e58259118626744dc88df1dea1a4407681a91da107f66a680e516b60fd45df87310eba2e140d88bdd17a20a6c5e486ab1bb62b3c54c8a570896158c2b9875f0bc216640fe9251142e28544e289d1194e251c12c8d8512a63ee47df88c5115624741388b2b14b2388406b93551aca135c02f8e6f13f209ec366830b22dd09c647782f92562419c4c2809b0262157c031800b04e109664e18ca712a60ad20fecb5b0ac61cc430291b30c5a) (q (ReplayFast.packedGroup 6 0x34f6227907c80d30acc0344d3b85f2185c80d8d3098931534694868f0d2e19540d54b5f8f4a3d0a57dc6531c652ad63ce923294e7023c9c44a41a0364eb2488c6bf0f4a1bdc69d86f8899b1afc3d28db90df111ae9c58b4085df222c44a84cd16be0bbc4428387070a0dec1ae8039148210a462c846b17c22d1c5888bd9170e1cf483d8c371bbd11ae520842922c64b7457b8ab5169e29cc5a9918915ba2d645a68e5316622bec05e86b304461cf44888d81139e322465389f30afe398c2358d3c96bf00e41778b5f104a13344248c49110215a42dd80df06ba38ba624c56918920762717cb4b16ea375459992df0bef35f477041d98ad216ec35f879d103e1be405381d90bed133644b8b4b16da00e41778b5f1c5e17342668c7d1e663d3e0258ecd16de375435987c120ca285c5b08b3315fa274439e8d809e6722045ba44cd912e0bbc01c85e116c6220462c8b7316da2da45ba8617275a28245058a03141a264c4f18c81137a33bc79b8fab16de196435987c116322d2c6408867099a101455b8a770aa22fcc4ba84bf1e3b09b46994d458ab23512775c20721413b3e28486f69b9b34c466c8d2a96bf225c5af4c599b9a3162766c20d06fe37a68508c7384c6097c173823e96bf22545af4c598d7e1e7437b86f926323e92619c7b30ded2d7e5b98b6d18e62204177803918fa30cc5a98b5116be194c62c8c6d210130ce01c82ef18e6220463e8b6318662e7c59e854d05fe37a263ec6bf0f3a1bdc37c9319041e081c8c64c3399f6185c40d86bf0d821b0c6198c7d10aa28041c083c1018e0d02639c88118e62d4c8c48b5116be4eb43298a09133e42026f4cbc318b22ef44f98a149b9b1afc3ce86f70df24c6410582012319062e24a854d124e267c4c2832b2526168c35a86b7016e062c7664d77840e313a69dd31919ff0b5483b878899f7185c5b28b3316ea153486e8d0498fb2b7c5b2854d16de2ccc5ba86b30ca634ea619ca031866320417f8c59169131ce1778039158130ce5048a031902316479e907917b52b065b18b690c2e30cc56086bf0f3a202c37b845f184d30ce30b91a11581309e6f493ac96072acc43c42ef912a0bba55fc36115bd0bbe44082ee95272e446208b9494eb375430b8b6b146a2adc53b8b3315fa1aac8ea8737044647747538931126e24cc65389bd142e3efc55f42ef912e2da444b8b6d05de172454949ad8c2e2d848d48b6e8ebb0abc02f44bd8c2e2d8a0b2c09f02ca036a177c89716da2da454988251e3a2a4c4f88897233e181442485cd05de2d3c5ae8b55169a46a46b18b590f1a12f45818b16897b47dc2b488250d0626b41868341103e4dc425d84bc85df2a4c2e688970c0a0bbc5b58b0316310bbe44b8b75112e2dac44b8b73112e27c48cf8a931092300c2b488250c0a0bbc12083048a831cd43ae43f785ea203c6198340860b1aac18a85e1146a2adc53b8b610e6a46a46b1830516de1e346a0868323ee285c50089c5061a43b462f42ef912e27c48cf88490b9a15a41fb8d0f14ea15040b980db091602741774c03912e2d8a549c89715252b0658c82f915822dca581cb6316e64eb4504899315f32d847998ade95834eb45048d7713092ae6355846f13a92a4e5a58b6316e62dd46ea8b6519a62dac51a8ab71305290657b8b5694731cf458449d59fa615e201cd13d111600e24b8c3fd1cc9212e7a78cf6907712ac29b45c9904a15a42fe85fb011242aa2bbc2d7047d12f636685691ce60bbc868853325f912ee04482ee860f11bc5c4425985fe2cd2118c2ff166500e689e87550eb60134440803916ae2c2c5ea82311eea20ec9398af71682261c775840305fe2bb450b836512664032118c039227a22041188b57227a1d6c44a8af6846344f444a803917a60c1c89e875b0eaa08c44128dcd109508c65c9913d17022eec4408bd50eaa2f1423792731746416c4c78c811dd500e689e88810eb601343aa873100722e245af82311eea20ec5d5849525ba2eac5898b49130e2a4c17f822315ea275c1b280e7203d08c689e8755060e220401c8bcd0d562d7c5c4875b16261cc45cd82590462172479e84bb097a2cba25dcf3d17362f3435584bb16e9096689e8755110200e45e68b8917361aac5f08b5f0eb62c4c12c8b2f05f20f1c7b08ab884b344f4440803916ea44f4183888100722e6c5f08bc30c2e2e243aa8bcd08de1aac5af875b1b9a2d2417f8576807344f43ad875500722d745c382591eea20ec5d4849517822f2c3558b1118fa2d1a12cd13d112a00e489e875517961aac5ae88810eb62bdc12c8b7290973c7442583f684b344f43aa83070eb637348a54039a27a22043aa80391eea20ec4b88b6b0eb61d543988b4b009a2bdc4c38b6516c22bf424a8dd515be09645998365010a2da24c3c0d50702174c8224971912e44f241dc8250b8a3c7212cc4950d56203c17f8cfd145a2ac45378b3d0ca601f49bf8259133900e689e88950071189e4c3881089770dec1f384ba897b0be40fa897d1382317a25dc46f09760bd44be89c1131e317c881857c897711bc1a0833f016207a4639408383aa010201cd13d0eaa20ec42288971e3a00e45b5407d892a33fa01cc03916a22d3c5a68b53231233ea01cc03914722aec5be8b7716f2060c59a8983152d00e6355875b0e62189c01c807d01062824499899f1fa2) (ReplayFast.packedGroup 6 0x4cec72a50c586121f0c0a28e170dce0ce40574dcf86123d8c6e7801f040e314402d932b07be04f48ba8da304fe109403b84e32571373e7b18dcf1ebd3d8e02c820f18a13d7e851805f027a1b9a734ce130316032c3aa882f01ca3bac7348dcf102617644264e698612428c8528341041e05943734dcf8f62373a709cb63105e03940c58cb70f621d541c08eeb01961c1c2a68e1317aa2f0c5f08bdb1692185c35983f7139e39a437f820d16264e045c44e6989fa11ec28490c113ed384e41780e5031632dc3d8875507023bac06583091b9e1aa4409884d1c262da47348b6c9d870fdc50a4e698ca62dbc57e8b610f821cf48624e138eaa083476681172235373e37b84fd1b9d032e41780e503161c1c18486bf0eaa2ad4763879d15361be4103820f1c26461c851805f25061094290806f0ae2032c2f74e1389ae373e23d85092182280265bc3810f7123963ac837f213d1ee618490a3214a0d0410780d100bd1c1e18483e110f61c1c3dc88590c6618d460a8dcf276242942b881451c7a211c65b827526121bfa3dcc3e1220a32b43dc87bb027a45d465b8e6904fe10940d0807708b11c1e35f87a51b9e11c637e80130df1062e0c58b64853717d41dd418b96da11c441780e51d86222c383818b11022f0a0c5c7bf0eaa1f044728bbd0f3a2ad437c8a9b0f061e1414d82a50286062c922857106220ffc290819f24011c1e41780e508e23b0c4458b6316e62c644408ab7146a1efc2a686d116ea194c3e587c11c262dbc35f879d156a3b1c54d87830f0a31f4703845f133a05e40c5905b0b3e02344c787071df60bec4be4ec39d86285c5b48d551e653cf680482889d872d8c2a6847113262c64445939308be3b1c5b786b31d862cca763c75507853b0e17b89848c3318640d486909bd3106c6f44da79b4e0c440a28f629bd3050c0f080750cf249046dcc4df00c9369e3f482831ebe1b2c6c9c4df0f1511c64458b1916e62d944408b7516c62dac41780e5072a11c45b44ac189ba1f4c6838c4b00e511c65b6861708e228d455b898319a63d5c0c48ac1137535ce1888521201242f405744718a9a185c24c8a3514ee2adc4c18cd31aaa0b1c2388954945f21a443283fd0f7e3a72238ccd30ca635cc2a684990d560bdc517898512fa1c0c20489bb138211c2683c6cb21c9316626e927b222513365cd8bc31e7a2f845a48d350c2e0bdc8a643ff80ea050c2fe860309fe3a0c4f88649077a05cc2f7818b09c6007c144418b89be0a1403740e583160ffc5cb8ba717a22cac5df854d18b22f7c072908b1a0e1aa435586b317922f5c2668bdd0c2e31f486e899d23462192683c3ff18b22f7c5d38b5b21162e5c2a68b4519f70bfc7614c599112316263ec6171912329c683905a98b30ffc5b84c49841a37a2266c7a51b7213347ff86fc87871afc1e143ff912e0ffa5abc75518f90ffe5b68b4b07fe22044458b630d562dac3aa86a916d233ec5b943ff96960ffc5b14ac1933e25ba1fbcc89194e26346d383f687ff0bbc440864b16ca15345ba8d4107fe285a408d25310a10ffe11889848317062c44d881083170ffc5ad8bd1174e2e5c2f08ac11022222407288910d662f5c3558bc9177e2a645678a5717ba1e740c54ac187fe2d6c5cb8ba70a9a20444488bbf1a762f72408cb7107ff0ffc408889916da0c5435586b316d61d5462c481187fe312444c8b6c87ff0ffc4088ac116ae22345b64b5795822e8c5c98bbb16ae202c325936f17a6364c6988a091702264c4cf905b095e167a560c89715822d2a646d0770f092b0644086ab11160c5457b875b1581316662c8b6e95830c545b58ac116e5309e40583150c2e4eb46138d93141200ac4c9899f088e167a408c3ff0c9631245488bbb1726293c5d18b570a9a0be45b6888117aa3b1c4c28811137228545048c8d22aa22449b7851317a5312644b8c491695373635f879d258131261ff82f90c962d8c5b2854d131a26749498b60892f155c24b8df692bf0bc423ac04b04c50ffe881889b05de2e5c5ad8bd1174e00e48a5910311221aac5e486b317ae1e745df8a99159e295c2f08bdd0317185c1e386b70d6a1aac17c854d10aa37345048a03141a264c4cf8945137a416c8aa8f5108be227c45388a30dfe23c44af88ed03d23124277844708ea168c0c5853b012a0ffc958514b85de2e5c5ad914b2205455605f86190af5452e5df8ba70a9a34ec4488bdca2070bbc5b84a258e6e289245fc7c7117d423634580049fd720ac7f5504587d2440a128c73504a13e1e2a791da997b01a482245138a263e1a291c52319790f4e1b083d29fc7144c8464a258dca289267ec563241917be0a285ee888f00ec2234a3190c23f8a24cc49919f9247e51892868103020448f46e786121b9a0efc6c903bd3fae7f591f0a20701648cd4e69861239a2876c6bf2501296e33b8a5a84431cdc1104c8f80ba323a855c58b27793e9e0d08fa6a153209485550a1803e488a840c01f232541f63399194a07f0be481f4f5f8fd23d7a43ac81910e941ee17c936a8a93170c2a44a6594ca435283cc1a123f52b4e1858ad2a08b0acc8eb5031902648da80dc59923913f762b1918e9fa7209c8bd4e8b8d9a3a2a7e8c6c325313bbe2758eee9f670c549754fa58616478a7bac07923013d8627590309e87162c8544e538d7a3f72717c18f2735)))) (q (q (ReplayFast.packedGroup 6 0x2da470a8a15194e090430b8b4b16d621541e0830488af2f4c5e586ab14550b4e06d82ef0c96222c16943138eb639a2169cb7516e62da470a8a15194e12f49d642bb8d8644d2147c2d30779042e36584df1a361f5482440db96ea222c14780cb01b6042c2b488250612207c5b982bb16c614ec5b642bb8576192c5b68b3316c22bf439e8c1885771b0c36080cb1bca010c43a428f8196042c2b488250612222c4f789ad1a0e2104338867516e62d8c5b68b6916c22dac5008e071ac646ec141878d1c7a373c3c3410b96ea0a3c15d8b6916c6036c5b68b3316c22bf45b7810b0e7a1d54962831285770a3c06d80cb104a15a42e68b6d16662d8457e8b6f16321f0435982f70e7a0d7c1118d811832275c32589391c8e16ea085cb3316c22b7c57e8b6b16320bdc085428f9116032c4f780db072a0a3c5b48b630c2e2db451a8a77156e2d8457e8b6b1632343c0fa8df0851f2e645e58b8708de0aea0fec78f1651036e5ba875b111612ec06588250ad22a6c1848c8706fe39a440f828f03fa386410481ff1ebe1b3c02d845b08ae036c1a083c116e616bc32589f51f5a280a4fac85510a627d43c7925e8b5f15a48548602851f012c2b483090d06341c63988410ce219d42d783091402381c0a280af05060a3a515c73518bd21061848d070ad21a0c40f8841158201c40378a2a9b970b9c1304a9b89762a6a29dc53b16d12b465b7919916d52a6e5b68b6301961d6c734888b16d22dcc30b8a9b142e264c5b58af916312a6e51a8a77156e2ccc5b08b6b1632396c39a906f15f22b443cc899310d233946e58fba935b0c3c7d045c991621b8a29dc9ad16d512ee5ba8b6d01961d6c734888b00963b344f7853b0626285c50a8a1b1326249c65389bd0b92192c4e8899309762da22e4c35d111617243028b6316662dcc56f8b1910a20bdc05e878d1b0615fc0f4845f1c110c4e065831313df20942b486bf1d8e1e7498c8a9b1c72180c3008d1b1a3114ee5b4888b01963b0c3ad8e6900963b341898a171436264c4e889bd0a76172432584bb8e1a390c25d470d96c6185c5b9453b9c86181425d86590cae2d8c51a8ab716662d8456f8b6f163234a435980bd236e1c3438984b10afd12ee9bc86910d1e2d8c51a8b3316c22b7c5b78b190a7634a40d386b3017a46dc2bf84af0e250c4e7d4864b1116032c41285690b9227c47418f7b07fa48e44f78313103e170425d830f0086180c226813d12261bda7bdd06516dd3b0e412875b1cd2012c2b486bf1d8e1e7467a931915360c3c3c1823f1d1f1ff41304e6987123e6272ac3811f3138de7708b4a9bcb032c2b490cb0b910c4e7f9831301f2207c03a819d1c6d376614483ba9aff180c8a885fc9aa74aac6ab4c6984161bfa60ccb6d15fa49dc5b74ad584161be210cc2b10431289615983fa8913142c244429b85364d2a3fccd7f10cd0426084885487a70bdc2a68d6b133a24941e947038c2e194c4348c191ab5062e26e92e50c01032e44b80cb16c903c64c989850af20c0c180904081972d8c44087f90196062c44580f1105e03941848b6d16e615346ba8b690e060e045b58617278a453c4288a09140627144c9899f1902416c75c8d5b1ef611a40488c6915aa2c4c57a80bb144931a657d8b6e8ff322043fc8b62916b10fc37147f996da062c44580f106fe032c41780e506122da4381c54d1aea1fe445a8b730c2e0fdc4288a15141227144c98d5b01620d0c0f486df16ea28143818d54916b1fe4423d3c516e51fe62a68d7517722f345e5928d0c2e3b0c6aa43f19772354c5e5428f867a0ef2078c82f01ca062c147888101e10a3e18486cd050a431492187d3002e050c1de83f1214503c60c5882f01ca0c243fc88131cd22104547882f01ca062c18480cb11161fe440980f11cd231a48dd88410c96051421280151caa40241dc85290c0a01a40e083c110122d8c423828f148602c445a8d5a98d32104184852103423e6c1e08dd901623a3a420c145103237946e7860281e31fe440c8813031620bc0728309108239a40a280f1151e0a0c30184d722e903c641780e503160c24065888b0ff2204c734814506fe03c42128e5524720ee4302864b07822d8c63492270162440a634c8190d520cf405780df0a9a3ca44ce83f7051f2f4c1478bca81e320bc072818b06121fe44098e69028a0dfc3ad884d103203c42ec47f98316222c065882f01ca0c243fc8fa70ae2384c40f883f0612431463480770ae2051407890e50162429419f84d707823a3e88990c08ff320bc072818b218a0c24445837f10823e9c2b8814518d201dc07887f921ca2a7485280b107821e8426b8e8f222718145b191039ab6264c504931e98d3051421280151caa0ee40348c688ff305142b8830900ee03c4872833d1c7a14843fc50e5828a15c40578e170bdd03c606380f1015d3e9e41780e5031643141848e69140220549a98fa6a18b1f5414192429f4f137c0c5888b105e03941848fa700ee119403286050c9614841e090a30a1228fc245859f264a26727d3c019084a444c02d91869cd3341c560807100de381a709d10704260abc71e4dcf89ae428a3fcc1450ae20c248e992390c060e9426b91848197220406547078cf24902065c82f01ca062c383830901961d547098e691b9e206436086c30ff2051486290090f66083c4f883dd1f4e) (q (ReplayFast.packedGroup 6 0x351a732c4a71a35376668884551a352a6e54d8b628e0f1f943c544598286106c33c807500ee1c1c649856f061217f422c89f11bb1397e4408c589c8f007c00b84a70fda3a3211bc6c9061e005c96687ed046d390e46f81be9c7310647e94d598fd612843924c598196010462c86c70d921b146ac81430342345a70cc0691011356644b88951116032c3a78c590d8a1b24363881b103201044118df1028a367403c87db151e0a3c70c8e390c86315c6ac4e398b6616ac05783391099386662e8e831cfd37c63648dcf8d8e2802663ccc70ee9305660a8e829b3b10946494d5985a229d268bc07500de0c446494c59912e17ba568cd1f002d2a4e6ce88648bdf010406588230e9e35cc2f7801f061e347c00b8675028606846f845ef8196208c020874f1ae6222c61e8db915261f3c6f581c10916491409e85ef0cd619d468b8de509be1e0c3c68b7516c62dcc5b48a0516c90ad659c82b50b3d17be50385ef23692a4e06588230e9e30f46dc888b0082356403a866b0286345c6f28a9308aa11944f88e83051240ba549c0cb008235640a181a10cea222c411874f187a36e468b866b1ae6192c3928dcf0f7e18042608f1318b213344328a15194e277c5b98a9315a22da26acc8230e9e35cc5038d591bca005481e8a749ab3208c3a78d73003a22546ac4d738a6214d43924d598d0e482c68d4d17833e06846b94c939e7a0efa2f7c7e505061e2c53a84df00850b2e16782cb0e4d0ffe5d58b2f1692399457a4041912a01020e0c27d0f461e12020c0cb10461d3c44581c110321b243628041028a30b410c860313e201e42678e188083206443680408433051468b8c2c8383032c3a781c1104617bc68f821900ee225c21242198432032c411874f0bde0c3c00f888b03820ff4503841102860ffc2b48c93094e0c3c3a788230e4a1cac3df81d503ba0ef41e083df18a22dd44338a15194e27d45b94c938bde0704445830f0196208c3a78a0708220ffc2b481430432007c22c8c9307791166741845918bb016c74042198bde0c3c44580cb0e9e07041fe88230f9e0a147458d590e4e1e1409e8a0704661e343ce83bd082208641e0856916ea2dcc1568b6917b7194c5b245ef81961d3c4118c3d0bde1f6468887250c06128462e45ef9116070406588230e9e281c208819d028617bc1fe8db907fe4b1c30185fd05ea0c44302806f08aa1c9464b87bf16c6316471c84cd965e2f6c5e686ad099938e64338b6516d6285c50a854d130a1b5c7f24c598e9e1fcc37b45ef9116032c3a785ef25ca31622f7c0cb1046281c20885ee9c33192414481751c79356626e87e31895345e8ce8d5884330c3c0658db907fe005c7ce821919150ffe0658db907fd30f62b785711bc917be0a1884100de15c42f74a079a36315c61e87268bdf032c6dc88230bfa180c74184ff09be19246f2817306220a3c2f743f18ede331c43341c18196208c3a7888b247207042b4886d1a120fc43d6c30f24e10fc644b87ac8383222c91c80cb0e9e208c0208e1900f21f640188725094201cc041830f1d3a08cc0ee8e3f077e04f444b83c109161d3c0e08e1b0f1a244c5128c430a960fc45cd8bc317122c4c5f08bcd0c2e11bc68b928887e32dcc4fa8a091326267c6c18b6307e202c41a18381140e2e7c59e8d3715d1281e30b8a051d750fc61f8857b0afa11bc7da43f187e22e82020c6c70d921af47f889f713f6281c0208021008627f44df86170ca6190c3df8d989c33225c065874f10461eb400f830f1a3e005c0a18df1877e324e0ee84a70e551eb6445923901961d3c41187ad1bca15bc6498dcf08aa019430187db027a1c9c32482cb0a1a14144044de58082010c3954c938bf617f40a18d1b08aa010a3d6d23910ea1eb43e78e6f227e298409e92d11925373e44589f101961d3c411872b0e4a01043ed90a70ade0a240a18db91d060eea5fbc4a117ed36e61848c429b132e545de8ba5140a2f6261cc019002e0b4a436c6c70d920b4a3d6d23910ea322c00c8017008648249b942378e4e08dc0ee926523690a6e31991c3182a18d4600827d05351eae3d6881d235a1eac26b885f10da17fa3d6c81f228a30e43d6885e9b072e445d08bcd24c23e3268dc72b214e1c92688c52f0a561c92687c2a91c79338e359877098e7134c2874b57851e38f41878070959b1b04361807095372d9472f8b32952b1b04361807294eb0c4467140cb912a032a51ccd1116fe28e45e242ad90d2340442941c183820a8c15683b694a7039c56f4a2b902a3f0c2fe49ef803e3bca3fbc2f7163109fe616827f04ea1fdc03842b5856a2ce243ac841028648e40f0806e908301d403b8db88d9f0e2474240cb9102032a2d7c0bd06550b6616c878a89772f4c5888b4704464ad222bd2c317250c165298a95159a3032177ca4b151a2b1c60642d3808600fc2e040cb912e032a06dc3611b05032e06d82ef0c96032c169888b060a115c3aa8b571caa12ec5b6453b9afa385225dcb4b16ea1d547a74457809a2dd45b08b6d08ae17341c08e15143626f450b899316e62da45b1861716d6362423781a5245215fa22bcb6316e62d2c5b48b3315be2bf41b28a74860b0b4c44580cb01b60bbc32588250ad21d6c189837f009631245ba8e15060a40b450a430596c6012c6248e1516c2285c4e2868318e608240f4845716da) (ReplayFast.packedGroup 6 0x41be0538a80a09301d403c88271e1e1b14503504190060b243c24fc39f86180a81dce4716e13fae9c38fc89fcb4da48b88ad89f8714ac22a8d7e9f77081c84a4fb58d5a29d48608311028a099426083b90ee60f044f18a0b1a85314e21f8c531ec113ce1848d7089df13cc277868e9f5b2f643568bca9f431b1c36480709f031be440482c920ed3dee6f4891a9ebf07048de4c8d8f3a323437c4f4f8ac6180c7e48f810f460bb44044f1f841e3c7a795c78d200d3c5e35f8c3287eb158c1fa85fc9d932e7c1288bb8892f1ad424b4e8da71e0e7a6b4cfaf09061e1c2818d689c0b19a439c873b0d7e1e748038afe9ba719a44184d6985922022032c889110201945b84d0f85da08241314c918cd22db2626c5391ad101960328ac59112289e4188b6d14271ce45b04a01809a0472399c6c3040a1be2334c7330e722dfa2a4c0d5068d0e3e5b58d4f10621cfc5c042d385da098c1588808846f2f9441a41d9979e2e945c193811619020e1be909e80cb209c032867301063c3c11b8a6505a60e3c3a4916f0b0a0762169c06501062224362856314b6221c339887d1e1e08dc53287e1104e220499485490c0a18c48d9862d1cde022c3c28f2b05460b4c4048a510e621d4499b883117922f745878b5b27722caa2a4d16d1e1d0e3e78786c5104e158c5ff85fd22da06643778a06846f1f8436286731c722b146188fea8107019433988270ac6020c35e87d70e9238ac6848dd3140d020e03286730ac61f5c715808300ea374c3a88a268107019433982370fae38ac2a493350c5a46cc4448083104e22042b18a131fd6315c045866914020b34363886d101235fc04f82b105663df46c7838f1c09284e33988271605280631686690d8e1c54271907c8cd338ac62b86310ce6209c2b1872f094635fc6eb91328a9308dc03287d71c5619cc2b185fb1f5e45b211bc0650fae220443e8673104e158c71c8c311fd612942e085b70b8e284c7f9894f01f217f47e4801b0c0a18b46878f3d0e621d4450040a5828235fa041c673104e158c9a68c910a9202940cb84a5094631340218e73259a38aa032c563046e0194312866919222ffc86a8f0f0332129c62b900080cb08dc3f086c500ca209c2b180831e1e299452d84a720021c9462b82d70ea21ffc0cc87851f9209ec11c4147882e44fa041c2370fc21b140328827110219dc33c808300aa22248478e85028e3d7a742c7e10d8a3a1426f84a720020b443ff87849d0b1b145434e47a39e20d211bc7d7100a08dc03285631112374c6ffc82710f22c0c6ff86c7140d38169d78eaf106937fe4138879083a2c0c16b84a70c85374e41380771d9933f6530883497ef28dc88b806e94c3279439f934e946f1b1c364806e8ddf1bbc0094a27904e01dc0cc8d7f0c06007c3638455207508de5138749046d289e3eb88810cf219dc40291b50e3e38142c78b8517921d0c587458f8e8220d484e8b08828f01342b1801d0d8e376453e93550c0211342c78147247a30ec1c685dd02c60472402c8811d911c7e41387ed046a1c9c1d3ce8d0c8508de41386770cf2391c35e8cfd08fa3d7a032c82700ca1b143f08da701062b14787841b227d020e41386770cf244fa032c8271102158c03287310fae1d243a882371c7228dc43e841b08261ffc00980830c0a46cc31682e3074e1b2438f85f513b62014500c8311c3120160678f3c8e3f1c5440287310a6e20c448d43a78fae209c11b8065146e106c71c87510ac644fc1d3852b0e5e077c11c43a7904e08dc0328a370ac6180c1d8911085c71b1c5fb80188107158c2fd85fd185a289c09e83a70766020c3648a008107289c89f8a610a56133c902805f0106476211bc0650e62209c44085630cee19e47238237236617c41718dff08323d3c03842e38fae1b1c83c8e8504ea0b8c3ff82dd00261c7c22e42378cd201943a88749110222243ff80130ac630ec78b4065904e158c11b84d91f5e019433b867915a24c0c3eb8d1b236a29f485d8071028a3f7226cc6bd08fa0aec6e9881e80cb38e49948faf1ab2019211bc8270ac608dc71c87d710f2106c8da8d591ef617ec61684d89ef746d42b191b32492343a70ccb8517ae2f245ee8b0f1f3a1ab46f687431ef62822687c073028a180c292852b0c8608e417688090566343a6acc8270d8e356226cc82709b1374e1888de489b3344436484d890e306cc6e94237904e220433b86790cd208dc67e87d7236a22244388e191f413e9e04588089f43158c61d8a590b1a177406480710d8e423c78b4847908e2daa7cecbd717921e3c5ee4f1796e22dac58c8f1715f91d0639f874115fd38668d9862d0be609d4171808b1c320eea67ec6690cf219dc41388810d7a30cc37d8f5f1a3633f41088e85189a3e6611a812c9ef7271436f929d03ea2caa739ce7309c635fc02d91429ebf19dc33c8e649e9f0c446b84f3d861239f41ee82a507793b3643c81991afe180c761c45514f93aee253872496071fac5814e8d8d8e129a740ce8121613a1633b867900311b3e2e986ce9d07005400c803c9d0306fc0b5816f0b212c7606485929293174c2b190af01aa0e044a485d307022c74009884c957b2af42c94a5f9412329c4cf8a5f1d311bae7d787871f5e1bac3c54e7f96da2b7c5b28b6115fa2ccc24a822306ca039c88491829a8f0c3462147e58fca))) (q (ReplayFast.packedGroup 6 0xb667a082d890eb067c34046879036207422e46818d0200e434348738a9e15345ce486f87ce486c02f4859803a03fa413c19d084d1fae4e190cd03de1cb465386ad1bda350c8ac8319079e26344608eb118391f860f48cff0d521b823efc09102ba301a3eec0d70702174c8d881268f8703cc8f5920b20e11eae1848341214a035c158805e8e2f385468093ac8d432cc488a8b148b6b2d6c81f8b2a899f1af46a4447789de11da183cb9b060e2f3222cc7df172d105e10786f8882b04c49c443a38e9a401a10cc20b18a106fe3c98795118100e64438038828f1af491540e58d5a2daa01cc8810071020e22a84a6807300e49d74065828635fa01dc7b3101100e60df803b0072019444480e480cb00e40328ab5007200ec0a3808283bf1af476b4065807200ec41480650fce13746589055189604f40a283b300e639bc6054065807200ec032814788261f747154065871e019401d856910fa06fc85f803900ee10547fa84a50fd60b8c20981df082a06fc0328073185a27c414487c3182a38f2072d197156638aa01cc03b105206fc2b48415028e00e443e8859033a37a453280e5090a31ea072c039037e105401d85691052051c43e8de91e1e1b145328417261608da01cc03b037e10542b48829028e019401c8c970b6e03d42ef4039837e00ec20a85691052051c10c8e2b0746222407287f300720e3c8688ce70ded0e8e01d8569037e10544148147099e08662b4819d03323f0c63d4147802a30e2072c03b105215a420a81bf00ca086443e88891872050c22c801f1afd00ee03283a3007616d407288270fc21a841d1803b037e01942da80e50d8a10540a38b708d4313743628c4724de2a1c7a087268b6b16d41d1803b11122acc82a8813102a296a33cc13103920e7a2dac8890b69051e4138f0f0fc2051a2dac3a30b6a1afc01d81bf0cf200e45b68b331cf24cc458c871715f919e61d1803b0b6a1afc20a87e10e9232322dac67900760e8c20a81bf104e3c3c53285b5094e37aa2dac6c50fc21d443ff84a70f0a400414dc1dd047100ee1d18415037e01942da803b1ef61f9c26e8c4b25ca4b9c30189f1027a051402f86a113f100ee43787ab1236210420d829b00751a863658c208b6b0e8c0df85b513fe204c40a887310ea1374350878a93ff0e8c0df88750fce137462592e514b6180c40d8145158121d669c85b5874627fc4098815102e16d43f38e7b17fe01a4610917e8b6b27fc43e81bf0746019420a87d110ea205c40a88131c4609f48e985b5184219224ffc1bf074621663e888788f571f9c42c429b8286078414d806f0efa29d214dc29b0f5521be40a8817228a21bc736485989ba312c97292e7228a216413e8786874722241d1467796720d8c58f43a387462dc2267c827209910763648a428747019443e841d227a020c5b78b6516c615341c78b6d16e61acc5b48b331696185c33b82ff0f1a0e8c4ea8a4113fe117c10686fe81072ccc032887d083a44f41c78415037e20d41ae8be5239e27fc7758c490612020c22c8e830f72204c40c84cf1505107620a81bf104e2b3458187d710f21074413883510621cc47668819187a1c9c1198a5c959b209c0df87d710f2106c20a88310e6246d46ac8bf9159a08da5fccb6b0e7e2d82566c6bd104e01946708c4f040e30f2541c81f1506180a54ac2a505112a0e0a28a94945708341be833e8077050c20d8879102a28ac31985fc806f00ec01b905915051fb6364823300611f7e5c2846f17911c7e5c78bf91771105644084148cef2dcc59982ff229e2d9220ac88916e219dc3f48415037e22245b28e2b1b9a0e3c36290490ffe4b0233bc889144e01940df84150e3e21f43f687df1c560b3416b888900f220a42b480750cee39cc6bf8c7b0b764acc2ef8ac510621cc468f8a072416206c09d883519fa163c1ae92f923be096a562c6bd22191fb64448b648e3f105420c87df111238ac5b24415a75e1054562467991120e3a32acc510416017a2f9c6551cb11056032887d0b3201d403c81bf104e3f4c71c87ed082a0b5c33b85f30e3e19e45df8b9716b62f5c5e48bdd168a3e742a686ad0c2e454a38fc0791d0a412233cc8310e6237fa33bc01d0d8e1cbc339c56f08aa451a2f9c6bd1d2106fe33c8677037e222470341bf910206fa197c0371be906fe44480650ce606fc6d3864b065e039443e913d0e3e2da45b28b4b16e62db42a68d4f0be62c646138d3a8e2f1e7480345f39c0a20c2197cb71037e209c362908f18c106fe4448881037d0b2630b93ac837f019433981bf0e2e2dc419783090832019433981bf227a19e433b9079106a0d7477582c914ea0edc1df8acd00e2428c2f98ef10f6211ec63942c988320b441648e47190641ba83cc8310e8319a45c0873f17891c7e0328b628e2f289c072432f846e2dc20dfc6730e2e1d2441386bd0cee19e468d8d1f25a2423c981871f103e345419781bf20751c7e33b86730cf21c5c3a488270d7a346c9818d1f211e3bca38bcb6b0ce619dc38f871717ae1d0493447178ce62d9403286730cee1c7c43e907920fa2efc5c28bdd08de1c5c8cc507d8e8220c283ccb97166e27fc41a4a81a66e0e8a0dfc04d0ce601942eb86790cee42c40df816302d6016c0b791e10c0243c4540506f809a175c85881bf02c605ac0b691e120de0ee238fc7510e3d) (q (ReplayFast.packedGroup 6 0x2d8c025915f06ae204470a8b4b142e0bfc499899f06b616b674c821b09163a3c32143578cfe158c1848c430d8e33cc54542b1912a225c44582b116e62da401c85ac8563222c44b8b730c0a0d5c1588a010c161d3c4118897112a2d9c2b185910b1a17dc067896b008638c499090aa92d71b1c4b545f78ac60cce18592708563225c44a835711160ccc1588b7316d22dd43058d8f0b8a174c56f8b3315fa2d945b3836501ce194c2b189a91c2a17dc5a549a98612310c9388dce85630d5c2e2874f10462254302888b00820ac400f86c70aca40ac2268595066a207a158c6050562206436286c9042601742418595019e27f454589db13510ac676e8c2903aa0aac1588e1b20550cce1ab85c500821d3c411884906660cf419882af14861074614801f1db90cce1ab80411092291444b8df10e9e208c3028357109201045228a8f0666160440f4b1d97b62dd2547c343244e20741858595205611346f2496b889a40aa386cb730b5b182c5b34357910203c644580bb951e225c50080bb16e62dd444a8a4100821d3c72a8823112e2adc53b8a3515be2dac5998afd16c62d9c327854f06ae37ac5b786ad233236643e38a0914061f140788c811cb623321abc48b16c2011c3a1846f12d502ee3a7889700822a3c72a8a1f0ad2397c38680430176282495e40bb96e602ec5a540438e9e208c6f586c50d06351c02140bb96c624cc4c989c510222adc53b8adf16d62ccc57e82ff06ca0d5c0708b610e8611bc7988f390b5a15e405d8551201d1c3644b870d14011c7e5c7871f0af12a3e44a889716d22a3c72f80411116225444b8ea9062a2dcc5b58b3316ea2d8c5b28b6716c211bc82d898f132632040d34add933e285c0d34a8f912e4e945474ad3912a2da2547c89500821d3c411889711162dd45b28b691022194c6698a17142a267c653859f091637ac5998fbd1f5a33ec5ae4a718ca6334c6368f8c81cb03945b74873877a0edc0cc904690d729c44398b8a9023199c5a547ab9d2e2d1a339cd3517c11766056886a8afb2ebc5da878f17610cee827857d05972e1c2378bca815b196c5b24041912a01041038f1b0f621ebc3c6874f1dd61af4628830b003e225c4408849265602b406b8f910b220d1473e8f790782385450a8ca710a62dca056c6bd189d010605682cb094602b4165844d1b7a208c35e874f0dee1fcc562823900ea086c489878d1a2a222c440848b0f56225444b85d91f820d741c0833706762a3c0438673008228044088b7294032254701481196c643d45998a01141119ce31f8b7502ee04a456e42cb8d7a1d3c41181df15a60b2a2ecc89510461d3c05687ab0bb22124440888b003a1af444b8dbd0dee0b2c026878d12261ec43f980d1196e2b1411c8075151e03fc08e81a50ce629047548e030d2226e44db8ca7190238545f08811173529c64398e248f57225444080ad0d7a1d3c7b188971ca611f42b2805f0dee29a406b89b11f221fcc2e288490ba616547548edb00d2122c3d58e15142e267c5b2859f0b4a15545384add96ca2d9c32d85550b3e26744c585e716e6183c5b14a019266267c4728add16a249b469b48e58cce3a9a165c6bd140102b658e86bd0e9e208c6f2830d11ca3d8c056891300be1bdc28182cb0fb21f6c2539136815b1d3c35e88231bca0c3447280ad140340a40ef40ad912a222c3a786bd10463794528830d103e15c4520863f163a220475480ad0152028c2a588e5112e2e74500808702ee0f7c5f24a018702390c5004be596c62dd45b990dd1c292e7658e8077094d2c763a786bd104637942b68d4695a71fcc803492b86f62da2165c72710120b2c11c48a986fe2b4c1a080cf00851ff681f8b4a890b402485e83b8834f28244d58a97146a2adc30585550bce1794085c85110aa13b407cc1552371036606c864b198a037c07c93ad0c0a38040588b1d19422f9207ccb9d141103662e2856117fe02c42c886050e2d02762e28561104a02742c885930a12120c00e844d1d4603e40cf85b6813b17142b0810b0c964744662809d241e036422692fa82171714412884d070a222c5b9810b124e282449589bd124624bc64089250b8a2094426838516ea3e5c2e28825109a0e141ae856116322ccc4548b3308122dac7fd8a77146a2ccc5b08b6905ee40cc3fe8fe310a9042e44585c5104a21341ae83850162301c7cb804b16ea2c6455b8a77146a2dcc56f8b3316d62da417b906b06520c9c72b81e9053a1ff40d389bb137226dc6538c8110a221a443292bb0f2e1b641fe87bf118226140858eb116cd042e2b089ad19623d3c93c810b1c59069e2e28825109a0e145b0888b16e628d453b8ab71dea1a4445e81a7090a10247f147fd8ac21814305909316ce3ebc30044858b8a20944268385146a29dc1ae856110d2285c499835706aa037c070821b198a16f4812889f04ba14c44c2843b0ffa0b9c2ad8485236a19d45b34c0796ea2ffe70a8a17124e2dcc5f2c42916320c9c1e38b4a973b24cc58e4ab5956a253a58ece3716652c0e3029092959b36fc02f4ac18b8a15844128fe119892ad603b819f19ce4742559c561104a164c907809d003a2a0e662935b0b7929d62e98567163929965a48bd5044643fa52dc1d51db9124e247849317e929067268bb51782181c5cc49ffa04a1ae43cd49f99ff20bec3cd86bb1319) (ReplayFast.packedGroup 6 0x1c461b382232271147e67287c90a3e1c423cdcc0110bd1c7e79b85b380fe1a4201ed0610cb63ba200cc9931dcd005e24086f6802b20d470388310e620d7400c8017002a00f479185b322821cec63b89b28b670d7400c8017002a00f479193670b6517de2ab86b9131916ce87d89b28b5b0dfc01044f38b26142470042cb85963ddc5da403f81ea03cc568803e88df20ac3928819242e21b2211c82b0b66067c68d40e58b8a0e043ee80d501ca048c093888d204d0fce40b8d0286af01a40ba86cb0a12113c473805e8667159423e859500d21bf2048c37722ed00266538c890a9e414442885790542057427a88bd1156014c46c896313ce0d5c00480c106360ccc4ff898c80130024048896886af32242a7857909ea262c23784610f360ccc0608091011e26343b38f86866732242bc84f51ea227e444f42b18ca619345a48039167508c62b08e010b2611fc3224159a18e33da072c561104a174c3ee8949243242bc05dc5090c89010e802897e8083225c56f4037806e225c7994037912a225c5b4874f1046225c02082b100420dfc4278861017600dc0218381112a03940ac8d1f0d92007c1848861104636e42b08f791dba07741188077094e1c943df887307822a4a118c1dd0612109471f83bf07be0522072c315019e159c07286c51b7103965b58b67109e193c5b78b6115fa4aec0728ded0e8628241998b65138a171455e415990461d3c18a889700822254158802106fe213c43080bb070200dc0218dcf2056482c1ab40438612158c6dc92710d8e010c50a8ca710aa0f040ac8ff11bda26fa0acce131b1d010e2b18db90d8a0c24938884f00860ff495d8b6f16d626a491c84f31f69010e363856310d2219c32587bf265228040678e1311f6388201bc02106fe213c43080bb06ba22544118897006e158c5b4804302b22d2a021c2b100821d3c411889710a2108c3c68deb0d8a1f3c02184550f05056643088111406329c6408cd3046221844088b651666171479f403780421d3c411889706ba0ac444a804116d2056401b8a031902385201bc86108462ccc36287cf0e4e385410d8a17126623945a54021912a225c440803716d200845ba81598c9e2d9a010c89711022dd444b888b16e605641f985f70e9e208c44b82b10042010472a804b16c6108c5048a03138a264c6408b6b16c22dbc2378f310d5a1e3c54f80b10dc61d0c62a81e915fa1efc913834322be16b22fbc5690e9e208c2fb45ad861a48521f9c881112a00dc44b8b6907e60c1e44b8b6482b300dc010888b11023f04158889500820c2472f8ea90b3216b41838bc102b22e3a183c71f10c6214450489c5132622a43278d13060e3dda454cb8d16f62ebc5d88f3108de1ab405886e303d20d0a431cbe10c9e2ed238fc6730c9e15f201bc021112e2d8c44a8897006e2da20acc89500822ee40108fc10562397c2d68bad177a153c6f68cd90e3d00de44b888116ea225c158888b16e60c540ac898f1912264c64089b914123784347885110aa13c4150803714ee28d4289891e806f225c02082b11f82222c01b8b73132628245b284230b5b1d3c4118deb0d8a16a46dc4159912e00dc5b2874f1046225c02082b1111600845b985ad0afe05640588a15194e21541e0834106160c34211920b1bd516b67088b6a82b315e42a78e151cbe2d9a01bc88b112e2dcc440889716ea225c44a82b1004216b45b4810110c628245018a0d1326267c64089bd1e6e355466982c716c63d5c34885991ab600dc0ac807e90c71d3c411889700820ac401084231bd6122c5b08b6b16c63e34237912d133916b644b88951102222c0108599062a2da45ba8a9b06662d9c4cf8e5f142e3852010c895112e2da47e085c51102225c58e802087e7194c5ba40219116220444b8b7316ea1d3c44b8895056222044458fc121e617145b2804b0042343c18a83f326f21a443478863142a329c42a885102b613c45998a350b5a0e548dc4863862a38541998b670ac646cc6dc89a90d8a051443143f3856201043a78823112e26e44db8ca7190238545b583091bda21545b783c11bd62a144544021862a225c44a8fc11102222c87985c500420d5e5ba8b6916ce2d9475483338aaa2dcc56f8b3315ba35aa010cfc10e9e222c44082b1112a010444b835714861efc3e780210d8e276c184881116d62dd44338a15194e0fcc5b94021948a171419986c91fe227dc4fe8021137e27ec3298d988667158c52288230665290e2b18a451046290c500833386663792521c5630b8a208c00f86c714fa1c9c22684a11362290c34089db06124cf2521c07504710d5e0208a451f8217143a7882306ae3b0c5008d111d7528063648a371f4201cc8da4357808213047e0888b1102225444b87bf0f9e0d5a4edc56318850d5e5ba85c526ba28544ef8b6f254a2dca158c8950e9e208c44b82b1190e0d5c2e292551a1917de6f584a300850d5e445889706ae2dca25ec8190ade15c46f282331db90d5e44a889716d20ac4411874f190e0d5c2e9889709790d5e44b8b33112e22544458b6906ae17dc4ed8e5f1481276e3028b730c162d9c2b18c2d135117de44b889505622da43a7837f1102225c02585ad95be2dd45b28b4b0ca6039c6828a171266267c2d6916686af1d3c44b8895056222041bf888b16d2192c70b8b7315be2dd45b2861701ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eec3468bc2946f085c3e0889716d926a61bf85631292174c06a90af102e4be469f83428fd7291c5618a89173e4e3459187eb139d175641285c5193913367198d570c96122c8e842178b5a085a158c81b1bba356210bc897099a32340a0804b0b8a0ac442482168b3727ec32142178ea6208c10b42b182821334646821b163200e444585c50b9e2dcc1d382b1166620bc6358b7514ee2adc5b78adf16d22d9432980e714be43fc45f8933142e38721d3cd1f1665085e130825f190e0bb410b42b19666171401c85cf16322dd456f8b6916ca039c6aa8d7d21fd094e59e82b1167105062668253074e1f6c3ec8140874f094c3df84cd0ea6208c821838506ba356c646856311162dcc3ec89fb0b360e9c39585d51db90e9e01c8563043626a4325819b15f228dc30283a695f3280c640886515ea2eac52f8b48946f21445b786731b322daa4d4c233135202962b180a50c064b4c90749a982862be21d3d2350b1905060a0801484a71d4c266859b04a601e411a83a722f9166e6ad8c8d0ea600e404e86650c4a3aca129c4cd0ea6208c821838506ba222c6ad8c8d0ac600e45b9825310361b1c6ac8141084a166c7d784830c5a4304964459b8b2602c47cb848516d62dbc58c878f0ff905066ac86c91036222c01c9043070a2dcc6ad85630282029432581a1146e324c855858d0c0a1c5c7c8425386ba158c39387250466094c2cd8077094e175698189a88b3700e42b18015247e35cc68884a100de386c91c878d210645cc2c9860501624eb43fe8a03165e344c2cd8b1e8ae31d4c03c823522fa190c3638c97094d133601c8c59019615c444b85d50b5a222c64b84cc8bab0e242ea9042899b13344088b69205a28546698b6495f312f403b80a51ab237ec5fb4571912e3594445889516d62dcc7de8a0913262da458c8b630c2e2be2052c571003a01dc0524d658b5a032a262c81b061613126adc8232135356636386c900dd2fb61bf8bec9a8f128c53e49a7877a0a3c14445a98ada269c2d490429a73100c7b347e78fce1fa400a4d358d86488268fcabf1631346e3278e32898b0c34905902a85932dcc5b182c916d1130e26284c2976b2ed45c64cc999922e6a3f7c07700ea1fba68ac6c71bb102be057806e946f3e6c51b4d139e8e2c924bcc169210a0ee40f182888a37146c137891d12f2019c32e8eee886b10d44044b09961a1e3c5844d0b88fa1bf25f5c37d17d5252e1d0894b0bd5340e58f8eb50ca600e45974cfd81ce0d946b58d791dc133ce6bd8d8099cf128c0a34cd9a12e179a65bc01f0d8635da658c1a10d01328635e8db68f770c2c186806e882f1eec20b4c998d7e1e747724c978ea639a24a5c98912952d5e5ab828f03c60c46188806e991b0e248794c87803e1b2476e4c838d7e26b467a8ef3062211f40374c7f89b23bca4f7c0310e563b7498189ee98f71f4c3ea801498ef15b42674c739146119c4524c6786120ef2632c8190f0a14bc3c44c498fc6319a621c7850f161404270456d8ada15ac0374c3d8a12164a61cc0d302ea164261bc5d30702035409142cb904a12946b991d081f3153c4dd89b91326329c4c582cb1c163194874885120a2179c56380f8985b0ef41db8199084919f633e8014984f193c6cd4c2182d2017a066c0cd00dd30568e283b881b70bdc06d48dfa1b643220dec8df037914661428518980f182c7ea8e3a8d6b1ad477e4423a48e108c8ff4bff8c6e47b25f2c6f90dee083c23f805e8c73035c31c859097c3005411c90b697b735cc68d40718e9a01c25dac64f171d2ec65e68bb90c9e2eba5cec6e514952d7640b833e963b10441db4add88220052566c5710ade01ba55ec5df0b75142e0d08dfc88eb430c41a40718d7a427a010c4751516142c286807106ee0084553c233153707fc547c75118fd01c606785670b290086010847506ee01bc2b28a9b01aa0cf402587512045008623a837706820cfc06781ff004201be037807080430ddc23a833f03fe0d0406790151516142c28685010d8e159422e858d24160ddc010889b0bb92a2e1bb8e9b07ce2b3223ac3771036205c185830d0ea23794545889108ea11f4285901310de035419a8abc88eb1d4440e837705e22a3c286859501aa0cd423a4a8f91221d445458dbd20260ddc437805f01aa01ce0258d0e80e301cc038801495172a2c19a830b102e035c06a80cf0d8a0ddc6f28abd151e2a9a55ec50b154f017c0258d0a951f205c36287e5103a1404844845d0e46012c12f4a8b8d8a1d445478a9b102e1f948d28a8a95370ddc1a0924d00d2142c2ca4a8f902a20742b3856526da07fc6f24a8ba49a1f3c8444a439e7627f444e8a430f3a2f345ef8a459ac22e22521c9fd05e21f3c3a888090d8a45ac3c14a018f9e1b143d0880909f61e0a4ffc1370c0127f644d8b7493f71f6c3ec80148b372c5458b84290b3625f24fcc6c51fcd27de3628e8893cf2f745498bde937f193c72d82c71fc5166e640892f152e166c770415786020c0c45384c702ad26ce64c8ee093530074907497f83aa08e24b4c54f2299247e82f8c6d20c11c466ef8c370e21246e5ba803916cd23ee305880b194e262c42887670bc9239e8d98d64858f2194163886891cb196c55348a9969241fc59c48738a161632436c58d0b22142c394401587ca005448d48638f262142277c4ef0af1) (q (ReplayFast.packedGroup 6 0x2c244238d6c8093213c33986610f5634140248b8283a700e43c686891136213c3d58275081e005428881d304fe2e820e9c9fb0ad22fbc47984a51a12180c32186c90a4a074c11c427584ea07f44278e790f5509d601c878d0d12226c4fd884f0f560c241ea8bfd076e04f45f78ba104ea144413fcb83109e19cc5888661005a012430e82ee84eb005434082e904ea09fc404850500bd2fbe4fd882b1a8e05143648d0915a119be0a18bfc85df19bc72d82ee8d13213c3a888470d112f1e44d866096b32d643c78b548cdf1e5c3c98bc68cdb19b4337801485df0b1c1774bdb912e4aea5e7c9fb18ae190a5d8ce5f0ac635fa18bd2bb11360c5a5d5c2f10f1a2e966a6880891e719d4338801491772f143c78bce8ecb4e8c6be8d048cd32bdc6db45a9905616a42de40f3905616a492385b701ea03cc5ed45a9905620645f7856c8ae315b43a88aef007e128c5638a4b151a213c1ae87ab1cd23e749a78b6b0f76031c0d980af024248b409f85c70b9615f4520888916aa2e44004867317624d8225cc84f06ba1d444fd801515a208d484782e70ae2096c40d8f9d269e2dac063820906820f542159350807f128c252882b007d11de577882b0e6211dc07a89fb1a8e190c1198d8488ef2bbc1ae884f09723e7423b8b6b0b3f222433944b98b5217349234477909e1eac398934f16d6226c430882b08ee192c5d884bd0b8111de1788aef0f1a11dc4348865152e0ff43df8b5508de190c40483d50a5208d4438801488ef20ac5778ca324be19845c88ac714962a34427878d142a286c00489bd0afa1a3c11d853913f6202218bcbc70f261e545638a4b151a19844278b11005a012430e8865117a40e470e87aa8093198450b8d61149600b430e8b11143626f49bc8bc7037e22ec3ca899f1ea6185c23b884f106219a45e28a8d0e6228544ef896d1266182c27b8835108e09043c68b6b05e211d40808049062e05e44fd88090a721a5425c817f02fa122c2d08643101e086c1ad87aa862f1e5445588f300a625ec45e8f53207206ac34a8f6f09660bbc2cf880b1a8a08be1348d32805b20d45888661005a285c50a8a1b133e329c4de88311ac221549bc8ef50d1e1a442598a4b05422eac2d288ab020a3dfa016c84f106a211c58886610f1a21943df802d0d1e14e44188d610e622dac0e9c2f1101100b63308b1110ca2e9443482c7109e20d442389bb137226f44c9899f194e20c46b088550cd22f1c5468a4b158e1d943b08b6b03a63efc731802d16aa07f44658e7708e9074e3c982a1109e211c12082ef037e22f476883d1081601ac4848d45063e0c5c11781d2974b1f146b08bc68cc319845dc42ef85de2f1c3cc830485df1e543c782ee962316643298ba4908f2c444238b08974b4984330c78f177901ae330806a97432e943c78ba097232e543c78b9097072e0c3c78b7e96232c44423c8470f560d9c6fec8971f392c960ac8ba083fb07f45924aef95de1e3c5754dfb9da2100c5374df59bea065c00d4df5a4ce065c0a446998d324c0c2c64df199ca1f248254de98e9a44f26f2c1ef0dc131d63e48c749bbb1d441788809113645aa47bc27311ed3766341806e9b2f174c87c49cb9b2e272a6e7c6c100dd36fe3058da89b732b042c94da98c9a36a483440d98b8a20944458313193a225c1d380d89b6f225c5a54da78ba621326cfc9a9019509c60f782711ff1363e6408e5a9b171eec1a24d7998a20fa45f545838b06081c0674d77816202ba6b4c1810355359632c90d280133224004904e84e3202c407827098e73d1436f86dd03de31ca6adc187031a4c426acd115129b25348334d3f895e15e269ac0cf103d148e7928522834f194c0d3446b8b3211aa3efc0270fbd347e329912891cb1acc4724cbb8faa35a2473c56311cd25ae00f896a8ad715ac65d4d17803e34d2388c73b0e2112f62b484bc859f0b3c8204bed827e345a4fbc56d231515be5669320861b158c186456786162fb2171c7cf13ed03c62d680f081bb15bc17140cf8aca0372037c0cf00dd04e609c806e826704cc037413f827e01ba062c0c500dd0326064806e818f031c0374145828a01ba050c0a100dd029e053806e8147028c03740dd8ace01ba04fc09f00dd02a6054806e811b0234037401d803a03720a6c01d0299052600e814881f7007407d401b8036052207fc01b01fd2b0e1bb8ac29a270c3c67a4cdd82da058c28c4cbb9d3e16da16ec28305b9325e85980fa98b3034c2e9811e88d711ac9bf85a11a4e039c5704c3795be2bf41b28b3294a32944542806e8207088c499890f06ca091c0818358984f3b2c8f9413b827601ba188c54d19750c3e187831097ef481c9124bab82b605843484a7580420e8a3aec0df21fd0c3606986310b21039606a83810ba601343ee8d9f186e064453a80e501fe261c186847f202a1d741a140e58ac2039253acc370702174c6cf819114ea486407f490d8c16309a28fc2f70d560d7c39b8d8a848b1cdc111890d1262273c50a82452066088428f8080881b194c30b905b131e32244c98c811372282443482c71dea21547ab840c8b67194c4c78c891326320465d89b91bc2387416385b28d4b265478a40f381e647aa072c3810b9a42bc07286a51b3d17be66e8324859717bc16592bf15f3128c2114ac387d210e2503c1a1140d291e06a90208d1b) (ReplayFast.packedGroup 6 0x4e243078bf499771a2c60e4c998d7e11c25facca721d60f1c42a9115128e0be42ba80b7131a04c40c290672562362c0e84a07994e0f1c42a8613222a13dc6b7894705f2281c5fa4c6f9fb2419a5fac2c913191a766b78ca7078e445442a86130d3a06fa482cf5513190dae65391150ae61e541e38d4310aa181427b868b1ade249417c8c6f18c60c9c1e28c1d016206fc77f85911206174434e800314c60dac0fd469d89ee35bc4a383c705f21a74503898c8d3b1aec3ca89048d331a7434c4a579532295c5fa46d9910e1b62607c6bf181d2d0e1b18b42975b0d8c59d4905928e3bfc3b48904940f178c75881c920f51b6601c8ca7078e213c36c8bad10aa2224386490582560e7a36ccca7078e31e44448b688027220400942c9853e47e4665401380263e42143cd73140d004e44a8e03059235bc4a38ca7078e213c17c8e63222a21543c684f70c0a004c368828703d200a414f8e091932231448280050482225c0fd870d03923dac91a4287994e0f1c42a860518f20b2449282f91be60cac058806d062a158c2c885d3112e0e9a009cca7078e215488a84f71cc635bc4a382f9005a1d7c0098a4b210e3fa47c54013994e0f1c63c801300db225c5b34013994e445401683c710aa18143c682c9124a0be41ca8563005e1b6419580b10b2a380400984831f5e32ec994805b00ba2f147ee84650a6a01b414386ea8db3329c88a83c710aa181416485631ff61d7c27b8e6318f235bc4a382f9005207bc36c88c5115624744779389025217f432582c5080633ec833809b1b8536ae1b08daa9b873f646c5c06302610b2644b8ca7109e0c541ca8895059135fe44c8b8e9afb21342c8835d1c891f5e36287d69adf2adc6b78897159d33466688d549adf20d4698c3631561332e36c8fd686d70dac1e38fed1a5e3d946b78a7a888711042214cb5a36635c48048ff3198901ce3ad89a900e532b63a28b88995305141de4ca3861e0ef210cd1b30c620862617d30d1821306e7c88b1306da2f7a608cf9117bd30265a48367162515be566856f1e2618025f7c74922792f8e3a8913c97b72074870856c957b20ac55e4bc7994e43aa5c1c6bf170611c25e2c4650d0217ea5d5c5910b260d5c24149ff959a05d40b889ff09be02ba335c625028619ac6924ba18192164a5c8c01f0d9a14ba5c1c2010416017c09d8fc896b32b340a2860118121ba2056c0ad10c92c9668090c8815b02b45b34b11861e207a584c47d1a251c762b285910b1a034c600871c8f5703543d54b038d8a4afa2bec5610b8a20948e885bd033e15f2577c0c90b210fde1fb89ce9537066400d4a73861229441428c110a3114be3c287890a5e1382523c2f712f9284e35e900693b701bc1a0494d870e369a13ac5610b8a380413a8592923720642b687250e4e129460d48bb931e266c83048478d8e1b2403747dd8702174c3ee8a468ffb1d2c76a47d78f9e1e12374c6e9051e17f4300852d00291ba60a18c2e8cc32ccc58c82f70cc22dc436186c10d7a2064354858d0b2629a405880c926e2027c1d386e90fae1bfc3ac90311cfd1f5e40d878d00d21434656805f16e60aa41de87fc8dd3204c3308b710d821b0c40c859301920e9c04f858d0c0a29a458c86bf103607a4374884d0716082c31d8b7307f63b8c4d38db68cc31af45b68a13105e1f5c40c867d0f560d7433047d796662f8c41b47ab8666083c65a8593068211f43dd433386860ccc1a347238c9a194c48d470b8186001c539468993b6397a33dc49516c119ce77986fb0dee07543f98dc28cc32dc435e8b6d19962d82199c81b06661eea2c1c58307db18ec1f686608b07160c3398cad01ae0fbc2ca86f508fa362a339c67b0ce619f437e833d10bd19f63618dce8cf7160c2ca867388fe46aa330c63d0c7632b41078661068a206c68587ba8cc318ec107863d195a162c37e8fd11b9d0b8630582e08b3f1b2440f457d929e3e0c24185928ae305c41dd451f85520eea25ec613118112e64a68d3088ef282450b8e5b117d11d63058555180e1dac8a643179aea2f149468b7f179a2c945dc42ef9386329c36e885108be2c0a162c89716650026307800884ff405c66142758a1242ea0fec70f058a1c2a04ec75b0baa0c4c04e402da576213c0168dfc83a70bdc0fa8245131a152c28f402d9ba600b207cc67b0cf901263098e60805b22ec427802d17b63e72016d2bb1706213c01687d70ce601243d58d61106a20c49a7831706ba211c1b48ba108ee15c43918a9a805b2f1c427859f109e00b42be868b106a012403b8689109e1e3442382f1101245ac045850524ba12f4232402d8d16012403b8689109e1eac3c6860b106a211c1b4836305e22bbc0fe88090a72022c5c1912f0a0600b46b089b917422a345258ac7243200245c84049909e226c33080490afa182c444867301f22e840168b8281f303e400a89fb0d12213c3d584a51a12190c3648239175614a42378ca915dd03e64fd878d0d12226c330884f111219cc0e98b59009215f4327860b0f560ba44048539225e20d41b4836315de07f473b8b8301f22e420e9c84f0f561a2444d8661009215f44fd864f152e286c4de88350cc21e34427884705e2202429c912e8093213c344889b13f61eac01c81d316b201245d0882b1a8e2e0c13a88311ac220d423a83690972129423b4275909e))) (q (ReplayFast.packedGroup 6 0xad220ac6fb089a313a01ac61f1d6d00961648025006a30321b9c75b19490b261648372880f20642b681d50df110063648ba0878b04e402f42c9859220d21cdc39f07350b2655b82c91a622ab2164c2c9154a0da455842c985922aa455d840107ce20c439f83c5158e08345f544019576016c41883c585922aa4398873f0e722b1c565891314250e7e88e81ff019d0e6e06a911d04124792164c373059235b455d4373959e225c55b436d8f3a1f5a1b5cb5f082e1e9437b8cff09fa4c6431d91aa85930d9c558429f8b2a117c3f042958f762a2a0f5c37719d907464e08a030dbe214c0f483c1153902ee1c480d5202a42bc4d48593187202ea08fc4df061d018e24a80e706c224bc4cd90ff1a6e123431586512275018648987b3272d000e1e382f9062a329c49289471ade004c36c829503d200a40008bdf1542000c5898c1b15ee443c0f58327179a02c40308063029e0f146978f2502a602d4489885715ea2e6c1cd907b195a06ec2e882bf1f9a2e240268f1b176e047c5ea80df16921ad453282230802229c49a84931232274c0e8870e80c7004c18a86d900022f7c0018af70d1624941e382f918360c9c14a8b1303d63c348878aa1005235bc653911510aa13dc4559087135e1a7431180b70b5d018636c800116e9000e36c800113fa018412086d900020a540148d6f128e329c1e382f9178631e488a8855053e13dc45582c911de26340318003000e0724746409589263352030c6d90002004c5ef8925194e0f1c18a8855261a0f12000c09500c2329c1e3800110aa249418a908d1d5e00141b6836a812b329c1e38013000221544928241012a3ecc1e24095994e000488a83c710aa13dc14a829f005235bc4a382f911560b24477898d00c6101c53b84bd0006001c33c4063994e0f1c42a8295128e419c95881c90bc6000a030c01316e20006009800115320a540148d6f128e329c1e3911510aa0a7c27b806100c6419c0e48095048207d48438769052a00a46539115078e215427b829f1ade22f436c82f9062a1a744c68af71e1632ea04acca7222a0f1c42a84f7052a0a7c0148d6f1182004c54c82f90592281c001898c80c70a540148ca7222a0f1c42a84f7053e35bc04a800100c222ac4a088d90202249417c840314620b241b98327131a15d446940618026187434f4001924a329c1e38855000218746e783c48003329c88a83c710aa13dc14a829f005235bc4a382f91156230446288ef1206247444d800504820b244c68001097a000c00381c907320e7c203813080070a546539115053e0f1c42a84f71ade00a4462891d1182240c45588ef128e0be40fd8d432712026c0988063030a31ba000c00100c2000c54481fb18f2350c20a4095994e0f1c44d8095000a0904219844b18f22a2425e444b9a5a2b9a219c89b0026025400282f1194e0f1c42a8605222a1e3414a81e917c61c2c37f893f11da112c23e847f0df23c6c02586c304ba098c91a8433047e04ec168930e8e17025465383c71136215438588ed127f185c6968ae891db34b4571470b994e4454016875f012a0f1c42a84f7052a0a7c0148d6f128e249417c857326d20c9c1e288ab118a236448e8d2d0e1502566538013113644541e3885509ee0a5401486d91ade0be45788ea1177e178473188ed059226345a282950052329c88a83c710aa13dc14f8d6f115623bc0098947062a0e5470f809b026202546ad8daa91db0c541208af688971e7464c436b878a0be46b782950052329c1e38855222a13dc164898d0a960a7c462891d0d16251c49283270aea307425e85e3000629fc1b5938886db0a546539115053e0f1c42a84f7005235bc4a3892505f2443c518836d25620c9c1e2908711da15d422544bd852a329c88a829f078e215427b80291ade281c25e490597de2f8c85c8bc88b5f009c30f8575120a2302225c5e318390a5649282f9078e0cac0138df31ade251c653911510aa13dc0af8bf50da2112c14a88ab210e23bc46c85af06de26343b48399073e06140478ccb026116be6b78ca7078e215488a84f7124a0be4195802717ea1b440af8295210e112c36c8013128e2f7c5a2898d080616ba476cca7222a251c17c898d146216be3b49066852b249417c83c70656329c42a815f222a37cc36c8013128e0a547c5839f030a023c6c5860f0b5e04c4476893f1ba62f7c2018dc29ba724941e38ca710aa362c30b8df31b9f0d8c6e74d8b924a0be41e3832b128e329c88a8295073e023c7c5818510aa057c6f98d8b06c60dbc06188d511d204c463c8dcf967a226c5994dc394620dca6c5cca700260be44a38f8b0db23dc45ef444b924a0be41e3832b194e21540af91151be6004c6b789470aea024c6c582951f160e7c0c285e3026223b446b844a9b17024c2ba815f09ee009c45588d908952fd649282f9078e0cac653885502be009c6f9801317ea15d40498d8b0897030c1b7844a9b17329c1e38855222a13dc36c8d6f128e0be446a88d911d222ac7fd82951f162f341cf84070bc604c25fac92505f20f1c1958ca710aa057c88a84f7004e37cc0098d6f131a2fd41b780b315322f24812928a97eb0be46539115005a1d7c49283c7065637cc009831517ea4d3c5e44ccba0a2030a5facca7078e21540af911509ee009c6b7894705f23fec7fc88ab118a23bc46c891d0e16) (q (ReplayFast.packedGroup 6 0x15d42a040818aea0202095c575059204aa456c575204922ae2ba82c92071229e1648982914b0b248dc48a38aea0b244f6489f8aea3ac241fc5751fc520f62ba82c9201d1fae2ba82c918091ece1648efa897f15d425f47298aea3c2a291c2c90aea148a391c2c91bf51a8e2ba82c91ed901fe2ba807e8a2715d4289468d8aea0b24762400d8aea003233dc575114519a62ba88a68bf315d444f45db8aea0b245f944bd8aea0b24466449d859215d446443ad8aea0b2445643538aea0b2446140678aea0b240334317859222aa183c2c91189014e1648052855f0b2446042a785922292128c2c9117908f62ba849c840b0b246e84203859215d445f41d1859230d2009c895002501ce0168851140632047d5805596d21c8c5b24013802607443d9801310263f7c03981d10026204c238820b009a08141078055104a208c0658817102a11f42c2858b040602bc41f823d1c2e029407e423d904a20548b288971d01080e41180cb002611f40e8881308e2082c102820f10420514334407383a2004c4098471040a015441180cb102a01cc91a847d013e25020e8c0550026208c065881523660744039923508fe1ca44a041d180aa208c06591b3102a074491a883d10d9074641180cb2366205441e858c80e720544098ac90ded015600988251046032c40b881510261e7464c8055236600bc82b8bc509ae017c03980d7040e12f409d88751f9101ce41288230196004c40a879d102601548d99057178a135c0178c990bf2017c41082110cd246f409e8cb103c10156009879d1932208440b820b041e0a9410282af181632a43344013904a208c0658821102e205440981d100aa1f4c25480130f4601cc5e2934b0f124d8c6db8cff19d60a9c1518203009a2bdc4c383451e8628fc03742038eb620fc12d407383a2015463d87bf111620847c888251046205c40a877f00e6050c1df83bd07fa06841e085fd0c0a43dc5e98ba924ea2f2c5c3886503cf35ec128407383a201543bf8faf09be004c3ea87bf1116208c06582c510423e4440a8db717f62854653883d0b1a164c3028073112e3c0a039c8230196205c409806f0406079c11e837f00e5004e0e8805518f61efc44588251046032c16288211f22205c8d9925d09ae3ebc3bf85db00be3fac4d880d312ae192c6db8013152e2c7c58d8b2706f6285a02ac1d1104a208c06588151026015418391b3062e2f142fd87831336239a18bc81303a20c1c9228823019620547d7883d14d10c1e40b881510261e8c51d878522d60a8c974880880ab208c0658817102a204c7af81c100aa491409e86010dd205c42ed41d19116209441180cb0ae6208440b8d7503b207445e08bbb16fa2ee43468bbd0e6a09443f589cf1256433a0ecc825060d074644582c510423e4441288230ca607445e98bcb170e4bfc5ec86a30e6a0eb46e483531aa50746164857510423e4432988231aea209406582c5102e205401681d10e6228e412088971f56285c50a89c5133e329c18b81d91b3e0e2479a885110a636dc302861d0c360f045b5858d08be3ebc3718bc503d200a414e8079117a30b4675825b05da0a240e281f91a8a42421bdc9d1133e18ac1288aea862f174c0ecc1d915c22bb439a8aea83b3194c74c867b16d9074601688211f22194c4118d75104a032c40b8815062e076444b8fab142e285464089eb194e074422f885110a618141e08a590b1a174c4d793a883b320844128823062e00b47c886531aea0b141bd8db703b218144288d9b1412280c60c8c81140d07664108f910ca6208c1628c19059215d401688211f22194c4118d75058a209440b89fd10d221941fe8a071412214c1e083b7220e348c96a8a13138227340ec8afb149e11da509c2c90aea00b436f8b9d03ea11dc5864a079f2227144e886df03b207a457d8d23161607d496a49fd805a208c6ba8825019620847c88817102a285c50a89c513d6329c36f845f10a607a452c858d0782348c2e989af9f2e1ba21bdc821104a208c18b8f910ca635d416288171a0a2bdc50b8a15183227144e88ca706f643bc0ec49a98f121fcc3c5499b9d0e007c8414941907a16422fcc817102a2e0c105820110ea17e402f80cd015d24fe3aa891317c9246639e8cf691db0f5458e48bba0ea13fc5c848378aaa196c67e47e1a6ea2d6a3d2cbdf16b62f445e48b450d5633ea38fc78b0a5a310a387c6c70d9203da33cc7bb0cf11c2e0d980f502411b6620783ba8d3f37d42de469d83b6031c36082128cf3031c1a0461f8aea0b1c6f0871e8b5f41841a5905e8267033409981768aeb16bc54c857514c619e441a45758aea299c2d78a9914f620d4418873f151a29dc30f8a910d7a1d442d78a9914de0d8c535820d1af115d62ba85af15321d1453d45758b5e2a642ba85af106e2a6233cc36914dd187e2d78a990c3e20c2328c20d06ee0bc43ab8eeb04c6096c311923b0aee012c08989b48c470ddc3ab820d05e2098c77583e918a21b0491380c70095187e2d78a990e7229ea2f1c2c90c1638ec42a85e50bce0a842768155210d16be44b8a768aeb0d9c53743118592266c79480e919020c4443482c706a23f2a25ecacd027602ba249cd0316451236142827d027e04d426a805e889701d461644339ea203a445d40139b6e105c50b8a151266004c613441797f6094c43242b584a6) (ReplayFast.packedGroup 6 0x158c69286031f8618143188df908b601cc5b9802d022e280c08785d30386068c1fe8aaf1cce1efc3a78a7c821f045c5018c8100aa00e47c880131f5605043a7902a80e73e4407d85d3021e369c66f87311f8201cc93a84ba83bb158c4798fc323a1046601c80a50cd62272088c0650ac6210426f86cb08ca46cc13e934b056640ba052c065003e19ac0a180750ac6104433781dd1926205c08c8fc3022206cc0c880a50b82225c2ee41e597ae2d0c5944111882219bc11d814302323494316887700f63f2415181dd0c5e01dc2b186031bf20f5c3028065003e01d464982f5034610e406f835d021e0294424804b07222f8c12e821b065a045c504893306b23d6a087c111021e164a08cc1dd082219bc032801f0286158c0ca81e508ca15bc26985950b1a0a248e2887700b20a8c87c81190871079601c867500ca007c0ee81950c9610440a180751926205c40d866f047619ac03b86050c5e46cc318862d07ae21dc15482a308720d7412f81e5221609541c2808b10121efc19681171406320441a91c0865b20d45ee425f8c0a21241ae832d0bb907960ca843906ba158c0f2889707b62f8c12f43db86ba1cac226859321f20cb61c1825f906a38620f2c07700721fbc44b913d1f4d077620880650286158c26f84651fba46cc13e8876822f00b442840658286045c692862f0cd60c3c7e49009082200e444e8143022e34943178fc900720c3c804841100ca09f422583c10cd60ff43028f9108422dcc42a8a0319020154434411780ca0c3c2b181a1033e35c428f846480cb0c3c0a180770ac601940d083bf17da079408b8013103d045e2b1830f00ee01940d08d7108ca138c02d8143077e2fb40eb81e503ba099491a85210cea00e42ca881f022e1efc12f84a7105a0cb4321425f8cde035481d41178072158c0a192350b2a119426081a10c9608ec1ed81170cde035472341178072158c0a192350b1a165433a84650982192c11d91270232045c41683fb065a097a1fdc1d907b6163c41943db97be2f5c7d18cc710c90cb63a887310ac6050c91a859501620f0411d81d915020f6c81a832d141220c41c6cbdd1a862f22196c7311f6e1cc4493832d1072241211dc14300ee158c1c6823b07f60c3c2c59009077e204c8d98fc908ca067c28f84e317da14040eb84708a3f050c1dc900909ae07844ff805e87f70fec3ce8c0b005e09f48d943fb88fa1b0400f838d0476050c03a8c9306120fec1448fc887f730cc6f4851e8513007c03a856323660a242328595205e134c8e18171238a0fea1c6c14300ea158c00982bb071a46cc7e48465034215142ca858b09a6137c02f828902e240ba2c5c2bb1a262fb22a2c56308fa344c91a438d8026050c2b1838d08fa0c3c68992c720110e362b180130576050c1c6900910360c2461987590a3f0e7437e82b30a3d0e362b181a10eaa209211dc14303423f242b1838d0b16209489e85630342050c7e4838d0b1620946f485930822349437d819d032619ac11d85450bb9162e0a181a11f9206742b186ef258e11f43ce830f0e6602ba11dc23b099e128c187438d828610440d08d251f921bec2b185870b16209489e87191bd201341c692508e33158c0a18fc91a4a162c41285870c62449c87c80a51a261c64876482580ee30cc78b86c100c91bee3168f3d041e42946c6858b0cfa37a437d4823959a05143004821847a21a2374c7e112f919363ca879304a118365df8ba72116193401c8bb2886717b42f4889f0c1a0aba0ecceab161e4a845a241cd9b0a16ea0d3c5630dd1042e1038ff68083222c44b8b73112e22545b480410202076444a88211116225c00988251d520b147c88823146a2d9c5b6870d0aaa069c5b184330216267c8348b60834f004c44b8b67146a010408081d9112a20844128ea9058a3e442b981a7163207345b041a78082174c4458895102e205405d80e4808322544108897104a222c5b981d900263aa41628f91104620bc0208b67034e2da435bc60b16da1adc58c41a7862a076444a8821112e004c1628f9101ce2d9c5b4905d133e285c0d340e386c20bdc50b8a15143624cc65389bd01c60b8442a883f0812397411587f8918309ec02f46b785ee155476f8db312aa31ac4ce86ab194e262c2f141cd8c1607344ce899f194e26ec50b885505c223020e6c2f70c1625542aa8f530cbe41742f981cd142a286c65389bd1cc60b8477b8f2e839b03a417b8cd3058e187c1a584bd124e235c33481cd20060ca41e780c28c3f26ec30f44338866155424c82f7092e25542d98cef0d6e1aac11e86691c3a255e16384bc92ab155485a898d130a102c4ce89b9142a36cc30f4941a20e1e1214bc2970101042e4d58a09142e179c2f28a97021524ae2fc825086231cf41884575893a0942188c4950446039c1b28d3720222694406901e859315d418840638592018a04ac57505920252473c2c914ad2336164908691930b2475f40098aea0b2400441d38aea074a23bc575059211da261c2c90aea130a462c2c90aea31ca122c5750489230e2ba82c912a916ce2ba85b2881b0b24206451b8aea0b2428d4157859215d40ab48c18aea26fa0f8c2c90aea07c23efc57505921f7a45fc57505924072085c2c9021507e616481f8837f0b240df43d385920f4a197c2c9065d22f62ba8d4487a30b241e845418592)))) (q (q (ReplayFast.packedGroup 6 0x2ccc1d382f72066392c24b870903a215646fb40259102009457e8b6116da28d444a8b69109e3e440e9806d0e1a193c10c875f02b22d942aa90691b7e01f44ce89a1133e05fc653898b13a626ec17088550bc6088441f4159804a2db45b08afd0e7a03c45b1856102b1086644a8b690c9e2db457e873d18322cca0e9c02516da2d8457e873d01e22d8c2b1815980c62cca042c9cf142a1332031c89516da3e440028db715fa03c45b18315010a05645b58245079a018a0acc0410eaa320a042cafd16da088c1af8f91112a01045b78c191bbe192c3f789d70b7624e43ae406386be1aac0e9402596c203c45b18b6d146a22545b4831500821d6c44083891f222b7c1d38b3305ee0c14036856302b2181430d861d0a3e16443f78b6501621254031862b01ce392c042892311c2267c115840b1afa041c50b83cd19ca00920acc0f116c61d6c4408895060a01b42b18b6d062a056416b8661043216320accb3305ee2da45b080f116c61d6c1c48adf1f220c541d38a3516d6027435587350fde2d940ac849500c61f2c0428a03136e102c7fd883f10a90b5e0788b630ac62ccc17b889516d22d843ad838915be2db47c88315074e28d4020847d05ae1fbc5b28717092a018c7258d13010a280c4db822b16de102c42a82f3107d0b5e23e85630eb60e240258f910082036428f8ac1061e344c10c91b31fe632d437682ed03ba0b5c12e430581e22d8c44a80410eb622045998b6d1f220e2456f8b61146a2da418a882f0c16193c35b871701c62d947d5809d0ac22c2455941db850a008c62e8b9083ab31b4727417b81e22d8a041cd11010504be36486c7018e1072078c8951102023a065c64f1902256443482c7223e179c0c288c2811f15cc701808f00da397c6db80cb1f22185c0788af7112e1c5c9d693a91baa01545048a0321ee0c4c4938945074e148c58c408f811e286c4de8a17132628542a7817b1c06185c2bc87550c2e3e4465388510c9e153c4c585e509da215415085e702aa1e34368802b08be09442f18e090dee23a447d81db0d8226140468397025e434c004408f9c063e44327854f02f6185c182808f0af2117c76388971f55023e701817b060a3e44327854f0ae6185c020874b0d7a21943df8edb0e4e122c20a81d5011e1e346dd87fc811f3e4432782c710ca21a42a786171c76301c5028a09140614744ac85e7030a176c4758461152e15ec0478153025d11863df87011f22193c2a78573008228b459a8b391a8e15e4451808d08c203c43b5867b1ffa2c52182cf910c9e153c30b898f13262564504885110aa0a842f381550f1a179427684c110d2219416381850f7e1d8c28e8255060905ee44b8e031f2215cc0bd806d1cbe2044482886900aa315430b89091406251450489271b6e032c599874f01e24ea457b8b190a4639a455f417b920a3e4430b854f0c9e2dac5b08e0b131e32244c98959137228242f3869110a221540bd82a1058e28d441f49058c2e28546538909120a01b2484c57310aa032c72f80f12751241630b8f91142a329c08b875f10aa2144150898b142e264c2a7864f0bca179c27681551c1a292c46648f3990225644a848e58c9e36b454b41c382d6070a1e9ccfd07a5184609f83b88a2b28544c58a17132618442bd81530bcd0fee5cc8a411c150b4628a83fa85370b4414d48418d82113c37b430b8616438241cc7b11d9d20ce3d680410d7a1d2c63f48258eaa3bca3f7c89700a91ede48b85da8f6b02dc05f892a8f370d3466a454986f215220d3cb7d1d922eea08fc5630c5e1e6c09e900b023e069a24fc49f1c4d18f631e87b48f5720642c8423f847e33ac3ea8784832f063c0cb8124848b07d417b835f064a2884492879904891d6645288548e331d6c1c4451fa126147c700438980820e246d34715a322219a37dca331b611bbe343830e8ce70c24526466f80f201d434043ef82e60fbc1a0466b897a2424116459f8d7a296c37c458b86ca30922b7c5e7131626722a2c49511c9130e13582670985148632585ff1d51147e55a8ac089c7187434844bb80820c241428d3488e3174c1c0832c88cb035431d885d0721116e067859488a715847a543fb893a3c421edc30b0b3d0e461be921a855720ac38a82aa870b01bc2c8432d81aa1eac7d280ce8557487c40f42a980f201d4732403180f2207c8858030854720741cf428989463b6212fc0d506fa0834199423b902a08ec067407388fe01ca12ac6bf0f0508ee1198c868077016401d82ab18a107fe35e80410ce5050606b867d2522017a08cc8192396033a088c0d302ed043e3dd8032814b1b0436180c680e71ec437f406583fe07aa009c56300ea050c032801f014a04440098309192606847e4860307ba116c633881f054a01042298b5c80270444032801f0286158c009862f08ca34942b784d30512470c3db401382220294032801f0476050c03a8563023201cc32581a11926206c0878013142a329c7c4856f0b19004e01c8f9100262dbc7d58865146e0502087c065003e04440a1807500e60684649881b007204640ee864b1f22004c052823b00ee158c2e98b73021e11943028585022e117450184a91902085c432814184721d3c64a410f8222019403b85630be237e42ca828900b243e2039c0750286044408c81dd00723e4400980a50cd608ec032801f00ee) (q (ReplayFast.packedGroup 6 0x161c2428885086e068c559867e831701040518e9d023e0ffc13e863b08320ee40ba805f0c6e34d43c086c5019e2a1403b84211bb24dc42c38485110a062c29884ba8843033c2ec80ae8833047c02080a31d3a34d43628781019e2a141ff828304fa04e404f813f00be005427984210c6e141420c44218082028c74e8d350d8a033c542809f023e09f409c805f09e60a0c09f80150f020ffc3d585950b9e140c20cc4ab0a6e104e440867e87ff0a0c13e8013237a46cc00a852d2032208c1da8d06823f028c74e8041023e0b6c40d8d93061d0b6e5428145077d047e0518e9d0082047c16d83b1950a027c1df42db85b6047c0518e9d019e206c184830f0f16113c2c685d321f23e5c2b842db823e028c84283b11cde3a7467487852146470c8e2881b0d96027c242411f85b6047c1d8c50d09fe1e1a08fc0a305b6421408f42db81463a7406780410b2a2c24375411f80be0704051805f1d3a033c40d86bf1cda047c0d3c8950c89047e37585948147225c05183b300820ec454281a7019e051404f813903320b6c7378787023e138469e84ff0b29069e02080a307622a141d989ad0d9a158c54d805b0a5e1fcc02089ad0ac2069c20985631f22028c54d83b10e1205a466e806d0a961b3454283b30252312c38f84c10a4a109475485ed1316285451741a781460ecc02089ad0ac60ec454286cd03320b6c621811f91024a8a051c041023e028c0d389ad050a14641ff8b9118ca1c244458c5c87ff069c28c83ff07b239ba1ffc1a70a32304c3c683c1008226b42b083fd07fe220475687ef055a3e421ffc1a7023e0a14366801f11064a8c3f98c4280d30a1403488ba834f047c02081a709062a1436583af07fe108416d878b089e115426d909323a2106434d868487ff222c0208483150a0ebc36589a90082120c54283af0d96069c06780a3023e01b41fe84d5089e136c20c83ff112a29b21ffcf911d5a0e542e785d30fde0ffc177878d16d21e143058b190f7e2d9417084e88833106c20c83e48907222c0d38041019e2c4436280a304eb266c75641a784ea10ac0d342758e12010454286cb09b60ebc3e9878a834f104c08f888d08221c240678041061e344c58883bd0d8a09f43bc87810efa069c05785d9090609d407e44838ba622642418a6c8bb3033c27980fd0ba630f447444f38b8a13ca0d3c041019a4dc402f818b0a5214c40d386370b0e12ee4fb867e834f0104287858913ee064e44c867e831733142a1883a814701041848a8503160f549318519014637620c5c11f00da222c756804107fa062c40c854b019e158425d851921460f7c53987bf23fa0b6c0c9841b1f22176450b8a1513a2262c73788bb20ea116c26084fb084a1fbc2f2860b006e069a212c5cf0d4d062e0208309150a26b46708dc51bb202bc0ce818b05b6109413e83a520e510966338787234e428a16dc7e7208d062e3c08c67214613fc27e8594823f01042b189ad023e158c384818b09ba18b48d98603238a09f416d83bd103649ba08fc0410ac626b4009803907fa4a8c2129047023e349430084df162223a436288950026147c340411f80723e440208563135a047c75686050c4a46cc9428b1116ae1b141e0806910aa3a9450185f1190221a43f785c5011216da4b2cc530dc5076e51281da91d3033c2e98aee89d3193c2aa907f143626242f285e7137a00f451186910d1e05444b284e911d20942042c7370109266e0128b18930f28244cf906116c90bbe71d8b68810b0bbc04241d583aa417a4c1ce6b00bd0856445821490d721ac9be42159d5a03c410a498181e234324afc58d1b2e1652061c0c3065525466db8b5a92473a741848e230f3a116c3c183c51b4524461538980845b1b3488041cf845a073c0058d32921319f43768e28920b003447e48eb8d82342a470c1ef0cd1218e17e866890b720ac392480787fa334a401c8c90d291fa63ab89108ec70b0c461475d8f0645ac40441c7838e07ea3adc40921bd084e1ea8309068a0d041bb82128a27081c81b406d80da144a3aac02303c2066c0b3801a88b7428c23f86fd040e0cf422d4717827e31ea246d1570a5d0b6e16d81a10a6a00521e2c28304fa123400a84d11eea0f12384c40f15b91ade09c83b88cc31e5c1534523819e32bc1c2406d80da2ecc2918b0506ce2cea291c06d0a460d745d98661175e083459d836916ce2b9c122820d00da2ecc41887311af119860368bb30cc21cfc5bd466180da20c45d945238a462c82317c6df063e214a291c06d175a2eca28ed0fd06020d520aec15d07a1144e0368f6889db0e0c062811c87ff28245018933190221a41ff44cd9a221392230c9fb15890b5e1bb82d6872f1f3c4044385819e0e12017c013005e0c3c0a283bf20320a0c00a411f8c5e047c1878b5883c71e3448988511c761a8406981b50c0a426459d40a7a26620a443c8785075e15843c2878322b6078c044847d014e17021c4c7bb14a107f63558cd503fa19aa08fc62f023e216c017435f9376282450b8de10d1e214442a851309e22292182c6c519c10bb6653898b21cd0b5e106895e848b029491342218fd203e210cc2f71fdd074e06880a518a10566401843880fb186c4314025910222547c88b6116da03c45b180250b8a2d9424a87ef0ba62b7c4038adf16da28d418a89a5133e24e450b8ce510ca) (ReplayFast.packedGroup 6 0x4a40b5801b111a21ec6008f911ef241d405684c11f3e285200dc16b014600bc06781e10ac6008c0b3812900da152c04a8063003600f44428e6f20ea3e443f787bf0982047c2f6401b814600bc067802303c2059c73780a3005e033c01183dd050a19cc0b580950fde158c03681e102ce006c03b812900d2159440e854b1032010483a845b098217b44d5899f01fa174c2c08849108a129c2b3834318521cac2358b6481fb028c01780cf03c2158c83a802302ce006c03b8d3d00d2018c0208597067203f20b5c0a3005e033c0f085630046059c00d818f00d21d542e7888b0d4e226401e90a30a0e13ec83a403d83c2008c0b381da805f018c02089ad005e1c5c01780a300822a1436583b5007a1e24227816b210a3e520b5c02f00822a141da86cb007a1e2422784d5098226b40c98309025222544af806d012a018c3df86050c8a21ec7c88ea90bd2047e84b8864807b39bc031802f026a31ea017c0630fe601040518063035a2a144d6802f007a047c2c9859502d6173c0b7411f88f2047c02f416f8082064c04a8a8500c6161432284d50dde14cc3e784a881f716442c984790c8900f602089ad0146018c0d6819300da00bc542830905ea1b2c21d809521f2174c44a816f0fde03ec0d3827d0efe017c27384790dde163460b86050fa2122c3df8041007a3e4416285551d5a20bc4328a17142a366c549899f130a262c1508b6b0b4e179c3588c6b01d2055449541a78d960eec3c48c5b089e16320c9c3ff181505be38e816b90ba18ec13e83ba81f70254020806316ca00f63fa894c805f01040518063035a1b2c4d68095007a05cc069816b005e325c44a80fa824b0d645298b64807b01040518063035a00f4227877f210a165201ec0630fa2010404a80a300c606b4365803d0ba6325c2e789ad0f120ffc0368a8507520b543df8f910cfe3aa4092885f02ee3ab40d28c7b035e21940c98a1a824b16140b786ef034614cc1f2403d808226b40518063035a1b2c3c483ff00b202542c8863702de00f407dc7d10cfe068c63d403d80da025403180df01f61f443df8041007a03f63fa884c807b3e441c3803d16c9025603180a3008215844d6809501fa049409c81ac824b15842e28a6900b2016c02086cb08fa113c226857d05aa16f42db830d01a647942b580f50a6a1a1207ec095008215844d68063014603f402f84f3034e04940d6c30f1b0e2c42092c0410ac226b404a80fd00be13cc2e280630f7e2a14365847909aa0c24377849f182e0b5487c848b0946005407a8cc50c9608840ca8f9110ca0c4c50b804d14722744092838716d6335c5b641a7813e2a1436584d51e0903f604a80410ac226b42e280a304fa03f42c68e010762047e40d830f089e4d2a07ec041014615842e2809501fa0f8c13e805d023e402440d830f2696302c22a86450d3616da08fc041014615842e2809501fa0f8c13e805d135a0eac16d81a681fb09f41db83bb10360c3c9a58c0b08aa1a7a04ac5610b8a018c0518777197a0eec7378059210a21b2031c0a300823a74067811f04fa0a0c1ff806d012a206c18780630b8a03f43c6818b00be29a423e844d0b7a16dc2be819f01a6114c44b863b0cda117c0208ead06260bbc5f08b6d14122dac51c86ab25c1062e286887281fb1e0c5f884d514d2017a031c11f012a0ed4187881b0082028c74e83ff050609f406780630f062fc426a84db00be0f9453485cf0ba6325c440867f034605bc0b5859480c7222c04a830f00c6113408f828303160f9444b83b5103601040518e9d07fe033c07e85950b1a173c2e98c97038609d207ec095061e018c226811f0506062c1f283b5103601040518e9d07fe09f406786370a1a03f402f85d302de0d3a031c11f0506062c1f2877b0f1a225c04a83b507520c3c184881b0082028c74e83ff04fa033c76c868708f2017c4458ead035a18dc2c2816f00c60d3e64b82758826068a031c0cf058a010438c8239009a3d2462c8a39033e21e40318b18835b09d40d6811084eb01b40208c9704ea22542c8888102d619fc0d142758b9e16243f78177034a0bbc5068193937a33345b4418b8316225c04a830f0612047c13e80a31d3a033c0c9844d0942165431d82748327047c3bd88970082028c74e83ff1a1a22544408f9100da1e3433f853705de14e450689bd225e2da20c5c88b023e1dec44b80950082028c74e83ff1d5a1e3440d806d1d1205cc0b5819303162d920c9c8951102200433f85368317010424585310a4e21e42128f911c9e392417740fd8b1a29b428684ff0f05025602080a31d3a047c1ff8283019e2a1469a8cf50d8a1e0420c83b9031623a404a83850b1a164485d850326e2147c255888b18ba221421b81930a6e068c1f24095911601040518e9d150a10640678095015e376444b8484812b173c2e287ef0082028c74e811f07fe01b469a86c5150a062c47486a9011a033c67a80df01fa067c0bc8879112e3e441628b650aaa1684241891f13420c041a7840916da274c5118b6b16c21cd404a418b814610641dc83c100823a740678a85023e0ffc036827d0c0a05d431d863700be3ab40c58421015e13cc06f887510f23e4444b898710a9120e2aa86270b41108608f828303160f9402080a31d3a0ffc13e863b08320ee40ba805f0a1218dc69a86c5019e2a146ec93710192))) (q (ReplayFast.packedGroup 6 0x106c11683b3074a0ebc00a80870ada44cc26d852b09a2170431f848d129e05da053c8290fa2036443c8dcd0f3a1afc3c180a320ee1bf478c80a7263103663ce87d10d7e02143c180f9059e45ac5d240ad89b614ac6c285c081471e74607408580264eba031c01316e101061878610807b1e141e28782806f031405740318e722c6a009c8971102004c6db8031112a2bdc4458ead01e22d8c7c8801311163ab406c8031112a004c6db87ef1632028c6a0403191163ab40bd80310702225402087dd1b4e174c06a8949009a095c2b38115010a0d1c06787bb187203ea018c0370062222c2ea803c806f018c01b88811f2202b47d58a17133e04bc5b240ad912a015204ec03900d900c6440803700620272031c0ad00c5027644a87ef013902b60728037110203fc09280ad006104965b288811f2200dc44a87ef01ca049450b899f025f2db456f8b610c560b12092c0131c29047e4cf835e813b3e440098811186e027207fcf91002600dc44a835d06fe00c440887ef013b14ec04e40e5912a004c020838101ca018c3ee8da70ba60354238887b009a095c2b38347019e496c5d540e580263e4401b8ad301ca367c036864f1c2a285c4cf888b01fd045606a856708ca033c86b40ff95a63e4401b8d9f00da193c02083811d5a337c07885cd0ba621aa072c88b1d5a03c40728b6281fb10cc30485e881bb1dc4261876e8177206c09740ad80820dca051c003142900c64458ead01e22d8c0188b6c813f195c6ed4031912a0b144408030813b004c6db82c505fe40347708ad716c900c60098db70062027461b4031802636dc7c88031013b039457b40318a3e181456f80131b6e100c17f8b6916c22bf439e82230b16011c3fc8935126e1f2c3e488b3137a091c1248d65052d009602382de8037285c23b8d54802734340128895112e00c44458ead0fde03c4009801b058a01045b28b6d16322d8c04e80391f2225245b08fa915be285c4cf862a813b2da40098b6d00362dbc51a803116ca222c75687ef072a01b4386855516c241a46d4899d194e262c8f485e70f2605443ac409583ae2a52047c115037902161cf80ba80d31edc13740318062225c5b58897011e006c018888b1d5a00b44408f9100d2004c6ba809516de021457e4095912e004c5b6408f803600c44458ead005a03c400988811f22397c22b8b8d121a35fc5b1406980d208542e28041112e327458c406991163ab4012c013112e0092018c03100d2023c4c088ca811f00c472f80130036225444588811d5a3e440478bb5172a2e4c5808b7707261cf46e440698062018e445803d82f63ab2018c0410062007c360847d007a11c43678824807b1714018856108fa164c53486c1127e43e2018c56100820aec018830f0b8a158400d803d26e21644031805902ea269a031c561007a4dc4279805f00c6171444588950461018e01e8d850ac24dc402585c50b22164c2798031061e004c00d80411ffe378c65a81dd1a6a3cf42bb842d059a1bb412e838a807b17142b0801300822a0a018c5c50ac2004c018809f24ce36e2018c56100820aea009c063006e004c3c680310d7a00f43a580410ffa11f4034830f226101a635e859f13de0aa411c40318026006c0168d0c8027004c018803700c600f42b188328063018c01e80130e9600dc0ff847d061e00c42b084ce806300f4009874b00c600dc44b81ff08fa01b44458ead1102013435e8895008227bc154821b053608e44bf859f18a21fcc76d84a700ee4a8c07f809518b2058c0b683ba802722043a7889500c600f400d8041013a01b42b180130f5a225c01880a3194a1a040348145176101a601e8881013a01b400988950082006c031874f0ac61eb444b803101463294340888b1d5a369c4fd80370d8e25ac39383f5043618140348850814700f40318037112e158c4458ead0e9e006c0208849014625ac2c68f8916d62d845048afd16de2c643a189c51f9d028e0318897006e0e2c01e88490026010400d874f1102158c3d68031002a222c187814516ae2e843448c5d217500c603c803110361b1c0a28d9c813b006c01b888b1d5a02744288a09138a22047c8889500c6028c4458ead177a2c8c5838bb91f9e1d0c5be40a3912e0b1401b888b1d5a243432780a30e9e018c01e801b00820e2c58c8b6f194a0bdc23a8b648147006c01b888b1d5a02744288a09138a1d3c031803d008225345b78b6b15fa2c647e7874316c1027644a888b1d5a182c7014037911600dc75640638b5a225c44580631102225401e87530b8a1584020809d0d7a394c16584d914d9018e44a8753007a006c02080630ac6004c10b84d90d7a423c34480dd061d018e01e8c8d058a222c756801b00da018c01682ef1412267c0518b23163e36cc56c40a3858a00f4646888b1d5a006c036802d05de028c10d8a031902282402a8753008220bc17b8b650aaa261435487270f7e21944408c108147006c756806d005a02561778069941224cc1d382c50fee0492031c06d007a3234162888b1d5a01543a9801b00821af47298881099a3e44031821b16d20e9c58c82f716de2d943058125126223ec4aa40638d7a2b1476e87f30e3500f64c08c028037225c00d402fa3d2285200dc88b1d5a03c400d8b6280470a6c70783ba8037028c03187bf012a00bc2a5856300da033c01181e102ce) (q (ReplayFast.packedGroup 6 0x8c407c82c5034e0bdc0928d1d037a0f541818301022a0bd40d781ad18d61e34882817b0f2a055404e840118220ae40d4861d0c9a17e421d84e1077201b4242852d0e11138609e81450d86081c7498279191d0ae604e8c1108020d940d7864b059e196432b84850672133c07d822309c21cc4250816f13ae274c02388b71432092483282b90101138609e884117ca1b0c0a241a9835a1e4c11882f705fe203c17a80f9035e31ac1af899f1ad605ac26780fb002638cc5498a1b114a26f40d484e282ab22240aa44dd8ade36ca0aac1ad046203e40d382c505ee049408f878d220a05ec0d7860b0f260bfc08a880f05ea31ac608864f06be267c6b5816b0ac2133c21e80131526055445244a18e621d2426e411f825e06bc0d382f7024a0b143c684a1220a05ec30b823101f234740de83d5022a203c17a8507023e14541a284df025210f40b582cf0ade414a21ec2f5035e22242678c110026138208fc12f035e0bdc092878d220a05ec30b81ad0f261e54118830306020bfc08a82f501f231ac04e8c11023e133c07d8013044613a421e864b0cb2195c8328485081213ca283c12f035e05ec30b81150a0e04bc0d7817b0c2e0bdc09283d5022a203c17a851517b60d140b582cf09be414c094856e8a2b04bc0d7817b0c2e04944078c6b016205942bd8c9f1326304427dc64f06bd128608a81a709f62244302812f02f61284283c09d0826047c60844fb834e08c407c82c505ee049468e81bd07aa13ec27ec89102f513ee302812f04620bdc092830306020bfc08a82f501f206bc0d68c6b109e1e543c984a1013a304408f84cf01f6004c11184e90cb2195c21e906507fa10246d184f38552059421d830b028910f64078a17142a264c4e88ca70af615e46618855087a1f7a274c7931c662a4c50d88a5137a186208fc2f7035e31ac0b582cf023e414a272c4c106711386407864f19b2219226fcc67051e025226ecddf01f50ec603a8095076105260a4845484d306bc327854f1dbd0896356826903de089446844db889e108400a44d984da08a446744d7858a4572055c339015601b20f3c1ad01f6004c0f38afa89ab227c15742318da208c4269c89100c513464448b1885db183c2a782ec899b066c00a446198ae118205dc6bd0175055e17f815687a715341e94099901e026219dc54f067505d602c8174807b08b401e43b38d8e0eca262c8170989130e7cc8bf6875f206c1d743a790560e9a1cfc82b073d12ee2f086448957178434244a98bc219020a6c5e1029905262f081488943178431f449f8bc21392246c5e109c1052e2f0814a80db180403644858bfa01b2241d22d00d905160a2806c827704ec03644718be201b2235c62d00d91196318806c88b718d403644598bea01b209bc13700d904f609e806c8287050c036445789a601b222ac63300d9113e33a806c8897199403644338c4a01b2212c4dd00d91086338806c883b137c036441b89ae01b220ccacd00d9104e2b4806c8803158c0364157901e055a1e9c65307a50ffe37288c487f7213c4fa43f58a9e14521f9c5e107f50f962aa854487c714a434c417582ea25e21eec78f14f100de2b68036878b20ac67343b58eae1952013c0270f690ece40c840087632c7422541f18c9e23ea014c02903e100ae01588be875f1af420e41f9805207e21d5c05d1e7908ee2b0823a87531af453a436b8d7e0daa1d3c6c724050e9618488ec8747205448d439f8d8a31221cec37710dd0e4e36287e4871b1b14383438b9056351a12ec03904b90e1e35e83a2870319dc0b5437f93ca05ba1b9d34f01f10d3e331812e867b113492543398bf601b219bc5ff00d905f60be807e8627180c036419390120ba40c9430d968e2a8c42840a1814202ba01bcd85006d0bbe362885a85bf1eec0d3812500032a5c0008a148027004c7b941e58026079216dc01325d5076600981d8859f004c30642cd80260e32165c0130dd10b1600987e08577004c55e42a98026239a14bc0130f4909d60098fa284bb004c52142578026279a123c0130b6908e600984588463004c7ce422180263c9a10bc01318750856009914883ff004c95341dd802628420edc0130bad06f60098b0e835f004c5df41ad80262f5a0d3c0131689064e009889c82f7004c5ee416f80262e120b6c0130bb905ae0098ba682c7004c2ef412f80262e5a092c013165504560098af081ff004c41640fb80262f4207cc013179103c612e8383009502662f285eb030e0262072cb2d0c162c8a06cc0cf00de0e1499385928107020c39240ad8aaa4532050c0a1103d00e60098039275d029e5b58d6116c100e6444883100722fe2051c013239e2dc201cc887014e2224051808500720e941d7808797ce20d201cc013014e222405680a30fa21e7411686bf0f060f14043803907861bf43ab804d073a368c19b90a307be0cf427f90211246175a01cc0a71112028c3e8879d045a1afc3c183c5010a00e469e84fd0a5a47bc1f98236815b391c04240a78d7e1f443ce8783014645ac4028f80810f021435f87d10f3a1e0c043916b014e0b3c5d240a78fa21e7405186bf0f06029c414803901f221e40568d3d22dd02b641487d110f21e7405186bf0f064abc053c829186208b414180150ada03e405640878f3a1f4435f882910fa22243c180a30072036443c8dcd014e) (ReplayFast.packedGroup 6 0x8f44ea87611aa900761fe82270e9a1af46848015034e100c4a8822f0df21d342038233044e1af4684801505e20e1c126824f17da128c211816310e206cc07a83d9003a0472117c82b0e9a1af439584a301e208045f640f185e203c454741bf8f1a03e41138387024a04bc0d784fd0c2e071c0df81a6838f06bc635816b059e20820dfc1af0c2e0bc407c878d070e04943a686bd1a1200540df87bf1de220220dfc795048231ac43390f7142e0f041e383cf124e25440df8411120621c408a836101b6071c3fc42278e9a1af43ed823505ce190c404833d0ded07260318891046203e408c8007044e08bc0d6812f01f609a468e81250482004c0d7817b034e1acc635827f142a419488f8e5b08120eb424e85db12f6193487583cf017e282450589271e5a26144f1832b097e0724699427f8c2e1e4c3ca8c6b1912329c4f990eb0c9a06fc1538729134609fc832911f1cb610242ed427f845231ac50b8a1b13a226f471a8cc30e8e12cc258857f0d1e1a5c05e8659119109a60318951046203e408c8007044e08bc0d680fb0d66004c09781af112205ec30b8651024a085469d83c71416154c2a88a9321ee278c32c8657048710141d682a912f63c72117c1ad01f609a4097422780c6089c4a881bd035a03ec3598013000e04bc08c81af034e088c11783fd0816102412188af1b92352c2a785530aa2153432b89cf13ae176c25e82a9124a277c49c897511ba34cc13281c90ce604940ec90ff01b603ba121c0fb028e06f2117c1bd01f6069c0d69065142e27440a38dde844f06f40d680fb0d66004c003812f023206bc63581a70806088c031889102f6185c76090f717f64e743fc83cb143a090c32684d90e51001e11880f9035a1e3403184d3000e254404a801301f605ec1138651024a04fe0018a15027d089e0de81d7834e4e740a3c73d02dd02564a8817b035e394c3a4843d012a0a541788125000628540a3816b1a0a069a0a3c7490d7a342477888090f7e04fe5fd81a6812b3c6c4a88861012a081c57b40958e9210f472986bd12a205ec43081af012a05ac16782df15ee2f947b18e9b0b7e0d7408a8765034d02563a486bd1056033c21e902b028e2bda003c4d302f6018c11880f910c204640d7878d000e1af472987491e36471421e80cd105634243848ef1043e025478d87490e66075c568805f026a0eea04ac82b2056089c03a813f012a0eea113c9fb032647d210fc30f0e921af41da800b0d6d03363a4843d061e394c8e286bd035a31ac0b581a7039e347411d82f1076a002c0928e1b0272033400d83b9015e24cc1fe841101be166c10d835a839f394c3a4843d238a3c6c0e78411081e25fc2cd842f1c35073e3a4843d061e3c6c728843d061e1af437d83b902722f92003c4d302f6018c11880f9023206bc0d680fb00260fb4003816b059e2bec50b8933039e39dc68e8115037a069c111929a839f2bec50a89df194e285c4e88c6b024a398c76f864d037e241c4b988bd134606a40e78747092a330c11481a6839f1acc6a58e3524b2089c0e741a995f6285c4e886b3123205ba003c0fb02f61e4c3ca878d0b32001c0de821f02dd001e07d86b3072a15cc635878d0ca21d5c092843d061e001c005808d028a08bc50b8a1503522612117c40110ca419432583fd090a0ee423591c483531acc3c98795194e277c731864d062e24542af8449088a09fa005c6c3199d001e09287930f2a15cc635878d139e329c4f98e6303521934003800b11fd087e2cc86b302f61cf411789d312ba15cc63581a9000e002c10f41a993a628644328659223e41944e789df0d660e540d4806908921dd2117c6b307ed06a620086b3072a31ac4e789d3194e277c50c886520ca447c325865900d21dd469984c112f60ce402981a91cc60492034c2bf00d1087e359855f120a256c4bb821f1f6237244e786590cae277c11785da87db03ec359817b035e346c50b8a1513a227cc35a854b0aaa15740b583ed037a05bc39e83f79b02069a1f6c0fb1a36285465380f918d61e343288757024a398c32685f9038a0fb421e830f094205bc21d83f7022a1bdc2e380c908fe164461080ae8943182c32780fb18d636140d3811501c605ba21ec6c108fa1bda21dc60b0c9e03ec63580e3034d0fb632881250c16193c07d8c6b00ba016410583b502de23ac1fb8d8507d90fde0b7860b0c9e03ec63590310b8e0fb60d380e302290efe35e874d15a90c0e2b08ef885731d5c15c430198ee0b3a15cc20d19f2242437f4279828a02ba08cc11900c505560a283be8293104c267411f89e213dc27a906d1322359a08cc2c502320bd411880f90f1a069c17b81251fee0f541bc810b0f7219e402d811f10fe217c1d8814909bd047e0d382f7024a08c407c81191fee083c1bc83d505ea0d0468e869d0f1a042c33c87b908f61bdc0de811f025e203c40681af035a05ec30b888918220fdc250411f858a046473b812505ee069a08cc80f05ea08c407c81af0f1a04540d382c505ee04941ea811f02aa18140d48119040e137c067827882331e3411880f9058a069c17b8125023e05541f681a905ea4cac25d878d046203e416281a705ee049408f8155035218141ea8115101e06bc02e850902323eec3738279825210f40b582cf09b906a6235846500be083c64782791cfa23ac0374155823e))))) (q (q (q (ReplayFast.packedGroup 6 0x315c547418786fe1e740c3834f01da026c1b18fe50492076416d835d0642134459787af165a244c06987570f1a0c04486823b08ca165437a8df908fa2a3c119813b00d9061e076809b06c60b6c0c3809b01da0d8c2688b2f06ba0b6c7f283fd08062c5c0fdc913036a0f640ac418789a22cbc3c687af165a2abc30b83208137092436880ed03b20b6c1ae812505ee0d8408a8407185e0bc43d789130f621e740bd81b504de026c0f240c387da1212030c7570476018204dc14f022a31ac3c68241081e1c244a88003078e445498a8d59142a0ab4504818704ce09b41358867197e249c24e85db0eda2354480898503f612fc04d80c2881f06d4178878d0872226c1e083d90fe6214c15689511406192c1678d5919020acc1328867002a0044009440d826e1212203c88905b50ace0d9887101ea0acc94781a2880b01fc34943ed9a2e1062124c78d05b61ebc48987b10f3a222412483ed07ef226c0d743ed85b603b41b1832191362c8a124cc2f03ca07643ab82db05e203b41248fe506c62cb419083f907030c041bf432185b606d4617807900ee03b41ae8b1f061a2854653885110a643d430283c1069e044421c842723d204f2186ccd31a0a0ff458b91c508710c066d28b2684930d74092817b05ee0d8408a81b5049209bc129842107f203ec00990650d662abc50a83f10c0a000c2608337027a2542137c3fd080610e48e2895084a71a2c167816b10d20ab450a83c106420f1c653870312a22144097813d0c0a0442124c64f121a004c23a83f902d503b616d83ed03b20c043ab82db05e20fdc34580ed04921efc404826f16821af41298ef084df0fdc34580ed03b20c043ab82db05e209243df880922d61f0412a81e484a703b40ec83010eae0b6c17882490f7e202429385290a8601dc1fb868b22d614e41bf81a71f262d1c7f28a2d162a0d7435e83f90c86130c1c0881519423c6c1da845f049e06d420690b1166e16142c48339023a44bc06f826e849303b41bf81a707ee3e4c5a381d906021d5c16d82f1162a3f941ae8249061a0ff44338a151436000c4de8da516622d04384841113f60fe44048ddd070214e4294852720da44bc2618605102a0ce2124c1a71fca0b6c0d981a501da0dfc1fb868b1f26218418081d904a609240c9c0150eae27ec11381931ca6022a129c0ed07ee1a2c0ec83010eae0b6c178840516821f641fc88090702094c29c8cd0880b0dfc6d281a686df10943c1430d8d16069c5a3875705e22c5421c836f04a60c3412483f98d7a34221b7c3c10d16069c4328a93142a2a8c0018da516622d0472991c4861b1a2c0d3864b04a6193c0f182499b4a2d020f1c4130eae1af4415908f002a03d40d185bb0b82050c09b85c709460fe402f848118d103b61fb81a71f262d1c0ec83010eae0dfc7f282db0f1a244c0da81e3140632046d28b410d7a0c341c08d091056423c00a80f501da219c48683fd09b60922076c301034e3e4c5a3837f07ee0b6c7f28da516821af40ec8757061a0e04684879d03ca244c0da814f0f1a0bc41ae80ed08720ff4384836e861b0b6c0d38fe506023e4c1fb81e31406320448981b503b20bc41ae8d5519a603b46d741e38f1a1a2c5a381e306190dbe3e387c5162a10a459886a1078e3d9c6ac931514060ab43b6818712fa176c04d8c7081db0d7416d81d9034e3f9418087571f260fdc48987bf0f3a07943e08b410d7a1f1c3e281b5029e1e345a38b1506de0f04215817102ce0f644298b311412280c506899f190226f441882e500fe12f446e80ed1a1220ac2618f99007e005409085ab034503b61bf81a707ee1a2c58a836f0702094c34a84b301d90fde0d38dcf16290fb64448b4887d735841b943e588360ce219ec89105b50c061b9837f1ac2069a173c89b05b5065e07a81b324a2065c22781a285bf06cc4fd4295827a01b2137cd5f20b909a638483b8849b0514242424b803e1b1c251856d08b9092609b81a2846305bc39e83e48393011c1b2824882ff0adc137414788121272095c147115d047e44d806282330d8408a401d8a9e3cb44c286bb0ed21d9c095894a800f018c44d8007010a304200bc5e51eba1a42003c23101f21e340e48017024a007400382071e35007611881c9002e04943c680f9003a205c3dd86bd0e9225ac37b4007846204640d68007025e072400b811f02490556415902a823f03e435e878d0e921bdc22f811f060231dc0b5854d1ace09a44c7411f835e1e34302861702f6217c1f58062802f072411880f90e921af40d68119000e00741268951023e20ac00b854b143e2c42014c30f002a2b4481e8154802f03e43a486bd023e20ac0d780170c9e287c2098b10802f047c09781af04d2263c4db890b02fe285c79689850d760a5407c8749062a06f435e812f035e076450f816f002e45542bc8f510af61a3c25b8029004e12d4125417f84d226dc4c7812f10ca21a416387c522aa0a54694869102fe01fa08fc12f035e31ac0b582cf0a9a047c134898f136e0a546b381c7047a1a3c7ab8865058e0b4425787611bed0a5630b827f89a605ea134cc8112fa1d84432424d803a001200bc0f90f1a139c00b422f836a13b20dfc30f0d6d007611880f90392018c3c68007025e04640d681bf003a05ac167854d01f21e341c381250e9a1af40d78c6b0dee117c448817b0c2e) (q (ReplayFast.packedGroup 6 0xd8c08c81d906e6353c0fd8b2682a31344597863705d6181431b88b921ee2c5c1fe83d7087101861a781d901da0d8c2688b2f005e046408082db06ba0bc4030889b16462244596861710aa280c5068c81137a20c479b8731021a192c2498151162e05c421c8871034a1a5c29c880913f60e020b8c1d901da0d8c2688b2f05b60bc4017811907fa1c2487b87bf06fe20246d2852708de2c9a0a8c8551406320472d8a0d137a251420182ff1172387c1cc87bf0582202424e853911e21a5c0a881aa80c303b41b18061067a2cb2030c34f01da0d8c1738b2303b2134459782db05e200bc30b88551406283464089bd10621cc4086849306fe0764076836309a22cbc4188731109e00bc08c82db1ac236941b98b270d7a10dc2158d0900c104364328c4d0d1d0186325864f03c500be017806101370dcc6b0837e805f0b6c0ec811911220d7403082f106e61e34076812505ee05bc0bd810d05ce06bc017809b013a00e430581e504ea05c40978e3b015a28244e2817282e3018404d803904ea0b9c0d782db112205ec04e860b021a03b409282f7132d026e17381af021a0b6c448817b00c204941b9878d013605c41a7409b85b6076408c889105ce30bc01781af02f604941ae806105e21e3407681870f4239bc0da80d304de062c156886907820f1c50a895123d2119404d418b8c96193c7bc846506723ebc2cb418785b6076408c889105ce30bc01781af021a05ec1ae806105e205bc0928c6b06e61e3408080ed03ca09d402281731382272461589c5190226f450584771ff623e4731886702f3102420586a282e72a7c37187310e6a07a407d825b01e608cc11a84a323ea03243854045835e05bc17b8c6b06ba05ac16781e700361d44022402f85ce06bc08682db03b20464448817b06ba0184178816f01da049417b8c6b06e61e3444487ff185e05c409785c702d60b3c01781e504ea006c022c985138a25b42ab85590dc607a418f81ef04c60ab433d80450812102c79085da805f05ac3c6835d0f4239bc0da826f04a600bc66941718c2e43d450489c5132615e42bf880b06461b8a086c2db1136018408c82db0472117c448817b01da049417b878d035e043404e80390c1609d480980ad0b8e05c2056c0ad02d505c604e856102e504361ae82db03b2046403080ed024a0bc411c81af02de0dcc236845f112205ec635878d020230bc3ff81790b8e061c086818b1cde079413a82250a7e030c0b88a15095e3c0472d86950c3a2322112c5c70ac2117c39a84b501f644bc41583b3211e136c0fd418b80b606d4069826f0b2e21a40178464821b01841ae81d9023208e40bc85c70ac21ffc40087f3185e06bc22f816f06e6192c32781fb01f61cd4086848b011205c47378465067104362e385610b7229a40c58f7d00be043416941fb905603cc01f85ba830f018408c82db047205e42e38c2f01da04940d7816f06e611b422f889102f631ac3c689b9136e329c4ef8c811ff621447318e3b1cb6014c302897b0b2e034c73781e504ea080c4328eef0edd05e661782db00c203b409281af02de0dcc236889102f631ac0b582cf02f226ec4dc89b7133e329c6408d8f1ff6398c66982c7054e0d2c2ed84910b4905e6167816b185e0b6c08c806101da049417b81af02de0dcc231846d112205ec635878d02f206940da84e30d2a39bc25a81e504ea006c29f8985138a0abc2ac88e10dbd05e616d811900c20dcc448812506ba05bc0bd81af01da0bdc61782cf02f2061c0b5846308da31ac3c6810102b20ff41568cd303aa347c1e683cf142e094c07580e9055e094473788c90cd207947b782250939061e0b5878d06ba12c4257912f0d2a06940ac83fd19a6094c50a8e6f04ea030a0bcc2cf02d630bc1ae82db03b2046403080ed024a0bc40d7816f06e611b4448817b18d61e3408083c1086e214c156826f1412280c506834b0812102c3d089c5133e32044de85a503ca12c4780872d0c3a1a8a0b9c18b097616320b8c11902e205ec2b0806104ea079409283730f1a076416d835d185e030c4e78a151aae03ec3a8882b076603cc684908f094600fc00a85bb0e16192c0648865046632520b8c63d060504660768fe50232049209bc015238e0e32096c0eb01d20aa2062c1ef0a35030e4e18ca70c5d026e09e851902ee1064062841d00d901863ce818703b203b404d836309a22cbc7f282490f1a0b6c1ae912b05e21d5c3d78913165a06d4030834f025a030c21c889b03f60f040b88b170242100c1568493007e03ca061c1b50eae134459783fd0e12030c2308bcf102a20ac622848b094e2c7c0ea8859024205cc05540c3833a06640d08121016205cc46f80c2825b0d7416d81d901da092404d8fe506c613440c38b2f22561ebc5968061122606d40a787b103ca1f1c3e28369026e00540bc807f025a0d3c0ec80ed06c60b6c1788fe506ba10e444d83c11646076c30b82b30c963652096d0a10d7a244c3ab87bf033a068444d81db105611bc1c5812d082a093c117413781363f940ec824905b603b41b184d1030e2cbc895835d00c21efc7cc882b1136076a030c913036a1ebc59687b10eae0bc42688b2f0f1a018411d80d31646099c2e38b1f061a285465391e910a611941e0859502b204449818137179d099e48980d30eae08ec0da8121187229a40ac86f5033a) (ReplayFast.packedGroup 6 0x30bc08d82e7035e182c0b5865b0aaa31ac064899f0be616bc50a8a1b194e262c0f891e9137a398c17085e30f2e3cba08dc01d05b60464076812505ee013c4448c2f02d6155408089851136032650b816b0cb606bc3058e5b0c3d013e16d888905b6226c00e835d05b6076408c802f0236047407d889102f61d7c617816f05e2049463580ed035e054403d87310eae0dcc355809f039a012402780b50192396c2ed82a71ff61e640fb8de6819300bc0888413003a0b6c448817b024a046450b8a151326000c4a8822d061e36140a280af016203241a782391955044620e86cb0f0502d620487cb04561c52027ce63140632043ad8e631406320472d8a0d137a0bdc3558a09130a274449389c50c3a0f3c0a7809f0b32176c25e8353009e192c08890630656317c05a855e8223245c3af8c6b03de3f6425f812f0b8e04444a88403097104462098110809f1aac6358a9710d225441a4822d01ca3354365848f1e0202346f2866880931aac04f817b05ee31ac305864f1a7205fc02783cf0092095c5048a030f962614640855d0ab6396c15485db03a207bc463891704e505fe32786ab039a027c0bf8a09142e0b8472d82c70ae905fe35581cd138a05fc3cc81f70dbd05fe17b86ab130a34e418382af02fe247444f87cb04e607bc11488d0839b23e44588952837708a447a417f8c9e2434432817f142d01ee178807b101105fe4e886ab0e6a1e5c4c28e3509a905ce208887082a322440d7817b0f7e31ec3e981ab036603d44a8870908720f040a881a30286182c327825682a306bc0bd864b089e182c12b407b85e245ac3fd878719d6096c12a807a823b0bc43a8882b113637ac5008ed3072d046e617801d005e04640ec82db06ba001c08e889b035e05cc448817b023605fc3df89fb0fb6243407a841109b605420bfc35d05b6076408c802f023a05cc08d889b10561d441788809071605c4384817f17da064e3648dc682e312940b8417f91221d4417881930e122b4400a8439235e08d4547411b91362244415875105e206cc4fd8809071610dc218830f023614a456884ab028a0ee208dc75113f620241d1846f03f61294769811b03260174555417385b6076408c802f023a226c00e8007185e03b44a88403035e1d441788125112205ec0d583c7262a34e415687bf0252192c4048ddd08de0cdc2828ed2823b30bc00e80ed024a004c08e895103560b6c00e84fc823b007416d84fd185e007400980fb05b6001c0f2816f024a00bc08c810101da076408e80f90eae0fdc08e80f9072a1acc2cc82f718d624340dd8a17142a261465389df05e6398c03e885121ea1dc418b830702e63d6448e817f09b506ee48686b31cb6447c4338e330692102432585db093a25d4478817310a2282c4f1876f194e447c4dc89cf255a330c259848f0d2e35a402884c882e7181430b8173025d047635987350186273c50a811c8357000c8b441a590361b2c0a283bc826f04cc20d918d00da0ce40cd8136831710943844187840208cc12d41518286068a04dcc8b0d8a08b43c18425083a106c384801500634714020401d85ce03b41b1801d162e0cf40a8803107820764268802f02320b6c1ae82f101361c2443889fb002a064c11a801100f62a3a04dc1d902a21d4416d82f100620f04017811906ba1f644048543013610e40da805f10620efc530409b805e076416d82f102a21d443ec88090a4e150c29c8ddd01da0d8c173809b163e2c8c00e8b1709a22cbc19e8b2d07fa334c4188a1b14c226f435e81df20da44bc1da88150c0a0a5204dc0ed06c6007458b8151005e04640ec82db0136104438484a505e21d444fd880902e314a423741338d8a1f8c1b7409b81da0d8c17381d909a20cf40a88031078200bc08c82db013621c43a8883114c20fe40c9409b83b20bc416d406180c21e0a00ec37f07d6054416d80ed023204041b181d909a22cbc19e8b2d01360d3c01883c106ba0bc444d802f06fe05c441587511646185c09983c905fe100c51486bd032621c414381991942002c77893190ada20241cb850b0f7e07942518bfb155e1e4c68c8a17003a0cda0b8cb230c2e100c58f81ff106229c42d984b11acd04ce44d8b23072a2cbc3ec8487101210e429c85290a4e069434b846f136e493c58f409b81da07641b184d1072a0cf40a88031078200bc08c82db06ba026c178889b0ea2394c35e843d19420ed400581b501a610e42438193033a04cc2c2812082a303b41b18380823b4ab41a4886682233a2c07288130d960732072c7830382018620d805e806320c407287bf00c20764076836309a22cbc017811905b60d743988a61087a002c06780c900622c9c1df86bd23ca1bdc37c8b2308fe017c17888091bba06d47788ed30a520fe43218b1f049e0c34093811d142e161406f899f20c20ce2072c06101da0d8c017811903b20b6c1ae88310e62039453085d1037610f40058893019e032459681510b210396418873100c207640768363005e046416d833d165a05c465388550c0a03942008a61087a002c064859508a600c423f8b27077e1af402f86f9036a04ec242806d022219bc78991c520ee1f5a0b9c401087a002c126417181da0d8c591873103b21344597802f023228545fd8865162e192c2498f790c9e171c0b8843d00160c3c6c28145019202ba0b8c73101da))) (q (ReplayFast.packedGroup 6 0xbdc08483cd078e088460880f90d5631ac8ee80b501da00ac128875f03de41ac114891511ee24a2135c00f02f606bc30b82cf184605aa076c00f02f606bc30b80f9000e06b413a80ed07ba45342a987ea82f3003c17b8c1102f606bc30b8c6b059e05ac2a683d30b661b5c75c89b9142a05e443441898f9e026a077c00f168d02fe1938cdb10ad009e05e80bf0f321e5c153802711b609c4114893121fe0d540c480ee8057154c394802b04a215fc4ca911884430f3c31080bf021107f6007816b0a9a304407d86ab02f631ac24c826b133a273c50a806b1aba12740fe822112fa28244e08ffb21d6446412841fd8a9a1aac63582f705f60bf43d982a90b4607f4234832f03ea37bc659426b938632246538271131a3fec875826a803b04f4737801c806b1d0c16981f5138e0b6c35886af00690b6e7e38f08806b009c3cb86a500690b4e0fa8799079a3212125c09b1622122420e824a8593094c08f42c1801e2dca15bc0e110790a963a1816e803300644d5427b8e7e2cd206dc751131e2664497892d2272036c10d81e901e1003e448800e84ef0de40da80d1024d09be23e813a80a33cdc347869105a2014403f411b8826136c08d426d8a9e181c47942378ac2211c6a4422b8a9a320472d82c88237046c24281430029089e5aa8b4f11422d3210ccb5316aa2d3c7838b4c83bf4e54983408988260ce4242808925b104ce2ac867a814b153c73840878cf6236c2ed80ef043101864e586de801f21f4031825300c6003c030808716950186052800f072a35341b5400f801e223c0ef822b00c2018c3338b7516c6153c5b48b6b1666193c14a88310da633ea030c06316960c24052879f220a003c44781df106a0d741f784a909fe0b8c1c7400f83be0294007813300c2223c5a587e915ed070e1b6822720ed068e3e7826e80c31afc3cf836b150e106c98c91ab1e3e0182007c00f00c504ce052879f034602943cf801d2386146420c81330386330414181a52581070e8e183bb04fa018442f41338f3e00748e18133062609f420e8ca28347115420d822520ea1062099c26d090a018622d805e801f08dc1c780a50f3e223c3e786c50266307c088878508361eec00791ab08b611c422c806101ca09ec1528277083e0d1400a80c726e2070c0d140a5814a018a159c61509dd0a562a78c9b0c0e191a052c0a516dd021e0438236814b2dd411b8187052a1ebc5998b6d05662d2c3888afd19f20834723881b014a446a159c187010f0c241f08086852b061c11b87af070e3182137c82b158907ce356879103e61b7a136c45507c909ae17e802b063a1b820c6c18d0ec5099e09d848480c33004030425b850a0102126c4190499095617d886284a7006c41a42498f9e0e2c581422f97721cfc5be422b846e018a112c41b00da007600e814318f5077e03181df046d034e09e81ff0b2a1634069816c841716547d7806c840b29145e6420190560f6a0ffc06d1e2612120f8c83500c5079e64d905f173d07965428dd90689078e2b0921c83bf160c0c341d9a37e2cfa0c3c0a700c505fe63584bd055208144b38fb10e261cf424d412d834e135c4a8411b884a0ce208cc01f1d16312c02d848c81db00b40d780f9035a3a5487a40eb8c1e448c19d40e98f76473403740cd90361b3436589da8193106c3c440c386160d0406791210f75025619f881b103a1bf498c80aa80f701b419c819b1bad013e3078968808b00f45fe402f88f20bc43a8889b10120e2c2828216803b04f40888e8b0289006e074801d009e0b9c16780c9013a30bc0b580ed02de006c3df802f0f9e011407d402f80361efc00e804f05ce0b3c064809d185e076416d82f1024a04640768007005e03ec4fd8865142a329c448817b0356214c4a883c102e500be064809d185e007400d87bf02de03a402782e7059e05ac02280ec803700740b780e9009e0b9c16780c9013a30bc0b5802f0232040407681d905b601ec0f2801b01f6004c022c495008a285c4324045933e274408d85a48037001c0d7816b05e2049417b8751112220240bd8539229e04bc00d80f9019a025200dc16b05ee06bc635801b130a1564167816f133e3d4c4e2804508da03ac2d2849109621b7c06181ef142a19a472d895681d70d2c0758cd3055a286c1e683cf137a200a03dc01d005e076416d807b01f6015e6ee805680f70b9c064809d003a0b6c448817b02de03a402782cf035e30bc0b5812518d600bc08c810101da07641ae8701092a01ec398875706e6073409689bb1412285c6f08ffb02f2334a096c99f13a21e6c2d240e983b2077c0748757025903a617380c9013a0b6c00e816f1016013c16781af185e05ac0928c6b01da1efc4328a17142a267c6538d270b423d4c07d80e90f9e079427e86bb05e601f4731892a825b007416d802f03b222440bd82e705e220248b581df02fe05bc40586a9009e0b3c0d780c9013a30bc0b5812518d603b41ae878303ca1acc35d86b9003603ec4cf81870b42197c20c812d067201b415b85290999077e354801d005e076416d837304ea1aac0ee80fb03a337743c1417f8c0a202c354801d05ce06bc064809d185e013c0b581d905b600bc08c810101da1bdc37c883908be082c02f889108ca05ec1a781518b66416a08dc34d0e25032600e82db09fa013c16d80ed003a049408c81011112) (q (ReplayFast.packedGroup 6 0x31ac0d382f702de0104305864f1c7624348a691e914121f1c3e2855d0ab624c44dc8a15124e40cc15481ef064a0f3441f404182de0bdc13f8c6b008228245018a0d138a249c4998985190240cc0a780bf01260f3452440bf84fe0f3c30e8e57017e17bc08a80b103d20e0c2e380f10e1603cc11a823323e9024e04982510cae051a0a7c61b08da14f437184f903d207bc224814e828f22ac871849c812720ac434886507fa1efc455838b03260944187814509ce3052020c2f70b3209fc63585731ff623e46f68e630c0a09440208119142e28544e28927130a1b8c1948093088623fa08cce5b040621944338657028d00c641587310d8a1f3c6f580b91a120a941c58709023206f41788393140200c48fa41ab906a049407c827f000624c488a8a09124e318c52a81e9037a06260d381892271054e07c827f054a03ac0de41518e6a05ba024c1a7000624c40d587052271010e13f8001034d009e164864f0c161e5c3cc911f058e24440a985db136e0604349400d8b3220d460881af01f2001402480fb004e001c0d68275001a20d409280f904fe31ac00280431412280c4e2893319023f3c8668a9f037a07a40f781a705ee40cc4be8441029e193c486855d058e1f14154414f8ea216642b9890502a203c2021c83501f2049413f853f18d6001447c8ded1cc638ec029860512f6010486689c1138a32044ee81a705ee11dc4be88651882195c22484c8808320ac2b081e903ea06f43a880f1046a08cc26d8485067209340a18d14801b20d460881af024a03e413f8c6b000a15cc4a8824705f20f1c88a8043141207bc4e28985153e024c220800d11fa34e40d34027906a001407c804901f630440d7812504fe0c0c05c860b0c9e010471d91e91412280c50a8027138a05bc07d87cf0ebe09fc6358869061a202c36f825503ea053c0de82e31cde3772186c959114606142f34255938a254c36f86dd055e07bc231889f04aa2612020c1af04fe182c3e786c501f21e34075822d191600f43c181bd098207d401183c10bde21544078fd480471b1441580230e5e0e7c1d391f50e120102181c835000a03e402480fb10563044092827f12a2000c4988af70ea227e40d3821b227103ae17887510179003e00780ea8603003c25d42ff801e0fca166c00f0599095e007825685d7003c6c442e7801e467a16dc00f13e10b4e00790128587003c579426b801e2e1a124c00f0c9105ee00787bc818b003c5e54049801e158460881af024a05ec63587010d56012400381ad002614fc04c81f71412282c50189c513a2278c64087a90dbe31046718d5d018a21920fbc90d0a7e1aac47c8ded1cc6181418382a7123a03f432586570cb20ce42ed84c107e231041618c3f13c103f67198dc9142a0af442140998d560be400183c7035628844e78a15008637c46a58d5d05ca07bc3354049801e304435581af024a05ec2b9875f01660e5405c864f013247a471d890d1372285450487c90f9621a44e280270dbe1b740f78049001e05ec71d8a0312b231ac2758467180e03f42ae81850551026600781af1822193c1ca875f0d5605ec3cb80991412280c50689d1190226f46f88d5d10d201260fb88c30092003c0bd82d1225d07de72d81a682a7193c640886912b21e5c3cc860b00a60b244bd85db1cb6061413580ca8133003c0bd87970f3206bc30583950ebe30446358e6310aa0b2404c8049034d026618b88ef055e193c35580991372273c50a8df11aba21a4488927d0bb502664b086ab1386026435a898d08e6379444f4099931624944e1809906360c6421f90ac81731584138801d0e12108412440b3801e1aac092817b18d6254417c8003078e273c50a8df11aba0b9425e80670bb6235c48e80b30172214c12380431412280c7ec8985128a41ec0a988d281730f1c17c87990592398c30e8a03021217bc4a281530c5102ce007817b024a25441e38c6b01720b2442982470086282405981f7138a0ffa164c7990cc102e61e382f90c3a02e4084418b88020074138818b00d909c6129801d238a21dc1dc827d061e017c20e846500d9036e0f780da84d7156c30584cb0bd1094e23587a10449092e00e83b9051e1c2426d8249884a0c4a0fec4db062507763cc8853053a1b7a0c4c21b01e105e64978c81080626cc43441518436025c87f411d8f1a062401640ed83de1b5406dc319117a263205ec78d005a0e5c3e78a011da60bba043c041002900ae5fd877105260f42013c3cd03ee4012002c01b04a6018c444800f0592094c0d7812f02de05ec30b812501f231ac00280fb0e6a358c0fe8599034e0bdc55c85530aa2009c0154005801e0b241298c11035e04bc11c817b0c2e04940d382f7000a1d440768599105605442a5880b0aa6154405e8101010e1b143e789f9023a0e2c10d878d162221444a88a09126644e2043c00f01f205ec6358007022e28245018a0d138a24cc64089bd0dc6396c79b81ef010d02f60078751182205bc0bd812f035e185c07c811502c602f4798899301b628244a88249022d0546007882b0ea203e40bd857913aa264c35481dd1412064c1c582150ada2c42076c00f02f606bc30b816b04d600d62a68150800b003c097817b05ee0884608816f047203e40de80050e860b4c01a895101da05e42a5854f0d8a1f3c415824a8057003c0bd81af0c2e) (ReplayFast.packedGroup 6 0x285c50a8a1b1326329c5e389bd21ea21541e083cd0085005e4a8879d0d7e06bc13f861701f61b4488f81a705ee396c1108017006205ac0e380371aa9005e2a7864f10ca0b1c3df87830982005c2f2801900fd00c6209801d00620f648e280e508361f540fe40318826014c01882e909b5000e00588351822018c09781af04fe185c07d8125000a000c1ca8069035a001c00986b321ea2abc4868a091416280c4f18c810ee21dbc88f8d551c660afc260816b0c96196446185db08260c4c19c82f712ea04f416d8f2d00be139c264406985e206bc13f861718d61d5c36886bf0f3a069c17b800900d205ac16781c7047a219401bc3fd0f7e00da004c07d142e28544c98ee7001101f6327861710ca04343df82ed137101a63ce86bf0826014c1e091c50bde08940f485090dfd014e209801d0062146421084db047e1c243ea82dc800706bc13f861701f60494002875712a2085417c83c700063b8c5048a0b021228540f489e3016e0b9488f8517035a004c3598d1b20ca3cb412140438ebe233427884f50d1e15e4325854b0a9e00c201bc01d03c21e143c180e502220a0c21283d9010d00c600e8313083a10941878268801720d40318835000a04940058af712a206f407d81af182200c40b582cf006e06b400981a8806f06f435f879d006e285c0b7899f13a241a439e8fc503161efc23280e4806325440de80fb035e0494635827f02de1cf402981ad000e004c3598043142e28544e88ca713be4ab4179803103621dc2021c1af04fe16640928c6b0ae6010c0d34053837a00140b7873d024a31ac13f86d10ebe02e4327860b034e0bdc01b8a17142a286c071893313a2329c4c591e9137a309473182e10bc6102c20488cd101613c463a8404806f1e7435f8865016621a2005c063048203ec0d78c1118d609fc368800b072a00dc0b582cf00a606b4003801315f61acc50b8a1513a2329c4ef8e6300fa0bcc0188771054e24544ec82bd01fa330c24a874680a703fc024403780160e5407d81af18d609fc2b98599034e00dc17b81ad000e004c359890d0086285c50a8933130a329c4ef8e6300fa0bcc01887710ede014c48a8449057a23f404b83588087243435982f7223e396c832814708120d4c0188a091416249c4c289e31eb21dc40348291079a0c92018ce6300fa00c2005c2f10eae03ec0d7827f12a2000c50a800b02d62bec6aa80990359002e4a8827f0016004c09f400b8ac21d5c35f879d0786002c21e847f00860ed4325864f08ca099a05fc46500bd02ce51783fd0f7e070401e821111d63a4c18783d9077101263ab879d009210f418740998f7e1afc042c79d0eb901263ab879d19ea002c067404188ca11ac02f403785e21d5c35f879d0786002c21e847f047e0c3c8e283b5027200dc1dc804b085a0982018c2f304a1009e8328e33031a352a002c00503e100360e08982800b226c41a808503e200c441a800d02d60b3c60881af024a03e413f8c6b000a15cc01387010082254405f8093035a09d40248a17142a2714493899f194e0b347fd88f91cc6014c18b825112c6236407686e3034e0bdc4c685f70652234c23984b11d31012641a800504fe06bc608800d059e05ac0928031004e1c040208951017e024c13a81ad01f231ac2b982c710ca1f140248a091416271449389e3034e0bdc70e898508ea051c25e83ad00ce155c2ac88d512f6247433481ef20d61b8c1928f61079a0f3c3b988d3057a297a024cc11059e2194002827f035e05ac380804112a2049405f8093035a31ac1018e1d034d009e0b582cf182206bc07c827f18d615cc07d86ab0e6a009c00381ad00262bec6cc8a17142a186c30e89c5194e277c1668ffb1882094402980ed12c622d2013c04912a21aac0b582cf182206bc13f8c6b0ae602cc3cc87970db6009c50b8a15124e24cc6538e63062e23640d382f7131a0ca42a5855511a625c4138402790d228bc1fe80cf004e09c473183cf0c3a155450180990bdd0126608804904fd00c641a800d02d60b3c60881af024a03e413f8c6b000a00c4380804112a202fc04981ad04ea032c5048a03138a320486682c710ca07bc3e281a705ee38744be85db0aae04ca065c0f9024a09fc002816b0e0202fc04981ad0a7e09d463582cd11f2398c12880cb142e28544e280db2199032e13f80f911f20494002816b0e0202fc04981ad0a7e31ac73182510232069a049c75f0126280c6408869145e0ff406782710c16155418640bf8e0203e413f8c6b0f1a001c3c7811d0d8a1f3c30585550f0613042f289ab131626244cf8a15141a0b1c4328e63059227a47a687cc8083304402181248063049413f8c6b0ae603ec3558031072a010405981ad00262bec4868a150802329c0fb40b3872a024c5018c8110d228bc1fe80cf04e2182c2aa914d01330bdc065409390a238ec302818a80830e54355827f18d6001c0208a03190221a451783fd019e009c138861d0aaa291c065404184fe1e5c3cc878f072a1aac6358e6304a224540d382f7016a09cc0208a17142a261445e81ef0375010688f8e1d0939009e3cb879904a21e3c1ca911f058e28bc24e80cf030209c46df80268063049413f895101661e3c3e08098801b20d407c800d00620a940de4031906a001407c800d02a203ec0d78c110e62054c0d58951006209d40d6812504fe)))) (q (q (ReplayFast.packedGroup 6 0x434076805280ab000441a835d026e2974051881116ea0b04071805502860e3c3ab8cf1041a09148038be91ec631445b781d3068e0264627878d08a2059c1e082e705ea0ab40ff80a50cb63b045d1414380020b045ba80a314ba0e6c151825f01aa17443dd937b23ca1d042c986050722117c1e0835721ee2dbc967928c80ab000441a82c116ea028c52e835d00aa38544188a150e62329c0a18c9124ae08341228f2a81c7000441a82c1014629741ae81470b960e3c3ab820d048a401c7b181d3068e31443c683c105ce06dc07182ac828f0e3c00088350286028c52e835d0eae33c41068245196e2fa47b181d318a20d1c2b6845f16d2059c17381ff052a2d8a0a1c001106a028c52e825f030d043e161836901dd030e59b836915c500ce000840101aa0ccc10780410002043c06183e9006504de09b8003800620c20a0cb0706ce2cf209fc0010b7e0164042413d8002104c026807d0b8e42bc90c9045032e18142358faf2176017c08b8c7b147504ee59e836915d104de000865120f104d600087bb083a206c1788e410f0628ec16c87ff04c102261288723011104ce00083790ba20cb2087c0010b2a1644379847d021d0496000810d0e92046635e856d078a0552086c0010e920e1c16b820d0c462fac489407f8002394c1f38749016e017c06b830b019e0ea435e807f08ca1654061859108fa0de43dd813b02da02bc2d881548213184c91840fd96aa1ab411340f3a4be1cfc73a40ed800220ac3a8823b06ee486480d85c71136035428481fb0e1642ec6b984aa80f7000420080d5208a4a542ca8faf00f503965a6873f16a900c6307803081c7192c8bc40578f9e015a05cc0010d8a02e43c28111220e1eec98b80d7118201ba06dc0010f9e1b1401081d081a7411400040a18002104c41587cf0d8a1d4484781931bd60e2c8fa87bb01ee120c05040cb8002104c41587cf0d8a1a0c1c483a7071610743a8829b188d02e620086c500ba11ac09b40b780021af47b140b395ea2ba456d8d0515c902ae0008eeb1c7631e43c683c1087a19e204dc2ff04d502669178000812f00043ce86bf02221e0c3dd881f08324c647dd407f8002100421980970066244c03f85950cfa026203fc00108fe11f4379807e8133000421984010dfa16540a0806f0a8e115c3784097800210cc20081b907d2035c0bb8595061609ba019c00112262f9421e881b0d8619f41c285950dda00ca044c8ab10cd000e0018b810e8a2c2a00fc001003e081c18587bb2656059424240878f4e021c0b182490111025620e918c810f000402e84130d7e106c16a918d09b6007c7dd8d190671021600083e700be09241078001012a0d1a024c043009101fe3dd806f262d01f600083790b8e0cb203ac001080211ac20d80ab053e0d0a034c04320a205748274053800203540f1846508d60e72028c00106ee0334028881716ba2a2c20d8cfe80a300041bb80cd05e2207c34187bb047e107467f85492421006e23584db0035012630584fa80870c54000402380460a0c36c403b9c7621443078b8e806f33bc51e401b88260f92000c01b000207c2018c60b171d00064448000805322a483f8bfb16a1009e5928864802f0c440d3400b846a372a004c73d0d6600144e78a151bbe31d40134005994e277c428876f0c0a1392000c001106a047a001c73b0e722bfa000c83500c6000441a800b025e153c0d78c110c9e09fc3058125000600140048031035a001c00b90f5121a47a460382fb05fa280c3e287c7142a131c154895910d206147ed4009906a002c0978001035e30440928c6b04fe001400187490d7a0bc40d382f7002e1e7400440178a9e193c13f81ad000e2434027876b180d002e41a8001000a000c0318e53035e3044327827f0c1604940058af7006225440d68007238a24348f487bf0f8a1f1c4dc8a1510d2005c0b584751eae0bdc461401787fa394c3a486bd105634241c58ac5011600ec02f829b077604e409a8ad0801706bc327812504fe0bc40d38d3905ee2544024816b001606b400384751219000641a8063106a09fc0d78001025e185c6088125000a000c3a486bd002e2bdc4a880310052001c0b582cf21ea15345028a09140628344c9899f190226f482d8d2b00d60b1c7808050802f09fc0d7812f0c2e049463580050e921af43688017000e43d45048a0d132624cc4de80370032069c0b582f7229e2814223906c806f049413f80050e92254477181e90311000641a8063000a20d4608800300022bdc018803712a1000620080051ca6049413f86bd05e20ed40058465034e010c167800101a62542021c0051ca61af41da846508021d2402140499ca6471435e874910563424024849f0e120a2402987f3043d014e72986bd076a1d24415838b032606fa00cc82b211e136c00c40439056342484784db081a0052014c82b1a12287c384802900ea113c00c4037880200dc0e7891308ca034a01bc749143e0c3c267403186da28cc78c40199a12104c384801502860c4c242817509fe092200bc7cf0f3a026c0e18f1880171d2435e87cf0109000e002800b00062bdc41a81251822018c09781af04fe185c0de80fb002e06b400380130d6643d45578a091416280c4c989d113c632047a88ce3223e2bec71982bf0cb2230c0bf82f71e59005e0d7827f0c2e254463586d1002e) (q (ReplayFast.packedGroup 6 0x29e6768000814b26d400040a381ae000204cc0d50001022e068800081072ff4000407780860dd2038c347000101761a0800080b70c2400040578086030202ac3df0001013e1ea8000807f083c0004037841a0002018c377000100be1bc8000805b03fc01640298002003c184802f006200a4630402d800200b420c8dc4806300041be820d048a0262016c001003a00b2017c029014d00b614285190d9a428c3d080c880530004014800f07aa0c2451583790f720d0408580c708f61ec46508002805302940768001001e0f5444d88891cee232c184883101e608bc3a080290a9e00b408b820511e6280a016c0010a9e003c1ea830904ba015c479878d14064322014c001001e0f5417881731cee0de444d888910621d044fd80e3045e03cc39888cb023a21445048a03141a264c4cf89bd006e0814014802d24c22dfc6da8d82805b1cfc59a818304562de2014c00108320c241c5803f018e09e2013c00108260f54184824a801f20d401380a3106a009c52e80010052097c41a835d041a0914013800f013a1d5c67c82c118a22fa43c68beb08be0f04016860f10ae4584504402d804e2d8a014c187004f222400740158ac2170c5ff400f800220d41ae8055001e297400a8071070e36f440b87bb089a1fcc2614015814e003e44d8001001e20d41b8804d1812013c02a835d0176009c0a0801503b609dc41887310b1e02dc775891300be3284690847b018e19e409382df08690056000883506ba02943a480b71dd601fc72980ab07ce017c5018679036a320421e815907fa079a007c89b00020154086883506ba038c1788751004e03b400787f1218604ec025816d1a1e098c00880c30c2e005408b88510f1a015a00ac8350fe22824501899f1902077c6b080b306d22cd2008c001021a1d4411d80db01b200b400887bf121a00542358522802b0004545805f066a11942c8401180021d4411d802105e220240178ed31516205c53e400f804e015408680ed05e220d41ae802903b602bc0168205001e1efc4fd801107fa21c41e083fb14063204418841701c900460778aae801f01540868029106a0d7401381db015e03b4016820501c60bc4041805b00221224280850d006206cc00a86c7001e048406f923d033a067c2908871066e0f0401d8831055a282411780e51992100c4cf896f167100c6000808300aa0434014883506ba009c0ed80af040a0044286850109121d4402d80e300ee1b1c42c800f0242048c02e8437102e00c41a340778002020c02a810d005220d41ae802703b602bc076802d040a0044286850101c61eec063805d01be48f4054852100da00ec4188a09140608bc072899f1902417475e405d8002048421b92f88063093c393401181060bc402a87511012140c282853900ee377441a835d01c6009c01481db015e0174145805b021a03b4016801103660054363800f024248f443a8521066e00c401d8831141a3bb4117400f81da00b4058808b007605340078a030a42332465c408b81da00b420c845d09160bac045811701df03cc418408b9412280c4e2899f190203f46c182b510622a5c39f8182802b00040639165024100463a880150d0208d4008859b07fa479c8928521066e21a4680803a8107000402a810d004e03b441a835d0052076c057802d01c61d441f3807905a605ec1ce82490412343c05880c701e22d7408986c7046a29f40ac84270106122c1fe81a103320cdc0078b8b03aa081203cc00107ce0bc4404808b00f2121c14689b5036a49fc02f40af80020bc43a88057140239bc1f380d1036a364456181210726209a014c001004e015408680ed106a0d7407182f10ea2008406d80c510121efc4fd8001054603bc1028001005a02bc23c82170c0a11ac0148116815f000406a87bb22ca4a5405783c10906214c014cd01005103be000802d036603541f3839d10e20ff40cc81770c0a2abc10240c580020a8c06a80bd073a022c0da8487158502f600085050a06085a013c001106a009c02a835d017a1d247758118817b009c052c58f1061013e7c7836701dd009e44d8001106a009c0878055021a430c1ae80e30ada0bc43a8804b017a43ec00582630136058c061804f002a03142d4921f014903162b680f70e1e2be2027c4a51a1247fc35484db1ac2013c12c8b4c814b058c2b682bb0b52136c25191f5001e066c6bb409b8002029404d8331095a06740c889b4814b00042b687511056026c40d87bb0662342425180150b82142c0ca89b481370004010856d05e21d444158a8b00de1c8440f406f800201dc2b6838b101201bc28292f50b2901de3ec85431011009e02a810d1136029410280010ea220d41ae80e3007e043417880770ada20ac013881b0f76423c251838b002a37ac28585c10f7e21c4325844f0782219450b8a151326329c1fd809b018900fe41580f5007e36144fd8a7c804f20d41ae80e3021a009c076c0c51ac209aa071caa70001009e000810d05e21d4405e8077105620d41ae802713f600541c58393046a031c5478341041210ac1458010804f15b441580e309460e2c2e087bf0c96113c4868027171d038e00080c7015e04a40cc848310e200ec1e08a091406264c4a282191c3e076203bc0010ea220ac03b87d9094a34240b887ed07460e2c177846f103620246c280c7015e1084169814a814b) (ReplayFast.packedGroup 6 0x4fa00ec0030036104c44d807d035e007408a40258006006c0a381bd06ca03ec1118c1108063a9c3fc893512661f243e588b3142e0b94033816f12421cf4012401d8006003c00d8147037a304407d801d005a06b400380130d6600ac557885107fa282c0a889e3008309943b8402b801e00a435983950c3a186c0158a15194e277c4298771052603b2015c00f00060e54719864b001300240b7401d801e000c00d8147037a069c1b280fb044630444a882c508063a9c3fc8931126a24cc3e487cb194e251c4598a171f160b94040816f0e7a072200dc00300c6226c00780290006006c07c8c1101f606bc305864f003a00ac1ca805b009e0104097826d131e280c87a88f90f3201a2020c003001e00a40d7864f01f21aac06b8115034e01040de873706ca088c02b87bf008605ac032cdb300bb267c0244043801e00a40018043017e204c02081bd01ae0454027805b0ac201240b78185121e011c86c405799e62192021c00f0c9e1e3473787a323d2028c50a8a2f02cd0106027803100ca03340208c7b0822020c0c780a48057000c00d81af1822193c015812f0a9e0a5a01bc003001e00a407c8f0713260122015c00312a2304400d81af0c9e03ec01581bd034e0b1414b80370aaa04540b580c70302034c28483008057003c014800312a203e400d81af0c16304432780fb0482069c162829708062a5c2ae855b142e28544998ca723d223e47df8fb90592094449e85f904523a9c1ad8077020a239200ec003001e30440d680131b31006e44d80290006003c07c8c1101f606bc00d802b025e185c00e8a15114e329c0b58027022d0076001804f008600740138083100e05aa021c003001e016c07d81ad000e004c08b906514160ff44f183b704ca338a015c003003606bc07c8c1101f6069c02b81bd0e6e010c0d68ddf13a2285c01540438166010a015c0030052003c07c8a0911f2278407d86ab035a001c0098117059a187401540578006006c0d3840101ae15cc027805b01f603e43558c11006201940a180f700ba07a4235825302e203a40d6800700260ec40478091014a192c1fe870910d20fc42888421142e05ac4e2837b12c9006e00181af01f630444a881a7058a006c001800f005204bc30b840301f21aac0b782390e6a358c04f81cd1572150405a87990aa60f2c15382af0bb6235c72d8a171436264c4de857f1aca015a02ac003001e03e447c8003001e00a407c82811f72094200dc003058a069c4a881af01f2304407d801b037a1cdc1118037022a01440b582cf1a0a0a5c50b893313a2459c2ce8cd480a3000c0078099005e25442e3813d009a048c50480df1266459a01bc003001e00a407c8737016a088c20183650b161fe449889330f92270c6538a171f0a23e47df82e50ae9006e007802900060b140d38951035e03e460880fb0482006c0b582cf1a0a125c14b8a17142a15644998ca711f23ee47df8251060e17e44a182292272459c07380768037000c0078029048215cc6088951034e100c07d80f90d5616640b78735003606b4003801320ca2abc0788a148037000c07d80f902de1cd4029804b0062100401b8817024202bc20e813518f61f54227801b062603247178199014900de00180310802069c4a880f901ee11ac20d87a100da014403a8129078227044a28e1e8053000c635400f84fe000e014800306e220d2001c0ab00061af44188731006e314400780fd0f620354039802902ca01540ba80b721420362055c835015620c401490c306d209ea055c83100522bac39f8ae08007000c83c800f0156289a053c0a3026e244c087409188d6115c19c40158ac2170c089801480e700dc3ab818700e6244c05180d4805b009c016403f880203fc0c58173026e00fc2ca4019809e016c3a880310032038c36380a7028a0622020c1c1017e059c0518e6e807b100402d804f0062019407b8091023211ac0b880e90b12115c287845d06720f8c05e40238d8a013c01e822d004500062b0882b00b6062c00081830d8e051402040bf83820114116870902ce028c00640438802016c02780ff0316061488380428167158402d8253003a02cc147810b023609f405f40f3809e0504208825a81e3329c429816113861b7c0ee915901e60c5c7ac81cb131902460488166807f11ac23280d5007e017a020c0f100821004105418b80b6100440f40438d9a0692015c0430055000611b80008313137c0004187857200020c2c1e5000101160228000819b0334000418384020002074c0e9000106060f18000817702ec000417f871200020bdc3050001023e047800082eb33c40004173921200020b8c5230001059e109800082bb144c000415980860d7a032c0650001055678f800082a70f6c00041518ce600020a7c2ab0001053618580008297152400041478ca200020a1c1eb000105061d2800082770a8c00041378cfa0002093c4c5000104863dd800082330ac400041138c720002087cbe50001042e63380008043008400040fd870e000207bca8b00010246048800081eb0ebc00040f3808607e2078c3ab000103be687800081db010c1e840e59b82000206cc6e70001035e73b800081ab39f400040d19f4a0002064c3e70001031e90c8000818716fc00040c180862292059d0a3000102c674d8000815f1a0c00040ab9a3a0002054cda30001))) (q (ReplayFast.packedGroup 6 0x24cc64089bd08062fec8a68e5b1e6e22ac2a9893b00ee1a32000c00300c6000c00480011ca61d2405b805f014e043403f80c9037a05340678889034e30440028133002a18dc0dc811502d616540bb883708fa04e44a84005800600240008749014e394c064814d111230440d380cf016e017c08681bd00fe001408a800b02d605b407388370b22247c4a8816907fa02a2005c00900021d240538e530192053409240058006069c06180d700fa0484840895102d6122c20181d48003000c03188890006018c44d800300c6000c0078029034e06bc6088005022a00040b580650006003c01481a7000a0454000816b01ce0b3c0d7800b072a304407c80090e02047404981ad04ea00340de836502de011c3a181cd002228245018a0d138a238c4cf8c811b1e26f454f81f3020e16946aa88ab1e02057c12840118006003c01480f910a20b3430e80ed053a0a64030400d804200f2000c029001e000c00581a7035e304407c8009105615840bd81ad000e09d4000864f1c7624348f48a091406283c3e287c7142a256472d8869097a0ff40ab8985113e00340de81ed043a233c1328150801b003c00180290012002c000882b0ac205ec0d68c11000e069c0d7890d0f8a1f1c32791e9142a396c25e82751c7628244348a0312b2055c4c2889f038a1efc02d875101ee0bc4010806e8017000c08f800300c6000c00581bd035e25446088005022a03e40d382c506ca0044006876502d50046007802906ca100c3278a97142e28544998ca706aa354447c8fb91f7e08740708251055e227c4568cfa801b000c00780290b32001408a81bd034e0d944a88403058a03e42b98009001a032c0d6827502de1d0c0e68011141227144998985153e354428e844101c22412008c00f06ca100c7dc8fbf0022285c4e28933130a433454f8d5108820ada008c029080632fc72d80888017000c00280630006003c0048751035e304401882f101c6012c00590fb01de098c04d816d0021001600180631112000c00781a701ae254444d81af005e02640048c11000a03d4009860b0c9e2a5c50a8ca723d2215408b878d07821f3c4a0814a8027000c0078005034e035c4a88c110806226c0d7800d002605ac1678d05055a28541e08ca710a2181403d401388020264004802f01ae20ac2e3870b00a20134091815313f6086c3e1400d800600243c680070f9e02e2002c003001e226c0048c1101ae0b140d7802f0ea20bc407180db0042001c13a80050c16243405687bf00de01e2002c003001e002406d8007035a04ec010889b035e304401780d705e21d440d3895108060264029816b059e031468282ad101228541e087bf13f6046443880e5050e0012004c00300c622240018063002e0034004889b0006003c014804f025e183c2a7805b072a30440d7864f04da263c50189b7056643d4828869102b60302006c00300c6003c0018009182200340038013121a0fda006c003002e006c03981bd01ae045435f879d02de011c07d873d0012304444d81af034e193c1118365001a1efc63d886501e6285c475890f21b1003602d80450e1210b4058800c802f000c0318003001e00a40048017025e153c4a88c1101f600740d6800700261acc16282cb025a2614501865d13c2042406e401d8006006c004801712a2007444d8003001e00a43af812f0c1e1b4460881af0c9e24344328257054205bc50d83cb119a26f477b401d913600a4007800301f630443e587c900361e7435f8147037a002400b812f0c1e153c4a881af0c9e05bc39e8049132624cc827857908be1bf40f481a7058a088c54b916711ca040c1fa817c802f000c03180030012006c60880fb028e007400b81bd02d608c40d640178006006c0048c1101f600740b58555003e000c0b78175037a04cc00b8114803f000c007802902d6196c2aa816f035e0174693401d8006254400d889b00fa069c16281af004a0452004c00300c6000c004801f0036304407d8147037a00ac00e81ad00061acc0b5812f0a9a069c111816f0e7a12544258d5306a2404200ec01d005a006a015c003003a006c608802d0025007e00d801d001200fa00ec00300c6000c004816b0036304407d8147037a00740d680130d66007c097854d034e0b14095401f8006304400e80130036051c0de895101f6069c162840304461fe4001835d06ca00cc08a401d800600743df801b028e06f44a8800902d6304407d816f034e1cf424a82231b422fea00ec01d0036002407f8096803b006c3ce86bf0012100407f80af02fe11f420e8155231900260018063001e000c00e801b028e06f42098c1101f6007c1ca804f004e06b400380130d6600ac0d7844b001100ae001800f00b604bc30b90f5155e282c1fe89e300820eda00fc0030036051c0de8c1101f6254400f81ad0026075a00fc003001e00a44a8801d025e006c0a381bd0da2304407d875f0d7e1e740d382c50446100c00f8bfb0ff228541ae8365194e251c08a82811f16226c0d790f5119a139c042802b00b2022c09080d10129007e001801b0f3a1afc00e8147037a304407d87bf0f921f2c04b87850f06044440b82650836226c0018029001e03244a881a708060b14097841301f606bc30b802b022a162c49889371266329c4a389bd02b23efc1d08d650c960d4c04388ef003e0234098402b805e) (q (ReplayFast.packedGroup 4 0x185c00480050e921af4608800702d60b3c2a68c7d02b243744ce89b913260b1c0358f8d20da0acc69f82d0800f000c0078001025e06bc30b8009000a04343a481270016001c87a8a0913263ddc22f815d18ed001e0018009000a04343a480b70f1a001c1b687cf0346008c7a0400b801200140868749024e0522002c00300c6226c00780030016001407c8001025e06bc0b78f071326282401d400b9136000c0038039182200040978005035e00dc0b740058006018c44d8003001e00a404e8c11000204bc0d78617047200140b582cf1ace264c0ac40058006003c0148001000a058c08a81af025e05bc11c8617013a069c60880f9001220ac209800b037a0d943a183dd035a009c4a882c5080605e479f89c1131e280c36b8f3900aa15442a981ed0bf1002e0078003000a012c0008239035e03e409780090ea200c417880eb0142098c87a827503d21722002c003001e06bc000812f0472185c04e81a718220404002803502d500160078003005e0404000823902de06bc07c812f001220ac2098005037a02ec3a183dd035a1f3c0059071029e1c9a005c0090f9e00bc05d829b0f161e1420d8e6f0f4603240458c2900e1001600780030b3206bc000812f0c2e02740d38c110012090407580a121ea06b413a80191412280c5068951058a) (ReplayFast.packedGroup 0 0x300c6226c44480030052003c000812f035e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h91 h100 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u120 Z2899 120) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z3868,Z875,Z875⟩,Z1546,(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 (R u120 Z3295 120) 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3958,Z1043,Z1043⟩,(R Z1741 u100 100),Z2430⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,⟨(R u57 Z1231 57),Z4037,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1417,(R Z4107 u100 100),Z1417,Z1417⟩,Z2147,Z2745⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3026 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3901,Z905,Z905⟩,(R Z1583 u91 91),Z2348⟩,⟨⟨(R u65 Z402 65),Z3318,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z3977,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,(R u128 Z2471 128)⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨Z1281,Z4054,Z1281,Z1281⟩,(R u7 Z1977 7),Z2633⟩,⟨⟨(R u71 Z732 71),Z3721,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1454 u61 61),Z4125,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2193 u44 44) u59 59),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3919,Z951,Z951⟩,(R u1 Z1649 1),Z2377⟩,⟨⟨Z442,Z3375,Z442,Z442⟩,⟨(R u7 Z1126 7),Z3995,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R u121 Z2522 121)⟩,⟨⟨Z619,Z3585,Z619,Z619⟩,⟨(R Z1318 u122 122),(R Z4071 u91 91),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z2035 u56 56),Z2662⟩,⟨⟨Z790,Z3775,Z790,Z790⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,Z2222,Z2817⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3211,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3941,Z1002,Z1002⟩,Z1695,Z2401⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨Z1191,(R Z4020 u100 100),Z1191,Z1191⟩,(R Z1900 u69 69),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,(R (R Z4090 u32 32) u100 100),Z1378,Z1378⟩,(R u121 Z2093 121),Z2701⟩,⟨⟨(R u65 Z834 65),Z3805,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1514,Z4167,Z1514,Z1514⟩,Z2276,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2908 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3876,Z882,Z882⟩,Z1552,Z2331⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R u120 Z3299 120) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3963,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1745 u100 100),Z2434⟩,⟨⟨(R Z552 u44 44),Z3501,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1249 121),Z4041,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),Z2607⟩,⟨⟨(R u7 Z703 7),Z3701,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,(R Z4112 u100 100),Z1421,Z1421⟩,Z2158,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3037 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3907,Z913,Z913⟩,Z1614,Z2358⟩,⟨⟨(R u65 Z409 65),Z3323,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z3981,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1795 u100 100),Z2488⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4058,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),Z2643⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,⟨Z1459,Z4130,Z1459,Z1459⟩,Z2198,Z2786⟩⟩,⟨⟨⟨Z162,(R u128 Z3097 128),Z162,Z162⟩,⟨Z976,Z3924,Z976,Z976⟩,(R u1 Z1658 1),Z2381⟩,⟨⟨Z451,Z3382,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4002,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1874 u5 5),(R u121 Z2529 121)⟩,⟨⟨(R Z628 u69 69),Z3593,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1327,(R Z4076 u91 91),Z1327,Z1327⟩,(R Z2059 u100 100),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z798 1),Z3782,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1490,Z4150,Z1490,Z1490⟩,Z2255,Z2823⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3946,Z1017,Z1017⟩,Z1701,Z2411⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨(R u120 Z1198 120),Z4024,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u6 Z1909 6),Z2571⟩,⟨⟨(R u70 Z668 70),Z3652,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1385,(R Z4094 u32 32),Z1385,Z1385⟩,(R u121 Z2102 121),Z2707⟩,⟨⟨Z845,Z3820,Z845,Z845⟩,Z1519,(R Z2300 u61 61),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3880,Z892,Z892⟩,Z1563,Z2336⟩,⟨⟨(R u1 Z376 1),(R u128 (R u120 Z3305 120) 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3967,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z563,Z3512,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4046,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3708,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1425 u91 91),Z4116,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R Z2166 u122 122),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3911,Z925,Z925⟩,(R u128 Z1623 128),Z2362⟩,⟨⟨Z421,Z3333,Z421,Z421⟩,⟨(R u70 Z1102 70),(R Z3985 u91 91),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1802,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3574,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1300,(R Z4063 u91 91),Z1300,Z1300⟩,(R u71 Z2002 71),Z2647⟩,⟨⟨Z769,Z3754,Z769,Z769⟩,⟨Z1466,Z4135,Z1466,Z1466⟩,Z2205,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3928,Z981,Z981⟩,(R u65 Z1675 65),Z2387⟩,⟨⟨Z459,Z3388,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,Z2541⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4080,Z1334,Z1334⟩,(R u57 Z2072 57),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1502 u32 32),Z4155,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2262,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 Z3247 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),(R Z3950 u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2419⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨(R u120 Z1207 120),Z4029,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u6 Z1921 6),Z2580⟩,⟨⟨(R u70 Z676 70),Z3658,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,(R Z4099 u32 32),Z1395,Z1395⟩,(R u121 Z2109 121),(R Z2722 u61 61)⟩,⟨⟨Z856,Z3833,Z856,Z856⟩,Z1528,Z2304,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2942 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3884,Z897,Z897⟩,Z1575,Z2342⟩,⟨⟨(R u1 Z385 1),(R u128 Z3309 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z3973,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2463⟩,⟨⟨Z569,Z3521,Z569,Z569⟩,⟨Z1274,(R Z4050 u32 32),Z1274,Z1274⟩,(R u7 Z1971 7),Z2625⟩,⟨⟨(R u71 Z726 71),Z3715,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1450 u61 61),Z4121,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2170,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z945 u91 91),(R Z3915 u100 100),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1634,Z2368⟩,⟨⟨Z433,Z3341,Z433,Z433⟩,⟨(R u7 Z1118 7),(R Z3990 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1821 u44 44),(R u57 Z2505 57)⟩,⟨⟨Z612,Z3579,Z612,Z612⟩,⟨Z1307,(R Z4067 u91 91),Z1307,Z1307⟩,Z2011,Z2655⟩,⟨⟨Z781,Z3759,Z781,Z781⟩,⟨(R Z1477 u125 125),Z4140,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2218,Z2796⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3198 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3934,Z998,Z998⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4016,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,Z2548⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1346 u59 59),Z4085,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2080 57),Z2688⟩,⟨⟨(R u65 Z826 65),Z3794,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1510,Z4160,Z1510,Z1510⟩,(R Z2271 u100 100),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3263 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,(R Z3954 u32 32),Z1035,Z1035⟩,Z1724,Z2424⟩,⟨⟨(R Z521 u91 91),Z3481,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1223 57),(R Z4033 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,(R Z2589 u122 122)⟩,⟨⟨Z686,Z3668,Z686,Z686⟩,⟨Z1413,(R Z4103 u100 100),Z1413,Z1413⟩,(R (R Z2138 u44 44) u58 58),Z2733⟩,⟨⟨Z866,Z3840,Z866,Z866⟩,Z1532,Z2317,(R u120 Z2892 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u120 Z2900 120) 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z876,Z3873,Z876,Z876⟩,Z1547,(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3296 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3959,Z1045,Z1045⟩,(R Z1742 u100 100),Z2431⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,⟨(R u57 Z1232 57),Z4038,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1944 70),Z2600⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1418,(R Z4108 u100 100),Z1418,Z1418⟩,Z2150,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z35,(R u121 Z3027 121),Z35,Z35⟩,⟨Z907,Z3903,Z907,Z907⟩,Z1584,Z2351⟩,⟨⟨(R u65 Z403 65),Z3319,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z3978,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,(R u128 Z2473 128)⟩,⟨⟨Z577,Z3563,Z577,Z577⟩,⟨Z1283,Z4055,Z1283,Z1283⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨Z735,Z3722,Z735,Z735⟩,⟨Z1455,Z4126,Z1455,Z1455⟩,(R (R Z2194 u44 44) u59 59),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z966,Z3920,Z966,Z966⟩,(R u1 Z1650 1),Z2378⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u7 Z1127 7),Z3999,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1860,(R u121 Z2523 121)⟩,⟨⟨Z622,Z3586,Z622,Z622⟩,⟨(R Z1319 u122 122),(R Z4072 u91 91),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u120 Z2040 120),Z2663⟩,⟨⟨Z791,Z3776,Z791,Z791⟩,⟨Z1486,Z4146,Z1486,Z1486⟩,Z2250,Z2819⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3231,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3943,Z1003,Z1003⟩,Z1696,Z2404⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨(R u120 Z1193 120),Z4021,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,(R Z4091 u32 32),Z1379,Z1379⟩,(R u121 Z2096 121),Z2703⟩,⟨⟨(R u65 Z835 65),Z3806,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2283,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2926 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3877,Z884,Z884⟩,Z1553,Z2332⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R u120 Z3301 120) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3964,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,Z2435⟩,⟨⟨(R Z553 u44 44),Z3508,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1251 121),Z4042,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3703,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1422 u91 91),Z4113,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2161,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3039 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3908,Z916,Z916⟩,(R u128 Z1617 128),Z2359⟩,⟨⟨(R u65 Z411 65),Z3327,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3982,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1796 u100 100),(R u57 Z2490 57)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1997 71),Z2644⟩,⟨⟨(R Z760 u32 32),Z3737,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1460,Z4131,Z1460,Z1460⟩,Z2201,Z2787⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3098,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1661,Z2382⟩,⟨⟨Z453,Z3384,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4003,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R Z630 u69 69),Z3595,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1328,(R Z4077 u32 32),Z1328,Z1328⟩,Z2064,Z2675⟩,⟨⟨(R u1 Z800 1),Z3783,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1491,Z4151,Z1491,Z1491⟩,Z2256,Z2824⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3237 u59 59) u61 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3947,Z1019,Z1019⟩,Z1704,Z2412⟩,⟨⟨Z493,Z3443,Z493,Z493⟩,⟨Z1200,Z4025,Z1200,Z1200⟩,(R u6 Z1912 6),Z2573⟩,⟨⟨(R u70 Z670 70),Z3653,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,(R Z4095 u32 32),Z1389,Z1389⟩,(R u121 Z2104 121),Z2712⟩,⟨⟨Z847,Z3823,Z847,Z847⟩,Z1520,(R Z2301 u61 61),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2936 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3881,Z894,Z894⟩,Z1564,Z2339⟩,⟨⟨(R u1 Z377 1),(R u128 Z3306 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3968,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1752,(R Z2459 u64 64)⟩,⟨⟨Z564,Z3515,Z564,Z564⟩,⟨(R Z1263 u91 91),Z4047,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1965 7),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3710,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1426 u91 91),Z4117,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R Z2167 u122 122),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3912,Z928,Z928⟩,(R u128 Z1626 128),Z2363⟩,⟨⟨Z424,Z3335,Z424,Z424⟩,⟨(R u70 Z1103 70),(R Z3986 u91 91),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1805,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3575,Z607,Z607⟩,⟨Z1301,(R (R Z4064 u32 32) u91 91),Z1301,Z1301⟩,(R u71 Z2003 71),Z2649⟩,⟨⟨Z771,Z3756,Z771,Z771⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,Z2214,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z3929,Z982,Z982⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨Z460,Z3390,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,Z2544⟩,⟨⟨(R u6 Z638 6),Z3606,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4082,Z1339,Z1339⟩,(R u57 Z2074 57),Z2682⟩,⟨⟨Z814,Z3789,Z814,Z814⟩,⟨(R Z1505 u32 32),Z4156,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2265,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3255,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3951,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1715,Z2420⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨Z1210,Z4030,Z1210,Z1210⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1400 u32 32),(R Z4100 u32 32),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2117,(R Z2725 u61 61)⟩,⟨⟨Z858,Z3835,Z858,Z858⟩,Z1529,Z2306,(R u128 (R u120 Z2887 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2943 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3885,Z898,Z898⟩,Z1576,Z2343⟩,⟨⟨(R u1 Z386 1),(R u128 (R u120 Z3310 120) 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z3974,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,(R u128 Z2464 128)⟩,⟨⟨Z571,Z3522,Z571,Z571⟩,⟨Z1275,(R Z4051 u100 100),Z1275,Z1275⟩,(R u7 Z1973 7),Z2626⟩,⟨⟨(R u71 Z727 71),Z3716,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1451 u61 61),Z4122,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2183,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3083 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z948 u91 91),(R Z3916 u100 100),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1640,Z2372⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,⟨(R u7 Z1120 7),(R Z3991 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1823 u44 44),(R u57 Z2506 57)⟩,⟨⟨Z613,Z3581,Z613,Z613⟩,⟨Z1309,(R Z4068 u91 91),Z1309,Z1309⟩,Z2016,Z2656⟩,⟨⟨Z784,Z3760,Z784,Z784⟩,⟨(R Z1478 u125 125),Z4141,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2219,Z2797⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3199 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3936,Z999,Z999⟩,(R u65 Z1685 65),Z2394⟩,⟨⟨Z469,Z3424,Z469,Z469⟩,⟨(R u71 Z1156 71),(R Z4017 u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,Z2554⟩,⟨⟨(R u6 Z647 6),Z3621,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1348 u59 59),Z4087,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2081 57),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z828 65),Z3795,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1511,Z4161,Z1511,Z1511⟩,(R Z2273 u100 100),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3291 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,(R Z3955 u100 100),Z1037,Z1037⟩,Z1725,Z2425⟩,⟨⟨(R Z524 u91 91),Z3483,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1225 57),Z4034,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1414,(R Z4104 u100 100),Z1414,Z1414⟩,(R (R Z2140 u44 44) u58 58),Z2736⟩,⟨⟨Z868,Z3854,Z868,Z868⟩,Z1533,(R Z2323 u125 125),(R u128 (R u120 Z2893 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u120 Z2902 120) 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z3874,Z878,Z878⟩,Z1549,Z2329⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3297 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3960,Z1048,Z1048⟩,(R Z1743 u100 100),Z2432⟩,⟨⟨Z533,Z3495,Z533,Z533⟩,⟨(R u57 Z1234 57),Z4039,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),Z2601⟩,⟨⟨(R u7 Z700 7),Z3697,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1419,(R Z4110 u100 100),Z1419,Z1419⟩,Z2154,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3028 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z909,Z3904,Z909,Z909⟩,(R Z1585 u91 91),Z2356⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3979,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R u128 Z2477 128)⟩,⟨⟨Z578,Z3564,Z578,Z578⟩,⟨(R Z1291 u58 58),Z4056,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2641⟩,⟨⟨Z739,Z3724,Z739,Z739⟩,⟨Z1456,Z4127,Z1456,Z1456⟩,(R (R Z2195 u44 44) u59 59),Z2784⟩⟩,⟨⟨⟨Z141,(R u128 Z3095 128),Z141,Z141⟩,⟨Z973,Z3922,Z973,Z973⟩,(R u1 Z1655 1),Z2379⟩,⟨⟨Z448,Z3378,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4000,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1866,(R u121 Z2525 121)⟩,⟨⟨Z625,Z3589,Z625,Z625⟩,⟨(R Z1320 u122 122),(R Z4074 u91 91),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u120 Z2045 120),Z2667⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,⟨Z1487,Z4147,Z1487,Z1487⟩,Z2252,Z2820⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3944,Z1004,Z1004⟩,Z1698,Z2409⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨Z1194,Z4022,Z1194,Z1194⟩,(R Z1902 u69 69),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,(R Z4092 u32 32),Z1383,Z1383⟩,(R u121 Z2098 121),Z2704⟩,⟨⟨(R u65 Z837 65),Z3816,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,(R Z2297 u61 61),Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3878,Z886,Z886⟩,(R Z1555 u32 32),Z2333⟩,⟨⟨Z368,(R u128 Z3303 128),Z368,Z368⟩,⟨(R Z1056 u69 69),Z3965,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1748,Z2450⟩,⟨⟨Z555,Z3509,Z555,Z555⟩,⟨(R u121 Z1252 121),Z4043,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3706,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1423 u91 91),Z4114,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R Z2164 u122 122),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3050 u91 91),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,(R Z3909 u91 91),Z919,Z919⟩,(R u128 Z1620 128),Z2360⟩,⟨⟨(R u65 Z412 65),Z3328,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z3983,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1797 u100 100),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3570,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4061,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1999 71),Z2645⟩,⟨⟨Z766,Z3739,Z766,Z766⟩,⟨Z1462,Z4132,Z1462,Z1462⟩,Z2202,Z2788⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3102 u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z979,Z3926,Z979,Z979⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨Z454,Z3385,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4005,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1876 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R Z631 u69 69),Z3596,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1330,(R Z4078 u100 100),Z1330,Z1330⟩,(R u57 Z2067 57),Z2677⟩,⟨⟨(R u1 Z802 1),Z3784,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1499,Z4152,Z1499,Z1499⟩,Z2259,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u128 Z3243 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3948,Z1022,Z1022⟩,Z1705,Z2413⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,⟨(R u120 Z1202 120),Z4026,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1915 6),Z2577⟩,⟨⟨(R u70 Z673 70),Z3654,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,(R Z4096 u32 32),Z1390,Z1390⟩,(R u121 Z2106 121),Z2713⟩,⟨⟨Z849,Z3824,Z849,Z849⟩,Z1525,(R Z2302 u61 61),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2937 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3882,Z895,Z895⟩,Z1569,Z2340⟩,⟨⟨(R u1 Z379 1),(R u128 (R u120 Z3307 120) 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3969,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,⟨Z1269,(R Z4048 u91 91),Z1269,Z1269⟩,(R u7 Z1967 7),Z2623⟩,⟨⟨(R u71 Z721 71),Z3712,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4118,Z1428,Z1428⟩,(R Z2168 u122 122),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,(R Z3913 u32 32),Z931,Z931⟩,(R u128 Z1628 128),Z2365⟩,⟨⟨Z427,Z3337,Z427,Z427⟩,⟨Z1105,Z3987,Z1105,Z1105⟩,Z1811,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3577,Z609,Z609⟩,⟨Z1303,(R (R Z4065 u91 91) u100 100),Z1303,Z1303⟩,(R u71 Z2004 71),Z2650⟩,⟨⟨Z777,Z3757,Z777,Z777⟩,⟨Z1471,Z4138,Z1471,Z1471⟩,Z2215,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3930,Z986,Z986⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4013,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,Z2545⟩,⟨⟨(R u6 Z641 6),Z3610,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z4083,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2076 57),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z821 65),Z3791,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1508,Z4157,Z1508,Z1508⟩,Z2268,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3256,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3952,Z1032,Z1032⟩,Z1716,Z2421⟩,⟨⟨Z507,Z3477,Z507,Z507⟩,⟨Z1216,Z4031,Z1216,Z1216⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1401 u32 32),(R Z4101 u32 32),(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2124,(R Z2726 u61 61)⟩,⟨⟨Z860,Z3837,Z860,Z860⟩,Z1530,Z2311,(R u128 (R u120 Z2890 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2944 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3886,Z900,Z900⟩,(R Z1581 u91 91),Z2345⟩,⟨⟨(R u65 Z396 65),(R u128 Z3313 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3975,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,Z2466⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,⟨Z1277,Z4052,Z1277,Z1277⟩,(R u7 Z1974 7),Z2629⟩,⟨⟨(R u71 Z729 71),Z3718,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1452 u61 61),Z4123,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2185,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3084 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z949 u91 91),Z3917,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u7 Z1122 7),(R Z3992 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1824 u44 44),(R u121 Z2516 121)⟩,⟨⟨Z616,Z3582,Z616,Z616⟩,⟨Z1312,(R Z4069 u91 91),Z1312,Z1312⟩,Z2022,Z2657⟩,⟨⟨Z787,Z3762,Z787,Z787⟩,⟨(R Z1479 u125 125),Z4142,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2220,Z2804⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3200 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3937,Z1000,Z1000⟩,Z1687,Z2398⟩,⟨⟨Z472,Z3425,Z472,Z472⟩,⟨Z1158,Z4018,Z1158,Z1158⟩,Z1892,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3623,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4088,Z1375,Z1375⟩,(R u57 Z2083 57),(R Z2697 u100 100)⟩,⟨⟨(R u65 Z830 65),Z3801,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1512,Z4165,Z1512,Z1512⟩,(R Z2274 u100 100),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 (R u120 Z3292 120) 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,(R Z3956 u100 100),Z1039,Z1039⟩,Z1727,Z2427⟩,⟨⟨(R Z525 u91 91),Z3485,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4035 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3677,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1415,(R Z4105 u100 100),Z1415,Z1415⟩,(R (R Z2141 u44 44) u58 58),Z2739⟩,⟨⟨Z872,Z3861,Z872,Z872⟩,Z1534,(R Z2325 u125 125),(R u128 (R u120 Z2894 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u120 Z2903 120) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3875,Z880,Z880⟩,Z1550,Z2330⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R u120 Z3298 120) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2433⟩,⟨⟨(R Z551 u44 44),Z3498,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1235 57),Z4040,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1947 70),Z2606⟩,⟨⟨(R u7 Z701 7),Z3699,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1420,(R Z4111 u100 100),Z1420,Z1420⟩,Z2156,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3036 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3906,Z911,Z911⟩,(R Z1586 u91 91),Z2357⟩,⟨⟨(R u65 Z408 65),Z3321,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z3980,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1794 u100 100),Z2483⟩,⟨⟨Z579,Z3566,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4057,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),Z2642⟩,⟨⟨Z746,Z3733,Z746,Z746⟩,⟨Z1457,Z4129,Z1457,Z1457⟩,(R Z2196 u59 59),Z2785⟩⟩,⟨⟨⟨Z161,(R u128 Z3096 128),Z161,Z161⟩,⟨Z975,Z3923,Z975,Z975⟩,(R u1 Z1656 1),Z2380⟩,⟨⟨Z450,Z3380,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1869,(R u121 Z2528 121)⟩,⟨⟨(R Z627 u69 69),Z3591,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4075 u91 91),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u120 Z2051 120),(R Z2673 u56 56)⟩,⟨⟨(R u1 Z795 1),Z3780,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1488,Z4148,Z1488,Z1488⟩,Z2253,Z2821⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3945,Z1013,Z1013⟩,Z1699,Z2410⟩,⟨⟨Z484,Z3439,Z484,Z484⟩,⟨(R u120 Z1196 120),Z4023,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1905,Z2570⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1384,(R Z4093 u32 32),Z1384,Z1384⟩,(R u121 Z2100 121),Z2706⟩,⟨⟨Z840,Z3817,Z840,Z840⟩,Z1518,(R Z2299 u61 61),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3879,Z889,Z889⟩,Z1562,Z2335⟩,⟨⟨(R u1 Z373 1),(R u128 (R u120 Z3304 120) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,Z1749,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z556,Z3510,Z556,Z556⟩,⟨(R u121 Z1260 121),Z4045,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1952,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3707,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1424 u91 91),Z4115,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2165,Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z923,(R Z3910 u91 91),Z923,Z923⟩,(R u128 Z1622 128),Z2361⟩,⟨⟨Z417,Z3331,Z417,Z417⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1297,Z4062,Z1297,Z1297⟩,(R u71 Z2000 71),Z2646⟩,⟨⟨Z768,Z3746,Z768,Z768⟩,⟨Z1465,Z4133,Z1465,Z1465⟩,Z2203,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3158,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3927,Z980,Z980⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨Z457,Z3386,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4009,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,Z2537⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,⟨Z1333,Z4079,Z1333,Z1333⟩,(R u57 Z2070 57),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z804 1),Z3786,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1500,Z4153,Z1500,Z1500⟩,Z2261,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u128 Z3244 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),(R Z3949 u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,Z2415⟩,⟨⟨Z496,Z3446,Z496,Z496⟩,⟨(R u120 Z1204 120),Z4027,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨(R u70 Z674 70),Z3656,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,(R Z4097 u32 32),Z1391,Z1391⟩,(R u121 Z2107 121),(R Z2721 u61 61)⟩,⟨⟨Z854,Z3830,Z854,Z854⟩,Z1526,Z2303,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2938 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3883,Z896,Z896⟩,Z1570,Z2341⟩,⟨⟨(R u1 Z383 1),(R u128 (R u120 Z3308 120) 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3970,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z568,Z3519,Z568,Z568⟩,⟨Z1270,Z4049,Z1270,Z1270⟩,(R u7 Z1968 7),Z2624⟩,⟨⟨(R u71 Z723 71),Z3713,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1434,Z4120,Z1434,Z1434⟩,(R Z2169 u122 122),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,(R Z3914 u32 32),Z937,Z937⟩,(R u128 Z1629 128),Z2366⟩,⟨⟨Z431,Z3339,Z431,Z431⟩,⟨Z1110,(R Z3989 u32 32),Z1110,Z1110⟩,Z1812,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3578,Z610,Z610⟩,⟨Z1306,(R Z4066 u91 91),Z1306,Z1306⟩,Z2005,Z2651⟩,⟨⟨Z778,Z3758,Z778,Z778⟩,⟨(R Z1476 u125 125),Z4139,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2217,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3183 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z3933,Z993,Z993⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4015,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,Z2547⟩,⟨⟨(R u6 Z642 6),Z3613,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1345 u59 59),Z4084,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2078 57),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1509,Z4159,Z1509,Z1509⟩,(R Z2270 u100 100),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3257,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,(R Z3953 u32 32),Z1034,Z1034⟩,Z1718,Z2422⟩,⟨⟨Z513,Z3479,Z513,Z513⟩,⟨(R u57 Z1220 57),Z4032,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1925 6),(R Z2588 u122 122)⟩,⟨⟨Z682,Z3666,Z682,Z682⟩,⟨Z1412,(R Z4102 u100 100),Z1412,Z1412⟩,Z2126,Z2730⟩,⟨⟨Z863,Z3839,Z863,Z863⟩,Z1531,Z2315,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3896,Z902,Z902⟩,(R Z1582 u91 91),Z2346⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z3976,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,(R u128 Z2467 128)⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,⟨Z1280,Z4053,Z1280,Z1280⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨(R u71 Z730 71),Z3719,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1453 u61 61),Z4124,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2191 u44 44) u59 59),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3085 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u91 91),Z3918,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1647 1),Z2376⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R u7 Z1124 7),Z3993,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1825 u44 44),(R u121 Z2519 121)⟩,⟨⟨Z618,Z3583,Z618,Z618⟩,⟨(R Z1317 u122 122),(R Z4070 u91 91),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2034 u56 56),Z2661⟩,⟨⟨Z789,Z3763,Z789,Z789⟩,⟨(R Z1480 u125 125),Z4144,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2221,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3938,Z1001,Z1001⟩,Z1693,Z2399⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4019 u32 32),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1895,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4089,Z1377,Z1377⟩,Z2086,Z2700⟩,⟨⟨(R u65 Z832 65),Z3803,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1513,Z4166,Z1513,Z1513⟩,(R Z2275 u100 100),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3294 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3957,Z1041,Z1041⟩,Z1736,Z2429⟩,⟨⟨(R Z526 u91 91),Z3486,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1229 57),(R Z4036 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,(R Z4106 u100 100),Z1416,Z1416⟩,(R (R Z2143 u44 44) u58 58),Z2742⟩,⟨⟨Z873,Z3866,Z873,Z873⟩,Z1545,(R Z2326 u125 125),(R u128 (R u120 Z2896 120) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
