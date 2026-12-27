import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2462924 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351522422836) (lf 155653) (lf 155653)) (lf 11879702699) (lf 1540282755446358086) (lf 3162371)) (node (node (lf 10403111059) (lf 16913268860) (lf 10403111059) (lf 10403111059)) (lf 136901614280873) (lf 121510733455517) (lf 3350935)) (node (lf 120407060603027) (lf 140200551866527) (lf 1603340847750348836) (lf 1089543)) (node (lf 55528894308389) (lf 14027432139) (lf 1153054011731837104) (lf 17046757502))) (node (node (node (lf 319495) (lf 116560715481146) (lf 319495) (lf 319495)) (lf 7583703081) (lf 136904298930391) (lf 3178765)) (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 104466222637226) (lf 69825364451415) (lf 3539285)) (node (lf 6241624093) (lf 5033746499) (lf 8121000009) (lf 14227767301)) (node (lf 1384489) (lf 14027448523) (lf 140754200232120) (lf 1187940))) (node (node (node (lf 1286277) (lf 131954818023496) (lf 1286277) (lf 1286277)) (lf 3959840787) (lf 1794139) (lf 3375385)) (node (lf 118208171548823) (lf 8389107741) (lf 140202699612375) (lf 3424613)) (node (lf 6375612447) (lf 47833655337027) (lf 68727060930605) (lf 16912449541)) (node (lf 1342097980676988962) (lf 132506252353741) (lf 140754468831452) (lf 119856968712216))) (node (node (node (lf 1695919) (lf 14362132566) (lf 1695919) (lf 1695919)) (lf 1396149973036711974) (lf 1810525) (lf 3178801)) (node (lf 101715094462601) (lf 4228341815) (lf 123710025179297) (lf 3449251)) (node (lf 1318945) (lf 972891882211819716) (lf 69826438291535) (lf 14362402902)) (node (lf 15906218155) (lf 51132995624981) (lf 140754602934462) (lf 11275108392)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 46730922074131) (lf 16643981412) (lf 46730922074131) (lf 46730922074131)) (lf 1116994424628740264) (lf 139103322218709) (lf 3522881)) (node (lf 120409073901723) (lf 1144019321196298414) (lf 8121016421) (lf 1187973)) (node (lf 94569275629700) (lf 14027432133) (lf 1153054011597390000) (lf 12080021521))) (node (node (node (lf 1368199) (lf 12483067962) (lf 1368199) (lf 1368199)) (lf 132503030833321) (lf 136903762043033) (lf 3293453)) (node (lf 1237015) (lf 104466155389082) (lf 69825364418591) (lf 3490135)) (node (lf 14832345243) (lf 55530236715075) (lf 8121098281) (lf 14630469637)) (node (lf 10920688686960707141640) (lf 14966972619) (lf 8389615675) (lf 16107315312))) (node (node (node (lf 1679533) (lf 117661971955796) (lf 1679533) (lf 1679533)) (lf 1387141674136125460) (lf 104576584825608357357961290) (lf 3195163)) (node (lf 118209782145171) (lf 103916399665309) (lf 140202699579599) (lf 3285391)) (node (lf 6375596055) (lf 56630687948871) (lf 16980517101) (lf 10201653272)) (node (lf 12550791339) (lf 8855446076609906966672) (lf 1153060608667254972) (lf 131951596797976))) (node (node (node (lf 1319057) (lf 139652339056726) (lf 1319057) (lf 1319057)) (lf 104465954168998) (lf 68725718605901) (lf 3473717)) (node (lf 7969714099905612644488) (lf 4228309023) (lf 141302345474209) (lf 3219847)) (node (lf 123705863954585) (lf 972891882211803272) (lf 16175194319) (lf 1835143)) (node (lf 12684992677) (lf 1531274456545656852) (lf 141304359002353) (lf 138549740404776)))) (node (node (node (node (lf 172037) (lf 15033876534) (lf 172037) (lf 172037)) (lf 16040452263) (lf 122060287959190) (lf 3326211)) (node (node (lf 46732801187861) (lf 16643981414) (lf 46732801187861) (lf 46732801187861)) (lf 94905178124558541550665770) (lf 139103053717709) (lf 3342661)) (node (lf 1286173) (lf 4228358193) (lf 7584145481) (lf 11275378728)) (node (lf 30239321546787) (lf 15906480325) (lf 203417839091762) (lf 12482723857))) (node (node (node (lf 6198790635083801870468) (lf 138550948364346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3691421747) (lf 136903762026697) (lf 3244303)) (node (lf 47832447000599) (lf 33539064504365) (lf 140202833862875) (lf 3490139)) (node (lf 12684861589) (lf 55531042054213) (lf 1941675) (lf 819205)) (node (lf 101716705222793) (lf 16040845519) (lf 2072701) (lf 17046683665))) (node (node (node (lf 647185) (lf 14227914836) (lf 647185) (lf 647185)) (lf 103916265447573) (lf 122610379350219) (lf 3309861)) (node (lf 7896026205551489900678) (lf 139100905971885) (lf 9371954918371161194654) (lf 3391859)) (node (lf 14966595743) (lf 117661570228358) (lf 16980484269) (lf 12214919222)) (node (lf 7315234859) (lf 5704933443) (lf 1720444884831944766) (lf 98967321215016))) (node (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (lf 104465886920854) (lf 12839352759550854397980) (lf 3408183)) (node (lf 1269787) (lf 69823216705591) (lf 9445746397716005191840) (lf 3441021)) (node (lf 1008894837687255184) (lf 13893214411) (lf 17114718415) (lf 1106022)) (node (lf 1433647) (lf 990910679573102740) (lf 141304358904033) (lf 109963242962996)))) (node (node (node (node (lf 1220741) (lf 136351656640566) (lf 1220741) (lf 1220741)) (lf 3288719401) (lf 123709622509781) (lf 3482023)) (node (node (lf 99516339626131) (lf 138554572243056) (lf 99516339626131) (lf 99516339626131)) (lf 105016045559979) (lf 9298167940976811344028) (lf 3391829)) (node (lf 2214830101) (lf 175926021586976) (lf 6912811049) (lf 12214902838)) (node (lf 88859811084653856798556166) (lf 7449731147) (lf 17181909208) (lf 14630469649))) (node (node (node (lf 630801) (lf 119860189937736) (lf 630801) (lf 630801)) (lf 3959873587) (lf 123709622395033) (lf 3522835)) (node (lf 84023517546408279781031942) (lf 4094074925) (lf 123710025162911) (lf 3318163)) (node (lf 1302559) (lf 112163609419908) (lf 1663147) (lf 16107044869)) (node (lf 828755251310133384) (lf 132505178595529) (lf 14020088513050138345532) (lf 102264782405656))) (node (node (node (lf 1433735) (lf 139652204838996) (lf 1433735) (lf 1433735)) (lf 101167217803412) (lf 122060556427418) (lf 3162411)) (node (lf 1261025489527685140) (lf 1135011022429913244) (lf 123710025212121) (lf 3252619)) (node (lf 12819095703) (lf 114912455614601) (lf 1957999) (lf 13422878792)) (node (lf 7315365933) (lf 5839151123) (lf 141304358756543) (lf 116559507521576))) (node (node (node (lf 3422773267) (lf 1835108) (lf 3422773267) (lf 3422773267)) (lf 101717107875993) (lf 139103322218715) (lf 3359035)) (node (lf 10404224882845128286226) (lf 105015911309487) (lf 7315693637) (lf 3408255)) (node (lf 3422904355) (lf 1679437) (lf 62129856946225) (lf 16644104312)) (node (lf 7449468971) (lf 990910679573102740) (lf 141303956250849) (lf 15033860148))))) (node (node (node (node (node (lf 286727) (lf 138550545711156) (lf 286727) (lf 286727)) (lf 11879702695) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 84672462880915) (lf 17047486590) (lf 84672462880915) (lf 84672462880915)) (lf 136901614280857) (lf 139103053766861) (lf 3375425)) (node (lf 120409073885339) (lf 140200551833775) (lf 7449927751) (lf 1106053)) (node (lf 55528894341157) (lf 13758980293) (lf 1085498367919390896) (lf 10200743953))) (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3195149)) (node (lf 6641530511650192507012) (lf 104466222637210) (lf 69825364451407) (lf 3359063)) (node (lf 10805813403) (lf 11880072519325024026691) (lf 8120999977) (lf 14228168788)) (node (lf 26940786663461) (lf 14966989007) (lf 140754200232120) (lf 835601))) (node (node (node (lf 1417349) (lf 136352864600136) (lf 1417349) (lf 1417349)) (lf 1482805) (lf 52233044189211) (lf 3490073)) (node (lf 118209782161559) (lf 68723570810925) (lf 122610245099679) (lf 3457381)) (node (lf 4228112411) (lf 47834058006599) (lf 68726792429645) (lf 16912523388)) (node (lf 102816082665643) (lf 132506252353737) (lf 140754468831420) (lf 15033630744))) (node (node (node (lf 927837191354318982) (lf 131955757547606) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973036711958) (lf 51133398294605) (lf 3375413)) (node (lf 119307280507017) (lf 4228341791) (lf 141302345490593) (lf 3506553)) (node (lf 2214846489) (lf 936859236700815496) (lf 69826438291503) (lf 14630469639)) (node (lf 11879686309) (lf 1531274456545771588) (lf 1153061708313116862) (lf 11275124776)))) (node (node (node (node (lf 9798992004) (lf 116560447045686) (lf 9798992004) (lf 9798992004)) (lf 12819226795) (lf 122610110881943) (lf 3252619)) (node (node (lf 46732801122323) (lf 16912449636) (lf 46732801122323) (lf 46732801122323)) (lf 1116994424628740248) (lf 123709890928797) (lf 3547567)) (node (lf 120409073868947) (lf 1144019321196298398) (lf 6913040457) (lf 10200743941)) (node (lf 98967322140804) (lf 14832771277) (lf 1007699) (lf 12080783412))) (node (node (node (lf 1630343) (lf 12483084346) (lf 1630343) (lf 1630343)) (lf 797232803100295312) (lf 123709622493385) (lf 3326221)) (node (lf 30238247673875) (lf 1548349) (lf 12913148743045081579550) (lf 3539287)) (node (lf 10805813397) (lf 46734412128323) (lf 7583899689) (lf 14630821978)) (node (lf 97318121824421) (lf 16040714443) (lf 8523833435) (lf 16643981329))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387137825643986964) (lf 104575551798932480008470554) (lf 3277083)) (node (lf 118209782210711) (lf 139100906021045) (lf 140202699579551) (lf 3309935)) (node (lf 10805829787) (lf 118211393167559) (lf 16175177933) (lf 11274616839)) (node (lf 102266259734699) (lf 8855446076609772716176) (lf 2089087) (lf 136349643374616))) (node (node (node (lf 1450129) (lf 15034171482) (lf 1450129) (lf 1450129)) (lf 104465954168982) (lf 68725718605853) (lf 3506485)) (node (lf 7969822186296669536392) (lf 8523341879) (lf 141302345375905) (lf 3375485)) (node (lf 725166411895472272) (lf 1663051) (lf 16175194287) (lf 819207)) (node (lf 15906218149) (lf 121510599237829) (lf 141304359002337) (lf 139649252048936)))) (node (node (node (node (lf 303109) (lf 12214632502) (lf 303109) (lf 303109)) (lf 16040583343) (lf 118761685827734) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 16912449638) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 94905178124558541550665754) (lf 139103053717661) (lf 3195211)) (node (lf 2214830107) (lf 4228358177) (lf 7584145449) (lf 12080021509)) (node (lf 56628540153895) (lf 15906611405) (lf 2039929) (lf 13422362641))) (node (node (node (lf 7379382255801213173892) (lf 139650460008506) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3959857203) (lf 119311307448473) (lf 3260687)) (node (lf 47832446984211) (lf 33539064504349) (lf 123710025195679) (lf 3195229)) (node (lf 14832345237) (lf 55531042086981) (lf 1958091) (lf 1089636)) (node (lf 6789194545579406164104) (lf 8781650092566125297862) (lf 1711436586065690716) (lf 92369177608216))) (node (node (node (lf 385055) (lf 131955623329876) (lf 385055) (lf 385055)) (lf 103915996881045) (lf 122610379350171) (lf 3227943)) (node (lf 7896026205551422750854) (lf 139100905971869) (lf 9371954918371161129118) (lf 3424627)) (node (lf 10671579287) (lf 1646665) (lf 139104396091597) (lf 12482723847)) (node (lf 3288703013) (lf 5704933395) (lf 14093884496544365527102) (lf 100066832859176))) (node (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 101717107974313) (lf 12839492372788972978204) (lf 3424567)) (node (lf 50031738724379) (lf 69823216705583) (lf 9445746397716005126304) (lf 3539325)) (node (lf 2617548835) (lf 14698520779) (lf 17114718383) (lf 16107044871)) (node (lf 3288719403) (lf 120960776315028) (lf 141304224751857) (lf 116560312827956)))) (node (node (node (node (lf 1351813) (lf 138550679928886) (lf 1351813) (lf 1351813)) (lf 7583703087) (lf 119311441764553) (lf 3514795)) (node (node (lf 117108525670547) (lf 139654083887216) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559963) (lf 9298167940976811278492) (lf 3424597)) (node (lf 6241394717) (lf 175925887369248) (lf 8121098341) (lf 12482723845)) (node (lf 100617059377319) (lf 6375989319) (lf 17181909176) (lf 1835025))) (node (node (node (lf 368669) (lf 15034024008) (lf 368669) (lf 368669)) (lf 3691405347) (lf 136904298930329) (lf 3277077)) (node (lf 87421443301523) (lf 4094074909) (lf 140202833862863) (lf 3342687)) (node (lf 2214846491) (lf 116561655931012) (lf 130857723052202) (lf 16107217008)) (node (lf 828759099802173576) (lf 132506252353743) (lf 1711436585126035516) (lf 109961363914776))) (node (node (node (lf 1695879) (lf 119861129461846) (lf 1695879) (lf 1695879)) (lf 103366241058964) (lf 999920078253801626) (lf 3195179)) (node (lf 1261021641035644936) (lf 1135011022429847708) (lf 141302345490653) (lf 3375481)) (node (lf 14966579351) (lf 114912455598217) (lf 69826572574823) (lf 14227767303)) (node (lf 11879686315) (lf 6107586627) (lf 140203773386943) (lf 117659019165736))) (node (node (node (lf 82814444134824463330082835) (lf 1835110) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136901614297257) (lf 123709890977949) (lf 3391803)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 7315693605) (lf 3441023)) (node (lf 29139809902627) (lf 6241755205) (lf 7584194609) (lf 16912449543)) (node (lf 4228243495) (lf 1761367) (lf 1157564759124410592) (lf 12080414772))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 1220629) (lf 835684) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 139103053766813) (lf 3408193)) (node (lf 102815008776339) (lf 140200551833759) (lf 7449927719) (lf 139269)) (node (lf 88255274378863047984037892) (lf 14832738507) (lf 9445818464107209818288) (lf 10201735192))) (node (node (node (lf 1122439) (lf 119859250413626) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 136903762043081) (lf 3244301)) (node (lf 7822122132367603810436) (lf 855787295844155546) (lf 69825364451359) (lf 3408215)) (node (lf 10537361557) (lf 1613893) (lf 6778593321) (lf 14362001413)) (node (lf 3288670247) (lf 16040730831) (lf 8523849851) (lf 1187942))) (node (node (node (lf 1417373) (lf 138551887888456) (lf 1417373) (lf 1417373)) (lf 33538661834773) (lf 51133398278171) (lf 3522841)) (node (lf 100615985488019) (lf 68723570810909) (lf 140202699612367) (lf 3195245)) (node (lf 6375596059) (lf 56630687899719) (lf 68726792429613) (lf 17046683653)) (node (lf 11745468587) (lf 8265082710607389065360) (lf 140754468700348) (lf 10201366552))) (node (node (node (lf 270353) (lf 136353804124246) (lf 270353) (lf 270353)) (lf 1396146124410372118) (lf 68725718605909) (lf 3391797)) (node (lf 101715631349897) (lf 8523341883) (lf 123709890961617) (lf 3539321)) (node (lf 2214830105) (lf 972888033719779464) (lf 13503521126143398363182) (lf 14630838362)) (node (lf 12685025453) (lf 1531274456545771540) (lf 140203706269886) (lf 131952670539816)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 16040452267) (lf 122609976533143) (lf 3260675)) (node (node (lf 46731190542357) (lf 17046683748) (lf 46731190542357) (lf 46731190542357)) (lf 1116994424628641944) (lf 139103322218701) (lf 3359043)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 6913040425) (lf 10201636888)) (node (lf 98967590576260) (lf 15906513101) (lf 1007667) (lf 12214255633))) (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 1080961229026328720) (lf 136904298930389) (lf 3162383)) (node (lf 30238650343447) (lf 4094124085) (lf 123710025195735) (lf 3359067)) (node (lf 12684894365) (lf 55531042021443) (lf 1958125) (lf 1835013)) (node (lf 97318121808009) (lf 14966972615) (lf 8523833403) (lf 16644186232))) (node (node (node (lf 253969) (lf 15034122324) (lf 253969) (lf 253969)) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3178785)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 9371954918371161194702) (lf 3342703)) (node (lf 10805829783) (lf 113263121064070) (lf 16175177901) (lf 11275395112)) (node (lf 1417261) (lf 5839167571) (lf 1720444884832075870) (lf 138548666662936))) (node (node (node (lf 1712273) (lf 14630551642) (lf 1712273) (lf 1712273)) (lf 101167352037526) (lf 68725718556749) (lf 3522869)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 9445746397716005191888) (lf 3391869)) (node (lf 1008894837821505680) (lf 1486230763086635074) (lf 140203907735759) (lf 1106020)) (node (lf 15906349229) (lf 121510599237781) (lf 141304358969585) (lf 100067638165556)))) (node (node (node (node (lf 565253) (lf 12214648886) (lf 565253) (lf 565253)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 3416479)) (node (node (lf 99516071190675) (lf 17046683750) (lf 99516071190675) (lf 99516071190675)) (lf 94905178124558541550600218) (lf 9298167940976811344076) (lf 3342667)) (node (lf 1946378261) (lf 175926021685296) (lf 8121016393) (lf 12080685108)) (node (lf 56628540137507) (lf 8707854109071898132676) (lf 3080313) (lf 14227767313))) (node (node (node (lf 237585) (lf 116561655005256) (lf 237585) (lf 237585)) (lf 3557187619) (lf 136903762026649) (lf 3293455)) (node (lf 47832447049751) (lf 68723570860085) (lf 123710025162959) (lf 3277149)) (node (lf 14832607389) (lf 97926681079912863791333380) (lf 1958059) (lf 835589)) (node (lf 828759099802173604) (lf 132505178595533) (lf 1711436586065690684) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 136353669906516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366442524836) (lf 122610245001371) (lf 3375401)) (node (lf 1253401) (lf 851282596235411612) (lf 9371954918370892693662) (lf 3506547)) (node (lf 12819095707) (lf 40136939708425) (lf 139104396091565) (lf 12483354682)) (node (lf 7315267629) (lf 6107619411) (lf 1720444884026638398) (lf 102265856147496))) (node (node (node (lf 3422724115) (lf 138553095848026) (lf 3422724115) (lf 3422724115)) (lf 101717107974297) (lf 123709890978005) (lf 3506487)) (node (lf 50031738740763) (lf 69823216672815) (lf 9445746397715736690848) (lf 3359103)) (node (lf 2885984291) (lf 14698537163) (lf 1144046262788145326) (lf 16107233392)) (node (lf 7449485359) (lf 118761551593620) (lf 141304224751841) (lf 117659824472116)))) (node (node (node (node (lf 1613957) (lf 139650191573046) (lf 1613957) (lf 1613957)) (lf 3288703017) (lf 136903762043093) (lf 3547567)) (node (node (lf 117110136283283) (lf 138555109113976) (lf 117110136283283) (lf 117110136283283)) (lf 103916399583387) (lf 9298167940976408625308) (lf 3473749)) (node (lf 4093878293) (lf 4765294659) (lf 7584129097) (lf 12483338298)) (node (lf 95668787273862) (lf 7449731143) (lf 140754200232120) (lf 1835153))) (node (node (node (lf 630813) (lf 13422592072) (lf 630813) (lf 630813)) (lf 3691405331) (lf 136903761928345) (lf 3227927)) (node (lf 100615582834835) (lf 8389107765) (lf 140202833862815) (lf 3514795)) (node (lf 2214846487) (lf 116561924366468) (lf 1941613) (lf 16643981317)) (node (lf 828759099802157192) (lf 123709085556937) (lf 141304224653533) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 15034138710) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 120960977551514) (lf 3260715)) (node (lf 88520954929301) (lf 1135011022027194524) (lf 123710025212065) (lf 3408249)) (node (lf 14966841503) (lf 119310502109321) (lf 69826572574799) (lf 14228185172)) (node (lf 11611234469) (lf 1744981) (lf 140754603065566) (lf 119858042454056))) (node (node (node (lf 10134659219) (lf 16107962480) (lf 10134659219) (lf 10134659219)) (lf 136901614297241) (lf 121510733455565) (lf 3440955)) (node (lf 120407194837147) (lf 140200551866551) (lf 6778560549) (lf 3539327)) (node (lf 55528894275619) (lf 7315497029) (lf 141303419363505) (lf 16912539772)) (node (lf 7449468967) (lf 52232641470487) (lf 1157564759124345056) (lf 12080431156))))) (node (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 1540282755446259734) (lf 3219847)) (node (node (lf 29138736029715) (lf 16107044964) (lf 29138736029715) (lf 29138736029715)) (lf 833265998702641304) (lf 123709890928845) (lf 3440961)) (node (lf 120407194820755) (lf 860289795624386718) (lf 7584145509) (lf 1089553)) (node (lf 99517413531813) (lf 15906480331) (lf 1153054011731607728) (lf 11274616849))) (node (node (node (lf 1237127) (lf 15033909306) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 119311441666201) (lf 3260685)) (node (lf 7822230220957885309060) (lf 103366643761306) (lf 69825364418639) (lf 3424599)) (node (lf 12684861595) (lf 46734143692867) (lf 8121098313) (lf 14362386518)) (node (lf 3288670245) (lf 13893198023) (lf 8389615707) (lf 16107044881))) (node (node (node (lf 1679517) (lf 139651399532616) (lf 1679517) (lf 1679517)) (lf 1387141674136125476) (lf 52232909905947) (lf 3162395)) (node (lf 118208171532435) (lf 103916399665325) (lf 140202699612319) (lf 3309933)) (node (lf 4228112407) (lf 56630687883331) (lf 13429734148748914294828) (lf 17046741118)) (node (lf 12550774955) (lf 8855378520966094717072) (lf 139104060407996) (lf 10201382936))) (node (node (node (lf 401425) (lf 138552827412566) (lf 401425) (lf 401425)) (lf 1396149973036613654) (lf 51133398294557) (lf 3424565)) (node (lf 6789122479188201341064) (lf 4228309039) (lf 141302345474257) (lf 3187075)) (node (lf 10625473221738958618640) (lf 972891882211819656) (lf 17114734831) (lf 1835015)) (node (lf 15906250925) (lf 1531270608053633044) (lf 141304359002361) (lf 136350717116456)))) (node (node (node (node (lf 73733) (lf 119858981978166) (lf 73733) (lf 73733)) (lf 12819226791) (lf 122060287959238) (lf 3285391)) (node (node (lf 46732801155093) (lf 16107044966) (lf 46732801155093) (lf 46732801155093)) (lf 1531963) (lf 139103322218653) (lf 3391811)) (node (lf 981871590655615122) (lf 1144019320927797406) (lf 8121098343) (lf 11274616837)) (node (lf 1368103) (lf 14832738501) (lf 679987) (lf 12215001142))) (node (node (node (lf 110512261243017) (lf 136351925076026) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026295952) (lf 123709622493337) (lf 3211535)) (node (lf 47830836387863) (lf 8389107771) (lf 123710025195727) (lf 3391835)) (node (lf 14832378013) (lf 46734412161093) (lf 16040960203) (lf 1835141)) (node (lf 101716168319113) (lf 16040714439) (lf 8255135803) (lf 16912449553))) (node (node (node (lf 385041) (lf 14227898452) (lf 385041) (lf 385041)) (lf 1387141674136010772) (lf 104576584825607806998102042) (lf 3277089)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 8265145767599913156766) (lf 3359091)) (node (lf 12819112095) (lf 117661167575174) (lf 16980484301) (lf 12080701492)) (node (lf 3020251173) (lf 6107603027) (lf 1720444884832075838) (lf 139648178307096))) (node (node (node (lf 1204243) (lf 14630568026) (lf 1204243) (lf 1204243)) (lf 855785096552431766) (lf 68725718556701) (lf 3359031)) (node (lf 7969822190145161560200) (lf 8523341855) (lf 8302034753247350751392) (lf 3416479)) (node (lf 1008894837821472912) (lf 1486237360290627659) (lf 140203907735727) (lf 835591)) (node (lf 8707709976289488486564) (lf 120960776315076) (lf 141304358969569) (lf 102266661453876)))) (node (node (node (node (lf 1122437) (lf 131953610063926) (lf 1122437) (lf 1122437)) (lf 1450033) (lf 122060220711062) (lf 3449251)) (node (node (lf 117108257235091) (lf 136355548954736) (lf 117108257235091) (lf 117108257235091)) (lf 94905178115550791936065562) (lf 8265136760400524181660) (lf 3375445)) (node (lf 6241361947) (lf 175926021685280) (lf 8121016361) (lf 12214255621)) (node (lf 56628540203047) (lf 1695823) (lf 141303956054201) (lf 14362001425))) (node (node (node (lf 368657) (lf 117661166649416) (lf 368657) (lf 368657)) (lf 3557187603) (lf 136904298930377) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 68723570860077) (lf 140202833862871) (lf 3342685)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 16040681643) (lf 1089638)) (node (lf 792726454291169416) (lf 123709085573321) (lf 1711436586065559612) (lf 100065759117336))) (node (node (node (lf 1302663) (lf 138552693194836) (lf 1302663) (lf 1302663)) (lf 103366442524820) (lf 122060556427466) (lf 3408169)) (node (lf 18143619768341) (lf 1135011022429913260) (lf 9371950412022486253726) (lf 3539315)) (node (lf 14966579355) (lf 119311039013063) (lf 1135039063399170220) (lf 13422362631)) (node (lf 7315234853) (lf 5839151171) (lf 14093884496544365527102) (lf 109962437656616))) (node (node (node (lf 1812127763) (lf 139652607492186) (lf 1812127763) (lf 1812127763)) (lf 136901614297269) (lf 123709890977997) (lf 3522871)) (node (lf 50031738707987) (lf 69823216672799) (lf 9445746396616225063072) (lf 3383707)) (node (lf 2886000675) (lf 119860593524939) (lf 1974385) (lf 16643981319)) (node (lf 4228243499) (lf 120960574849172) (lf 141304224686305) (lf 119858847760436)))) (node (node (node (node (lf 188423) (lf 109963645616186) (lf 188423) (lf 188423)) (lf 7583703085) (lf 123709622509769) (lf 3383707)) (node (node (lf 117110136316053) (lf 139654620758136) (lf 117110136316053) (lf 117110136316053)) (lf 105015911211163) (lf 1826911) (lf 3490133)) (node (lf 6241361941) (lf 5033730115) (lf 7584129065) (lf 13422862408)) (node (lf 100067236438150) (lf 7449862223) (lf 16711876792) (lf 819217))) (node (node (node (lf 9887797121271134814212) (lf 13422608456) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840803) (lf 8265118743802991411352) (lf 3277079)) (node (lf 118207768879251) (lf 8389107757) (lf 122610245099727) (lf 3375461)) (node (lf 4228128799) (lf 1630279) (lf 68727060930661) (lf 16644087928)) (node (lf 1400875) (lf 132505178579145) (lf 141304224522429) (lf 117657945423896))) (node (node (node (lf 1695903) (lf 14362116182) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 122060489179290) (lf 3309867)) (node (lf 101715631349911) (lf 1564735) (lf 123710025179345) (lf 3424633)) (node (lf 8191210140627843104918) (lf 119311039013001) (lf 69826572574767) (lf 14362001415)) (node (lf 12684992683) (lf 51132995625029) (lf 140754603065534) (lf 15033761832))) (node (node (node (lf 10403094675) (lf 16644833400) (lf 10403094675) (lf 10403094675)) (lf 101716973658265) (lf 139103053766869) (lf 3522875)) (node (lf 102814874558611) (lf 140200551866543) (lf 59930162274341) (lf 57349)) (node (lf 29140078370853) (lf 7315628109) (lf 1153054011731837136) (lf 17046683655)) (node (lf 7449600047) (lf 52232641372183) (lf 1157563659344281824) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p2462924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c412586630cca187c30a86cf0dea195c34281a90e8a0ff449241a98026003c2f68739044206a412f85e70d3a0c52000c0010e79249617585d091ef23c420046a78dc21a9a477c3ff08011a8e37b86a28d871b0c2ce470586221c2c141859f0d8710ec39646bf8a921702188c73506221afc39e43fd87fa164235fc5090e611a7615e87408c6f1aec309c0550c2618da30cc2b505250c4618880b10e2e1afc2cc801300221cb42168721127a1c4c49f869d0d3e186430d86c30cd6093c15582bd0e82005400985c30a7a140439846bf8e5a17e44a28738862302a439286bf06211bfe085845e8d7f1cb4210891f0e8a16ac4aa460b91ee1cb2188c725124a1664000c725124a000205cc2eb04d61c5a000c8ef0d7e051c16f872501521c1400086ff05d60bb438b80b9126609ac31e82710e2609ec305818f0e1e18c418880550c3e248c37a89648d7f1c9449286bf11df251c3a246bf8e4a02a435f87210e5a23bc34b861f0dea248c2e8496784ee167a35fc7250152239424f80150026174437a861f0d7e1cb42fa85f90e821ce4398853f0a01259639a86558ac21732188c0130022003c32a866303520c4412749518aa62542455c8ab0ccd258e455869a92c324fc390495f85fa0a8a4aec20f00c5256e13b859c92b31a144abc6ef0cc923be47789558e52254e256841092a3155402546438d7a190a4a7c33707dd19be33786f70d05185e30b86de8c8f1b9c323494d82ba0c3a4a5c5d1073e173a4a4c2ab0b89251e2f7872c8c5f015407d862f0c931ba432449458e6a250e283873092832504331439d88020e742e649418c3e1bd42e845798026004415e824f0cc619942bc8666927f005400889368af3187c30a86170dea1a1437885cf062a15e42da493d84ee166a49dc4bb127315c42ee4937879a0f9a49ac3e70e4124ce13b826a92630abc2db492f8b22198c37b86ce925b12fc1ba845e92571bbc376492991f6198a477c015002223ba493c8bb0cc52496210872c923f108448f4923893e1042490c419123f12dc208491d8cde187c48dc6db0b2924662b385dc922f09ec136491588ea1162489c62f0ac60152336c61d0cd9243e21088ea8d33243c34c49118cca243e30a890d8dba165247ec8fd0b29242e139826c92130f9c483c61b0d3d241634f89038d7a19aa480c6ef0d3123fe140859e91fb1b6c47dc6f70de923e626084168c1f183c07d48f78bde17d43a285a50e81194e36c865291eb0a4433cc61f0cf123ce0098011049523c635386e10df5181e02a862f0c0e196c0e048ef879e0f9a32ec41b0825183e325860f0cba0702476c27704d923ae2fc859891d31b2432e48e784660ad412348dd870a2372472c41d0821238e11886f50df6187c30b86630d0619cc124831701ae098a470c3af0426018a46fc5ed0bb923761c385c091b7070c15248d98ada22c62f485dc816b02d405988b091af1f0c04787f8872f02141f24329865214e41cb48d5826a0a8a469c10b08b1234630c86c2919702c413148c986620f8a462c7c30162023c20183e507ff231435143978ed21cbc1ff88c9110616ac1cb48c987fe1da439788c91102169c1cbc39710d523261ff8329053e2324463c87d089721e4283887a87ff2344194844b07fe117c43585ab1106169c44088cb118e16f42ee48c788960ffc22f886b0b56220c2d388810b8617a42f3887b118e21f2468c5350651232e29885c687ff112c19481c9038e0ffc43585ab0b4e220c44085310b86176415143ff8f3a1da4397845d11a2220c2d2888107fe1214025444b865207243ce8769053a112c44188cb1102169c435845f11a3131c26280629197112c44183290532232a466c6150cca0922465c8c910fa21ec46385e70a6a177a464c5e90ace177a463c50f10fd231630f8696917b00140c188bc88970ca414e81c70f3a1cbc2d285ab110221ac16788c487ff120c22e43298f3a1cbc19482a707fe112c44185a50b56220443582cf059a231622e88c18906012a225c3ff06520a9c154879d0ed21cbc18082ff118a018c29d868d1102169c43584c508bd0ffe19482a705521e743b4872f07fe220c18082ff00c60dc41ba844a8d1b0b3c2a7444b90d6169c44082cf059a012a1ffc5a511020b3c46443298ed21cbc19483978216002a194c329024e1e74397886b1196169c460432981e216342c5879d0ed21cbc3cd87670e5a233c037810b010203fc03f810510d60a842d585a705be220c44082fd05fe153c4088063118e0e5c1b883a707520dac20b85c70b8621e443d885d08c2125c2f3887f0b2a1b6c30f866f0d1a1ab41308263089606540cb80b501620ffc02a87c30c5e181c302800506460ca419288cd1075233e3b4872f0015233621983f4919721ac2d38881118e1e743978127059a012c1c2886b0b4e22042d588830b8217a42f388a891931e7439785a50b56220443582cd06e6012a463c79d0ed21cbc29d800b0216041443585ab110623162b9857100c5230e3178623807e181c31148c18a9e2202300c601000922fe00288bd807e1804373862091771bdc337454f8aa2153c02548b986ea22de2628456916b14fc459c2bd0b6922c60ca8197115f001402a86050dd218ba456c62f00a922ae30b86f0915322944448891114f141c44b48a5914a22142878886914b1424451c51b111d) (q (ReplayFast.packedGroup 6 0x2a370c75d00151b663a8800a8daf1df400546d58ef2002a369c78100151b463ac800a8d9f1d3c00546c98e92002a362c77100151af63b6800a8d671d3400546b18eaa002a340c7650015016602c800a80af015c005402b8056002a014c02900150096012800a80b7016c0054027804e002a01fc681007d0016340800480ab1b2402a460d8d921832304c6c90c11174e36c85d28c7b1b6431e46af8dd21b12356c6e90d651a4e37486928cb71ba432d46598dce1962312c6e10c491aa637786d086471bbc191468f8dde1aba33dc6ef0cf51a2e37b86ce8cff1bdc356407b8d1601ea322c68b0cfd18e634586448c671af4358462b8d7a1aa22c8c6d70b21189e36a85908c4b1b4c2c843238d1e0c8a03dc63900f501563198054807f18ac01f46118c4a00fa306c627007d001630880048c13183400245d38c1200122d0c5ad0ba5088e14285a0816f007c05b419980ce088a0b3c06502cd06160098184804300840cc4335802a0cd2049c011012527d62d288b2831b07740c648c180da27d21e5c01d11810d460158350869f00ac1a7434d80560d3219dc01d06750f2603683ca878b01b41e243c780da0f22117c06d078d028e00c80a2814b0064052422b80d608aa0b5c06b045d01a6034816a82df01a40b74031804a00c20b8c06902e100ce012803291c300ac47040cd804e0332067c027019d034601380d081a7009c06940a78032029a116c06b045905b6034816c833f00a40cf419d8052067219ec01d06790ce600e8338947f006c0c64189803606220c5c01b03150b6600e82d8947b012416e4a3b86ea115a51cc581074a162251bc375076528be5178594946b00bc0774a33848e199e370866694630f5447b4a2f8dda1b72516c157054528ae2a5854d009528a62a785c2944f071c150462d8c5a0152512c4b70bc107f60ff81fd04c11ae608f82488c5300fc35c8628944712841ea8400944316041c68586943f10842ce4a1d8b4a16d2302c6050009168621e85a0943702c43de4a19805e0da250bc55b10a11bb637786ed0b69285621e859e942707741504a1184120aa2507c4c10bc928361ea884a941708e41788292941311fc2e28a0788b2115c0f6812711ba012a502c9b112dd0c2e0ac815d11c90c26185805d0611280e25485d094031f7c43e8883104e0884172831493ff124c248804a93fb1234247804a835f06bc1b449fb808e012416a49f982ba0c324fbc25904aa04c405249f5871a0f124f9c23905c20982368c6d10b212576014895c93e315bc17f85de93df006400e83f493db10942cc47698ed2018a4f5c2330462201a4f4c41d07e5279e0ac84168c5b1b9c316498b8b22262c20049e5803200741fb49e38bfe17724f0c233048d277e17e827093bb179c2ee49db8bda16624ecc5a50b65275e230893093ab14fc19885b312c60f8a34dc6e10d351b0637086c093a714cc22f49d1862e19bc13149cf8a72117a4e6c23112aa272e378867304c519de3458676923317c448c49c98a720a9a4e3c5390551271615e824893870cc41f449c181020a8a4dfc5070f4926f636e89bb8dde1bb44aa46df8dc21b7c2ca4903867e100234fc69f120609224dcc2e50b9d26de2ad8345136b23dc2e649b38162260c17589b1931a098a05ac263016a0982318c63100a926be2f4891886db0c841b649ad9322098a48ec231123a098a29bc537055126ae2b385fe9353021412449318b5224c24d3c5a912a9269617e85de9347156c2e649a1883a16624cfc0b90b6d26761188246851b0a3412c499b8a6a0aa24ccc58b07c9265e212859e932b023c125499384c2264637d86738dc219ca4c7c69907c91b3e36785908deb246c30fc61f0dea24924c6c6a90d7a19d24c5c6a50dde1b421ffc3cd068a0cc420083ff07c5262615585b6930f136c2cc48ef91de25e24c2c6a30db5186e35480b105c208e430d867504c5260e058840292fb25f412449818ab2160a4bfc3cd07c525f6351866292f70a042cd4979879a0f92344c4790b89187630e868892ef0f5c3004975816225ce170826292e30f441e988be86ab10141aa80da8c0b1ba430248c3918601524b7c0b1080925b61188262926f023c49b496b855a0c5a4b4c233055a091a310c621007d13f627e83e692cb0f34301c08f07c91806301860092c30d142004955857a16da365c08f049118d602a85650c6a1ae436545d385ca174a16cc38306790b5e16c804505ad251e43c842110bd25164a2883b084220da4a2c425086e217249ac5190a26143444383c3107923061c7833c8e0b1c1446087d70a3e20f2460c52b0a3a1f823a2c85f0a0e2182382c705110d1c5e38f85190e6d1c1642085250fc91b0e34e883f0a4a1f8a34ec50b0ccb14343eb435788220d5c20b4657890a230230ac43909e915e60c3825887fb1624103857e8003000439e83110e1615e41fe460b850616721fec58d0b16005400980110c161c4c125866b0c36166434f83fc8c170a0c2cd45798e7a182c00043fd886a24d212fc5b3017323ec37540018e7a0004188870b0e0a1c4c05c87250d86004c008827d0e2e08c4125866b0c361a7c2cc843512c106a62b388de81730c4438584290b31000639e87050e2602a400081a90e5a17d42fc85ef0e821ce43a2857905be02e20d4c7050e260c443858013002209f414287170e1e) (ReplayFast.packedGroup 6 0x69a366c2ad14ed0ade15b85410b6915963668564843b08743fc4add884e29ea555c19314952aa61f78a0187060ce235cca8907ed087610e88828c930f3c1f1434186820f5a317c47f07e5087611986490b5a1ae43b3872d0f361f7c5008881056a0b94317884d155617444a585cf15522b7410e86f10dd61bcc33386790c3a2a441498317028a2afe55f8166843b1cb43cd8767134e119410e4aab856a08cc37d86f90dfa199c495867b0c3a2a444d38293062e1194236813b155d18be17282b50b5a0f7456f862f088229345598aaa95bf16b44a0887895bb0ad411986cb0cc619b433c86f30526269c0a2846515452ace1198461088627a4149808515652b6e333824894031f7c3cd87670b5a08cc14785f305ca0ab450086870d0a1a0c333867b11f605fc4f082930522174456cc94b0b9e05ec0a281f90c0d2b5e4958670915722ac4d34ad5915609221ebc3d708012b4e495892295a31b1c2a34acf81522a52566c3cd08012b2e062826a95930b94538c2ad14e12b1e4f48a8908b12b065608456834f0ab40d34ac585e2232a561c15701052b060ab845c957f01543274a89824a01fc05142b384660aca35cc87f15121f7a159c2b30d712af61bf862295770ab414947818b5a1e02001c0030381192632487f883a30adc2da81d105212a9e1c083c48f171e2c00486ce94a724ac498464991061f7c52982330c920ad4147876510d60b9455386630cda19e447d86f30526174422189a69557269c55586f0957302e42e84a5394a6220a55bc1f70381294e5298441051e19243b287df05ca18be3cd872d0ece08cc15a8ab50de21bac333867911f6092414985cf0ba2252c08a8073155205143174ab584660ad44d385b506fe23d435a8117023e0a4c559c2490cce19f235ac4710c1a1ad2488c91104912ac62ca877691eb08cc47a41cf82ea073c0e04311810a27a2007c011001e0c4406d4a85950a22b203bc3d900ee100a557c23302fe092430680730c9603ea4d4c9a907e52ab6488817e94a7220c324828f0eca0b943ef8a53155a174455586fa955b08cc15a8145052619f4555c667154f1d0c43c4a538fbe1104553879b0e5a08cc15a8aa914a6173a554c56310f52a9e3ef879b0e5a1d9c2208aa584660ad4551894b14a71bec37c8667125619ec548817f134e0a4c2368a530c8e1882551c233056a0154316864b1546269c2da846d08de188447ac17f03a223d43314aa384661bc437586670cf2294c1494a5f885229ea529c2331522092404580fa873b129c1ce4a07894e23dc32a432b8c5a0cac45646498c921fe24d6c7ff0ab61ff235dc0a913590cae310832b0c09192652f828f11062204397879d0b5a1924426847f0efa281c43f849f14a5192644187df0f361cb43b38441043b044c377887882270ab417285ad0466198c33589570cf223ec483868505260a442e785d1062e0c540a281f9073e044c10e862d115a184c32686210c921aec0b380fb0956023c1ec897906f60f9a491c6710df2098c2e880a912452a861e68868953f10a45354a9d86620f9a54dc0f108b10cae1e8832b07c518f613181fd0c7a02da54cc42506d12a5e4ac8248952b0f342014a93879a1892548c23305662a3e0488248951b00240144a858c92196c0e0829700e603ea503c5c5140e1702504ca8505251df623f85c50b8207b44f28a09151a04c402588dd08ba01fc3be4a8d88fe0fcc1fb843115170e4419c4a898a4621e2543c46314ad2a1632286fc950721ec2ad887c82ff08cc0bf4a5f94be21ac43c87f904661f7c44182e50dde0ab44a08a818cc619e414984470d1529fe24f80a911c929f63d1876f118529ee061841087b70f6c3544a79855a09220d3c969034e0c5253bc7e714e2225a158c0c304d505fe158817f048d125e09a849694eb26dc41d4a738c3a1bf2538c221062929be37c85cc94db08e452d4a6b84fa1672534c0f7117d299e1bf862094cb0b8440e46918d16246a19ac2210cdd001619a80050d21298e11986a894ab295407c4a6184fa166a52fc5ad0b5e21da31ec63d0c6129763ba8a5b8d521be252cc2330b2219b43774a5786660f8a4a0c2e512821bba52ac6491159294e2ca86db11f61e02377c2ad0ddd29462d685ab1049293e2d68778949b220c43584a110b9292e11c8260838b071429d4a4987460eb41b34a4785c20abc18a4a4582ae043a521c02b004e104a520c15b01a126361d683508ef31de43c0c2e50ba11df60ab810c8ef32494403477585e217422bac05d0ae91dc602e84d489a3006c00c8258899b134402f84cc8edb016c02b84d48ecb16a42d288328ec3056c067475d8b161634201898d04c91d663e080b1101d1d563a8849b07dd1d461fa813307dd1d3e064826a8e9b169c2d488248e930ad42d4853f0e8622ac2da47438302239a395c81304fa1f12381c25904ae07a40c446f786e6114419c83ee8ddf08cc0c082468dd30b8418a466f84720b840c982610cde0c52005c73b00151b9e39386e68dc31c8c37046d98e321b6236bc7430dad1b5639f86d48da71d1c36946d18e3e1b42367c7150d9d1b2638686c88d8b1cdc36246bd8e661af2359c7110d651ac638e86b08d031cac34040638e12018a012c0170049063600d818c8063005c0184033802e00ca031c70300c50026004806280171dd400546e78ec2))) (q (ReplayFast.packedGroup 6 0x5c5858716964b001c370842f15d52c8e0038421087610dc39386c90e3e0cc45574b21800e1b842168aea936326c44c14b1f8a1e1cda29bc1090a6e116a58ec98904b52c6e0478a789633001c23084790d0204861e783e48233048418b811b023225e2090c121023a25e20bdc4a702f52c5e25885e085eb0abc2da41fd85ea07f42e74b158be21cba589c461137b26f42ca4b1185d609824dcc5ad13712c3e2ca86d4961b16944aa4b0b87860da2584c15d02ae0a9246cc4bb11b1039e00c801702d205640734b07897a018a4e8c019002e03bc075816101522742582c3170dbe1a1a581c56f0ada018a580c42915ff0a142ce4afd800e17e40058afb8a0e1cda57cc2bd0b751ba611086e895ef189c315896e95eb12843a3497d879a023c4be898295e715c40314af18a7e002a45fc333065a22fa577c68b0dd52bb61d4845c95d30b7c572c5730bbd13860b8806909c2053c2f04ae388320fca570c2ab04b52b661a38349115d2b4616882d300952afe34b86a1117618e4131831301b12ad633b859095671df423f85c50b820b34167839100952abe1e6808f0d3e0f9a556c3c306cd2a961e184f6919b23343384aa38546077c1544a9f855e0cd2548c2eb0462272c4fa4a81953a11d454484590dee11720a8c4ed09ee05440344a7785fa0a82539c3290b5e209a504c5a9136b0ca441347698f3a1da245ec2350c4905f60be88bc92230b0c2a285b4920b08d435448f584ee09a23adc249120a0f923a1c153019907ee13181fb04c91b36043823704911b1e25186548c0f006400e83f8875b104c1d6834c8a57128442f4529879e11321a1c07d014505fe2fb85c481bb037400187e505ca05fa15bc1cf052105fe2d68aed056a1be4495817e834f023c488417f8b6a14fc3f0417b8aba0d0c4da400381ba05ec0d3817f05ca000a095c1170d69000e303852b0a5204ac00186831591000e4d3846f0b5a0adc23686290cbe0ad423282330cf223ec540829105e6000a294c12b0c0e14a2095c233025623ca303c7490f3d14a6294852b95ca1bca294c2b50b5a269c55a84a115221d6c559875e82ff069c17287a70e721dcc29482b50b5a08cc0bf82b50b5a08cc4d385b508da11bc47a86290c461b1c2a387430cc619e447d82910526173c4a5814503f222b2294c7a70ee60ad42d682330a5205fe37886eb0cce19e447d88e702fe2b62294c8530f4e1ce415a85ad134e2ad42508ab310c5069e53982b50b5a08cc39c87a705ca174437d86f9125619ec4d385b503a20a4c08b837f0c521b1c33387430a8d05ee06e821d034e29dc0bd852b0a520b943d587770e7a0ad411984a11522219437884230832199c3e586cb10a914ae29482e50f561ddc39e86070dd62a0429588548c0f14a417287ab0eee1cf415a85ad0466269c55a846f08da2a0433186cb14121f2c254842310c905ee1728a770a521eac3bb873d056a16b411986cd0946129454886f10dd6199c33c88fb11ce05fc14882f302f6181a548c4a509460ad42d68233134e0adc221846908d60a4c3118645115a1bf417946cd94ee14a43d587770e7a0ad411988730d9a1bc437586671502092442a808515391b3653b85290f561ddc39e85ad156a2a0434186cc94130ad42d68233154a2abc50482f295030ad42d682330cf223ec14982f312960514551452b885614ac4214a77856a16b444b87390f4e148c2ca8aad0dba24ac4ab89a70b6a0acc1bf81138c522b4206ec21d051e29dc08987e90fca17d4540849f01ba108421b87db09422b843ee4a85920e189a06ec49f0bea16b4119828f15de1f7425184a509421f6c06e87d9079e24bc3ed82ad05ca1d2c3c385ad04660924548808f01161ecc54f87d3150a19cc31e82630b9e02dc37e863f0c3a015410d8314950b0b9434386fb062e0bcc55f4a818b5a08cc17282ad0ba21bec3338941087610b43d986cb0fb125062fa8598822729dc2d68233043a2504089877b0f5e226417282ad15c5044e24f8233051e17d40898a85087610b4210843715c22a0442487bf055a2b244ac86ca95c311e42e085c513f607b416a8127025a116c27983a1045d2a1608985f5093e0a3c5778a850257255c3428ac881bb17d42448ae911ca04ac06e84f0825717d42448ae911ca13c403e812b01452a1654085f50b5a08cc56f84a3094a2a1457082e5055a1bbc53882490d961dac3cf885f0d0e1a0c04587c50ce623ec54f85cf0c7a204a542c233055a09240428ae8950316b411984a9094e12843b1879905ca0ab453886870d0a1a0c333867b11f62784124817f05260bcc0bd81151509044e11987730e721e9c1568a81087610b421087c910a6218c36584a102252a0615682e50bea127c2d68233051e2bbc4388a810dde221a577c47909e217042e2812d03da0b5254ec47507e518de0478a9c895718dc255494194e616b44a0888694ef16b453b87e70fca0b9447e8aed8b9e156c3f14ae395c629c2179c5ad05e6157c2e74aeb80320074391848907f12ba624483f2834f16b417285d10df61bf433381a695cf11e425684f095cb18745644a738b5a0b945388a730ba129de53b82e50b5a2b942e786fd0c3a14a43664ae594ee156c294889095c71a1c34286830cce19ec47d817f13c22b661498ad905212b86377884e95bf1bbc4364a77912e148c44341a78c3a) (q (ReplayFast.packedGroup 6 0x19dc49586870dca0c541d285bb082a17744708a24882b001c2f8857b00150e9623084f10b2a17bc39f41738e3208c400380e70dae0af40d3870d00421b9c21189d100e21d1c25b81730152037c13189cd0cee118437284f10bde2c3a0b9c2bd0846006400b800701d224844a981610e461a0418b846513761a12038c00701ce1b5c15e81a70e1a008437384230e3208c438387010032005c17585a502e6098c05480e902c20c5c34386830cce23ec12485cf12960524038863c82e7169415e87070e02003433886731256255c34386fb13ea2c341238289062e17442e7894b03ae0dfc08d81f50282230a073c1a70e1a001c01086e708461c641188019002e039c3a382eb02e6127c25686810b560e9427189250d7603a21d2c0e70e8e001c01086e702e612b434085ab093e1c6417581a70e1a108c1188019002e249437d86fd0ce6187413180a901d2058426e8949062d05ce00383a50bea05ca1d2c71901ce1d1c17581a70e1a001c01086e7084608c41d280a904c619dc3728599161d0e960d3870d000e0084373842308210c66109830e81cf069c386800700421b9c21184b70bd617742f0821314761b54073831901be03041d284f48633108c3848019002e03a420a816911c1039e0d3870d000e039c581800b0a1e1b12010c1a70e1a008421d831913ca1d1a1fcc7190082001c16f82e10bc2177c35884bb097a12c41fc4a458082001c25d84bd0962291403186810b5e1ac4547c1c905fe0aa251dc43b13cb17bc2cc435588c213c218cc007034e1c34010843b13ca1c8c1e6871904620bac18c86d714760d541304a3b8b4a2ad21aac007034e1c341fd8355050a1acc274871892d70af417582310df61bf433386730c3a091c13081a383460a22329c5a508ca128455c8b0c86331c641758007034e1c3401083fb08760d5414286b313ca1c8c1e6823106321a042d586c503262ad4130431980421c641758007034e1c341fd843b06aa0a14359823106320984274c1930e6d0c6623c8b2f0ce2255c12381810e650a2615e831483f70aec54741a5842e063c00b801b034a06dc3884021834e1c3401084390e3e001c36a85210e6505ce58c86d48043090c0d3870d07f60d5414480070daa06844f28723079a1c641fd81a70e1a08c438387010032005c00680070b2a1b7436d86e512ae22ec351861d09d20c6407480a901a628ec0fd82650806101409c82ab073609241238631011605cc3298ad900410c6638c800702c2178c18c86b08bc70b844b54319834e1c340b481610e320104003831905560c5c16f82eb0e8e17ac55f810f05522cac2f18af3841a2bca595c4bb00c608342ef4abf8bd611e425885c108ae14bc2f14319834e1c340b481610e3208c400b801b157e098418c818f042e06da55fc7190082001c16f82eb05461d1c08785eb0d1113a62ca86e50c3a1b6c45d81a70e1a090c02180410032005c00386d705ba0af451d84e901d128ee38c83fb0462001c05480d302a6098c0ac82e105461ac2274c1a70e1a1c64020800702c205a418b82df05c20bac358874705460a8408784b10bca178410684e91476018a4f2c1a70e1a10bc4f746f5893e17721aac019002e001c07580ef029a034a0d3c7190dea001c11883550daa069c36b8abf0dc20fc623089e4803b007400c841907e12c8619685d2834f001c38c83550daa1cbc37a8461034e0aac2e28b198bee2c7c0054aeb8ba2252c25541a78462001c0d389e50dc11bd600383550daa1bd4391808f15d61a041e7898e95d71cbc003871904620d5436a86f50e462afc36b8479011e03542ca898f0dba0f3448086e7095a11643a18aeb0da2107c4a94aeb93861cca55fc2bd034d1bd63978007003a006437a868108ea0fda37ac7190dea0bac3a3800705c21ac416f872f06aa1b5406a8243157e138436b89bd8b4e26f255fc4410e5e001c02084bb097a291403189b183920aa237ac72f0e3208c457586f50e8e2afc25b872701620f544d846f5800e0d5436a87190b561bd2575c72f000e127c55f874709421b9c20c89ee957f1cbc38c800701aa090c27086d70b4e273405480b112421b9a270c3dd008601042448aeb0bd617142ee82d509c2178427982ff06020e961d2806286ab0d5439743f9948a018c10682a886ab1c64118800716561c9c05883f90bea2c840478abf12fa1a7c1248355093e118433586d10c8610dc06c816109e12afe595872707f22c840478719016208c45978abf16310fe638c8b2b0e4e02c411880070dae0af41fc842d086e1c8c38f8355811e0f3455782490cc619ac351864306a90fe600386d7057a010c020824305ba1c645958727016208c400c83f908c21a7c3708a9d0d02169c4e682df05c20bac3588747054617bc52285e08d3f023c34f896487f30af438c8b2b0e4e02c4118801d00320fe4391808f12fa092424f86630cd622ec321826301b20bac0b087470bde13c2595c42113de1c8c5958461011e1c641188b2f04922cb43994b2f800e0aac15e86d70bea1712596c421000e199c37889410dae16642fc85ef00161d1c29f89f49657001c59386d7057a108438c8231011e092433386f10b3217bc5868746965314fc2dd4b278842250217bcad50b69052617b826302921742056c2f7015a098a4c2c595130a1012585c01d003211fc1fb4717803a) (ReplayFast.packedGroup 6 0x50413d85090da9050600387330a1a1aca031ca110339010e2538654803b141c005401987aa0072006c007001a006436a401d8942100a006c0070e5e003436b85f50b3500363978007001a17e4021800a801b1cbc003800d0da210dc2d1400d801a1c8c397801d0e8e001c26886cf057a1ccc198859d164610ec2c786c9011e0f9c350869b0cda1bc412784fb13e9010e57d8732803b001c26886cf057a1ccc2f7801d0e3a08cc59185a2803b006c17e85df04d217841088172801b003400e872f15fa1cca00ec59d085a1cba00bc5ed0ace2692006c00709a21b3c36a872f001a0074230848908ea1b5c4de8680801b1cbc00386d5002e1b2439984d10d9e0f74383800d0e4e165436e86db125623ec02186d7057a050416f8b0502ca018c3a385a5161a27d402089110a861ad2031c73300360c1417e830300c61c740b985710b52177445a85f10e75050600386d50b2a1b74495801b02821d1c13587610bc2058e2f888a88283001c26886cf07e22c3209fc2ef1185010e00386d509a21c9c2ca86db0d4623ec397801700362c2c34083d5008609ac05487610806138457a4043800e2c2c340801b05be01043a3830509c20c0c0b440418b5612842e840198e66142439b40178c7a001c26886cf07ba010400c801701de03ac303814d08c205b42ca8b2508ea1b7436b86811256010a08cc571098a1792073c13f02821742060c20f033902ce18a85b5004324ac342401b8e66001c07386d5082a1c640108715002e006c2ca86db0dca22ec30e8537062a085c26e86d1084e1c9c05986bb037a063c13f84e88167105400380e70daa03042ca86e50c3a14dc18b84dd0da2109c39386db117602cc18a81a503aa1a8c36e89010d660a3410c87230232058c38684390e5d058e1e684150e321c1c380800d0162058c4c18267080a0e6c0c8862d14ce0caa213c0c1083e1cba059c4150e32001c060823d04c602ac059870d084e1b9a08cc00701ce1b5406085950dca187436e8901082a0464397841f0dcd15ee11e83d30d510696003841501ce1b542ca86e50c3a14dc18a81a50af50a3607380c100421c5400c801b08660a3235dc017003606da2bdc719000e039c36a85950db622ec20a80210e2a0984525858d0d6228bc2bd86d68c7b10bc397453780421c5400c801b15c1137600380e70a421b5220ac0210e2a006400d8ae1082a1cec38c82eb0e8e0b7c2b38b150bbd105600380e70daa1c64010871505c21ac42bd86d70b2a1b7449582eb0e8e0b7c20a846109ba28bc2d386810e5e29142f285710ae614dc031441596521cca1fcc4790d7d074e0588a9481cf001c36280210e2a006400d825905021acc060872f086e146438f40c18e5e001c01087150e32030411c86b10af61b5c2c680190036096412d82ab03a6002c07384dd0b69039e38c80e70e8e0bac01087150de21bcc30b861d0b2a0c5439f822105021c420e9c0210e2a006400d825b0556096438c80e70e8e0bac00380c104721ac42bd86d70b1a074c2db86f10dd61bcc30b88fb0c3a16542e883170e7e127c0b082810bf213d435989350d89074e01087150032006c12d82ab04b21c64073874705d6001c06082390d6215ec36b858d08c2181c39184650d02074c39f8281050617e435986c90d8a064c1fc849f095a249439386fb016219cc13343f9800e1c6411c86b1008213c4034810908b1074e00380210e2a1c6406082390d6215ec36b84610c0e1c8c236846f01ce1d1c175858d0e0e1c0400685950dba1b6c372892b11f618742da85cf1296174418b831503ea05040ea88c281cf001c01087150e32030411c86b10af61b5c02081d308c2181c39184650e5e039c34084b10d760aac38486d50b2a1b9430e863d082a1cec2f883f8882b030400380210e2a1c6411c86b10af61b5c0e984610c0e1c8c39780e708ca1a0435d82ab008212c438486d50b2a1b9430e84150c791c262f7860b0bc213c418080688c7b12c431e87328d77008438a80190036096a31ec00700421c5438c82390d6215ec36b858d0b6a0c5c29f81610e7617c4278457b8032006c165825a83a7001c0e989ef0dc113a636484e38162099a0e9c0c10b1a008438a80190036039c58e41698976018a073c72f00421c5438c8019000e006c37886f30d3619cc30b861d0b2a1cfc2f781d304b6182c07382ab0d92099c18b80a90162035c0b443a5865a0f8a060c72f0e3203041758747000e0e942f884150015137629f8732882b001c0e98b1f0da90e96060871905d60fe43a341d38e320bac3a385ef07f105ce25d8b068183008438a8019000e006c06086730cee1a1c37285950e7e096412d828105561acc18a82210e761c5c39740c1800e05cc3438617161e1c64130802101821c520d3c4650b4e16da0b9c71904c2008438a80190036096c15581a5062905a639780070dce03a44a9868081d30f3c23283e481cf008438a871901830064003801b04b20a0427486b280f70ae412381d3062901c6045807a8043008439740438b4e2552010c0430082090c07382dd00e21d1c00380210dce12dc0d3870d018205cc38c800705be0b8435882a115e61792060c4230032005c0b480c101d105ce00380210dce01c43a384b701ce1b5c15e81a70e1a108c38c82310e1227440b985a70d02254c20780a90182037c13186710ce6)))) (q (q (ReplayFast.packedGroup 6 0x294022818896e310bc59e83f281fb12cc07e4b6f8ad6089c2c14b6d879a262a5b5c9f10bbe15b45334abd93d20e6409883910095075622c845702060dcc025411b857a169434386f10df60a2418b89f512aa0754364811b15790d5615e86870de20c5c4aa816106a9256618a8959048d00c613e827b00612da620e840e96cf0b345134b6588622d8e13d859e96c310c44ed45538b8a17042a9865496bf0b3c166804a96bb0bac406470d8bee1c3231ac5cf129618d2399c1d90e652d6e33d89f696b30fc42e34b578ad215ac004414382861f8428b88848287142429187e280d701ac0a1471180d61c4238ac06b0e291c36035870c8e0f01ac383400780d6001a32ac06b0ca918f6035863c8efb01ac3be400980d60022274c06b09d1138603584e089bb01ac26e442780d6109a20ac06b082900c60358030806701ac019404b80d6012a1f8c06b07e10e6e035839a8d230f343484b558a9214ea5a9c06b090211f40254b5183d228fa5a7c5df12fa09c25a6c39107260fda5a5c2eb113510362068a40969320440c9887a968f17e44f648fd91fa0102164c06b059123e609a82da8043008417a43ab8756117c47c8457168b04a40a94b4388222d0603e80cc945b05745164b3f87e60fdc2158338967b01ac243848b00952cee23e845c96730bac2ea4b37966e22842d38876966f16942d58874966b22642d2889a966301ac1698b3507e2123c194806b16620b4c59a83f1091e209a59ac06b1662170c16582d305a213844134b3380d600243584b3180d60b4c59785af16620b44270886a8397072c29d40b585c202d20e5c20b03952cc603585af05a62cbc31e848f10d52cbe0358483090a195431e42d380d60b4c2e04b2d8266095a561c15b15852aae1d3837681fb01ac1b9804b08f603f422c415382a62aaa58ec15d16392cae23289d8964b040c1534b238a121ff258fc34b081d2c760aa8458963312ec58ac56d0bb92c3e378869b12fd2c2e0ac8082960f1c640d8c06b036200c251ac28514690e861d08aa693ab0f344ea4b03843a1fba30fc5a50c3e276257ec5070ffd2bee28387fc95f326e405c82f483831084207417982f2070257ac2f515e702e43c04aed92560bd21b0c43706c12b963f782390fd9195e3f782af0cad2b860ac830695b3117c22b812902192b46022849c957f20b429f8828956716cc2d48af90fdd2aae040810c91c301ac2f088e10bb92a362858507108129f63ff87fd0a221fc2533c06b0012009a52ac84d08ca21aa1c0c3a107020f1a527c19b04d1291609882dc948709ec0ce4a3b879a262c2c88349068e19dc05a4a2b8dde25645384a2986062b9249cc4c91271233646688ca8daf01ac00486d6944b0d941b38389067923860ac88e09423217c28687da92fb084430340cb81961042303c06b0c0d000e0d0800281bb172c06e4499846225f224ac495008e1262001c5cb000505f6009817c9417008c56c40dd848603720e8c5a903a127fe39a8a7c93fb0a3c52749bd8b5226f2363c5ab0d8d1dd62d6877493ef16b450549ef874e0d323a1c0810e85274603580090d8927264ea880882d302040b4495d80d625724cec2bd1339092e480897e810f021c12542f78b520ad417b46e9855e1ba24dfc09f04fe096230fc61f0dd526f615a85b4937727a403e88e4934b10d44a9c2850b3d254617586809293162c4c749358a86230a490c231119522ae0ea81d906351eb651f81bc8f53046c18b47a587aa12844b041478ba2051c20147a185821e7623785b6865f11b419783e28f1f25ac492421f84fa167a10dc21b043d1e1634c897e8edb023c15e8231119a1cfa3b0c08f049d02be05784a908050e7635188fb07391d1e4b180e885eb16a417a473f85d6232a2c6c8fb117617442c688ca80d71e943d0806b0a121eb239dc23912e51cde12c807d09a11cce0ea83148e4f042c153452d856a0922036c9c908b901ae3d089bf0f5201b403587330a5a1c9c2c4473380da01ac39385868e5f008418b47278bf21e72391c10b08b91c7e3548671119503be1ea8a5b0081034e07780ed00fa034a38ec53d0b051c661a883668e2f09ec2cd40c184da0304135471584aa0b2616382c900951c46140828300610e6620e83ee82870e4c09a804a80ab1a3c2d584490a5217441cc814300e604540ff80550c62192c2e980f9047e1aa2386c707091e13842138709859a170a227c44f0892050c08b8a548e0f17142e082cf084d0b4e1f882d30b891c061e1842b09d91b663c780090db11b262e7894b01ce07d445646bb95da1162346c78500121b22340c23104c1195e3e887fd0fda1ffc19a87ee87af21845558822843f087c461431d863a0f5a003c007156519560038ad08c7b001c5144607800e2a3202cc00700b1153e003876c80af001c02b4027800e009a02dc00700b500a600380288057001c0154537800e290a274c00713fd138600389fc89bb001c51544d1800e27da213c00712a1105600386568097001c02543f1800e153a1cdc0070d190a9609a812905490cae2d584a10b990a361c1837684cf049c086421983ba072a0d2c25704b60a040c441918bd617020bec333065a05f206cc0b101b1063e13d85a282e722ac4734007800e1cda0b6c5e90bbd05a60a980ce828317d400dc4370b3100361a68416800f1ccc003801b001a) (q (ReplayFast.packedGroup 6 0x3f65e380fd08ad0eae1d783aa816b08e405a40ed829e05640764cbb8a7e0bd255fc5b30b6e0abc55f4af180122bc435e4cb997222dac40b4cb78726115a65ac85710ce25944014cb3860232c662780569957049c16d4c57905620541578caa8e1316a462b410d88b20fdc0aa810c8aab10542aa8708995f176c5aac20b16aa114435f4b6b84721aa25a7c2fd16d62d3a656c885109e30cc42f4cab84720a4a654c3030bbd32966528458994f089c3b44ca5821a0fda651cb5308a62a8a4e7c10b139e1c9a650c3010ed131460228c50993f0bd44134c9d860a1da264dc83b066221e2370c0090dc1326605f8026827b04f40b34c9787e2121464ac39b0b89324e0e387269923120c5af85c2991f08240cf4a6f8b5a29bc531c5ad14c532360e482a699170dcc5af4b2f85d625b235bcb2f05a511ce4c1881c807f00fc35b84729913141c43e4c139132304c4184c878a0e214a642c50710c5320e2c28aa70a75070e0e182a0990311fc35f4c7f859a071c1534c7d855a0c5263dc82704661fe263cc7810fdd25c60cd860687d30fa41f1809112e131ce2a68c7298ef0b1c5f34c75828a12aa585cc4f16160022596cb2d00952c96592804a872b0f041ca4c73858e08a40e3818703dd31c65e381d498df042c627892d0552130c0e48008827f1694378811b05da04fa14ac667023505e614a8179052531b65a981d498d70aac1504c698592317a633c931104d319646988ce98c700243594201840214ea62fc2a30542040c62f49b58b5a26d2630c545057e287262fc1c700950e562a5837308ee0e523d4c6e50c3a1b7449582c10f5216da62ec41503a9316e2b182ed0b9d1e761b9839483bb0b143ce414b83ba062209fc7a1027d048e0a5812300d11c0623a870098b302741fb40bd817a009a35ccc5516a61ae2628c0a118a1315e15a823305212ce65098b350b4a224c40d855b1671284e2e885cd185e156c5094c37986e227a62acb5308b12eae5d588d2962b131458a4c5384be173a628cb5307ed313e08588d315460a8c22f8b53178e04d41c2849c8dab002436a4bc788ee2f1a626c9ef082d0036533800c95a301245684c4b83d20b72624c2bd100130e661c819c988f0b945324c17982e227a622c2c91831310e3ec8193101505ce3f28899110e20b40b987fe9883207c3eb883f13e6202261fc88115e6209a61cc209187130f6170882898771fcc0c087d89873080c0f74c3785d6206261ac925102508560cd821498670f344b04c318bda27c24e3c7231855115622a89c6985f2d2c40b4a1385d620522a7c2c914262eca29bc5370a9d30b608484b308b51dc603087709857016402d8057170530a628388289847308c4504bd994022f62613cbf10181309628687ea984720cc44a889b0fd62a7c40e4173830205ca610c8850fc61bbc3fe4c1f8fc22a7c4094c1d84ee1c0a60dc7df153e204260cc25b04aa0a0c0524b178bde2c5a579caf31261305e4178c15926202e44dc4c138ab626e2608c7650b6e0abc4198b0d0fdd27ce0c989f2981f0abc15e87ee961f1184587893084df181c533826e981b20b406e87fe981702040134a6594ca20ca604c2e510552a865508858980f2fbc2e64c059372209a601c9b917c6173a600cb330f021b4a5ffc27304a92ff608384c308b12fee1ba84af08ad2ade43089830f8d0a5e14b8ab705252f862d48be087af208c40682e107ad2fe6404896110292fde170881697eb0b844054bf3847220624d9c3cd047226ca5f8c07d004d2fbe5f6855b102e1dd44164bed90561dd440a4beb84921fea5f4c86710ae200c49b87cc8b7716ec2db85a9157d2f9e0c3825497cb204c283881697c70bac4034be1856a0a5a5efc41300fa14da083c10700ad2f762098bdb8192009a5ecc45717b21172572c9eb15c92f660ab810c97af0b944144bd594020ce41c7845697a711d41e54bd185f60be45c1c9d100122e0a37fc6ff00b52f3e105820503dd2df65338b7d06ea14ea51bc4c50ae228da5e6c4c1081d195e32b880297971b2c3e74bc9843a20ca5e3c47b00952f1610985dc978708744134bb5855a2ed25e0c5dd13a7084c183815513a52efe0418056977b224c44e85170fd12eee498882897730c0c3b44bb7871e0ce25dac8311036224c44c83350fd12ece164825a975f13145d74bb1902e1f944b587fe975f12c43b44bad842607140e54bab80120ea43914ba9882e103c214874287af20341eb87da974f20bc400823305251c2e4318b870811003e007870a957708cc55d4ba580c20c1a5d1c41d0a6d2e8620c8b9c973f12fc0048536973b104420780c90055054e0938152821b01fc0864b9b857a1fea5ccc7650b5a20c25cbca830b9d2e562ad887a97270874418410d824a043230cc2330c312e4642983cd10c52d265a487de971f208c1e68820971b0a0412a4b8b9116224c28687e897131fac446850d11292e1e447834510812e1628387fa9707007435e4b2585922c925c0c20f061d2dfe449846510dd0b4616885550b852df62b4856b14cd29a64bf83e3079e216a30ac3c30c2903ce0798a6882db15bc0b64b7b88362c7a5bcc19b04e1028e1fa875101451b4e00486d296ef032420b41e78b0e15fc0f3822a96eb04b403446e780121b9a54dc9310526118454d41e3837606e40f1822c96e709cc52744d189a2) (ReplayFast.packedGroup 6 0xa56285884482f305141aa869d052a30942d486150e622214443879f109e0abc4468ce117ae305457c89b908c211bc23685410df22fec314867b17fa2bc422c865f03e203c40bc469d884210440e085ef11c118561aa8145084210441fd829508821a74447853f05ea1bac47d86790c2a17bc39580c90d891cae44a8c09111e1e8c3b785a91672315c179894b18e91a761aa81450842104405482950d3a17bc6438bd30a0e226c39c87730f4e205c5fb872b0f92232c3ff8a058506167a465c23919fd1cae3d387730e7231043ff88ff0a1a1f9234ec3550c2a05121aac295028a1a745028885110e217c1aa84370a2220f21aac3cd110a20a414a85a9028a0d542f7888d19c22f5c2e786fb0e562f4c409472b847218921aac829055e0a5444385a9110a05142d188cb04ba24f457b872b0ff62c5c11986cb05be199c1aa48cb905216a44098c1f047230f414282810f8a1fec465867306a9281614a8a05184b30a44154a05852a2814612888f0a3a20fa612ca05052a2a32502c295028a10dc5028c25111e087c29f82f50de6187421b88150dd2254c3f14c25940a051421b821f140a051421b829512a616a466a4a05828a10dc2d4869d052a281439a876f0f46223c43087c70a7e0abc2da86f10cce19cc4ba8815184a17bc44a8c091882259c3fe4c41855e08cc56d4c258b46256c13d8c2092eb08e44ba4a05828a10dc14a8a050b3217bc5e9c59f15ef09ec13b8c24940b0a546428145086e16a434e82950b3217bc50288ff19a928161e685a915ca189437882f50a7e226c3e488170eda1ffa34ec2950ceb23e44284295828a17e414a86158842166214ac1451a0a0a5413d827d0c2a20a43ea85250ce91856682829504ee0abc12e81451a061854398876b0f3e1cac3fd8233035222345eb8ada8c2b05142fc85991a0a0a5413d8145086e1b0a14ac1451a0a340c14a8829171e201c30a843b050a03943ea8525103d1856411882b0f72185433ac81f086e2c1a30ac331068a14644b787d50d4a0a0448089370fdd0a560a28d051a06185440a886105c208e41e6867511961f1c1418285052a06a444a46758b522ad230ac1451a0a340c30a87310ed61e7c40982e1047219d414182850ff61f844f98673023606a4446467590be0f3434e87c50162232c33a862b080a0d14583883c8d3b10dc21d8a05107918560a28d0515ee185434e828501ca333441b469d960e142c41b46158b52340c1e6869d05060a1457286a90ce203942858c4081cb17e41e1861509da03945e983688d3b16a44ed8b070d3a341a583c5f9078613d4276812f178e01a402f8b070a9a162257bc1451a0a340c57b850b12892bde21b85a90876341c0d4869d95ee0b946848ae505021a72684c3cd0d5219c4465850b1011340e2fc8599086e340a57bcaa1108e21a43e7881d068a2bda683c50b0f7534160a285f90b35340e428884f16b7142c41a412b83a204ac149414590f205145ad4c4d84722ad44f94c1d884a00340aa8159189a117a0a2c1a902892a4e54986fa96b7322443d48f9990e213a0a2c14511f221ec440872d0ece1e6c426882711060b941578b5b0ff231ec10e8adb050a1f0a5adc88304ee0a0440887df13e619c45ad845891f30514440872d0ece1e6c426882711060abc17288f9183a1fe463d8adb0f86297c2148811082202a467fc11b0ce625ca56dc08f126b2b6c08d48f990f6220c43c88811412209c426879b0ece1cb442e83cd11f21fe463d8a630c4a1be43788c0500861e0445987a118c2158c254893491f3051444188f919fe167a47cc84d10ba0f344408a09104e1f0c68088f91021340611c86a90ce21cfa67fc87910f610f4655c50b1075319e1e68c3f8f02298c37c4c1d8b3e10a42128ba911f31164052825904ae30740c38caa814b01fc09280a4828b2b4447c8461088221ec44087670f3621344138883141230fc63382af05ca30541cf86f10dd6158c34d8679028a31ec11c881104ee0e5a0a2c2930c4a05141e684aa99fb10a44a943978b1e0e5c12b4cfb87fe21124d9c9b30f9932de1988cb699f314643f04cc9999220ea67bc85d0d3e1f0a297c5e713ba1704297845a92b30cd411088130302256267ac7fb0a3e1f4265bca8507c50e1e2fa84790d12170432a8387196d33ce2fa86b699e320a4677c50d0fa933b643c850d0fbd33ae2f982d1082a154a674c22112b1339e2f085dd14520c142b8876896b703c45ad4bb5976a20c25d4c45908ae27bc5d44ce588ae2dde4f7841716ee009a612cce718523394612888c99cf303444d4ce58a0e03743fd4ce3841e067a670c8870ab622322bac05f0ae932d665a87cc99bf0e4c2ab4c1f983e20a266ec475085a0fba2bccc59013a15e45a94cdb97e21c0a502c3450f8a02c45024cd58a0e335266cc0090d79335e668862499ab1f9440b8cb90ce227ca614cc291059334e6448878852b1ff43d1876f0e6a20ac60482951841334611c8810999f189408d4ccd8a4a1f6a535c43b14d52bde11c8af6999718ac313460b8876182a664c5190fbd331e6638410984f09dc6138c1c998f103c4f78b44998b211428c87e8998720d428c87d8968b115c5a2845e998319f41494cbf952621925d2c05f1749183e18185e483e7049c025413b862a0c5c0f9813b0c1d2ffe20a85bf030e2ffa65ec1ed04b5))) (q (ReplayFast.packedGroup 6 0x24642b385df05be0c1c10285810a7a093443387410f5e1dec3f4881b0f9a08e40c980b10eba28ea126c2f50de2093433983cd07ad09362d48cd70de108be5b98c26828b04ac0a2822f096220bc42a8865079a127c61f889e845f04ac43f416d8ade17a40b641f18ba205be4788c32825705140b784b1093e04ac42888611056319c44a412b828a05bc25884af0966127c0958823171e2ccc4198821048611040f884790bea17042e281ed05aa04b4117881f0a921444416422f8bea0f4461441f183e21e4438d8753106206bc117881f068a30cc5b686b70d4a1a9c11a823712021bec19785d105de184c45686950c0a0dbc1938322845f30a421b8831035e090c2fc83fd0a7a168c4fa86f10c4a2b9413d8cf0825705140b784b1095e127c09585f508f217042e281ed055608cc12189fb05aa04b409883f90ba6050411784f708761a7412685ad108e2af45e5469d846621a443187bf0ab61b2c49485a08ba7216442985ad05ca156c2eb86fb0dfa19cc30e8ac90fb2174c28888348ba71a7438b894a87f317d41fc43d3879a189c354862b0df230cc45343d1886e2a92095c14502de12c425784b3093e04aa126c233079a262c1a28b8714de211a095c233088204ac460879710d21c943af88670b5a2bcc17282ad08da11bc3c086fb0df2199c312892b0cf60f4c1e883e103a20a44126861102ea174a460c3cd04662a4c2d486270d161aa431586eb0df230cc17a8c010a7a229c1fe8c3f113614fc44643fd8bf20f0c1fe48a78f02211a3e9c6cb0f891c861138580825708cc3ca872110b2215c15685ad15e60b9457a878106fe1be4495867b02551b4653a88828933161c460858082df05bc43d447388e61f3a242c71704390a562f6856f0bbd05be4138295109a05bc441887d0ab612120b7c145052a229c26284c7093205bc44085e714c10cd600486d082df0ab444085e710fa05bc3e983350fbd1f4e11986d90fa62ba44ac4499828a229c26384c5109a127c440885d0bce1264514876889331f0c156849910210a564138145114e0a5451a4a9390ce319c4504a358486220410e85f315250a560a288a7109a2adc48c8295146a2b6e3618878852b0a544454ab7956e22020b6cb5502d92af633186a318652ade2f682ad04661afc2308cf68ddf0ab411986cb0dde1eca54cc1e50b092a4e38b835e946b17cc0b74919887a276a453c8271232213445385a904661a2c43e88790dd622d248cc827093e08cc2d48919109a21741e686250df61e044414919898a131c42685ed0ace177c45385a904661a2c37587691166081429e8580914f0f3442e414581c2222451a891901c220bc43288551122229c23c82ad04660f342fb81450a161a2c421866307861b2c27684390f9524660708855105e22742d4823310ca0f3434586eb123222d4444491981c220bc15685a910aa21941e682330d161bac2da893106fe1e8431286fb146a224444b8919055a16a41e682330d161bac2da893106fe1e8433187ab0e7a044c0eb89e0923316a43bb87ab0e7a15143118919113e26e43c0856309521adc4564a6f8ab629ba51ac0e110fd01561e7805494370af456d4959855a2562503c5ad1a0103be2d580ee8e5708c4395455389862e7a038c23700e10e1e035838685a317dc16884e10aa5015600880548d93042c585406780ce1b224b9c42d12811ade1a48a06884f11e421340038486000a2a7c0490a9d0bde11982f68c3308c44b9407187a601c2241c23317c110562d48618870f07b455e436187860d821c0c28f188d099e23f83ee835f172c5cc406b83da01aa0a2c5ad135e227a072c06500ce0c6a070c0e509060e1c0a280e10d6e06bc663859704ce2ea420a85bf10f62f9c67642678d6e309c5ff8ce4835f1094208859f168a1c441c082d906d103860728483070e209c0728483070e21ec24180e5070e05140708cc7085206bc43e855b109a1fe463d87c3055a26e449486ca835f099c0728483070e220a070c387084a10442cf8599168a0e0416c8a99006203841438743036206bc22c84150b7e16f429c81ee870f17d423c83870d1217044fd83f1024e04b42cc845b09e610dc1ba822e828b120c0a289d390f62a3443c41459436053c50d89d3090621f451a8827028a21ea51ac0e50d6e09dc6138bff08b2115c05283730caa095a0a2c85d0ab6051250dc9d3090621ec43e88270ab621343fc84858b5a08cc24249d384ce220a4bbcab71029252e42487bd12ea202a466c86910661f3c550881d04722ad44ba414593721bec3398144919710945ce448593722a4c42e448384ce03942f98ceb0d7e11e41af871717850d7e2f986bf08f2109c1af843d0b310d7e2f986bf0a92170c20a8ceb08f2109c0f285810ad616240f4859b0b320a1c1af819f036d109e2418485082a109c2e181e50a5f162451c83c484cf03944ee85e70bc2084c465830519ce15c423c86890012099c29748cb81ca179c4ee89d30bc11e8e50d884887b317742f08b150ade30721bdc3d912ed00fe5f4837b007d1cae04788cc8d3b10f451a461588762bfa2a0c43711fd05e621d821e82df0a142cd414f887a281209bc137029e05ba0a2c81112ea1f0a072c14502f20394210888b112623ac1aa40e582f2224c445814501ca0d56283889881cb222c44982950bf210dc2d180e5160d) (q (ReplayFast.packedGroup 6 0x14ea1b1c5a510221f7c3c787f8833f326420840e3910600b446380e3084a23fc67e836313da17cc3b840e3910600b43ce842711fe0a0467e8033033e1e8c25f84c308160c8c36289d10216020c0e480e28f47036c02d805900ae0032213c79d118e109c0168cfd0ee1109e2f984268f3b0d8c016458d881e10444f7858c8ee3213439687670f36220440887c30ff20bac1e3c23114350d961b3836507120f1a393c2eb04c51c8e413884d0f862c6c3fc471597de27f45f185d48c0f242c4ae893283c7181c0f14641898612fc13d8b630816180e4b8826c87a30be452740c982160f4406482f901060a8c09880a68b1b1d0c22f4473881e27bc22b443f8b6216944cf8b388853081c0dd43d383da0b721e8c0c304fa03021d1c5bf16be0dcc391436384f600a43a7810b01920bec496835d92ba09b2014c027005209b212cc42914be030c25f834d0825094e4c985ce847b2b542db422f950a180a0eac69b12c900b6016885c835b1a6c31283e3047a08ec59041ab8bda25ea071c253054d02ee676887a805b164c0a288c707a20f4c2c98145119e036c3b888c70b2605141e98ceb005a309c46780bb16ae036c085830f00122eac55182a3074601ac11585828177036c24f810b017628b40ae8ac305561154042872308c211cc42640db8216273c4a8845e805b0f4c4638593028a31cc467810b005a1dc40e4845f06e62c92016c593028a0f4c4638ceb0356233c08582810b3e00b45ab830f00122eac6348c4f054611841e5806b076a127c4c682ab0b06213406d819f04b2038c042847281b7094c0d6808306c602a41e68a950d4a036c13785a5112a22341ff884681b7224c67d888a805b164c0a283d3118e33ac0d588cf02160a042cf8c7300be02ec0ea8959087e2e340cf8715010a0efc1ae82ab005a152c1b9879d08be118424f847310b2202c3d187bd05d6163432080da8357164c0a288cf03560be411741ab93122d5c140800917560dd40d58b8d04b201ac5f8853b053224ca0d5c9890012042c1ba845f07462d5c140898b0e4e095c2988bf10b0606ac476498b93120024085837508be0e8c5d58b5704a601ac0418b7d0b060a640d588f493130bec062893291df0f344774473879a25e434b869b0d461bc444084730b4a16da0eac10b00be02ec4ac82530e4e28b40ea49598216020c52086c88177025405d808292a30dcc16441d582160754627845f05320dcc59640e3812a038c041494b8e3a046434a89d09253181c53389df0db11c1e143859a884f109c38348f9898e0c042f048cd84621892460c80b18862542453c5e70ef7325c3aecc910b811d163fe873795fa1fea1e9c3d3118d1c9634a8cd90e3b01640858a8e8d2b131c659443d887a254a2f4c4c502320dd42b888b708be2b4466f829f0a750f4e2c9814507a615562f985550e0d0f4e3fc888110ba0f4c4418695109a21e41e685a500c2017c2c981450e5a1d9c3cd85d3102217a42308bab00b51a563fc83d30d2a1dc426a815b02ba2204441885d109a0f3439687670f36174c408869d84d6290c13846958ff2220442e884d07a6220c43c8593028a0f342d2872d0ece1e6c2e988110bd2118463245e9879a2554378869b12ca1f0c13e8a15119220ea2e9c5a504620bac66743d38b2605141e8cc310bda2c540d48397898e1da2107c5a5157222ca101c2030fde0384257882b105230a4107836f8a16207a107c5f9086e0f0c2d187110e31080e101820f06de33cc449436f90a2221407084b1112a16b443083cd096612bc4e8849f15ea14f429f888f0bf215ac3908c2706dd083e1018cf301c212c425784b3093e083c434886710be1b9c57a8781190a14f437d85f90ce615ac3908c270fb627cc406420f81c212c410783278b5216b4450420f87a20f3407084b1095e12cc24f83d3064e174c3c086fb0d4e09dc5c18397041e2b3c47645d381c212c41fcc88d0a0e226a193c32707f206e41fec50710250fe6450888d103a0abc29f823915de16d21e9c3d101c212c425784b3093e17e449e838107a60f342e881b90df61b6440d86a715ea30cc29e83fd10110f4e2fc860b11990f4667980e1096612bc37084b110b2127c42b88f915ea17e42b5853d0e420ff466142038fea0384258880505ca16b43f983cd096612bc3c587fd093e1fec101880308f217d42e0868913f607b4025812d07a6175c28586fb0fe218941e88ae50ffe1c5c67a43d3900a1afc4d6420395ea141c29e87ff18f20ff437d87f10d4e30ca0dcc5ad047229720a2c14510fd067e0de81b90406067a1cbcb7319b609aa1b7c82b102a29b45f6414f8d360f920a2c87b104e05140a7884c865f1d144314327913616b45098cb90df1053e0a78cd2852b186c4c1426f920224ac3548989072d064e2ec8a4f04dd053e070849f0326053c67585f3100a1fd42d68c79079a087437d871715ca18920a7c77113f2127c3fc814f1266056c53383a30762220449988f504ee217414a83239076142c43c4295879a02a42cf843d08061cdc352892b033a0bd40d5871c829f127c14a814f110216a442e8cd107a50a5614a8867114226cc40d42958b521f0c42e83cd102208e466589828327038426284c70bda064c675878b195e0a520c9c5ed01c2131c262849f0ff225ec0c9824d14ce181c476424d86060a520c9ccc90bda) (ReplayFast.packedGroup 6 0x1554637810b017e1b2411882df191a098c155867112ae033e34486408193003401f84ad01c207044f7845f021630aa01fc00d0b2604ac00680fd086e23ac01f80cf019200343ae80ed01a60b242ab8045192607c2076cc2b0216036c25784b317060c64105842719190326064803f001a040c16480d388ee0dcc4e340cf8192309c01f40c9807e00342a080fc807f003407e80c9076e00fc06982df0eba155433a81e117120cbc2d283cd019e0e544d688b304622bba067c1e70a7e1e9c3b987390ba61ffa01fc3b701920b7c07e800d0882033c01f80ed06762e6c15e8afb0ffd078644988990a261fa2076c85910d2207440287cf057a1caa01fc8670e8222843d7881b10061f340f0892105760ae43388901007e32d2069c437005e0a14076830f00c2034a1dbc0c9001a03f417d82f9077a033c1db43bd801a032417c82fb14d617d41dbcb83095e181a1cac5a50b9e1be44958a1d057a0e3667a87fe841b08c452d40c98192076e1fc8894819308340ed81c9019231ac19dc32f0aaa19d432082eb0e561d12112cb850ff908360ed805d00c2032407e800d041a19d40698b89065e0f34112849f071908962aa8b8b05d62ce45d882250a7e141c10882bd0ff90896398876b0f3e174c3fd40d3886e00bc30a82850e3213ac069420d8eba00320f0c2eb0ee1076e006875d03c22e0c2578c4f1855032600680fd03b60322067c4370bea11e42e282cf16be0ef40a840c9841a1d740648b83095e313c067869c841b10dc5b1827d033a09a2101c3b709dd032625980c883c312cc65840fd801a164c07e812a83771b0c0dd883c82070a8c15081030216052c60c41bb99f2221207ec0fd040615ac07e820303760784102800d0bf20832108c5a50ba202e450e41e181fa076e0e482a9021601620ddc0fd040600340dd85f90d1a13942cc41bb8bf2161c1128bc703c103f607e800d03b606ea0f8c1eb1889079e42f87310ed61e7c3fd83cd0ba50786279843b09d9076e25784b318c6336428689d08377080c00685f903b624f40dd830f06762c7402b8395178e0b2464941bb801a080c2fc81db01fa1c340dd81e1196215a42f441e1944231a20edc0fd040600342fc81db0e0e080c006870d01fa17e406485e9077615a40f341db840600342fc879c837708ac0ed81e5054103f6101800d0e1a17e438b8615006603f424f84af096607c411381e10502168c0dd84df0422161a0f0c203001a1c342fc87170c2a03f424f84af096607c4113803303c20c64106c58709be16620f0c2270e1a17e42cc84df03c2161a0f8c6d70dce0cd437089d10da61b6417585a503e103f600682030bf2185401987170e1a03f402e8227041a0a040dd8b81071b313c02c420d840603f4113805d001a17e430a80330e2e083418c8b810e4206dc0f58c70841b080c07e800d0bf21854019870d041a040c26e800d0bf215ac390420d841a11645e3806b11b5083611385f90e42078602e8061041a25f415482a1036e040c62540fd801a080c2fc897b001a080c2fc86150e2e1c3407e830f071a0eec279847b178e08a451c81e107a60a8207ec00d04061e2c2a680fc8f17003410185f90b321e2c11480fc8f17003408485f90b12139422c477190ce215c401872b0f9913ce279812308b11a3646980588bd30cd44e8851918c50e3636b86e70dc21b4c36c868d0eda1e2a101c00d0b260e34095c12b04050e36006838d096612bc24f877108c2114c23c8bc7170617a43d188a7087e0aac64648a797a22a8a3cec43b0b311dc61c6849f0ee200343ae86750bd21e8c3ce832f079a155459c86fb0d4e260c3208847850610ec2cf47a3912a211c288889a8f3b155433a8b39065e169437d83cd119a29f23c7c27b122e25741354771801a0e342578bd108aa271a3aec5f50ef51c462d28c528d1308c436546418f8e1f2428387c4871b003401686410aaa17a4615810b189e234c16f8461139e036c155838d010a020c05486890d8b2254423850b11191a262d285b70de219cc4b68a7c8c83003401686079856042c627845f06ea2f42073c0e7062d17a64498a8d11150e3633a838d0de21a6c53e899907b115565f2881487b308c411e438d8b6e169459a8b291119032617d8cb0805b17d423c86890eba0b3c5af838d11ba13cc2768c2d087601a2006c02d01921304070800d084a2f34208834b11c2179c34a871d14cd003601680c9098200342f683d90b31003601680c90982038445385e9005a032426080e1114e1a5438e800c86c71cc43b5879f11850d760158027082d0946061827d06ba0ac2071c227033606ea064c0c901c2127c46380e319d609441b1888310f606bc3bc86fb0aa719cc206c827102227cc3ef440b90621fa44f9881a86c7038c01688ff084a0c8e191887a86bf224c285888a84a3038c01680c901c212fc2618c2711fe102c30340e3805a0324070849f01c609441af8cfd17262f2410e876516061f54403896b0ef10d7e3b8888284a3038c1af88c681c700b406480e10c822f0c064c6c5005a10942cf80c901c61c441418a250696067e015810b01b6130c20680090106094464640e3805a1b1421288c70b3e032407182870aaa067c24f8b8906c62e2a064c02d0d8a10942cf80e304ee00b421288cb0a6e03242a942078b1215fc103822a8d8b038c56d442792a2))))) (q (q (q (ReplayFast.packedGroup 6 0xd5e03b89af115105ce03b845302e60c04040876882e705cc03b83498bca26ac2f0417382e615c40408ca100ee02042f0876900ae31741d18c9282e701dc0b980810bba1da41ba88b718ba16f4181c1c70a7505ce18085e4821b043444b88870a422102086c173021a210a0a2c8430662222209dcc9b1099020600e802d10fe165436e892b00ee1c7409d85730606051442e8a0f10f60814030882706920bd429e8bad0b06016455383570102275c22c43498a12222a181c0770ae604ec4f14177855e2a6a0b9c51b02e5051600e83fb02ee1c740a24177803a04ec03b871d109a22a42b7860f02db22045048827102208e4348413b80ee22a42b788b0816b15cc3074077898e13143b48077003a00b203bc4c110ba0074260871d028a165400e849f09821c740a2816d088201dc279887b0db61a8c54a80a90a2e0c0c3ef407780ee2174413887b080e008c1a483470b2a1b7436d8901117624fc3cd80b480ef212442b882110160abc2d48bf50b2a08e43d486dd0db61b94495867b11761a8c30e81d105220a4c525817700ee04ea05ac0b5102105b60b688a8880f101c2ca44f3803a2132203c6db0d462b3442e43eb909a25e442e401d880e0fac00e84b10be21c0200ec01d10fe13ae43c84df8a1221ea26cc02f036d037e13c802f01c500a606f8028842b089c10a44d1805e1c62214c05f06ea2b62145c28b03690c0e1818b78884f2b943fc88270a5a2202203c01d06f6210c44883f98a1622221f5c01d11510f2628489d086f709a441f852111090d961bd86a886a3163c149431b842e0c6a16bc229030e06f2134c5090a2a20f2133c229037a07ac2c141738a4e20f2086c51d111100a64458b9b17d50076086801d0982232c1fc401d821a00742f685e70bde00a42188b6504ce309c134803105ae22e408c837508c20b7c0b98365098a117c078835086cb1fa444588311456200a1a8c225057a16ec3758679082a209a16bc35106c909a601481e38862167a0c9c16904e100a6014801d0bce17bc4404029821a00742f6802904f61c12014c429021a00742f382670bda17bc2cf8029093e17640c98c2703c628041f5845d02d203020f1c2d70316078c0608269015201f41fb846116a630e429e8ab30de2209c35386671842284420383450cca20f2014c01d0bda04342f38267085217bc5ea8029184e1ae402483c9069e28dc0f180c1168a0314299860f14cd078e00586b30d7a1b3c3a486b0805304345ea81e30af200a20f1c10d003a17b421480330bde1ae402483c9069e28dc0f184271596015a0f1c3050606078a214c10d043f10d410f426784ba0bf438e811904cd064e26284c703250f6615e83d8821b0fe4218810d003a17b42f385ef0e3a1a542688009085200ac1b244d1898a114e1ba86fe8853002401243f9803a17b42f789d284cf1a54494410d821a10d42cf8285003a17b42f383070bde195c1fc8bb4821b099c00e85ed0bce17bc08688e50e861164230888111ca02a44088827141208e417089cb157d043600e85e70bde220400e85ed0bde0432213c5e50232078c4be842884cf00742f685e70bde099c1fc8307086a200c4a98bb487f310d443d887d104e254c60d4397812e0fd2183c4351409099e00e85ef0bce17b42608881021b126442e8811104e28243e18975055e1bb433840e1886223fa00ec0e1003a1c5c0868bc10bc1043626284c70962043407083950efa12c412c88810bb6131c18389a114822e944ae820b040a0e5c2588267084e114c1fc849990f214fc43e43f980660e5c07081b7147e012419c83f7010a0fe464f445388a60fb40418058884f1df437b853b0a7a2a2c1f783f508c202144408ab307f32b943788667077b27143fc439792f60382086c5df0ae61da2070c0e104ba28a408688f905fa0464494410d81c228a40868b170bc204641cb410d94520c1408685dd0ae200242998ad8821b0c145d740e1821a007638e877b11f2099c07081191296002400e872481c31c7447c80e1175e177215dc42d0b3104360868707057310d42cc410d8efa099c08685e10bbe046426385730dae27440048c6316661b6454f800a821b09642cc82b90bba15cc5ea830715c204340aa83ed177d0ae626385db060e082c15c82bb076f2804545853a8577316402c42b996a611441f6853b03d632f2133cb1516c2159c0d484c70962099c653849884cf06a42638b61162a099c61885e884cf159c2ef81a90962131c58a8bb9035212c45b085670bbe2c5464082bb04160814641853d04ce21ec15c82f50faa146440f4395886a2bfa19dc28118ed0aee46f85df098e0c1a15cc5530de1099e662889284c730844154007800e099a12cc4310b3107c6268870283cf19cc4b641e18b4a267c2e6412b85d6206a081c5b70a7e2e6a07ec4d9130d03b60238a3c81bf1fec1188812805b00b400685ef0036037a070c57106020bfc5c140df801a00b425880e10bde177458b857106020bfc19a80db99b2142c4e8403f807e299c3c740d38bf2185201fc27b07a100b6006803f095a0384069802d01b630aa069c4ad084210440e085f9168e1674069858d01be13d41dd834c81a712b40e08b4713de117c2fc842104b20d3409183bb09e9032626e853a805b003401f84ad01c200b42108411038219d43a280c9069602a43038c2b17e2) (q (ReplayFast.packedGroup 6 0x141c41f414f805a125402287f908a600b4230884d10d60f3c67e87c3011e053c0168495044617cc2f384530a2e220c43e886b14e60fec4a28b6310220bac5ca85ce8a2f00b424a82230be621e428e887c88a700b424a82230bce17cc02284610a2e1fe44268a4d10ba1f0c4b2869711f6114a358c2a7054205541874517805a0ff424a82230bce10f428b802d092a088c2f9887c8a2f293443d885d10d629cc368422384461c5c4084223909a145c23086b104462c0443d885d10760ffc43c46b1909a00b424a804508c21ac44f6886b14e61fe441d83cf046232dc43c46b1909a145c0168495008a11841fe869f8ff2231442e469586020bfc1b646918e9e015a28bc84d093e145c2ee85e104260c042b8836c8a2f220c0168495149a27b4022846110d60f3c2d587f90e2e20441188a850a2d1a36118868a8ccb1204016409b8136015a32ec2311329195e46980568cab17c458c463d982e22720a6c14d09dd0286050848b07e5175627082d280b705744f3405987aa175202bc05700b601641b6463b88ca29a2317c5ad0b5e21a400e885a8c2b20ac40a89750f8d183e44e81e1113d136643c851f0fbd0a2e26c828a8c0f208c11c880c8bff09d415845e9887200bc55645db808223c400c45d5894223dc02045bd871e04d424d45bb8cfe1baa265c4cb09920db22c6c4a1146107fe2e681ff0ba1161649d836c8af305042fa848f055600ac4f586cb0cd6241c33188bb011e15e440f880912ea25144a0457987ba17d419889c308c20f9c28e86bf164e2e42247c5c5091e18f21ddc243055a091c1dd86ef1875155e56f87dc87771f4c42741df8a7616141dd837683231afc27085490b86077c23c856711b2064429d848d06ed154e030830e89631044212834c808b01142fa85f319a612c2165c5d5059617422a0c27704ad12c602285f510f510361bb853a859716ac2ad8870826707ac0c440458596171431e8045026606921e4c10f191a0c3c151414f829e1bea1b6ccd900120f2436a43358b5e2daa015c02b0819036e1ea84a1089e0db4200402b873612c2004c009170500961ea85ab094226da004c0090056009406d8334828b08c40a2452d8462332a27ac3cf0d150aee2fc82ba866b0cd43b48437155913b62fb84890d7d101e1758231080d09161fa838f13d106be05f802a80ab16ac02a85cc80430084523412f8ef21c545288ceb035d047638c805f149213b427a812f00d1024e3cc801d0f6101d649589010b4e0f3c0d385b307c6076408e837d0c1a18ec03a8093048a1aa203ac0750d51149e1c783f28a3710b454e4519808a126a125c24b0d4907c640887c312ea209a03ec70300fa07c228bc13b07c513ce42e83cd10991356550801d07f9133e1e68a0687fb0ff41ae8848870329941c08be2898f03a41f388450662222a249c3c1040d109e175880e87fb0d7450643bd80c208aa184c3ad069a017c5a041018462040212ccaa3148a0a8a0f3c92505d6079c37d417382e6127c47280a90612304423089e9010a145449382588613145c37841738b4a1074184808507e611840b94309835e1de437d8667084d096657283bc82af1a0c47d86870ce61de453f8726818f13545a040a3883a167c13d88ff19fa09642fa85e7098e031c1cc83f5014613a40428a8900fa239424f8c7f061104061568a970bc5031e67e841d11fe167c13d8259098e031c267865d0696179c47285f50202134c0ab830b066e2efc04283fd16be0a8a1fec8e5093e0c22080c49f099e0cdc2fa85e7083a18bc261808515120404184c883184a21ec39b87150df6199c5728a7882032d7c62f80cd991a0c3a063c41d0b3e09ec47f8cfd018e18bc23f8ac702b62d02063ccfd083a23fc2cf827b04b2131c063849317e227a2063c4cf066e03345b48aab16f61d0c2f3804b174626ec0638009020216fc646830882032dec05485e70bea26ec06380090b7a2a8c44181c50ab20ff433986fb02010ff657284f30e4e0ff440a40cd8152179c2fa841d093e056c5a080cd09a60fcc03085bf061e270444187150df6145e3398514899f107426745158ff22cbc40844f3985e1ffc4b68816820326e408043ad883a0eb212cc41d04b216741ca828104f6133e26283ad083a133c26ac05f02b60d345b444cf96820fcc2488338898f17cc4d044c587ea028c03e83ad875a23921cbc435072d13062e185c50aa213a2258c5c50aa2138224ec66710b21a24047881d049e220c24e87eb0302223224ec43716c5114e43e887b10d629cc4d1888288532954440440d8b86170416684e0880f0af449a43ab82b60e8e267801d09a90d761e783cd10b5021e11b808686af10b444143498bea170c2e081a3891a19520bec17d07cd05ce3bc80b9182105b615e82eb161a046c37986670ce6187412381a31621058e15e84650d3d0516175873f023319cc08d41018912209a03bc14510a9007600e802d020201dc25885dd0ace22a2080c16300ed020617a853f110901de00e802d023201dc040835702e60eac0808a0e8103046403b808102da0d5c1a48159003a055422c845f06e612740998bbe8397103443d416d80120d7208cc87f02e601dc1ab816d0ae20464080c5dd0bfe0dd42b8801d085222e422f8ad1020213740e5416d80ee02041d1801d06ae05cc42e816d10990e8e1ab8c9d0691) (ReplayFast.packedGroup 6 0x119465b894682fb17bc0be425f8bde05f4210839700e2172c21684d5086e10ec12f883d110a204c3e283450c3625ba12fc421072e01c42e5842d09aa10dc21d801d04be0b5430a8901066a0b4c405880f10360cc431d42d3884210b421d843704be172c26a85d505a50cd641c8335101118562e584d50d4a0b4e0d4849f0805097e2108397085a10dc21d85ef003a1b5c41f88510f8e0cc412f86710c29097e428890114d224dc230825f05a61ff236bc4371519175635586770d4a0e5c03885cb084210b426a843b003a08e435485af12ea1f022c4c5d50bc106c61e184370b12168c08ec1b1023901d623280748cbb00bc21c8095017a03aa2ddc4b516f5032e25c80ca81cf0bbc07343c18e5e16da023c04707820e3c0a845b3812e03aa261c231125e1a2225fc5f113e2067c2ee436f898612fc1b641478952051a1b0c2eb02350c9e25282ef0ba10c1615e81a684bb023c2dd422f8876250200dc5f9003505f6182832682e72f6c1d6412f8bda1c5a062ca9d19ba11d45ec407180e203142168826818b30942cc85f9104d02ae20e82d511fe243c0b94071904e01c4403882b10520dbc21b882916c633ba038c82b005a2094062883314a21b5c41488210f7209741e7871b0f221d4c0388c2905aa20c423283610b661e8463085430c22188c0d686fb0d8e04bc60184a5122501c612e83cf0f221d4c3f78ae5045e023c312868b0b22119423386fb0d2e198c418865d05aa05f460380ab088601c2117c7ef15ca08ba36cc27d14291b5e41586d719e103160628827086e2792062c0c510511b5e413882b01a630a22f5c5eb0d1b20c40b7801d0e9917ae36b88330bd61a3236bca510dae20bc2fa877d00591b5e36b88288d1b00743a688310d1a20a459887ef0dae20bc3ce87b912e615e441046d78a1220aa1cfc39f03ea18b21b0c82108ca0f3c378869b0d4e0f8c1928331103e1b5c4138b4706c2240c41146d7904e2d1c21b882313b6128441946d588de1b4e046898e8da3021404146c38b2a1b74495846d0f0a0df44ec46bd85de280a03ac90100ea03a2346c5eb060a28a40cf85e08d03108c53d45ff8bce177a0bbc5a902ed16164da868c82af09740ab45698b96284a201c3fb0805149e63d8722813b08e45624057813a015a07fc0ff00ad04160828056812f025c02b410b8216015a03fc07f00ad01be0378056896f1ef43e081a70f9902d6030805d074602d221fc00b0f9104ae09588a0878f1ce43b987a71132226c00587ff0f92205c5a583c710a5102e45987f8880725dc5fc840312c202c43dd430594520c142c243978bde0c9c18082ff0b090c9e2f785e10bbe15cc0cf42b189422d7212fcb7f10a105e6449840b132215a20b7c3270eca20c205fc5a50ba2118412f400b8d86002c35e859880170e5c01688710da2210444780bf0d4a002c43187a50d02226a05fc901072e00b44388853113211941e780d50f4e1ce405f400b801621f42f784b7081e238448f40bf80ea0f92005c89b072e00b443888531132119415887ff0506149c005843f0556095c04ac09500ad002e3688841072e214c016887102f2223c44d816f10c6127c20880bf0015149e44786d110820e5c429802d10e2226c0bc816f10c60ac43ff889912b617f4369888f0da221041cb8853005a21c444d816f10c617fc2328af3105a0bec12884b514f505be250816f008105e615887ff185e256c0bc85fc8563226c1cb802d10e2214c44c8465079e1b443d387730e722c3437886a70ba6205c13e852705be09ac15880a910c6128438545278e721e9c44c877311360e5c429802d10e20f3c2328b0d0ba6205c37588fb0a4e194c2e888630da7127c53d45279132169c59a801d10e10e5e1cb86d1086a002c19c80970a4d0e5e1cb800a8da310f4367468193ca21f208cc1190d011b3e3f2888f0a1a221a364c2df11f60b2a260c4c1059a0e6c27485c0841b16ac10646c3887621f235ec5f510f918de08d82bd14650c464aa840708c20c422f9c5ef10f9083e175820e8bab0c041b645c3896e17720b6c23102d916ee52a874712a915be2dd844c8ad3304c44945538ae215cc1b6453793da179c229452b8466189a170c6370f65043e170810e89cb21bc1e78850897b1f741e787d889771ef41e787c085ab152416a40838106015a258c36d074615bc46f40c586de20aa013c0c5004d125e1408256891b2184250886e879314ac43642d58be617042e181350b320b5402581e50b1213942978431001a0f2216ac5f3026a012424684910716081c0a7897b05a90d262fa83490baa07b424743c98b82125c2e140998132015a0cfc4bb097a0db20c4c5690ad60db2099c05f0aa504963ac8a91101d043e11c8ab51495016e02d80610392323415082f904261d0c087825b04ae04940c48133083a01240e2802d06ed04960308413031204cc0cf804906ee0712087cc8d03920a8417c874305fe017403f8125014a0f2420e88e5095a14da02dc05b04aa095c0a582a1054e0554087836c80b709dc361814b04b6015c5f8807f05461af41b6815d0962016a35ec05f0d7a0c3a361c2a1054e1ac40aa874306da1af626489390b2e1042087c07f024a0294087841d097e309c5a1420d841a2492359c2bd0ec1145e1c783f4892b0be44d844538282220a0d1c2d30346123a111c841107a))) (q (ReplayFast.packedGroup 6 0x7c25084650656140c4778acd04961a94196805485670ec426b425f84be2242023c04707dd0ac62b382d284bf20bc3f38c4d103107de5f9882e8373227c41781b9103106160c2868c823b14f41b5853a804712d425c836c803f1dbc1588023003e1d7c3b5850b13da1d5a011c2b10ed6008c2838772804717e43b3401f823a1dfc159877704be1d8c1ea801f0046261208ec25f0ec60f5400f80230942102431586e315621d9c011825f0ec60f5400f84a108121a9c37d83fb03ee0fec2ac855b0ee617e43b5850b0a1a1d5c3a584370786034c2d1811d0b0d0ace0be876684bf097c158c7770a121daa12fc76704be1dcc283876a800f00b421685f5000d097e15d802c830b1d342d788748207017402f862f0d61039643882d510e50136026881a8127019445a818480cb040c4ec4051805a0ac2027c2bd165101364e48812807311b452b40378e8a03841114035806e00d401c804d009e014417187ab13fe01943cc802d0f3610b412f836280cb1e6c07287af009a013c01b8051006a00e44ff80650f2e0b8c3d5817d0f621284049842d086e1e543c9846507fe1e7a12fc2e311d61eaa049c2e30f560134027803700a200d401c89ff05661e1c049878d04f610542d14093812601943cb82e30f5605f43d882498162040617585da81270134027803700a200d401c89ff05c61eac15987870f061e6c06980930f4d039617187ab05aa1e9c026804f006e014401a803913fe024e283879e80cb0b8c3d582b30f0e01941b28281050a09ec3c487830f1a024c3d780a30f2a023c080825e81270acc3c382e30f560d94140878904f61e3411882850f060af407286870d0a199c49582490d9602143ca89e908c216dc586809286cb1e6c1b282e30f560134027803700a200d401c89ff082b17e41b1436585c61eac50f879a86c70d8c28387a686af17dc0c8419f8be212fc4f8856d033d0b8e3cf8051009e013401c8035006e14244ff409f813e26fc0c38b7081cb0af407242b3809a013c01b8051006a00e44ff850d06c5024e2d3809284bf1e44015879a83ef1d8c195875e83b7012c59e894e80e7220c362843700e62e2422988a103ee0af442c802d10ee069c378849d12a61f3a039c07303b507de5c486c5110610dc47f880481f7023c12f40738576220a029c71d0cf6255c49585a9056a08cc4de85b706fe23cc47382490566075c30686290c96197c0fb807300a6111407d405380a60b8c0e7870883ef16a415a82330526120c0fb81ce830b213c232886c82eb1ddc39e88ae8007000c49589bd02fa19ec0ba853d0b520ad42db8461093205f42f68b610352159c2ef82df02ba1c240df853b076e0ea41cc84b0800705d4001892b111a26f4441853f0576226a0bac185000624ac15a817510ee069c42c4175830a24ac2d8817d02e906861d4853a830b000c00e871512ae0ad4119802d1352000c1ab41758852269a001c67b125616a411982e5161a1054001818502ea00b4222884a82eb24ac0ba8233161a11844ab82b5135210b42188cab10f506164ab892b056a08cc1ee86cb034e00b44ab892b056a16c42ab886b01a612da0bac0030aee24ac586867b05ca105408b89f506fe08cc0e8871d12ae23cc089400392562c3433d82e5082a045c4fa837f0e1208cc0e8871d12ae16a415a8249002201cc31486210ca2197c323800306ca22d44f08175034206121b2c8530d9610fa0d0cb0d022e0b94121828f0342303453881cf0d06014c2af88fb01f6110c2d04003925627d4586837f0cf60b9420a81170466074438e82b50b52255c3848249002218a43288621010a11844f488e702ea000c0c2853f0ee60d944314445888a1aa238ec039006a013c0288037009a0d8c4ab892b137a13ec4734715803a1c54016471b96a6328c551874311c90c1e183803305ad1c5623a88828e17042c1534707992a1702381c13101051c0623a81090966116237fc09707e907a60f4813100951bde085845d191601b2158c5cd0562173a1e4c3c90f8a204c0e9885e8de71b3c377c6ef0fc6147c44246ef8a0e144c3f046ed8792141c246442781722caa158c2b1084d1b9e1fa836915120ee412c849505f60db226dc1a709b603a2023c04706711b8604b83f28daf015c12d463b88ca12840f04007800e00b2317c2a105f6186e17c836c8c2b00b459b424b84962b322c4c85d102221ac3fc85890f85181e02b82568bdf10744f48bb707e9175635e88f1015d16261ea82310e3d115632b810b092a117435d836d163a115226dc08509b51506210841d001a295226dc2ab0a81026604c808289ab142444a4473951209621a1c10b08b90cd62ee85df05fe132a0cfc19f0b1105e63fe87d10a1a1fea02dc3970842016c4d0833509b6121c24588e5068605e219acae306132fc41d641c18a0e147c3f1405b80b626820bcc33907e9016e210839700b6070420984b909b62b8c5ed8b4080b717d4210839702fa259c47f83350612118424381790592016a0bcc55500e20e0461181790472294c491430986122b8a015c5f500550cd6210817d066a2cda1aac88b06aa224a1a6c4b506990e5e67e8704866b12b4239847500590b4e2ee8ca9033d05f60be89e484bf0cc4484852a82fb108412f839702fa10b4424801d10b610dc41b85cb09aa0b4c43382d5065d0b4e30380710c5e) (q (ReplayFast.packedGroup 6 0x4541258878822b09bc37c40fb84922042056c09d05e202b4179855e809f04ec1f3402b83b2044a003c1f1028200ac02780fb12e617d400381a30fe1001e0be807300e20b942d6822f0bea0d2438987b50fe61fec59387f5079a17540bd800701a6128402081150df61bf434d861d091e0a14155818f84360c5207dc04f03e217d416a81a30ffd013e01581f10282063c4b9817d00e601c4156823305ca16b411785f501f61f1441e884f0fa6023c331895711f619e43428abb15921f841268007009d09361e7824d0eb6110c61a40fb80e20b84183823302fa01cc17285ad045e001c069835d01de20dc07d87be860f0b8441a884902fa01cc0038851004a034a170c17d00e60ab4119824305ca08bc2fa84210b3a0b84183827b187633a43ec43078f7a0ab4172880b11c6285c4dc42e18bea10842ce822f02fa01cc156823305ca16b417083bb0d9609ec3db8007124612ec53142e18bea10842ce822f02fa01cc156823305ca16b43358957120e1a144918ac9062e058457380d3079e0b5c13d85790f6d0b5e17087d6831f00ac03882ad046607c40a085f505aa221c21f884112e6214c1988579155e218c2928421031e1f92015c02b03e1093613d859d110a00944a34141828207c612681f106a9015635286a712021bec4bf83e5065a0152142c33308c625fa08ac6f90d1e1bec34d846707ca04542264267864e07fc241424d86be211210ec455020619945a9818909ba071c085853b092a08661ba836c83e3006c440417782fa0934142400d90f221ec00681f1149a17b4644408b811602442e9400d803a05dc006831300e201cc01689a504321fe400186710c2508660bb81f10b6200742fe802d0626127c14080e1060e2d4c62a8bd5020e32920bbc31300e200344088239003a01cc3ef887b13e619c4495867b05ca127c0bb400d862601c4006801d184e0872006c00d04f607c42d8801d0bfa01cc189807105ca127c4d28b650066038c5ea82190ff20b5c628805705b6069210cc9a5006601c400e80730b4a090c00186b90df2153411485cf037a156410c8267074214ea189c01d00e616940f885b10bfa00b4081849f18da0624024854d038e195c29d8609021611841ba87f9154625541b682df0de21254339881112da0f6405486d083e3127c46381a9149a0c4c038802d0b3210c40f84313918e127c0d48a4d00e60a3c172834b10220c4c11c8559180a1be4495867b02ed0d2e24f81a9127a1212189c8c7093e06a40398a4d06261f7c4bd87f9000619c401683950c250c4e4638811055e21ec33789f3042e19c42c0853d15d90a162f085dd060215b41e241f1820631b40c4854d038e14ec38583a1153106c60e5828503e104960178279017a16ca072c01b0375036615780b38a7e088405940d3809e1f74436850d10dd01762188bdd0696232c5ed84d300ba0bec34e404f8b26013c072886b128210dc28e8838809f21bc06c804f085205f40398875109621b4394850710e217e4069897b0f821fdc047812510b615042d1827b0625049606c804f085205f4039887510da141c43885f912f61fdc06983fb0c5e20e421b81b10b4614f413d81248c5f142c4364309861227a2063c0c713d10c4e203880e809f013c42580d981b218c42cc40d98c6a0362097c41d07321d4424d404f90d6013c3e080d301b321c4436850710dd013e02787f701b220e447f843710d50366436850b10dd013e02788750c6e1a5c35088bb0c7219b4097885b01b2203c317871681b3023c06c892106261a2231bc04f10ea259442d812f964e21aa027c08f009e0f942c5858f057a08f2027c6a10d3619b4378804f161a0af40398689025e203a027c86d009e21c231ac5f910d518c6216886a86232b4c188462f8bea21aa126c2fd0bbe0ec41268b4f02b61a72316c49f08b629321d6c6730139031e06383ac8c5310b42fc895a8c472c2426944c989922dea28cc0490a31064e17e819312bd188602b83f283872f3c0e146138f86217440880b10a290f161d1836d178a17821dec2070a5e0ef41e2461198f22012306c2c91919040e084860d08b211fc3808c55003a18442fd81c702060794035845f0a66160446346118212183422c847f18aa007455181c702060b1c38082fb02b211840398083010a22042d2881107b21fe2306c15d02b6328c560810905462a8c1b987030095182616481c70e1518160fb868a8493092443544b18962192a300c9d51109174e24c82d28b430bac058876d0bb61fda28ec51d10d90d863f185070fc105d619784a10dda21c201ac03502e9044e01a8112803f007c01a836080eb00d403a455f803e00d4575439f806a007c1cf4119803e00d408c4557806a007c31b416d803e00d40b64311803e00d41884055803e00d402a40db806a007c06d44d7803e00d445f4407803e00d42034145806a007c0a24005803e00120d6c01f035912fe00f80350ba5086e00f8035043504fe00f8035027d12ae01a801f09550fa601a801f07d112e601a801f0c6903ce00f803501e5046e01a801f0235113e00f8035089d019e00f8066896f00d450544b5806a1ad2258c01f0c11127600f86048933007c3004483803e00d44564453803e00d43184445806a007c3164415803e00d43094365806a18321b1c0350c210b8e01a862285a700d4310424b806a) (ReplayFast.packedGroup 6 0x4e23983f307ea1c6c005c38f093604a446a4003843214ea000c051085a05f40398001110a1cd4001881511d6101c44780850a7e2a74548820f0152127c472848c800700044428051085a000c5b181c10036223a001c0010e6a05f40398051048601f4069800b00e2302400186f90082218402d85f90e2e098c333811a8017014403e80d300021cd444282bd02fa01cc21685a5051e002c475827b111e016c29f88b50dda0cbc37886eb04220f5435388bd11f619fc16f82ed0b9a09ac037855d0152113c133840906421272005c0510002221412181c1111e01f42fc8a6b085a011c243848b167a0ce426e81c707ea2a2415482a705f607940c481de8003002c072800b02fa01cc028842d011201a42aa801308ea0002034c05102fa01cc00580dd00e216c4044832f085a090c0498069093e033c052822300fa0fcc1a280d304b20b7c2c682ca80d305f4028842d00e6002c06e80710112024c03481ba812701cc197810b02ea024a034c2430b62245424a8175014a0fcc04b809b04b20bec1b680690405033e0be8073057a10b412185b1093e024c24a80a507e60fbc22a809b04b20cdc16f82fb009608441b682b3038e14f40d040a588c22cf423a8b0d15461b2437540938b4a03c4085807f01a60fcc1ea84610ade2c32044c17d00e60374038842d0486016c2dd80890196232c1b68251092a2a2407e8ae2811316942aa823105d6004c491846112562c32005c17d00e60af4028842d0b4a23ac0058b63087a1554320823105d6238c2e7855b0e720514188832e8017014421688eb00162d8c2aa407d88ea337428d845517b1002e02d817d00e610b4121800108ea2a0403e894300150006039832f0b4a164c069817507aa079c00084be80270af411882eb00fa004c39c8ce90e1d01f6203808507e50196175811880a3013442880510cea006c5ad4051909e0136044804d108e014402680650b620f74044817d0c2a01cc016822301a60f3c232807d01261a9438288ff084205d41978cad080227545c3407d80a2013403280a500fa0a0438240a580a20f7401680d308ca0f3c03282230de21a6c06788870a22221203ec08902fa01cc02880650b620f7401680d3079e0134232861504de1be42aa81a70556095c04280a517e2131c34b868b047201c415182df00820cbc210807c819f232411140b190be03643ed4093809a240449584da80fb104c1a6841080a302244878089009a17e4305897b07ba0144030c27700fa0302028c0890bf21664044817d00e6019402685f912f6182c1ee802d01a6024c29e805100c215ac058858106ee0802028c08902fa013421083dd005a034c23285f90c1625ec03280730b62024c29e80b100a201c44988af30de2128433983d6816301242494051879e25ec1ee861500e60b24358814b038e2ecc11580850b02131c2ac869711f60142049c465079e2cac378869b0d4e0f8c1e483310fae143441f404d80ca02240be80730b62024c07d80d3079e119409d804d01621f12026c13b01f6034c1e780cf009a02242fc8717012601940a086f10d36199c16b81810a4a1acc3dd414181a61194044817d161a01ca09dc0cf009a02242fc871700ca1fec3f885250fa103ee1ee802c819f0194049808902fa01cc1ee85b1005a034c3208745079e1194058c08f0276131a049c04d00ca16c41ee808902fa18540398a6b0bf2002c1cb802d01a6088c1978465004a1802026c5b107ba02240be861500e601342fc8163011201342fc8065019d01360a080650b620f74044817d0c2a01cc1e3804d072e00b404986eb11f605d459c404d8b6202240be83dd078e00b403285b107ba02240be861500e6034c04983cf08ca02c4495842101f601320a0c745011217e40be807300ca16c41ee86150282058e2cc8421016200b406941418bf2033e21d8aff037502c622080b10fea1ed42d087ec816302c43df87b705d6194a058c465011e0c141ec86f103aa2032046c07101ba01ca032c5b107ba02240be8437011a006c067802d01a6119430a80730162050403286f10d361d144a980d3065e11944b28640828302240be807310c61ffc00587c912ca04ee4b18b0c816302241ee808d003610dc067802d01a61194377800b01621ffa08ac85f0a3e1f6a067c8ff0de502c6044817d00e62c34378869b0cce02c44b286b310be06043ed40b1887e1ecc28f87c4811b02245a383dd0112023401680d308ca10dc0be807301621d1458682bd0de2199c06740fb84620bac49140cf96c633f4067855481630f74044808d005a034c232817d00e61d1458686f10cce1bbc00587c9110e1f940c086b2811b10dc47f8b470de5022646383dd005a0c8c0448425011a2d8c3ef899704ee1fe413e87c301a60c1437886670d66060443c408d864602244cb808d0ff20a0405d408d8646022421289db00e62044175872d0486101c08c88d7087a2d22044c0fb110617b41ee802d14aa034c006885d0646282448c859b0f86022413b81770ff231ec0b140898f8621741ee802d01a613cc39688110d3e02c40e9829503561a943558b4912021a3c33b84e307d625fc224844d04ca0ba4044808d063e08ec25880f881f70f740168a5506461cb407d86d9142a10f440882830fbe05b43fc40fb90f621741ee802d14aa034c2798a090f8609743fc80fb04ee)))) (q (q (ReplayFast.packedGroup 6 0x14e4298809701a6024c01883f30b8e0fdc216843103e20e240068033069e169c052c3b3099a177c2f68597045a21f40d9811502f20f542968402812f07240e3810318da2d4c1b683a906850176009805d00df042c154405d80260174030c07f05510176037805d07260e1429d405d802601bc15280130096153c5b3806f007f009424d40138016004c14f8155021601fc07f806100de00fc02e83f1092204cc206403f80260a7c03f800b02aa018403780ff021600fc099817d09360dc45a6853a80df0fcc1fb8431076d00fe0058013053e042c03f80ff02aa018401f829b00de14ec5a6804b03d6096c01288c6807f137429d803f00df0ddc146838507ed00fe09983a911bd006e37d86730c25005e18082ff0011004e00b801301a60b7c005803f0a720a9c052806f03e2006c07685a702fa0ddc1d481a9012e118405a406f81a6002c4b984c100ba16fc039803100dd029601f8539054e02942608b5f0b7e0e0c1cc40a5883a00fc29c82a7002e004c00d80ed05fe132c555840e807f005c00980d305be002c01f817d06020bfc1b6805d03e2169c05285ed0bb2025c23080310b121324184409781a607c42d3817d01822fc404b88e50b11030606981f10b4e05f40498083015221f44e68224814b004c01f805d060205f4052801705be002c19a80c101060ae406840c183e2034c2d380970b1102d60188588807f02940058133003631fc274803f06da05645df809b07e22d6414c853a807f082c646839b0a75006e0058133002e004c16f8025007e02d420e830b003502d6069806f00e500fe00580970062020c28c8159007e0332012c02503e1029600b801305be002c030830b060205645df857500e6025c15d80d300df16ac2c4406b80c6034421a85170061018e20e8244802f002c02b808302b2005c0308063038e0a640d24063854e14ec5a682c880c3154c18c40178a720a9c164838507060fda009c00b003a040c187801304160a9c16483731675004e05281f10206007416f800b02660c3c18c801708b200c40098025885a0004475874480270294081801d00160e8c063841d0025005e00e8073014a07c42d2800b08c211d45a98c8d055601ac2db81c50dd6114447d85d1001a1074472840f193227bc009c013050e078a005c0610016115423a821d118d002e012801705fa002c13d826b02fa009c2a985df089617ca005c02500c2002c02ec5e70981002e005802505fa05f428c805d007e23d44998c0b00c5017617e8a7712be302c1388209033900fe09a82dc80170184012817705fa05f40188c2708e6002c4f483f7086202d419c819d01da064a018c4350dc1009601281f1000e0c8c030804505aa2d94218818b027a0b342a881c703de070c0b54025804a231c01285b100c200fc02e80ed00620cdc500838902e613341a7806f05420a8c0e48c0b0d3901be17d82f901b900c602e8061007e16c4012803100de1bfc1f7800b098a0e2c1c282fb05f213341a780dc80df16c4012803f00620174076806100de107421a84cd069e00cc06083f7151211cc24a82a705f60db429c853502f503060308435083a01241c5838507da04bc04180c104f6165c10340c1818209ac38b87ad053e15f429d412f82d2009c24a80dd83120ecc1b6405d80c200fc2d8806f004a01cc069805d025e00c43aa81b7086a00cc06e83f7093604a409a808303420a8a06ec06101362fc402580c1038e08a406e81bc836f01843aa827b0b2e14bc1de81e50a32071c153807f07ed00c603081e3086209f401886e6825f018401f85b100de009419c81e316ca10c410f803100160bec17c818906da0ee41b3858315560c0c115405d80c2009402e817280df00fc03085b1004a01cc06985ab0a7a152c26e840b0dd623ec037805d151604ba037c073001a174407f82df0a620aa201fc06104ee078c030802500ae309c2f78497099a0d3c164806f004e00fc0c4837102f70ed41d9406f926600de14d808280331bc4353801910b90096030800100de034c3fd8c270ff618a4443888500e62d9401b805b004a0cba037c17b00de06dc3fe850d0fa106de613817b80c210b4475806f0e8a0cec05ecb3d0c4101860db81f1009a01840dd87f280c302f40bd8060837707c40268001109902f613e817b017a03020dbc17b0b62001c16a887b035721f428987de834302a416f81a083470e6c1f8853101fe0a9a0d0c5db10b905ee0bd85b1000e066616a88c682f707c4026817b109a17e438b417b83e2013433a40f5846603d43128cc082ef179c383417580e220ba0b6c073113d04f627480ce8233046409e4163885618820aecb3d0856033a0a6c4150ac905162f882b081a7034c4364141842604ee0ae83b106d904762a182e282330d9432740fd8cc20662069c0d310e6142443740fb83ae044a072c86d003a223206eca8903d20a9a06cc15b0299033e1f783f3066e026c02540a588fe1bda049c093102210b447585548127202c0268007102102262d785910c4e189432286330de20a4422485b9037e047203ec19705ce0982037c001000d01a62b984ca808f05f443d400b88e60fcc00583f480370db4269841116821d0c1f983f50b7a3232009c5990bfa2d8c0098ce302660c2c1b68189044e072400d8b51070e06dc2c1835906b62f7c1fa401b8e1632343118c0b0821) (q (ReplayFast.packedGroup 6 0x224a001c0130002000c06985a7002d004e0018185166e067c06985a71101000e00e816f021600740b78003054e071c0368bc70651003626a80e48007000c2d280248007000400e889d002605bc2c5800305920dcc59d834310ae118422f800d131e056c3684003802600740b7802d092a009c041813104b20f4c14c82fb0005009e00e816f00261254013836d001a1aea016c803003a05bc095881b005a000444e808301522472016c00101da227409881e904b2012c0f28ce3177a224c1458268802714cc0094025803a006e0b6801989aa2232009c45f000200740b780190ab2162c24f83b1068611845e38b5302820aa415181c905560dbc30783ab0106021400985a5131e216200ccaa3042604ec22f400d8002003400bc8a511390036000801d02de005c26e810b001a0db40e482a9040a16042c184e70bf5005e0b7813502523234006836c8027000442b889d010a2522006cb3706ea2204257845e8017072417c82148013000443f400784722ad439d4001800202ec000800b000e0024426804d033207c2004c41d0b3d001e005800701aa00040048281001a07c4051884d0a4e235c33589070026172c00e80d30a6e0f3c0274013800e035414080090002002c00681f10146149c3318679117623ec16a887d00e21fe41568c7b04f6024c03985ad0eea02b42c2844713ed0036000827b00160024026884d083a00344ed80ab00e50036000800900e20a043fc80530d0a19c413d809310f2001c43e853f0bc60bdc06b86188017003400982d503e2000442e800900e209ec140800b03610036000887900260b540f8804d109a00340048071055e16a442e887b0e5a166c0f185ed107601cc1a282e504221e0457980590a86151437d86f9096a1a9c33d811706a22582009c001118d001e00087c3000e000400982d509b210fa009c01300021f0c0f8804d134a2132009c0010f8607c4026884d0012004c338821f0395004e00087c3009a213421a800900e2014c50287f8800f10f4191400182fa01cc004807100020b94003804d02fa01cc016885101a6005c21084371092004c41a4017800e01344758674800310b4475800080270d1402c40018026005c00080e100b60cba00bc013085a002400080e1018a0024038800702fa01cc009800101c2034c17280410df224ac37d86a7044601643d28081170d004e216859f001201c400386cf055e05f4004801304ee0e04049828300e2001c2d480730032005c0584019801201c40098277012608e400385a902fa01cc0ab86e906c1005e00b87b30fc2027456b8cba802f16a405986e90f8a0eb43434013800e05f4039800900e2303c606808d0b521f443fd82e50165000600380010e89002e3fc80530ce10026005800700120142005c00b03e20134004884c8017002401680d3002e004c03985ab0016024c0d1804505aa006400d85c7029e15a437d867301a616ac1c682310c4a0f3c46084e480370064004802d01a6005c00980730b56002c00d804505aa0b3c0128cfd0ad21be434786fb005a034c2d5803101e214a442640318ce6002c053808301521452012c2ab0032002401680d3002e004c03985ab0016011416a8569005a002c04986fd0c3a21f406982eb062a08843e884bd0419004e2f38335002601a42f040198b26127c012801902d900960d182d5001221f401285c7029e1362012c00b0126002401680d305d601143fc82310e5a129425182d510fa21342d582ab16be0de401285cf0df61bf4333861d03f6063a012c2d51505006e0d1804505aa002401680d30016024c23085c70e0e0aac5af85e706f201cc2d582eb172e0bac37d86fd0cce19cc30e884d0ff21cb428a868908ce08c403d8119062d005e00d8009008a005c0a787070bce01cc01683fd01a6002c049820d0ff1005e00b8047004a006c004802d07fa034c0058093041a01ca012c0450ff1006e004802d093e293400cc9dd0bce004c2f0401785aa06aa009c571002d002600c80090ab2004c00d80ff00fe042c08285350aa60a84018803f12e62cf42a78024807f11841558073149a00fc24881e103e100fe5af849a8063002400d8105031201fc1f9842d118d006e0048013133500660048013003203fc4cd40198012004c00c804b00c601fc4cd40198026071c00c806113d100660098a27059a0b1c0e3804900de00fa004c01300ba071c05282a30032006c31083ef019e0ce4076801300160064018805d038e006c06780c7069e0fcc5f8809b07de0ce41c480a50a72025c0e489730bfe13340b883b302be002200dc013003200c4052805d001614e404b80d3083a10b402f82d5008a17fc039862d0b56006c2b4405f8026029402f80b50105017e216841d0026017404b80d30016006401880a901a2056c2f280730016024c080885c8033004c05282a30556017404b80d3038e118409a84e9167a012c0f885a700be01ac041806301520eac2f28073003216da035c05d0026071c27480a50169017e009805d038e13a405282a3026a012c005805f00d602d602b825880d701ac04140a580ba002c0098c8f0a72025c06981c9038e024c07f807f053a041402581a506da018c0c680b509d22cf41c7838b03e200341fa85a7086210d4019834f014902d6009800b00fe01740e380ff0096018c14e81a5031a0724082836d191e) (ReplayFast.packedGroup 6 0x14041278325011e011421c8a188037001c0018005008e08c402d8237046a163c01f80310092143402f805100ba006c00a8063007a0184022808f07ce1a8434d866d0de2093c27d85b4807b001c001805d00a200c4024801b0b1e05b401f804d0d6e021200dc003046a163c01e81dd08de024400d808a810b001c11b82350b1e017c0b680310092014402e8015010a0f9c34d86f1027e11b45864085800e0134118805b0b1e05b41e1804900a20174042808f008a10e401785e904f203ac1b4833f01520cf420283790d4e04fa00dc003058a11bc00d83e48117258c1f4402588c211940638add003d006e350869b0cda1bc412784ff0b71001605b801d06f6001c002841f027a006c0a183c311161cc401280d5005e16541b486dd07960cf40298075021a20a2012c0070006222c3e28595011e1b7448080e91626007a002c007027a006c446814307860d4c4458731000a035421c802f0bd213442ca8369074e292436e83cb00a601d404680e1105100162ca86dd0db61a8c00380031116014c41487c510be240449b83cd011e263c23284610d861aa411a82370009007e063841f0786035c2774005800a0c7424f812480370dec09e801b004a004c2848523112a1cd436f83fb01aa1f8c045801f1029009609e801b08720f0c0098143005e13441b4811514920cf41e58595072213bc3728583057a058430e831a803704f400d8025002614243e388950e6a20540478406804b107c00985090f8e023c2ca86dd120203a40ad401b8006004c28487c710c216541e686dd120224ac00d893712220092009c007002501be2908834804b1b5411a82370029000e0018007828200940038008804b001c275401b92ae24044ca808f09f9001e03780270bee001c00d816d009215241688031008e048c0ba815104660ab4012809d079e29642c8805f0cda02043658044813b030c04e812f018e172420f89ef01fe054c20b402585a2011c0ba823305ca054401f85490bee013403583cd0df6298c35280c502bd006e012801a813b030c06381190b910096013870d02a203d416885770b2a1b7436d86e512ae19ec47d861d02be027407b8c5b0d8e120c32d802505ca04f411982ad056e25a2012c3cf12020b442fb88290fde1afc482814f004903de604882b0ffa12e42e781f518f903d603780b7909e1424428408b90c21f1c030c0df020d009623084e102420f8c0e6832d0115001e013802502da01a402d82d1008e08c42a4806f009217dc01f870d02ea0544156815f079e14ac3128591021e001c26180f50c5619f437d866d032e018414880c513c203dc05b81cf11d218fa062c5ab094203142eb804f0ab20f0c2bf40258032009c01281350b560b442bb806f0e1a0e04572891b02d613d4405416b8b5623ec45d816b18061414130416b91f622ec04e81fd097104d62fb80c3018e04d209ecb230ff500962ca81230036009c168806f07021b6c47d815102be04f40208849101a0f3c012415f8bee030c35f41238e1a009a06bc12301fd034606b80d101fd056e0638b9c82af031c20840af809201341e680ae82ab12541b641518b5a17aa0a7c3cf150d051623386d2825f031c09740af815e01120a0c01d004d01be037800900de13aa086c0b3021904f63fa84a10c2104ee285803e825b031c09d406f825a01ba09dcaa9020104b6244842f0dc101be244806f0856009c2fb83c302a213dc096817e80df13b403741358b8217140f6810101fe23740f94133816a03340804131868e1262097c0c30201048623081210185049607080fe82331a040658b7509e103162508c3281830304062804a822b0d9c1d78718821b0384069410b879e2bbc0d34109883e008c58f836c820f008c340405589420152081c44106ed034e22e80d28203115c06940ff88b2034a072c10701a5038608580d281bb11f406940db8902034a06bc10901a5034625980d2819b12bc06940c7895a034a062c47b01a5030e23c80d2818311dc06940bb88ea034a05ac37501a502ce1b980d2816316c400185b6815b16c40018954815715dc01340a78b56036a02ac3d500a902962198124814710ac0ed408b8022022a04ec5ab064d025e13a865c802b005426b4005802a0012049c0231741023622d80d28113117c06940818d02008c0cd80c304f209b203fc5ad0ba10006000860480f700040fb4035800200d203bc001037101ce000863c80e30004307406f80020432036c00100ed01ae0008cbe80d3000461b406380023122030c001174d017e00087e680bb000439e405b8002206202cc0010bf50146000889c809f0004421404d80022192024c00110a9011e0008800808b00043e5403f80022242018c0011111009e00088a8804321ec004850910f1007600e84eb000221fc00ec56706ae00742f885de803b067c2b385f10dea00842b385f1028a20544158893055e007406985c310c20f5411c873500060b7c35485910d160224003871f0d0a1914375846b08d2009a010c0010ace17c42e18145003a034c32a86950322000c01683c3004220640fb8865105e0f54354825f0ce225d401887ca8043159c0a285f10caa1a540c8802d078614242bf8587111620a4409853d042e0082018c02f08721c62016c00104d20fe44214027855e0c5c0e88118804b1b7411886a8802f04144cd40138a12))) (q (ReplayFast.packedGroup 6 0x5e285804e801f001402e400d80a20016013801d00ca001405b80ab003213ac00685950dc6190c00786dd12562404033801108ca01d432481a71656006c1be84f900550016013801d06f6050c01380670106001401b801702ba165443d86db0a1223ec04a888c802f009c0a1837b00ce020c012815d00b2024c033806f0a960efc2bf818905f6005a01bc067010600dc20d8067019e011c037804b02523234151830f02b2018a023c41b066e015c1fa401b879e0512008c01b008e004203fc08301190016033807f000900e600f812c800b00e4070806f054e052c002408d88322cf40464037804a2f6c049826b00ae00da03fc067001a01fc041803901c201bc02582a30136036c09b409590be1284076400d804e007400640058dae0012049c6070009023631080048117027c0024089812e001202bc0570009021e04a8004810b0284002408398e60012037c2c90009011e1638004807b061c002402584e60012011c27f0009006e060801a80230384008801b800a03840124011808e0a9a006c143002200f4006852101090036002801b0022021c006827f005e025c21c85e9004606bc041401b8036004600684eb0112001404f80d500de0f3c2328595131e1b740088074811313ac0068005078610e40178369064a027c05b84650d321922006c067001a01fc00d400d80ce01fc006406f80de213a03fc00518e60384060802581a60094059860c801b0dec441800d00b2019c070807f054e3234151894d0a720222006c0df001a016403380e100fe0a8c16f82fb06da06241dc80b50afe0224069853d093e02fa03fc00500ce0aac16483bf00ce03842a580b3021a15fc04484610ab2127c0f0406381320012021c005083202840318255008608a40da819b012500a624f802880a711ac23482d300fe014a033c027003a019a041c09501d5019e03380648053001405d80290166015c59f406780ce006203fc2410931019e03388850a1e16545eb873110521b74372807f125618745dd82f50e660dfc08940678a121cd44158c09055e165458280c50db61b9403f803b11f61874033831480ff0b94074407d82c60012038c41f02b5019604585090079018e002818701790016002802680a711a423582d301e619640734047838e0302012c0d102660db2011c07d020e23f2009c4270139002e2308007818e2ddc0804005803a004c01f816d008e00c4028805d000a016c118806900ca155c28284fb012202e40564005821600140098031007e142c027850d00a2018c023816d00be10ac0128175007e01740058023009a0f542508053014a011400380ad04221bc417682ef0cce1a9c06486cd096e288a012c57700a2017415a802480a705d40b6805108c22cf405880710a9a071c37886eb0ab215842b1853b015223ec33f836b046e037404640078786014c17d80d9000e04140414053878614f40c485830452033a011c0bb01a20384099815480171064065800b00462e72012c23300a60b9434286f900fe0a240488557004a0e7c0fa8181030603f2085c0130011000e001810a800f001c239400180060002087c0030781041e003812a8207000c1ed4073800e01ca038c00700e103ee0018c0281ef000c12940f5800606b2035c00300d503b60018c3481d3000c3d440e780060a5a06ec003089d035e00187a080cf000c03340cd800615ea064c003117903160018a2e8187000c29440ad800622ca054c0030c49029e0018924813b000c2e640918006173a047c0030525023600185d080b3001c02c4051800e0142045c0071125021e00388a0810b001c422407d800e219a030c0030521010e00382da807b001c445403b8a8a0472009c027003a004c486402981760402009c007002600a442f888b111a15dc44287fb0e6200141ee8595000624ac05689f506fe014c34789570db61b9430b88fb0d46187408d80430d7a316c24184450d261ab4357864d0a8e00ec45581d708e2059c04380a6805324340038005002601844468577110a1fec44587311256255c02980ad13ea20a41bf8269007a204c014899d023e03ea030c8790027004c26f403981ba0432009c0130a1200744514013804e1424009400b8312002a009c013112a243400187fd0e6a00141ee892b00a624444fa8b0d1056150c2308039096a0344070810d0222047c07f804b080e0334551861b102900e63fe892b00a620ac4fa89570aee001401c886106f613ec01e899d102900e62ca80390db500f60038419019616ec0c4836d092a0be40e482a117b603b409381570206032201cc0030d4623ec1ea84a106560e740a381ff0299009600180e6800b009c0128005001100960028879000a137a00dc007110100160028031003604ec027401b803a001c0018005006201240238051003600942a282c30306091c33486630cce234434586f10a020f7c2dc4025803600140188007000600fc286805f02da0124023805100ba00e401e806300c2101c11e802500b501860038003079e0fec0b68051011e0f840228b0d00c21bc4375805b00d219cc47d814900fa157a01ec0070006011c028868b0dd6198c03185b509f6091a01cc007000601440b6803f00ba013403583cd0d6e1a2c34b8039027d006e0038003000a00fc01880490a1a017c1e1804700a2006c2a282c30306244437886c10cce) (q (ReplayFast.packedGroup 5 0x1401f8031000600340078005002200c4003804d02da002c250804908ca002401f83ff009e0f0c000828f002a18ec195801305560afc16086fb0df214f42a183650d4e01ac3478b6f0c96030c0788079054603e409c80af01120c3a00ac005001a00c4003804d02da002c008804908ca00fc02a8503144500460028001007e00140188003000a020c0108b3d0a1601f40274007800a00fc0188003000a002c0108007000200fc03f8005001a003c022803102da01241e78465005a005c02d8069002a129425180190022158c38880910a8a150c37d80f506c50046006800f08ca00641e78453090600ec0088b2a80330034160802a802b003423283cf014e187c37d86f90a8a1a6c054892b019a08ec06b80150c91005e20f802501960f440844007800a00fc01880070005004607a86f0801700840088000800f0014010803f005a008c21185e9005e06bc04380ea8003001401f80310002000e286805e800300140ba816d003201240008045000e016c00184cf0099000e0028001007e00c400c80030042005c00283c30052007a003c005001a00fc01880190002000c024802102ea001c026800b093e006c0368033161e009409980ff01ca038c1b6401b800a0f0c00d802988c20304039854d0452260200dc025026603fc0b480e50c05002e0068005001e013401f816d0f022bd457986fb0a8a150c23786a700d60b4c5668241047e04c2003c005004a000400c803f0062000c010816d07f601c4019800b000e11840608073007a08a42b08563036612ac0cd869102720c32003c071000d002e002800d004200fc0188019000605d4038816d00162bca001c00d000a01240b68175055e000c23283cf034e090411f807315e61bc42b08563094a1a6c1d2803480030014006800f00320124010816d02ea0b94157803f0062006c02683cd005201ec000807700d61bac25484a70cfa1bec17a80d700c203ec01d81f9090500a600280310112005a00dc005001a0064024802102ea0abc01f80310102108c03d8003018e005c1e1802f06d20b641e581008033003c0068005004205d40b682e5055e00c400c801b009a1284077804115ea2bcc11f86fb0df2151423086a70cf601f40298341009d006e0028019004200fc0188419010a137400d8029002d00ae0b2810e80530014007800d00f6016c0b6817505ca0abc1e180a3039a08a42c1855900e603ec07b86f9032a19ec0818052803700940214019800a05d4010808b02da00fc05d807d000a006402683dd0062013c014800d001e0b94157878115ea2bcc37d86f906fe151425a86a70cf6045c4b0858f011d006605d84190071) (ReplayFast.packedGroup 0 0x27003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462924 : (runProg 6 (evenMask 217) (s2462924,get4 s2462924 0) p2462924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h64 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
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
  have good : Claims4 f s2462924 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1139 71),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨⟨(R u65 Z405 65),(R Z4145 u48 48),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1416,Z2362,Z3613⟩,⟨Z613,Z1576,(R (R Z2566 u49 49) u58 58),Z3897⟩,⟨Z860,(R u70 Z1935 70),(R Z2907 u116 116),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1181 32),Z2255,Z3372⟩,⟨⟨Z466,Z4167,Z466,Z466⟩,(R (R Z1476 u89 89) u125 125),Z2394,Z3715⟩,⟨(R u6 Z653 6),(R u1 Z1653 1),(R u52 Z2661 52),Z3917⟩,⟨Z951,(R u71 Z1988 71),(R (R Z3103 u116 116) u123 123),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4109,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1235 57),Z2276,Z3432⟩,⟨Z507,(R u32 Z1497 32),Z2420,Z3778⟩,⟨(R u7 Z695 7),Z1748,Z2768,Z3935⟩,⟨(R (R Z1027 u5 5) u53 53),Z2051,(R (R Z3205 u122 122) u125 125),Z4023⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4126 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1344 u28 28) u59 59),Z2329,Z3545⟩,⟨Z561,(R u32 Z1535 32),Z2468,Z3861⟩,⟨Z739,(R Z1846 u116 116),Z2823,Z3960⟩,⟨(R u70 Z1093 70),Z2124,(R (R Z3260 u123 123) u125 125),(R Z4041 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1148 71),(R Z2196 u59 59),Z3321⟩,⟨⟨Z425,(R Z4150 u114 114),Z425,Z425⟩,(R Z1423 u96 96),Z2367,Z3619⟩,⟨Z622,(R Z1582 u96 96),(R u52 Z2649 52),Z3902⟩,⟨(R (R Z894 u81 81) u114 114),(R u70 Z1944 70),(R Z2911 u116 116),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,Z2259,Z3378⟩,⟨Z474,(R (R Z1480 u89 89) u125 125),Z2401,Z3722⟩,⟨(R u70 Z668 70),Z1696,(R u52 Z2665 52),Z3921⟩,⟨(R Z972 u28 28),(R u71 Z1999 71),(R u57 Z3112 57),Z4008⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4113,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1292 u28 28) u58 58),Z2297,Z3443⟩,⟨Z516,Z1513,Z2425,Z3823⟩,⟨(R u7 Z704 7),Z1763,(R u117 Z2781 117),Z3944⟩,⟨(R u117 Z1045 117),Z2061,(R Z3210 u122 122),Z4028⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4131,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2337,Z3568⟩,⟨Z575,(R u32 Z1540 32),Z2477,Z3868⟩,⟨Z772,(R Z1851 u116 116),(R u117 Z2835 117),(R Z3964 u48 48)⟩,⟨(R u70 Z1100 70),(R (R Z2143 u44 44) u58 58),Z3292,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4069 u48 48),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1155 71),(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨⟨Z440,(R Z4155 u115 115),Z440,Z440⟩,Z1450,Z2372,Z3641⟩,⟨Z633,(R u32 Z1589 32),(R u52 Z2653 52),Z3906⟩,⟨Z900,(R u70 Z1950 70),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3987⟩⟩,⟨⟨⟨Z188,Z4088,Z188,Z188⟩,(R u57 Z1220 57),Z2263,Z3385⟩,⟨Z484,Z1486,Z2411,Z3739⟩,⟨(R u70 Z676 70),Z1707,(R u117 (R u113 Z2733 113) 117),(R Z3925 u114 114)⟩,⟨Z994,(R u71 Z2004 71),Z3158,Z4013⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4117 u115 115),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1307,Z2304,Z3495⟩,⟨Z525,Z1525,Z2431,Z3835⟩,⟨(R u71 Z721 71),(R (R Z1798 u97 97) u115 115),(R u117 Z2788 117),Z3950⟩,⟨(R u6 Z1067 6),(R u57 Z2072 57),(R (R Z3234 u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4136,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1374 u89 89) u123 123),(R Z2351 u48 48),Z3574⟩,⟨Z580,Z1547,Z2484,Z3876⟩,⟨(R Z791 u96 96),(R u117 Z1881 117),(R u117 Z2846 117),(R Z3968 u115 115)⟩,⟨Z1110,(R Z2165 u105 105),Z3298,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4074,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1168 32),Z2250,Z3335⟩,⟨⟨Z453,Z4163,Z453,Z453⟩,Z1456,Z2378,Z3708⟩,⟨(R u6 Z644 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u52 Z2657 52),Z3910⟩,⟨Z921,(R u7 Z1974 7),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4104,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1229 57),Z2267,Z3410⟩,⟨Z500,(R u32 Z1492 32),Z2415,Z3756⟩,⟨Z686,(R (R Z1742 u97 97) u114 114),(R u117 (R u113 Z2745 113) 117),Z3931⟩,⟨(R Z1001 u116 116),Z2043,(R Z3183 u58 58),Z4018⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4122,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1530 u96 96),Z2462,Z3854⟩,⟨(R u71 Z729 71),Z1832,Z2806,Z3956⟩,⟨(R u6 Z1077 6),(R u57 Z2080 57),Z3247,Z4037⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z4140 u48 48) u114 114),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1409,Z2358,Z3589⟩,⟨(R Z601 u5 5),Z1571,(R u52 Z2553 52),Z3882⟩,⟨(R u1 Z809 1),Z1905,Z2863,Z3974⟩,⟨(R u7 Z1126 7),(R Z2169 u122 122),Z3307,(R Z4055 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4061,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1142 71),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4146 u48 48),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1417,Z2363,Z3614⟩,⟨Z616,Z1578,(R u52 Z2600 52),Z3898⟩,⟨Z863,(R u70 Z1938 70),(R Z2908 u116 116),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1186,Z2256,Z3373⟩,⟨Z468,(R (R Z1477 u89 89) u125 125),Z2396,Z3716⟩,⟨(R u70 Z661 70),(R Z1661 u49 49),(R u52 Z2662 52),Z3918⟩,⟨Z952,(R u71 Z1993 71),(R (R Z3104 u116 116) u122 122),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4110,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1269,Z2280,Z3437⟩,⟨Z510,Z1499,Z2421,Z3780⟩,⟨(R u7 Z700 7),Z1751,Z2770,Z3936⟩,⟨Z1032,Z2054,(R (R Z3206 u122 122) u125 125),(R Z4024 u48 48)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4128,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1345 u28 28) u59 59),Z2334,Z3563⟩,⟨Z562,(R u32 Z1537 32),Z2471,Z3863⟩,⟨(R u32 Z745 32),(R Z1848 u116 116),Z2824,Z3961⟩,⟨(R u70 Z1095 70),(R (R Z2138 u44 44) u58 58),(R Z3262 u123 123),(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4066,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u71 Z1150 71),Z2203,Z3322⟩,⟨⟨Z431,(R Z4151 u114 114),Z431,Z431⟩,(R Z1424 u96 96),Z2368,Z3620⟩,⟨Z625,(R Z1583 u96 96),(R u52 Z2650 52),Z3903⟩,⟨(R (R Z895 u81 81) u114 114),(R u70 Z1946 70),(R u57 Z2924 57),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1210 u96 96),Z2260,Z3380⟩,⟨Z477,Z1481,(R Z2404 u48 48),Z3724⟩,⟨(R u70 Z670 70),Z1698,(R u52 Z2666 52),Z3922⟩,⟨Z978,(R u71 Z2000 71),(R u57 Z3117 57),Z4009⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1293 u28 28) u58 58),Z2298,Z3446⟩,⟨Z519,Z1514,Z2427,Z3824⟩,⟨(R u71 Z714 71),Z1777,(R u117 Z2782 117),Z3945⟩,⟨(R (R Z1051 u69 69) u81 81),Z2063,Z3211,Z4029⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4132 u48 48),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2339,Z3569⟩,⟨Z577,(R u32 Z1541 32),Z2481,Z3873⟩,⟨(R Z786 u96 96),Z1852,(R u117 Z2836 117),(R Z3965 u114 114)⟩,⟨(R u70 Z1102 70),Z2154,Z3293,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4070 u114 114),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1156 71),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨⟨Z442,(R Z4156 u115 115),Z442,Z442⟩,Z1451,Z2374,Z3663⟩,⟨(R u6 Z635 6),(R u32 Z1590 32),(R u52 Z2654 52),Z3907⟩,⟨Z907,(R u70 Z1951 70),Z3052,Z3991⟩⟩,⟨⟨⟨Z189,Z4089,Z189,Z189⟩,(R u57 Z1223 57),Z2264,Z3386⟩,⟨Z490,Z1487,Z2412,Z3743⟩,⟨(R u70 Z677 70),Z1710,(R u117 (R u113 Z2738 113) 117),(R Z3926 u114 114)⟩,⟨Z998,Z2005,(R (R Z3179 u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4119,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1312,Z2306,Z3501⟩,⟨Z526,Z1526,Z2432,Z3837⟩,⟨(R u71 Z723 71),Z1799,Z2793,Z3951⟩,⟨(R u6 Z1069 6),(R u57 Z2074 57),(R Z3235 u64 64),Z4033⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4137,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1403,(R Z2353 u48 48),Z3575⟩,⟨Z590,Z1549,Z2485,Z3879⟩,⟨(R u1 Z795 1),(R u117 Z1886 117),(R u117 Z2847 117),Z3971⟩,⟨(R u7 Z1113 7),(R (R Z2166 u105 105) u122 122),Z3301,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4075,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1172 32),Z2251,Z3337⟩,⟨⟨Z454,Z4164,Z454,Z454⟩,Z1457,Z2379,Z3710⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u52 Z2658 52),Z3911⟩,⟨Z929,(R u7 Z1976 7),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4105 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1231 57),Z2268,Z3417⟩,⟨Z501,(R u32 Z1493 32),Z2416,Z3757⟩,⟨(R u7 Z688 7),(R (R Z1743 u97 97) u114 114),(R (R u117 Z2750 117) u125 125),Z3932⟩,⟨(R Z1002 u116 116),Z2045,(R (R Z3184 u58 58) u64 64),Z4020⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4123,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1320 u89 89) u122 122),(R Z2326 u125 125),Z3519⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1531 u96 96),Z2464,Z3858⟩,⟨(R u71 Z730 71),Z1838,Z2811,Z3957⟩,⟨(R u70 Z1086 70),(R u57 Z2081 57),Z3257,Z4038⟩⟩,⟨⟨⟨Z391,(R (R Z4141 u48 48) u115 115),Z391,Z391⟩,Z1410,Z2359,Z3591⟩,⟨(R Z602 u5 5),Z1572,(R u52 Z2554 52),Z3883⟩,⟨Z847,(R u6 Z1923 6),(R u52 Z2872 52),Z3975⟩,⟨(R u7 Z1127 7),Z2170,(R Z3313 u96 96),(R Z4056 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4062,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨Z421,(R (R Z4147 u114 114) u115 115),Z421,Z421⟩,Z1421,Z2365,Z3615⟩,⟨Z618,Z1579,(R u52 Z2601 52),Z3899⟩,⟨Z868,(R u70 Z1940 70),Z2909,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4081,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,Z2257,Z3375⟩,⟨Z469,(R Z1478 u125 125),Z2398,Z3718⟩,⟨(R u70 Z664 70),Z1693,(R u52 Z2663 52),Z3919⟩,⟨(R u52 Z958 52),(R u71 Z1994 71),(R u57 Z3106 57),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4111,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1275,Z2283,Z3439⟩,⟨Z512,Z1500,Z2422,Z3811⟩,⟨(R u7 Z701 7),Z1754,Z2771,Z3937⟩,⟨(R u117 Z1034 117),Z2059,(R (R Z3207 u122 122) u125 125),(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4129,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1346 u28 28) u59 59),Z2335,Z3564⟩,⟨Z570,(R u32 Z1538 32),Z2472,Z3864⟩,⟨(R u32 Z751 32),(R Z1849 u116 116),(R Z2829 u53 53),Z3962⟩,⟨(R u70 Z1097 70),(R (R Z2140 u44 44) u58 58),(R (R Z3263 u123 123) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,(R u71 Z1152 71),Z2214,Z3323⟩,⟨⟨Z434,(R Z4152 u114 114),Z434,Z434⟩,(R Z1426 u96 96),Z2369,Z3621⟩,⟨(R Z627 u69 69),(R Z1584 u96 96),(R u52 Z2651 52),Z3904⟩,⟨(R (R Z896 u81 81) u114 114),(R u70 Z1947 70),(R u57 Z2925 57),Z3985⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R Z1213 u96 96),Z2261,Z3382⟩,⟨Z480,(R u32 Z1482 32),Z2409,Z3733⟩,⟨(R u70 Z673 70),Z1701,(R u117 (R u113 Z2727 113) 117),(R Z3923 u48 48)⟩,⟨Z989,(R u71 Z2002 71),(R u57 Z3118 57),Z4010⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4115 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1294 u58 58),Z2299,Z3469⟩,⟨Z521,Z1516,Z2429,Z3825⟩,⟨(R u71 Z717 71),(R (R Z1795 u97 97) u115 115),(R u117 Z2783 117),Z3946⟩,⟨Z1057,(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4133 u114 114),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1372 u89 89) u123 123),Z2346,Z3570⟩,⟨Z578,(R u32 Z1543 32),Z2482,Z3874⟩,⟨(R Z789 u96 96),(R (R Z1875 u5 5) u53 53),Z2840,(R Z3966 u114 114)⟩,⟨(R u70 Z1103 70),Z2156,Z3295,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4071 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1158,(R Z2221 u123 123),Z3331⟩,⟨⟨Z450,(R Z4157 u115 115),Z450,Z450⟩,Z1452,Z2376,Z3670⟩,⟨(R u6 Z638 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u52 Z2655 52),Z3908⟩,⟨Z913,Z1952,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4102,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1225 57),Z2265,Z3388⟩,⟨Z493,Z1488,Z2413,Z3746⟩,⟨(R u70 Z679 70),Z1716,(R u117 (R u113 Z2739 113) 117),(R Z3927 u115 115)⟩,⟨(R Z999 u116 116),Z2040,(R (R Z3180 u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4120,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1317 u89 89) u122 122),Z2317,Z3508⟩,⟨Z527,(R Z1528 u96 96),Z2433,Z3840⟩,⟨(R u71 Z726 71),Z1803,Z2794,Z3952⟩,⟨(R u6 Z1073 6),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4138,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1404,Z2356,Z3578⟩,⟨Z596,Z1552,Z2486,Z3880⟩,⟨(R u1 Z798 1),(R u117 Z1892 117),(R Z2857 u115 115),Z3972⟩,⟨(R u7 Z1120 7),(R (R Z2167 u105 105) u122 122),Z3302,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4076,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1174 32),Z2252,Z3339⟩,⟨⟨Z457,Z4165,Z457,Z457⟩,Z1462,Z2381,Z3712⟩,⟨(R u6 Z650 6),(R u1 Z1644 1),(R u52 Z2659 52),Z3912⟩,⟨(R (R Z947 u81 81) u115 115),(R u7 Z1977 7),(R (R Z3101 u122 122) u123 123),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4106 u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1232 57),Z2269,Z3425⟩,⟨Z503,(R u32 Z1494 32),Z2418,Z3763⟩,⟨(R u7 Z691 7),(R (R Z1744 u97 97) u114 114),Z2753,Z3933⟩,⟨(R Z1003 u116 116),Z2048,Z3198,Z4021⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4124 u48 48),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,(R (R Z2327 u105 105) u125 125),Z3522⟩,⟨Z554,(R Z1533 u96 96),Z2465,Z3859⟩,⟨(R u71 Z732 71),Z1840,Z2814,Z3958⟩,⟨(R u70 Z1089 70),Z2117,(R (R Z3258 u123 123) u125 125),Z4039⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4143 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1411,Z2360,Z3593⟩,⟨Z610,Z1573,(R u52 Z2557 52),Z3886⟩,⟨Z854,(R u6 Z1924 6),Z2894,Z3976⟩,⟨(R u7 Z1129 7),Z2183,(R Z3314 u96 96),(R Z4057 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),(R (R Z2195 u44 44) u59 59),Z3320⟩,⟨⟨Z424,(R Z4149 u114 114),Z424,Z424⟩,(R Z1422 u96 96),Z2366,Z3616⟩,⟨Z619,(R Z1581 u96 96),(R u52 Z2648 52),Z3901⟩,⟨Z882,(R u70 Z1941 70),(R Z2910 u116 116),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4082 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,Z2258,Z3376⟩,⟨Z473,(R (R Z1479 u89 89) u125 125),Z2399,Z3719⟩,⟨(R u70 Z667 70),Z1695,(R u52 Z2664 52),Z3920⟩,⟨(R u52 Z964 52),(R u71 Z1997 71),(R u57 Z3111 57),Z4007⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4112,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1291 u28 28) u58 58),Z2289,Z3441⟩,⟨Z513,Z1512,Z2424,Z3816⟩,⟨(R u7 Z703 7),Z1760,(R Z2776 u53 53),Z3938⟩,⟨(R u117 Z1039 117),Z2060,(R (R Z3209 u122 122) u125 125),(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4130,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1347 u28 28) u59 59),Z2336,Z3566⟩,⟨Z574,(R u32 Z1539 32),Z2475,Z3866⟩,⟨(R Z761 u48 48),(R Z1850 u116 116),(R u117 Z2834 117),(R Z3963 u48 48)⟩,⟨(R u70 Z1099 70),(R (R Z2141 u44 44) u58 58),Z3291,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4068,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1153 71),(R (R Z2217 u105 105) u123 123),Z3324⟩,⟨⟨Z437,(R Z4154 u115 115),Z437,Z437⟩,Z1428,Z2371,Z3623⟩,⟨(R Z628 u69 69),(R Z1585 u96 96),(R u52 Z2652 52),Z3905⟩,⟨Z898,(R u70 Z1949 70),(R u57 Z2928 57),Z3986⟩⟩,⟨⟨⟨Z187,Z4087,Z187,Z187⟩,(R Z1214 u96 96),Z2262,Z3384⟩,⟨Z481,(R u32 Z1485 32),Z2410,Z3735⟩,⟨(R u70 Z674 70),Z1704,(R u117 Z2729 117),(R Z3924 u48 48)⟩,⟨Z991,(R u71 Z2003 71),(R u57 Z3124 57),Z4011⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4116 u114 114),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1295 u28 28) u58 58),Z2302,Z3472⟩,⟨Z522,Z1517,Z2430,Z3833⟩,⟨(R u71 Z720 71),(R (R Z1796 u97 97) u115 115),(R u117 Z2787 117),Z3948⟩,⟨(R u6 Z1063 6),(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨Z368,(R Z4134 u115 115),Z368,Z368⟩,(R Z1373 u123 123),Z2348,Z3572⟩,⟨Z579,(R u32 Z1544 32),Z2483,Z3875⟩,⟨(R Z790 u96 96),(R (R Z1876 u5 5) u53 53),Z2841,(R Z3967 u115 115)⟩,⟨Z1105,(R (R Z2164 u105 105) u122 122),Z3296,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4073,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1163,(R (R Z2222 u105 105) u123 123),Z3333⟩,⟨⟨Z451,Z4162,Z451,Z451⟩,Z1453,Z2377,Z3707⟩,⟨(R u6 Z642 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u52 Z2656 52),Z3909⟩,⟨Z916,Z1958,Z3097,Z3995⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4103,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1226 57),Z2266,Z3390⟩,⟨Z496,Z1490,Z2414,Z3749⟩,⟨Z682,Z1730,(R u117 Z2742 117),(R Z3928 u115 115)⟩,⟨(R Z1000 u116 116),Z2042,(R (R Z3181 u58 58) u64 64),Z4017⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4121,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2323 u105 105) u125 125),Z3509⟩,⟨Z528,(R Z1529 u96 96),Z2434,Z3841⟩,⟨(R u71 Z727 71),Z1830,(R Z2805 u114 114),Z3955⟩,⟨(R u6 Z1076 6),(R u57 Z2078 57),(R Z3237 u59 59),Z4036⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4139,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1405,Z2357,Z3579⟩,⟨Z599,Z1553,Z2487,Z3881⟩,⟨(R u1 Z804 1),(R (R Z1900 u69 69) u97 97),Z2859,Z3973⟩,⟨(R u7 Z1124 7),(R (R Z2168 u105 105) u122 122),Z3304,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1178 32),Z2254,Z3341⟩,⟨⟨Z463,Z4166,Z463,Z463⟩,Z1468,Z2382,Z3713⟩,⟨(R u6 Z651 6),(R u1 Z1647 1),(R u52 Z2660 52),Z3916⟩,⟨(R (R Z950 u81 81) u115 115),(R u7 Z1978 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4107 u115 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1234 57),Z2271,Z3427⟩,⟨Z504,(R u32 Z1496 32),Z2419,Z3775⟩,⟨(R u7 Z694 7),Z1746,Z2764,Z3934⟩,⟨Z1004,Z2049,Z3200,Z4022⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4125 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1339,(R (R Z2328 u105 105) u125 125),Z3524⟩,⟨Z559,Z1534,Z2466,Z3860⟩,⟨Z735,Z1843,Z2815,Z3959⟩,⟨(R u70 Z1091 70),Z2122,(R (R Z3259 u123 123) u125 125),(R Z4040 u48 48)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4144 u48 48),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1415,Z2361,Z3596⟩,⟨Z612,Z1575,Z2560,Z3895⟩,⟨Z856,(R u6 Z1925 6),(R Z2906 u116 116),Z3977⟩,⟨(R u7 Z1130 7),Z2188,(R Z3316 u96 96),Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462924 ok2462924)
