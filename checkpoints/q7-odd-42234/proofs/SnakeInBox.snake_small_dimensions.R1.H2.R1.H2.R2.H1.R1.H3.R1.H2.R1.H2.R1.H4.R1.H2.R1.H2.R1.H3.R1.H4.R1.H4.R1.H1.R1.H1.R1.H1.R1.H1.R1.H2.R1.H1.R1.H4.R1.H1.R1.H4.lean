import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2465382 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14227767313) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 13624713411) (lf 1008928926708908190)) (node (node (lf 5570207763) (lf 116561118134336) (lf 5570207763) (lf 5570207763)) (lf 3691421747) (lf 7315497029) (lf 68727060930667)) (node (lf 101715631349909) (lf 66524816023605) (lf 414377900465750036) (lf 17249042624)) (node (lf 53328528777241) (lf 139100905971885) (lf 120410684874907) (lf 3195245))) (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (lf 3020251173) (lf 14295867589) (lf 141302345490641)) (node (node (lf 83417800140907063963435012) (lf 119861129461846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 5302214727) (lf 16980484269)) (node (lf 120407060603027) (lf 33539064487979) (lf 119311441748167) (lf 3326221)) (node (lf 2886000675) (lf 4228341815) (lf 53332555767885) (lf 12214255621))) (node (node (node (lf 1286289) (lf 917544) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 1777861) (lf 7181459491)) (node (node (lf 1237015) (lf 983142) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 12396716465226540220432) (lf 62129789599792)) (node (lf 6241361941) (lf 855786745484361882) (lf 66526426882073) (lf 3211553)) (node (lf 12148056227) (lf 860289795624386718) (lf 139103053766861) (lf 139271))) (node (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 129207314784459) (lf 60480052543526)) (node (lf 7896026205551489900678) (lf 9076653869361651925142) (lf 14698586323) (lf 8120893496)) (node (lf 2080595991) (lf 95507501207548606221221916) (lf 1794139) (lf 3227973)) (node (lf 95668720124038) (lf 141300197728417) (lf 53332690001999) (lf 15704580202)))) (node (node (node (node (lf 1335429) (lf 14630920282) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 14161633475) (lf 53332690051161)) (node (node (lf 12013707411) (lf 128655746220096) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 14832738507) (lf 68726792478765)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 121510330671253) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 9298023808194401697948) (lf 990912328639266970) (lf 3252619))) (node (node (node (lf 1351813) (lf 123155503644696) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 12027664488512300269574) (lf 123709622460577)) (node (node (lf 117108257235091) (lf 14362214486) (lf 117108257235091) (lf 117108257235091)) (lf 270246767524986916) (lf 16040730831) (lf 7584211047)) (node (lf 120409073901723) (lf 270248416591036442) (lf 9076798002144061571270) (lf 3326223)) (node (lf 11208532131) (lf 4228309023) (lf 68725987057693) (lf 14227767301))) (node (node (node (lf 1417373) (lf 102266661453876) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 1663051) (lf 15772442819)) (node (node (lf 47830836371475) (lf 138554169589866) (lf 47830836371475) (lf 47830836371475)) (lf 279253966913945638) (lf 15101206733) (lf 6577340466)) (node (lf 12684861595) (lf 68723839311931) (lf 66526963769369) (lf 3309861)) (node (lf 30239321546787) (lf 292768064666533920) (lf 123709890928797) (lf 327687))) (node (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 129207314768067) (lf 59930565173291)) (node (lf 48932092846103) (lf 1515577) (lf 14430134467) (lf 8389492828)) (node (lf 12819112095) (lf 106115557187741) (lf 423388948615282714) (lf 3342663)) (node (lf 31339370061863) (lf 9445602264933595545760) (lf 52232909938767) (lf 1106040)))) (node (node (node (node (lf 1597575) (lf 15704662122) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 1459208065340948484) (lf 436900847076180000)) (node (node (lf 12013756563) (lf 117661971955796) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 14832738501) (lf 13429788191944845393964)) (node (lf 50031738724379) (lf 106115288719541) (lf 990909030104334484) (lf 3293443)) (node (lf 123705863938201) (lf 35738356244535) (lf 53332555817037) (lf 1089553))) (node (node (node (lf 581639) (lf 12482723880) (lf 581639) (lf 581639)) (lf 11879686315) (lf 14430101703) (lf 9445746397716005126304)) (node (node (lf 99516339658901) (lf 14630715482) (lf 99516339658901) (lf 99516339658901)) (lf 270246767524872212) (lf 14966972615) (lf 7449960551)) (node (lf 981886983818403986) (lf 103916399583387) (lf 9076798002144061472918) (lf 3277077)) (node (lf 12013854883) (lf 106115691372719) (lf 105181121517887267174711324) (lf 14630821978))) (node (node (node (lf 385055) (lf 119858847760436) (lf 385055) (lf 385055)) (lf 11879702695) (lf 58829979607107) (lf 1859749)) (node (lf 100615582834835) (lf 135802505339063) (lf 6107603027) (lf 1859795)) (node (lf 14832378013) (lf 68723570860077) (lf 119311441764505) (lf 3309867)) (node (lf 56628540153895) (lf 106115691421881) (lf 139103053717661) (lf 12483354682))) (node (node (node (lf 663569) (lf 12214796342) (lf 663569) (lf 663569)) (lf 62126769446957) (lf 1053962173398212802) (lf 495454789460115498)) (node (lf 3246879172297385738248) (lf 66524279136309) (lf 1744981) (lf 139104127525053)) (node (lf 14966579355) (lf 139100906021045) (lf 122610379350219) (lf 3342667)) (node (lf 252224121671548936) (lf 4765294659) (lf 6376054815) (lf 327697)))) (node (node (node (node (lf 873787397950718084) (lf 16912621692) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 14295802051) (lf 123710025212121)) (node (node (lf 46732801122323) (lf 128657088397396) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 1695823) (lf 15906726061)) (node (lf 10404368998033204142098) (lf 101717040857240) (lf 423386749323591750) (lf 3195149)) (node (lf 8264866511433774596240) (lf 4362592311) (lf 68725718605909) (lf 327685))) (node (node (node (lf 1630343) (lf 14630469672) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 1712327) (lf 7181492323)) (node (node (lf 6641530511650192507012) (lf 15033368672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973625493) (lf 1712209) (lf 16040706222)) (node (lf 4093878299) (lf 855787295844221098) (lf 66526426882133) (lf 3162395)) (node (lf 29140078370853) (lf 864796144299327662) (lf 123709890977949) (lf 1089648))) (node (node (node (lf 1302673) (lf 12080513076) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 120410416455883) (lf 15906414757)) (node (lf 118209782145171) (lf 135802505322647) (lf 5839151171) (lf 16577650871)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 15101272277) (lf 3277117)) (node (lf 88858040197222780681601030) (lf 141300197744817) (lf 9298167940976408625308) (lf 14630838362))) (node (node (node (lf 1712273) (lf 123157785346106) (lf 1712273) (lf 1712273)) (lf 97318457409680) (lf 7315497035) (lf 1071986469458493610)) (node (lf 84122774184073) (lf 66524279136297) (lf 51133264076821) (lf 139104060407996)) (node (lf 1318945) (lf 106115557138589) (lf 121510733373595) (lf 3211609)) (node (lf 58827831877675) (lf 5570617411) (lf 123710025162959) (lf 12214255633))))) (node (node (node (node (node (lf 548883) (lf 14228267092) (lf 548883) (lf 548883)) (lf 96218878664867) (lf 13624729795) (lf 1008928926440472734)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 7315628109) (lf 62129722712141)) (node (lf 6789122479188201341064) (lf 31339638497305) (lf 414379549934518292) (lf 141304157438144)) (node (lf 53330676293661) (lf 139100905971869) (lf 999920078253867210) (lf 3309933))) (node (node (node (lf 565253) (lf 116558433779736) (lf 565253) (lf 565253)) (lf 4094009387) (lf 1630279) (lf 123710025113761)) (node (node (lf 83418980732527781374738436) (lf 123159664394326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 6863008549520194945170) (lf 6375989319) (lf 1135037413930401964)) (node (lf 120409073885339) (lf 33539064487963) (lf 135804653084887) (lf 3162383)) (node (lf 3422871587) (lf 4228341807) (lf 68725987057749) (lf 12214902838))) (node (node (node (lf 1679505) (lf 983080) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 1613961) (lf 1925347)) (node (node (lf 47830433718291) (lf 16912449638) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 14027448525) (lf 811091)) (node (lf 6241624093) (lf 1548349) (lf 66526963769429) (lf 3277089)) (node (lf 12148121765) (lf 1581121) (lf 139103053766813) (lf 1105937))) (node (node (node (lf 1695879) (lf 116560447045686) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 120410416439491) (lf 60480052314150)) (node (lf 7896026205551422750854) (lf 9076626847213796245654) (lf 14295916739) (lf 8120893496)) (node (lf 4228112411) (lf 95509714816837451367415836) (lf 52233044189211) (lf 3342661)) (node (lf 100066766635142) (lf 141300197630113) (lf 6510338135) (lf 917511)))) (node (node (node (node (lf 1597573) (lf 15033171985) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 8338874188302428700867) (lf 53332690051105)) (node (node (lf 10403111059) (lf 12885819456) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 15906480331) (lf 68727060930637)) (node (lf 7969822190145161576584) (lf 66524816023593) (lf 990910679573217476) (lf 3195139)) (node (lf 106113677910173) (lf 9298023808194401632412) (lf 999919527894007962) (lf 3187075))) (node (node (node (lf 1613957) (lf 10201530392) (lf 1613957) (lf 1613957)) (lf 7315234853) (lf 12027736546106338197510) (lf 9445746397716005191888)) (node (node (lf 99516339626131) (lf 14362280022) (lf 99516339626131) (lf 99516339626131)) (lf 270246767524986900) (lf 13893198023) (lf 62129856897071)) (node (lf 120409073868947) (lf 105016045559963) (lf 8191327264458147414166) (lf 3178773)) (node (lf 11476967587) (lf 106115691405495) (lf 68725718556749) (lf 14228168788))) (node (node (node (lf 1679517) (lf 105565196386356) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 58829979623499) (lf 15772442787)) (node (node (lf 47832446984211) (lf 983152) (lf 47832446984211) (lf 47832446984211)) (lf 279253966913945622) (lf 1008921229322190992) (lf 2023651)) (node (lf 14832345243) (lf 33539064504365) (lf 12691900407449987481624) (lf 3309863)) (node (lf 56627600613411) (lf 292768064666468384) (lf 139103322218701) (lf 1105960))) (node (node (node (lf 927837191354318982) (lf 12214648886) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 981897982156300482) (lf 495455339820105802)) (node (lf 18143619751945) (lf 35737953558581) (lf 14430134419) (lf 8389492796)) (node (lf 14966595743) (lf 139101174472891) (lf 414381199000682522) (lf 3162443)) (node (lf 26940786663433) (lf 9445602264933595480224) (lf 6376087639) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 1187952) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 14295802051) (lf 436900847076114464)) (node (node (lf 7748434236364146507923) (lf 119860995244116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 15906480325) (lf 13429788193594314162220)) (node (lf 50031738740763) (lf 101717107974297) (lf 990910679573102740) (lf 3326211)) (node (lf 123708011454621) (lf 4362592315) (lf 68725987057755) (lf 1187973))) (node (node (node (lf 1122439) (lf 12885426216) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 118211393151171) (lf 9445746397715736690848)) (node (node (lf 117108525703317) (lf 15033221216) (lf 117108525703317) (lf 117108525703317)) (lf 103915996995733) (lf 16040714439) (lf 7449927759)) (node (lf 1286173) (lf 105015911276715) (lf 9076798001593970114710) (lf 3162391)) (node (lf 8338730055520019054755) (lf 106115691372703) (lf 123709890978005) (lf 15033475168))) (node (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (lf 12819243183) (lf 12175256455500821782594) (lf 1941701)) (node (lf 118207768879251) (lf 135802102669479) (lf 5704933443) (lf 1859763)) (node (lf 12684861589) (lf 68723570860061) (lf 15101272279) (lf 3326251)) (node (lf 56628003266595) (lf 141300197744829) (lf 8265136760400524181660) (lf 12886007872))) (node (node (node (lf 1187977) (lf 138550679928886) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 1679437) (lf 130307900137643)) (node (lf 3246879176145877778440) (lf 35737953558569) (lf 51133264076883) (lf 140754468831452)) (node (lf 12819095703) (lf 139100906021037) (lf 122610379350171) (lf 3211601)) (node (lf 252227970163572744) (lf 5033730115) (lf 123710025195735) (lf 1187880)))) (node (node (node (node (lf 1089541) (lf 10200875032) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 14295867589) (lf 141302345490653)) (node (node (lf 29139004497941) (lf 14227996756) (lf 29139004497941) (lf 29139004497941)) (lf 12282388643) (lf 5436465227) (lf 139104127639757)) (node (lf 102815008792731) (lf 105565532897432) (lf 423386749323591702) (lf 3244301)) (node (lf 2617548835) (lf 4362592303) (lf 51133398294557) (lf 1089576))) (node (node (node (lf 684626317392527492) (lf 15033172008) (lf 684626317392527492) (lf 684626317392527492)) (lf 12685025453) (lf 14027382921) (lf 6913024067)) (node (node (lf 7822122132367603810436) (lf 138553498501216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 62128917192783) (lf 62129722499121)) (node (lf 6241361947) (lf 855787295844221082) (lf 48934106603545) (lf 3244315)) (node (lf 10773096719422698307588) (lf 864796144299327646) (lf 121510733455565) (lf 983045))) (node (node (node (lf 1433745) (lf 12080578612) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 129206509478091) (lf 129757540286628)) (node (lf 118209782210711) (lf 135801968320663) (lf 5839151123) (lf 16577642678)) (node (lf 2214846491) (lf 68723839311901) (lf 123709622493337) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 141300197744801) (lf 1826911) (lf 15033491552))) (node (node (node (lf 1204243) (lf 12483084346) (lf 1204243) (lf 1204243)) (lf 105564995960976) (lf 5436448837) (lf 1062978719843958954)) (node (lf 101715094462613) (lf 66524279136281) (lf 414379549934633028) (lf 1153060608667254972)) (node (lf 35736342749209) (lf 139101174472885) (lf 122610245066955) (lf 3277149)) (node (lf 58827831894059) (lf 6644359235) (lf 123710025162911) (lf 12215001142))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001425) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 14161600707) (lf 1004422578034032798)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 14027432139) (lf 62129722712109)) (node (lf 7969714099905612644488) (lf 66524279119913) (lf 121510330785989) (lf 17248813248)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 999920078253867162) (lf 3342701))) (node (node (node (lf 1122437) (lf 117657945423896) (lf 1122437) (lf 1122437)) (lf 7315234859) (lf 56630687883331) (lf 141302345490593)) (node (node (lf 86321931657363) (lf 14362132566) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 14027448523) (lf 62129856929895)) (node (lf 102815008776339) (lf 279256166205636650) (lf 122609976533143) (lf 3211535)) (node (lf 6644097059) (lf 4228341791) (lf 53332555767837) (lf 12483338298))) (node (node (node (lf 1286277) (lf 16912449576) (lf 1286277) (lf 1286277)) (lf 1433647) (lf 1777873) (lf 1859779)) (node (node (lf 47830836387863) (lf 15704391786) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 123709085573325) (lf 811059)) (node (lf 10805813403) (lf 35738222026805) (lf 53332287332377) (lf 3293473)) (node (lf 810742502000967812) (lf 35738222010417) (lf 123709890928845) (lf 1187975))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 129206509461699) (lf 1925227)) (node (lf 1253401) (lf 9076653869361651826838) (lf 14295916691) (lf 2072701)) (node (lf 6375596059) (lf 106115557187765) (lf 51133398278171) (lf 3162439)) (node (lf 100067236438150) (lf 7121298999747529801888) (lf 6510338127) (lf 1106032)))) (node (node (node (node (lf 1204359) (lf 15033573472) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 1613893) (lf 53332555800657)) (node (node (lf 12013723795) (lf 12885884992) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 14832771277) (lf 68727060930605)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 990910679573217428) (lf 3219847)) (node (lf 123708011454623) (lf 9298023808193998979228) (lf 1810525) (lf 3219847))) (node (node (node (lf 188423) (lf 12080021544) (lf 188423) (lf 188423)) (lf 7315365933) (lf 13893165251) (lf 8302034753247350751392)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 252230719546621972) (lf 14966972619) (lf 7584211023)) (node (lf 837756402579759250) (lf 103916399648939) (lf 9076798002144061571222) (lf 3195157)) (node (lf 12013838499) (lf 106115691405487) (lf 68725718556701) (lf 14362001413))) (node (node (node (lf 1679533) (lf 116560312827956) (lf 1679533) (lf 1679533)) (lf 4058562945784431853606) (lf 58829174300739) (lf 1941731)) (node (node (lf 47832447049751) (lf 16912449656) (lf 47832447049751) (lf 47832447049751)) (lf 252231819058266134) (lf 1728595) (lf 2023635)) (node (lf 10805813397) (lf 33539064504349) (lf 123709622509781) (lf 3162411)) (node (lf 30239724216359) (lf 292768064398032928) (lf 139103322218653) (lf 12080701492))) (node (node (node (lf 270353) (lf 128655075131446) (lf 270353) (lf 270353)) (lf 62126769446959) (lf 1053955576194228418) (lf 495455339820105770)) (node (lf 48930482233365) (lf 31339772813353) (lf 14698569923) (lf 8389361724)) (node (lf 10671579287) (lf 103916399665325) (lf 423388398255423514) (lf 3244363)) (node (lf 31339370061861) (lf 9445602264933327044768) (lf 6376087631) (lf 10200743953)))) (node (node (node (node (lf 1597587) (lf 983057) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 1614019) (lf 436900846807679008)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 15906611405) (lf 16980484331)) (node (lf 50031738707987) (lf 106115288719513) (lf 1761367) (lf 3350935)) (node (lf 123708011454617) (lf 35738356211759) (lf 53332555816989) (lf 10200743941))) (node (node (node (lf 1237127) (lf 14227767336) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 963883583311200390) (lf 9445746396616225063072)) (node (node (lf 117110136316053) (lf 128657893703776) (lf 117110136316053) (lf 117110136316053)) (lf 99517816152213) (lf 16040845519) (lf 16040935630)) (node (lf 2214830107) (lf 105015911276699) (lf 1777753) (lf 3211543)) (node (lf 1351717) (lf 105015911309487) (lf 123709890977997) (lf 1089638))) (node (node (node (lf 647215) (lf 12080431156) (lf 647215) (lf 647215)) (lf 16040468655) (lf 12175328513094859710530) (lf 1941669)) (node (lf 100615985504407) (lf 105015642841239) (lf 5704933395) (lf 1728691)) (node (lf 14832345237) (lf 35738221977645) (lf 123709622509721) (lf 3211569)) (node (lf 56628540137507) (lf 106115691389089) (lf 9298167940976811278492) (lf 14228185172))) (node (node (node (lf 1319057) (lf 116560715481146) (lf 1319057) (lf 1319057)) (lf 91880723694654925561987088) (lf 5436448843) (lf 1071986469458690250)) (node (lf 3246879176145877762056) (lf 66524816023607) (lf 51132995625029) (lf 140754468831420)) (node (lf 14966579351) (lf 139100906021021) (lf 121510733439179) (lf 3244369)) (node (lf 1400875) (lf 6644342851) (lf 123710025195727) (lf 12080021521)))) (node (node (node (node (lf 73733) (lf 98966247473176) (lf 73733) (lf 73733)) (lf 1417261) (lf 1679557) (lf 123710025212065)) (node (node (lf 46732801155093) (lf 14228062292) (lf 46732801155093) (lf 46732801155093)) (lf 12282388627) (lf 5436465223) (lf 139104127639725)) (node (lf 120407194837147) (lf 105565532881048) (lf 423386749323493398) (lf 3260685)) (node (lf 2885984291) (lf 4362592287) (lf 68725718605901) (lf 12080021509))) (node (node (node (lf 630829) (lf 835624) (lf 630829) (lf 630829)) (lf 15906250925) (lf 1630345) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 15704342630) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163571364) (lf 62128917192781) (lf 62129789829200)) (node (lf 4093911069) (lf 855787295844155546) (lf 66526963769431) (lf 3277083)) (node (lf 99517413499043) (lf 864796144299262110) (lf 139103053766869) (lf 1089656))) (node (node (node (lf 1695889) (lf 138550545711156) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 120410282221763) (lf 56631493189671)) (node (lf 6715326495144419672198) (lf 7010591510958326464662) (lf 6107586627) (lf 991320)) (node (lf 2214846487) (lf 68723570810925) (lf 14564368537) (lf 3178821)) (node (lf 100617059360931) (lf 106115557105825) (lf 53332690034775) (lf 835591))) (node (node (node (lf 1543675923) (lf 128655343566906) (lf 1543675923) (lf 1543675923)) (lf 105564995944592) (lf 7315529805) (lf 1071985919098699946)) (node (lf 101715631349911) (lf 35737953542185) (lf 414379549934632980) (lf 141304224555201)) (node (lf 53328528793625) (lf 139101174472877) (lf 122610245066907) (lf 3342685)) (node (lf 58827831861283) (lf 6644392003) (lf 122610245099727) (lf 12885426193))))) (node (node (node (node (node (lf 1204357) (lf 14362484822) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 15235342531) (lf 1843297)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 13758980293) (lf 68726792478797)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 121510330785941) (lf 3162371)) (node (lf 87045020344130017658339344) (lf 9298023808194401697964) (lf 999920078253801626) (lf 3285391))) (node (node (node (lf 1220741) (lf 119856968712216) (lf 1220741) (lf 1220741)) (lf 3288703013) (lf 56630687948871) (lf 141302345441489)) (node (node (lf 99516071190675) (lf 128657222615126) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 14966989007) (lf 7584211051)) (node (lf 120407194820755) (lf 279256166205636634) (lf 135804653068439) (lf 3260687)) (node (lf 6644129827) (lf 4228309039) (lf 68725987057741) (lf 12885991488))) (node (node (node (lf 1417349) (lf 100067638165556) (lf 1417349) (lf 1417349)) (lf 3288719403) (lf 972891882010476680) (lf 1859747)) (node (node (lf 47832447000599) (lf 15704457322) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 15101206735) (lf 679987)) (node (lf 10537361557) (lf 35738222026781) (lf 66526426865689) (lf 3227941)) (node (lf 1368103) (lf 292768064666533936) (lf 139103322218709) (lf 10201653272))) (node (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (lf 26941189365801) (lf 129207314800843) (lf 59930565173323)) (node (lf 18143619768341) (lf 9076653868811560468630) (lf 14698602707) (lf 68726792364093)) (node (lf 10805829787) (lf 106115557187757) (lf 423388948615282762) (lf 3211591)) (node (lf 26940786663461) (lf 9445602264933595545776) (lf 6510338079) (lf 983047)))) (node (node (node (node (lf 1335431) (lf 1187942) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 46734412128323) (lf 436900847076180048)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 15906513101) (lf 13429734148749316948012)) (node (lf 1269787) (lf 66524279021593) (lf 972894631594852500) (lf 3227907)) (node (lf 106113677893785) (lf 1564735) (lf 53332555817045) (lf 1105925))) (node (node (node (lf 319495) (lf 12214255656) (lf 319495) (lf 319495)) (lf 3984766962290204688420) (lf 14430036163) (lf 9445746397716005191840)) (node (node (lf 117110136283283) (lf 123159932829786) (lf 117110136283283) (lf 117110136283283)) (lf 270245118056103956) (lf 16040714443) (lf 7584210991)) (node (lf 981871590655615122) (lf 103916399648923) (lf 9076770979996205891734) (lf 3227925)) (node (lf 11476983971) (lf 106115691405471) (lf 105180088500219139439820828) (lf 14362386518))) (node (node (node (lf 918828892453732484) (lf 117659824472116) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702699) (lf 58829979639883) (lf 1859781)) (node (lf 84022336846697872777953286) (lf 279253416822489110) (lf 5839167571) (lf 2023603)) (node (lf 12684894365) (lf 68723570860085) (lf 14564384981) (lf 3260715)) (node (lf 56628003282983) (lf 292766964886405152) (lf 139103053717709) (lf 12214919222))) (node (node (node (lf 401425) (lf 12214730806) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 1053962173263995074) (lf 495455339819909162)) (node (lf 48929945329673) (lf 31339772813337) (lf 14698569875) (lf 141304224653533)) (node (lf 12819095707) (lf 103916399665309) (lf 122610379350227) (lf 3260747)) (node (lf 26940786647049) (lf 9445602263833815416992) (lf 6376054863) (lf 10201735192)))) (node (node (node (node (lf 1597603) (lf 1187960) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 13758931139) (lf 436899747296051232)) (node (node (lf 29138736029715) (lf 14227914836) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 8707854109071898132676) (lf 15906726093)) (node (lf 10404224882845128286226) (lf 106115288703129) (lf 48934106488855) (lf 3178765)) (node (lf 7084274890716363292816) (lf 35738356211743) (lf 51133398294605) (lf 10201636888))) (node (node (node (lf 1368199) (lf 14362001448) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 1630405) (lf 1859683)) (node (node (lf 117110136348821) (lf 15033303136) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 8781650092566125297862) (lf 16040935598)) (node (lf 1946378261) (lf 105015911211163) (lf 53332287348821) (lf 3277079)) (node (lf 29139809902627) (lf 105015911309471) (lf 139103322218715) (lf 15704563818))) (node (node (node (lf 9961593105864873607174) (lf 128654940913716) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 113813212455107) (lf 1613989)) (node (lf 118209782161559) (lf 135802505322663) (lf 6107619411) (lf 135255098540210)) (node (lf 14832607389) (lf 35738221977629) (lf 14564384921) (lf 3326257)) (node (lf 56628540203047) (lf 141300197744825) (lf 9298154428528259072156) (lf 14362402902))) (node (node (node (lf 1450129) (lf 117660227125306) (lf 1450129) (lf 1450129)) (lf 106114751783085) (lf 6241755211) (lf 1071986469458690218)) (node (lf 88520954929301) (lf 31339772715033) (lf 51132995624981) (lf 140754468700348)) (node (lf 14966841503) (lf 106115557138605) (lf 121510733439131) (lf 3342673)) (node (lf 32438747504683) (lf 5033746499) (lf 123710025195679) (lf 12080783412)))) (node (node (node (node (lf 172037) (lf 100065759117336) (lf 172037) (lf 172037)) (lf 3288703019) (lf 1745093) (lf 123710025179297)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 6376005711) (lf 16980484301)) (node (lf 102814874558611) (lf 1531963) (lf 423386199232135190) (lf 3293453)) (node (lf 6644080675) (lf 34638576148527) (lf 68725718605853) (lf 12080685108))) (node (node (node (lf 9887797121271134814212) (lf 15704342568) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 1712325) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 917606) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163571348) (lf 12396644407632502292496) (lf 62129789829168)) (node (lf 4093878293) (lf 846779546229620890) (lf 53332287348761) (lf 3178785)) (node (lf 11611185315) (lf 864796144030826654) (lf 121510733455517) (lf 16912523388))) (node (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 129206375243971) (lf 60480052543558)) (node (lf 7895918115861830975622) (lf 9076653869361651925158) (lf 14430150867) (lf 991288)) (node (lf 4228128799) (lf 68723570810909) (lf 15101272217) (lf 3195205)) (node (lf 819750800901554310) (lf 141300197728433) (lf 6510338139) (lf 1106022))) (node (node (node (lf 1812111379) (lf 12483231802) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 6241755205) (lf 1941613)) (node (lf 88520954912905) (lf 35737953542169) (lf 396363501956268052) (lf 17249042656)) (node (lf 53330676293663) (lf 139101174472861) (lf 122610245001371) (lf 3318163)) (node (lf 10994520702001000833058) (lf 13356277955) (lf 122610245099679) (lf 12886089792))))))
set_option maxRecDepth 524288 in
private def p2465382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161c204846c8e471e2c39149d7880211b24eac027005614424e9c283055127462c686e88083010440b49cf901a16cc40149b78c721ac44d54041900e26dc2a78040808702440964041901e01042db880d135e200a020c9b70082010c2a985d893970a4436b49b7901e139c30c89b70db214b406b87ef1396200c2a386dc9397203c2d9880d0a921b724e3c2990dad26de3fd86df05f21fca409c1850c2d203e4e5880f0082010c2eb8813102e271c3fb89b70dbd271e40b84df083e143c05a87f30fde26ee18786de936f26ec4d287fa92230a4c4aa48139396203c02180410bae202430c807900ea1754319880709ae17ac03c8073083e111c21188170fe61c0428c86df138e0c143fb480f9026244440b880f0fff1bf44db87fe939b0c2c36f48118a721b72407c9cd1396202402080430b1a20342e98811101d24464e689cb1012186403c80750082010c2c686330ba6204c407807900ea18cc40688118d5201e403985df083e111c211865f0c6e1b0c31c85671022112448849cd80b6017435c4917922e157c3f74917861a0bec18387ff0ff6245c3fb49cb92e6205a4c5c0150256262a4e4c6810dd1271e03a80730a6a15043f780b5062e04324dbc6df06161fca34ec0050d3a1cfa30cc9b70c32017402c86030b6618124e2c6c50cc126de4db881693871ae433a49c185260cea4dbc9b70ff6186436f89bb80ea01cc17482f105f61fdc3f78551016a04324dbc9b7102526e633f86e8936f26e440c88170c3216344db861b137a26ea4dfc34f0dd926f617486de93771b6426f807700ea1bb437483430d020fbc40887ff0c8625c436b82910fed26de40b880d0dba1b7c2a482e9136e1fba4dcc61900ba01642de85c70c0126de30c854f00f201d4039810b021a14942848446936b043c2b449b385320ce24d8c0d71259186630c880d1006205c4d7c5430db926b60c286109357074433046198c32205a4cec2810d91244634a86748c33200c4ce85f31012134448887f70c3226343ff89ab0ff60bc436f49ab8b1a26ac3f7854712e926ae03a80731353035c4d3c3150215269603a807305d20c1c4d4498d86021b7a488c99d1006186c30c89a5131a1fec36f807700ea0ba417a89110ffd263603a8073122e1ffc4d3898d13531fbc06b810a931b151c4c649a785d20c4c37085470fdd245e03b8075122d26964ce8043008217642f985d6933b017402c86030c32200c4038817133a16344d287ef100e14e438486e0934b14e403a8073020a268e04a899093430d0c376499f818e267a4cec0c11006201c26785db133a205a4cfc53b0a35267629c851a933714e44ccc4cf0a35265e13986be932b133c27d49938bc6183a4c8c4cf09f9263e2c784fc931b0c34370498b88da162a4c4c2e90dc1261e26c8706930b134c26a88ee93070a24364498187320b223a9c5350dc11c2e3c6870a8e331c6402b47158ea6114c38a877092ff0a04165497d81360aaa499c09d126525ee358866092f30c04141834505511c5e38b803e92ef133c4bac09d09f925ce29a86dc8e130c3c3f947078e121c1a4b8c3590dd91dae04e82aa83fb07e40fe85690ace044408a8451089623ba1c4c78b0ed50e1e1c48049070d25be270858492db023406e492986fe24a24b5c4e709be175a4b2c96512d3172c34f86f292cb24bc4b249678326173431749658de61bd42e6892892c72414235437d86fa1a7c35088f5009e0dfc37b437d8de61bd41be88f58b8623d24b0c37b057d24b62a8892c8c3b1874082495f8daa0b824aec5f9086214c24adc41f0a2525662d186e892af02dc0e1804f0d3e173c37c49558c861b5a4a9c3070dc103a63dd80e9061e1e62074c0e90f751cce399878b0e7d25461498365057903a607486e08e53015c38a87288bbb135c2ee8568928f139c4a3494f86f61bda074c7bb01d21b7a4a6c2730799252e33f86ea92770eac49d494984ba01aa4a3c5f30a59251620d850a92870a2416447398f161ce200ec01f003a03d24a0c177077d24fe14c836b067524f61b8833a92770a6417049398576196a49bc023003e24ca49ac421009d24ce26784fe92630d24376492f8d42013a496c4df0a5d24ae010801f05020ab2494c37d009d249e31c86b10cbd24962c986ec92470e4c1e349218042007c156491f8846244a48ec6950de9246e31c86c89233107c32d45e989ae17a42138518922f0c4448849158846197a489c4df0a9e14ba488c37b07dd1d3e3c3874e921f0a0c1a782a8921b1244027490b86ee013a482c4891209242614082ab0792039c1654247848e07fa483c20f0681241624586f2865f1b5419785849207081419e49018c8e1b5a475c8eb000923fe04a84fc91fb04ac2c248fb818e0b2a47cc1d1059123de0e2865a91eb170402747258cee19f4120848b009d1c66392870d807e1c3438c48f38d4a1982383c707000923c632484690cf523be002803f0e0e1e2c38b469d8f161c1a34dc69d0d36013a476c29306ca0cea231c3590dd510b62168463081523ae02b870b0f1a1c92474c72500ad239e06b852e91cb233c37048e3816a143a470c30110c1237e46d886111bb0c2c41748db85f20bd441948d98a6a233c46bc41f0a15235646988610602211a469c2f105ea212a467c8cf11a2224429e889491a3150c29c88a2919f227445585371171) (ReplayFast.packedGroup 6 0x126c088845507121c5a1ddc72b07751cce29b84cf146e1b221ddc8cf077622ac41b8a3d109d0eee46788a307762134416885310b62144267858f0a361b842b48611061e0be418587328777228c4678a4d077620ec45c830511c9293641c8a3d11610eee14184d70d9214640188a4d0dc20c1441a879907752936018889d0f760eea525c6dd10b50eee2c783ba9493190c34a86750de61bd448281570ba5291e1d082ed148307444a14a3f84e60bf41e34a2187260bf409ac34505560c9c51083c9026a01fc0ad811901461cb439d472b8e5622ec42e88cd115a28fc422472b8e56216c3e386dc8e571cac4558a43106d1cae395883b108628ee29e86dc8e5728ec522872b1481291645c8a43860a1b7a395ca3f050613c43dd87e714860e4c17e834514420aac193832513a60f1c0888115033a06e413480a30e561c74383863f0401290e4468a390c72230251dc283148628ec41c4a4385061b2426b88af148322c451fc53d147b0c143704719874a0e8c38c4a3b89ae1b2251cc7bd102e1d744634809822a23ba036c07100da18523aec75d0ba2173c34d89290de91dbe4048011001a003c3b74a378a320eee1dd860e946b1044002876287770fec24e84fd09f6026423d83ba94670a0c364475d8de61bdc1bf869a877710443ae83bb0e0e18f4215473382ba044408a81870e6600b2518c7130e851d1e0c384550e8e1d0a3b6c70f0ed928be3708a2d945a0c2c180882c945b20cc182884a945728ac17c8305108d28ae41682f1105d228e51588af0bd6228a515c5df0bc62282514c8b90b2622c2203c93d080e14ba513c349078d289610a8724944720ec4c5c53d106d25ee3dd88b90fce2054465882b0c22183c0c0817d12db12f425d871892cf02dc1bc82be92cb2594417830f103d259617d82f9103524fe210865a8f73096c12f81b28cfb01a4256867d0f72085a49ec039006a14ba13ec4b104f9242631c897a8fd70e4c1d088608fd31a9433547e582e204b23f0c4b50d721f7e03286028fb700a401382c08fb3192c14a86d68faf018c02f86028f9f106c223453f8a7e1f3c451854110511f5628781550a151efe30c85bb0f7d1f4e06c82e08fa301dc11e82310ced1f3e29e854910491f3605a81068f971e4429e87ae8a7f22e4455853f10551f1e429884f0a7a216a3e2c2a3006a00dc16e47c38052009c16247b583561ed23dfc5710b7e013c3dcc675046e19f23dbc18506120f3a3dac23303890e46144839105e623e23d8c6fd12c900663dc80188f5f1ebc3e847a78f561f3a3d2c7a70f991e8e3d187ca8f271efc3e347918f661f123c7c7bd0f851e363db878e8f171e7c3c647898f2e1e2a3c3c7b50f111e063cd87868eff1e943c0476f8f621dfa3adc3ab127d1d5e3c9876e80d71e443ad4033804a00ca00dc01b0ead00ee012803a80230044035400f801e01aa006c00d00d500663f280188fa31f5c00c47cf8faa00623e6c7d300311f2e3e780188f8f1fac00c47c58fb600623e1c7e900311e3e3f080188f1b1f3400c478b8f8e00623c4c7df00311e1e3e580188f031f4400c477f8fb200623b7c7c500311d6e3e1801880c3018400c405f80be006201cc039003100de01b8018806700cc00c47578f1e0062031c063003100d601a8018807f1d6c01f40058eb600123a6c75b0ead1c463bf87108e8b1dfc3a240578f0e015a389c7870e251d1e3c3876e8e1f1e24387472f8f121d1a396c7890e5d1c9e3c687808e431e34396471d8f161d3202bc72700ad00fe390803e8e371c6c01f47138e3a00fa002c71300091c4638880048e1f1c3c00242ef85de2422472c8e5117124ae277898a81ab0c5406a44cb852624f213ac6fd12cd06ee178892a830f01b40c3418980da0622051c01f014501be0378274819f00840dd402d805a033a0edc02f03b5076601781d8885300c4214442b806210aa208c023082112fe03884be898301c426040a1803e028221ac03512d909f601c843484f301e426540b9804e02e205dc027017502f601380bc80ef01dc13c427b80ee09ea123c07704f9065e03a8196807700cc01d421f843e091a06ec03501b9037e01a80de81c300d407041e5806e07920efc03703bd038e01a80e2817f009c05f41e3806e078a0f0c03703c1071601481c4833301d40cc49d7890e275a510c18505fe0f2250fc1570bb201341c64a1d88ce160a50dc4670cf528662fe858291f70bbc47d4a178a92254a50ac14507d1284e2a486e0942310542054a0f82e20cea506c4d71121282e34d86f49413083419c47238e46015a503c237043128162d48a0386be1bb2500c14105551c7e01f877f0e3d1c2e38580048ec31e243b049ff84260ce23afc78d0ebd27f635486be836306c40d7833893f7164c37449f98d021baa4fbc233067127d612b834083ab075431e866093e7132431649f1842a0ce2295c6cd0a5527be217852893db139c36b419982ce05140cc49eb919e1b724f4c6c30cc11d96232840a8e4b0d0419c81490e490eee3c587648773160c1208149120a013a172c3bb00ca0ee216ec2e50d9e0b72491c2731245279e2e885cf009d27962e585cd009d17862f08615093a14624f1c1770779278629b899493bf0b0415e8153017503561d980d505c1252601b894893bb009c015850e93b70a0c140885e93b31fa403544098b0a)) (q (ReplayFast.packedGroup 6 0x2aac415401d8e42281400e856105060d3c4df86eb0b1a169c5268aa1037624844e982ab064e0c94386871b0e3e06dc03f8a990ee61cb43a8805100a605840ad80a304020b2c34088710a9214720ddcab10f7606ec3d0401d8ac20a0c1a789bf0dd616342d38a4d1542007449089d305560c9c192870d0e2e1c4c0db809500fe2a643b9871d0e620144029815b01460804340851d0a922a9a28ec4c10c2900764df85db0bc618243058ab1003a1eb4528879487f32a740518119055e05840db851d0a360fe43874ab18bce0a0c1a789bf0b4e2a641934721948622722f0c49303ce2ac442183a1105e1e6c41a838f063e2aec174830710362ae41d0839307460e941c7822b906a20bc40d8abd09c21f243cd87990fe20a0c1a789bf140a1bac2c685a7157e20dc2f087210e1a08ac55b4abf8aa20ffa55ec5db0bc6294441b4abb874220bc1c9838f142620cc3cd831f10360c543708ab98a7a20dc547c6d901ae24b454782e0956f0abc0518ab580fa136c28d45e18e6a1d0447481870c2a178424e84db005a1472559c6b111812ac60f3849315462abe4df858d06060c14415889d0aba0c1444e8aad89c2235a1ffc6d901ae0b8449682dd05360a7428583ff006d2aae2ed85e314a222aa554c58d137d19a6334820094a31b645284aa78a6a22742708aa5883e143a551c283069e26fc2c682ab012a2a8c29a86df113a13842864aa385060d3c15580950dc222742708a209543205440084e10dc22a7e29a88d6953b136c041851a953710642854a9985062934155871300fe1cf408c4a9782ca0c9a54ac283069e29dc52689bf064e16ac54a87390e2d2a561418a770556026408c44938926079a539c5ef0a3529162f785188927124c207883a89272914207c5a3137d0ee6391840f11d1079e18f81e7092620b43cf87f710ba29cc426885b03fa273442541fd8b7a1bcc37b84e103fa0ee2539ca7310b52a4e42c86a910a92a460c283c895071bdc54186f494e7217442985430fee1e7c1be8a2e881f1c5c207870a8927079c24988bb107629cc44382fd151b1b7c45c4a73901a1ecc1be4493892629cc54644d594ca25d4269c4d309aa1c2a546c845151a0c144664a8d94c22332539c49303ce29cc54687f30f36210c1be8a2c951b29cc18282fd14d62232544c5db0bc62a22539ca8d14e52a3e14d829d085e1f12546ca6114d71ef45354a738ac21d3c5394a8b89aa026427e440f89a6103c27d49dd8db22772544c8ab09ce29f636c80d70aae14b23a7c26914c22232134ca4d14ee0a0c4908393068a29f41e38327064a274c1558269033a02644d781190fce1cec39e870f0e9e2a041004a7394e620ca543c537099e14640188732950b1afc35e826b12d92a0e35088f49503134c53fc63f0d9129ee325820b0ced29ce1a283930ac2274c53e8a7b14e529f61a2817f079129ee1a5879b0fe60a0c110832506fa0e4c4194a7394ee0a0c1c98345064e0c944e982ab00fe29ca53cc4cf0d9129de141834d14eb027c1554a73833a046439d8a718e5e033a249c1e709262632537c011001a00da536c6430d32196a510c41f0a21124e51084e10b7a27542498a6f060a0bf45364a6f8b7a1bdc1a184e113aa0a0c2b081350efa29b64468a6b902e0df2249c5bd0dee0d0c37984e113aa0a0c18f87f310860ee43be8a2d03fb0dfc4948905092616240fe85108efb0aac37080950a6a143209ac283072604d22d8c03f0efa16c2510ca2110690ee637b86f307721612510c7ab10060a0c2b0837d144222023f2c4ad13ad07f604387e483cf079c0fe884d14d3214c4d7885a83fb07f4533ca5b1171297e206850094b7290c41d43bb8b1e13444ba41fd83ce0eec52d8a5f03f929962d285a10e1929361418a4c94c70c14530c5430dc1297e5218a5a83fb07f44664a4987ea10424c2c1b703722612133c52f0a5a10cc300806503c107f6141831f113a1eec3f38815116213442c785df0d9215a42b3863702220454089844903fa231c52486950dea1bcc33d8157046a096c2e98217092206ac32d41fd87fa07f4320844b089e199c38587070e2e23a41a581b904ce08ba52ec4d309aa1c1a34ec69d030d296e41a883909a2163c2ef88430a8613f437089530c2202541748a2b103605e42ab8a5981ae041a4bac54512e9295e51586de91cf1b644734a5189be15444eec0d70a5926c626e86c8934b073c0e588ea83cf079c41d88b91486214a0f3c3bb03ce21744c6c8451147290c46641e783ce1e7c3fb885b1146215c42a86b10c721b742a4881d0cbe1b7c2118a2b122b1b644d841e794a224544c6834507261ef440b884311460bf446383c713a6079c484491594a2137c52b8535122a205c421888d148e28e443886b10c721b6432f84230a5214bc0ba80d70c0200ec253841f088d245626f853513ba1b7c2a48a2b145a0c144d2881b10821b643ae80d70d5220fc29786391229295e26f86dd108622345238a3910e21ac431c86d90cbe108c20f854f12261f5428780d901ae02e252ac843147e232a529c273078d29464608a431079293e06b82e0949b0d2c51bc1b905511ede13987b691471a5445189e70de5258e01782831242072c0f3870f13a60d3438d48e584e61b02451c6a10c861bd411f82350cb619dc33d8419095e258a395c6c90ace15a448d863b08ea) (q (ReplayFast.packedGroup 6 0x1b2448d85670ad207cc31e863b022a00f413780050d821dc425d8454843b20ac44687e70f760a0c10e88b109a2163c36481870ace15a4545811308f5087646588c10d521f9c40b87bd0f76099c45584cf0d92246c31b88c70e661a542c68a011252107423081e78cb61ed433d41c981ce00740dd889d102a1f9c3dd8843050629340e48aa1116213442c783bb0e0a0f0c0f988c08393039c0dd889d14ee210c52688cd0506232c13485db0bce179410e81c9151a21c41d08ab10591072607381bb0506210c466889d149a29dc46582690bce179410e88150fce1eec0e481e710e107262f285e714ee293414183a1059207240e688e914ca2a2c1dc421d902a1f9c3dd809d0a8a0ab446081b5036e087435484d5081a2a14474867f039e196c31b866084d3210c44e85610e9e232c53b82831182291c3548871096220ac13388ab119e09a2133c3151182139c06b86d904ce18dc31c88c70d2a1b5c14e829b0f1e23c43da84dd882a196a133c6d909ce205c32f86610846071c29982e305ba17fc2fe829d05360ec41334269850629dc2588269149a20543f387bb099e14644cc891b084e03bc463858d0b422994500871714e20d0c39c824b064d12c640a87e70f7602742a282ab055a0d0c10e84b112ea246c2c68a01118d12c64c284f5097a183a133c0110f1d087628184ff0b4226120ddca43026b26bc41a40e785060c7c07385db0bbe178c09a8843119a22c445581bb06062aaa09ac4b1142e039c2f185df0bb60a0c18f8a430c12206c41c8aa7106d039e141801d026a099c42188cd0f7a205c45880e710562304523887109ba08741a581b913ce0abc04a855d12b5137641588150fce1eec466870511960f0c35484dd12361b240c381f3118e18f431d858d0b221c5c38f8a010e0e1e0c3488343022a2a141d2832689bb1b0c26b865f1156108c48a41f38d92061c2b4872b0c7a18ec08a81130d3a184a0c3c595157503be308860f02ba061c25e8a3081cf22c440a87bb10860a0c00e80e5060625f452688cb1182291c354887101ce137c36c85b10a6a235c2c685d10dde247c156809701de03b40f881f30c261cac25e84dd12c5247e26f81b5083e143c32d80b90c6e021448f865e8b630a0c181897d149a232c35480e709be039440a87bb0a9e235c2c6897b0c1e073c4f4872a81cf232c07288150fce1eec455853f09ae146c36480c3018a18f431d80e70e0e09ac38b84bd0d81039e465830301ca20543f387bb12f625b42c886150e2e039c54887068963290c4224267826a285c2d8801d063e290c3cd87050dbe295c36e82e90a6a14f441b84df13ba1b6406b8267125a0ecc25886008b63290c40d4135931a2b0409a882b0b7a28a209acac1108615842788303026a2234465884309c216f44ea856111821aa454f88cb060629344be80e5102a1f9c40b87bb09e20a0c2d88ac3150a19fc37c834312520c9c2398a988b63232c07288150f7601440be897b0c2a12f42d84ac3919620543f388170f7613c41d283a312f616c4239848312522a1437c86a70d2a231a560c5bd09c22b0450b87f710352b0627085bd153e28f255ec29b12012aee08885688e8705c42c442678aa2099a02bc0570e852ae60ee82de956f051c04380b88377177c45885e31156176c0dd882b05da2a9e2a88aa6956307444604aab8a9e2a9e27085bd13aa142c286896f0b0602540a38087025a100424382ab00ce01641a1846d0d361be21a6c2830699257e36c80d712be2772550c5df1072224c53188b094031a5437c434d869a2802548c1b705592a3e34a865a92fb0a0c1a6897c951b14d42a188cf14d320ac4ecc4e713b9079e51e8a89105500760f3801d13b2214c428859314d2213418f885b1262212c36e86df0f8e15241748a2b0db220743e28a511227035c48983b1076612c43a3422586a21bac112832494e30e941d188e893b300740f38a69109a214c416885b13b21634514881d061e284a514c4e10fed276642d8853063e24c442586dd0dbe1f1c2a482e9145620743e28a5107620ecc2fe87468fef157446b47c58f3e2a3c3e347c186922a423a3c7f7001a0044007878a88f70ff4308860f030e126c39f847b0c821c1a00ec01d03ce27643e0830503ce0074514426789be1b6406b82dd05c20a6c14e82670f8911ee27d86110c1e11ec3a34a29945226fa4ecc83b13a70fe441c47c1951a00740f383f90cd11eb626f850e8f430c543cac0d70db20b82334c6df1161124e22a8771007e1f0400243f98b2626fa125c161010604620b1c1631531020603f808106521b241258668803b124c0f3801d1076225427083f88efb0a0c1a789bf0dd6120c52685e102760c9a1fcc3f9060a22e21fcc3f9117117862d787130ef50fe644a834f050626fc2c6877c803b124c14181e7069e178400e87f10f320fe44df8a050dd60c9c19285a7044a1c6c396872f10861c8618382250c16028c157819d019d182e000807f019e0aba304ca2b060e2af440d43f98f321fc4141834f140a274c4df8325044206742d38a710e350076141834f0e42007417482ed060a0bf418181bb064e0c94141834f137e2814375858d0b4e0894270856110e21eec3f38815111a20ac38d87130e5a1cf430488ab153e0fe2304c8170f7a13845288abf0bfe17f41d889d88a3b003c3c741bb90e2) (ReplayFast.packedGroup 6 0x182c52182ed10e20c0c41585db1162276445585f10bde22c430483031056065440a87e70f760d3c4df86eb06a21634345862d0972044c2d6870d03f90086010808102c70d3c1334081948620543dd834f0506181c3be8a97152900863058a4300420c0c41588150fce1eec4df835102c60e8443888150fce1eec2ed8113010217bc4ec88aa804300843054163916217b426941138a062272010ca430c0e29341d08871102a1f9c3dd85db069e0a0c4df86eb069a1a2c38987190ef617b42f785af116222ac1128a68800302741a78283003a181c0dc80010a6a058c52187bb0fce20540db89bf0dd60d4419283270d161a0409d870d0e2e1cd439c802106060bb441585550ab622ac44e8113049626620dbca43036e07b6181855f105506de2ac847e82c728f44654055832a0fd2000c09d069e0a0c00e86070c1600040b189bf0dd60d4419283270cfe1a2c3408021060a0c0c17688ab118e20ac4388643032a035c36c83f5128e025445882af0b3206d448c889c804304ec141834f0042243c36f81b7102a1c3438b87730e3a01541004163871e0e840b182e9060a0c0c3de88ab10e220ac36c80d705c20b7436a829b053a14bc217803682c70e8c1a7828312420aac52680950dbe26fc3758815115616341a6868b0d02058c2cc822f1139000600e809d0c160d3c1418607068a0c1418182ed0f761f9c40a8001137e1bac1a88325064e19fc345868103ea04ec3868717118e1cd438e86430226178433b84cf0cf612bc36481a70402091435c411389ae044c08a86c9005a069c28f83fb0e0d00061d183a5068a0c1418188150fce1eec176834f0506000444e84cf137e1bac1a880a30b5a16ac34086ad0e261c7c39e87370ea20ca42cc81ed055d0ca6267809909f2103a0f6c283036e07b410086c106521274125851e814726fc1a880818b5a16ac38c4001868a0c1418188150f760d3c14184f10a0622c426b86c90c6e26fc37583510b3a167c33f87170e261c7439884f5055e028c000808089eb06d448c44d38b3a167c38c4345869e0a0c49082ab149a0d1423f86df137e0c9c40a889d0b5a16ac27b84f90b321c5c28d8739049511fe23f86df137e166444e447f874629341418921069e1b7c4df86eb102a22742d685ab0d02058a215c1150222028a1fac31514b10d161a782830556025420f8aa90a2507f626988e882b7173437b40ed89a2246a04ec01d0c0e027442181fd106628b41c98345050625e415586e1064a0c9c1e4819d044204dc0ad80ed019e06243a2874883fb02744228283003a07f441b85a7106a1bf43cd87f306fe0df441f883909a20fd20fec6fd0f361fcc141831f03fa20d4267837f07ea20fa0fec6fd0f361fcc0fe875d107220fc26b83f5923620f21a5c69f125d0326064807500f2186431a42758b8e08be26f850c839306542aa89a8813b02740dcc6090372232c2d8888c8373182436f409d89ea007404e85db148623340dc88ab0aa609d440b87bd0f6106e62f58a6b1161032603a80790c65027627a860b11460a0c00e809d14861ef440b882b032a157c06488ab0b4e22740dc88b109a20dfc36188c6837316dc2f9862e81930074521831f05061c0c44e84cf102a1f9c40b87bd0f76181c364837f14d6231c45886a71502246c32081b903f2199c225844f0d7e1af413584bf01921dcc04f859b039107e62b68567022a04442cb88ee83730d2c0dc826f03f21a14117405580aa12fc26940c98e1a1c5c3b388e90e0e10ac064851e86ff24741bf87b0813b0a0c00e831f06061a74526897d013a22ac2d3889d044a0d0c535891d1162231c156c4d10d85027640a87e70f760c0c381889d013a14ec4bb84cf13320ab427f86c9018606dc1fa847f11dd1c0e40b87bd147207f445884d70d87246c460469d86061b7a305ca43119516c61c985b089eb13d400e4609860a0bf444645b1868a294a2d3c5530b8e164626f88d68ac7027427f45198ab2140e2d98aac89eb13d445186fd148622341a28a5489eb0e4c45186fd111a135651686de89a71abc13586c089770d4425d87170b4e1a2c37444bb8b520d4c37644b185362ae21a8c35108f71a34375440f805a146a1ddc309030a0f3200ec01d10b6214c1dd89af10990fe631e81cb0cc10eee00e885b105a0c7c1dd82e9145a28ac187881d14961f1c3e28a510db2244a1ddc01d0dbe216a1dcc4df0a9e142a134c5510a19015e02b818884cf26fc1418563064d058e38f8751069e0a0c0b1422b8d161af208cc60b02310896181876a83931d7c26986c9149214020b1c90f02c6072210ec4d90a3107ce137868d0d7d008600f8021055d01c6038896c83930ca40db820083770e4c073c345147d00f63a18582803b00f400e80e7113a103c45c40e7803a00f445c81bb003a00f442180e709e22aba073c8b901ce103c44e40e79172039c0ddc3f91161007652d803d0dbe0c1400e840f1069007636f8305003a00f437287030786274c27883050f321fc4178830714560ba41a78283137e281437585a70376089419383250e361cb43978720837726fc2c684e109e2206c3cd838f074a0e8c55f898b0455039e2788aa2807b299c07381bb108623340e482ed05fa0c0c438882b007a2a24550403d919620ac446889d102a1f9c3dd884305062304354821d119e099c45884d10b1e)))) (q (q (ReplayFast.packedGroup 6 0x1bd23bdc69b07061bda3b8c7fb001e003400887a28ed7191432387a2868b13841a2896e8ebf1fbc0078011001a1e222d0c28105d60b221f8c4bd0b42264a112c6d50d9a0b7c171817301bd08761f8821c800f001c1124163800e058a122c0070489028e00380a28697001c1a54327800e0c9a3aec00714151d66003875c833b001c0ce4757800e2a0a3aac00714dd1d460038a2480c3001c030474f800e1f5a3a4c0070f7d017e003805e806b001c01a4063800e018a01bc007006d1d16003893c8073001c01c4407800e101a3a1c00713cd1cde00389e48e4b001c3924735800e277a1bec00706f91cae00387b08e43001c4944719800e23d2381c00711ed013e003804e8d37001c34d46f182ae052c19e46bb8aba02e2312c0070eae0dec31286fd0f1e1e4435d869d05220af415f89af12ae1e9a34ec7a30d3a1e3a361c233042d1aee31286fd0f221e3c174831714261e22356c23900ed18961bd878f129e1bd431282910f461a7602287808c4b001c3ab86250695199e4de82bc8c4b1bc42e885cd02aa1e9c3c882bf0a8626221ddc27307750dfe00386fd06fd187606d82e08a07078412f85028c331bfc1f4460b8b0617c625a867485530c5406b893a8057035c2aa8946804b0c5406f4007800e1ef2005c25d03c1002618a819507c9001e0058009000e1e0436f802505d20c1401541a38d52198a0c6c18d0c59066e0d1819b055113063218a8e893f185c24f84c08bdf01f447745ed8d760f3a2d8c5990dd916be268859909f90d561aa8a36844f0d541548227078d15962a887ac8ac7168c4b8451f84260d02281c2570ced13e613083be89eb16644b844d3839a0b221cbc28105d60e5c06682ca88ff0d5c53a447b80fe045a1e8c35d08f50e96321865a86c31c4c3ac42a38b561ba2016c2a50059027616083d10585011e389875906c1011617c86de80571f6c3cf402986ca0ce2013c25500ed009601284f50f650096003800b001202743d183a508fe00ac3d58299052200a40058009000e1e3c0238045004e009429a84d30a721e5c3d781c901ae0a8c1c281050c4a1bda1d2c02b0f56001c0058009013a1e8c3c78027004a0e943cb847f0a6a14e43d780d70c3a0a8a23fc00b0012001c36e878e874b002c00480070f1e02743d182910f160c1c26986e2805700a436a802b004e171c288413d879a04f41e343a3828604fc4c842a38d9e1b541d1409d89f20b1c014800b0012001c3c782e9074a0bc43d2879f05461f0a014c007001600243c984f900521ecc004800b000e0e943d282e90f1e009c012847f0f460a443c586dd060e027223fc0090016001c1d287a505d21e3c013802505f61b7404ec7970a6a0272014c02908fe1ba2269c00b0012001c3c786d50056009c29a854709a50e8e2aa852c80531b4c0158029074513e60058009000e1b7c3c743a580160024003878f06020bd41d244f580160024003878f0dba002c00480070f1e1b5401580270a6a150c269c50f0f4d11fe36a800b0012001c2c685a313aa1e9a215c17702e20cf2207c27313f90ffe1ac82a887f70d6415543f5899e267a1d2c7a305221e7a1d1c67f0cb50d3e1a1834d8b461bb21a2c4ad0b110a8e004800706f60dac15143298a9a08ba193c6990d2e013a192c1d10c760b34065870e84cf02d415f424b884a109c475424587020e0c02742258dea1bcc1c0838312190886267853b0ac5080619d8235068107f64e0833f04b2281a0f6c16b032d06e6406800f001a1e420d3c31712a103760b680dc833f025c14382aa833b143428781571269058e4b3890a827718e447941198caa195c24b411388360ee2051c00f002200d204ec195021902062688568805b007404e8001108200b404081131085020642180810146176c3cc87f1069e0a0c4df835102c616ac2d688390e261c7c39e8749027628ac183881b13b220dc2f88119064d04ee15584f90dc1028e04087990fe20d3c14189bf06a20c9419385990b5616b441c87130e3e1cf43a4824b014628ac183881b1336067a040c8430f321fc4303808081470aa40ce8221019d02061a78283137e1bac1a88325064e1a2c09d87130e3e178439887490aca1b240d380cf05520abc183842a805b210c0168113108202042ed83a1105e1f243cc87f1137e028c2cc85ef107220dc4ec881b036f151c4a94081906a1f243cc87f1069e181c4df86eb06a21a2c040859f036d00b6421802d022714d437083070abe206a016c84310821b7c183802d0fe21e6440d83a1105e0e941a78283137e0d442cc85ab0b5a20e4386871f0e6a1d24089819f906e17cc4ec4113899e0ca436482af033e033a016c8351086210436f830710360ba41d0882f071e1e6c1a789bf0dd60d442c6868b022607b441b81b907260e8c1d083a50f921e643f8859f0e1a1cd43aa806f005a134a0f6c4df07fd00b626b86c1093a126c28f856d022a00b20dcc835036f140c41c41138d5220f2040c5e10bda1c62010c63b0d91000604e801d0002182c5218021010207b40894081948602040b141139486020440a87bb069e0a0c303877d044a2a5441585f10aaa22aa040c8150fce1eec04080a30bde154c45540818ab22272010ca43102e176c01082e906060bb4304882b10e202042f588ab12be1b644ee80d707660ec427584e90a621e3c218800e8103) (ReplayFast.packedGroup 6 0x6c3b88133077e0f0c30787a70a1a02cc05b880f0ebd183e2d1854314c22564376860f05e211f44be475382da022c071472b89da1d4a0adc6fd02b61caa507c4e1068a275c2c44a0b809e24fc2984a09892224fa503c6d30581202605a856482ff05fc1e64111822220224f6c30b14a527a6068831c93cf0d0412b82e68ad7153c2b549e587560cea4efc0d909d614ca4eec3b300ba0a4418883b101460b8a4ecc011001a003c3d749d58d021afa4a2c945009d274e2ad89490a1926f6218852a84a3094403b493b862a24ea298c0b1057d14ae295853092bb157c14886d91032035c52780d512ba017249fc37906ee013a40fc5850b06048c230804e83370e6431d819a8bdf0dcc50442fb85f6208417a881e85f70c3417d886083db18d40f6862a83370d64175828105920b2c4b88463044e0aac0cd8141090617ba3cbc1c10cb50c8636483210cd9089636f84df0f2e21dc17489bd10ca24fc11289cf805a213a112c6d509be139411284e30f5e02d44e3c1c1058124fe26f82e90f2e21dc27284e30f5e1b540d48837005a0c3c49f884e937b137c17c8836935300ec22342118422003a4d2c53f0db924fe16080b51049141e2838381070624fa283c6d505862694283834b0df1269636a80b70585267e1b48367009d1416368865b084214144cdc6f913270dd41b9804e931b1bdc3798375069524fe368804f069624fa3cbc6df09be263443282f10f2e213a4c6c4df131a213c1828836931b0ba426f84e509c61ebc36a86cd131a0b7c1d5898a931b0ba40d48951131720dc18588828f2f0ba417a82fb110620941b28796922b08b448a4989825e013c0b78373130b082419c479b85d20b04515404180821e6a3d8c0410f611f0e02087c28f9301043e4437f80820dfa003c041000d09160208244869701041a5432780820c9a3acc0410eb10676020819c8eaf01043ab475180821d42007c041001d0036020800c80230104008474380821d0a39bc0410e6d1c96020872486fb01041be472b80821caa390c0410e411c660208718809f0104027469b80821a6a4bec22d008d25ee02085bf0b76013a0b1c313016a058a0cfc2ff033d25e632286470f1d147602080110a3925de02087430d4525b617a86de8f8b01043e241638082099c1608163047e055c1c5496380821a6c33b495f80820dd41b9832b009e1c64230858692af21a44d78870929f05dc5074949808217142e4804e928f19ec33a825b042d24f6020800f001a00443bf493584b2085a3aec0410b82170c122875c8ef701043bd86f288cb005c2328218925f0a8414f878a91f705b447d492d829a065a486c20d0ced15ae218852888f705dc48641658ad6159c0b2847a8077010401d492987420a24167417f82fe01c2489c1f50cd924362fa874691f7022c09640a38082003405148ed894a121413c48178082003c008800d0f25203612f805a8fe7036c296405b8082016a22bc64908ad1f4e26f8912880f1b2c20346b7853a1f4a35ac041028e013a0fcc6b500d21ada077c4d103f101b603680ee849700c412547ef805e269222bc45711d90d5617e83548cfb12d433e44078da2101a3e9c6d90fa51f5e32587d680571b6401542758a9a09d2361c1ab0d85037604580dc8eab0104007800d00221e9202ec0411291016e007875480b31b644f64041902e1fcc02e805b00b2010452187468083205c02086dc845f168c4f04041902e01044068549045e1fba39ac01303821cd22d0c39903a21682479c29f0dad206614886d901ae0c4c17140b9802602e2407ca170e8d201e1cc85a086c70dc437c436186c20d8a401c2150ced08be020880d0a6a150c29e890d1006201c05a822e8c2f0a041664615850223ea114c015017101e6114822d079d01d6241847d0c2d01ce273876e8083205c02088030ab201cc03a80790c5a017402c86150b2218123b7c6d9138d1c2610b85258d7219da064c013025901ce02088030b66203a020c0730e1201e403a805b00b2017426784d1100e01043b785550be618b2039c7090abe149438480c9103201d4039805b00b2017440b88f3008218543b7859909fa02544de810c8a4b032440c870900f201d402d805900ba14d440b88f3121a201c31686150ede166426889bd0a4924861ad891f8b5a1bb2292c07900ea01cc086810b012a149452f8446923313b436b48fd89de23f248bc1c105851c2640b87ef0a8e1c2437049138daa13ac3ffc0bb05851c2638487ee819303243ff88168ea711a42c140c98192205c48b88170ea6032230ac07900ea18b42f989128bdb17b430a491584520f1a489c8f3100d243e095833e921b203c020853d0a72273a357c5990dd1077e0958588836306c40ef43fb85020fea126c3a70d5e09ac0e6824c9217138c54d48f7821a042c04280e291eb02d428648f380ea01cc02d805900ba1b7c36e82e90a72150440187ef021a02d43a383050fe523b634b84170cea12cc20548a38756214c0a388ec90a70c4415f47fb90be26dc43e47db85c6002c17047d7842a19ea3e1c2c1057a054c3e147c985260af43e2c36d06de013a3e1c241009d1efe14f82a10f451ef619f857f0cf51ece37486ed0d160d4c38b47b18d9e0cec1a08157046a013a3d6c10f01011eae323865a8f3f13bc27687a28f3712540ab804e8f2f0a4c133477d86e6)) (q (ReplayFast.packedGroup 6 0x1be419ac37306ea1074027432b883e0caa00cc7a30f1a00643c088e10f0d0cae0a88657036e105c499840d0f260eac45a88c91186100440b84ed002216242fa832b02460cd4467880f14d628c2464c8b511fa21f42768816916b139c43e85f30bfa0044006878f0f231e9c4d7879090fb23f420085828f2724cc3c983be882f01a412c825314de275c0ef858900c20cac091841715211e4e327887d12660ed40398793082a22d4461c00d095a077a45ac78f155228ba3c9c64f00e60a6432b8933081a110421f841d0f8a1f243808a5905a218d43c986d683bf13bc0ef487d91fa10042c184ed09ce205e3c783d38f4e20443d741b7902e0f4c20f81b690f7232443988c3136e2112423c6ed0b4622644fc889a894b211c252884e908f276c016887d147e246c43d44a59092211c42b884d14ea21520dbc933036e0f0403489d702a229bc40b8657094a1b3c2c48a65013a29a2252c1b714d2054440b81b7094a24cc1e0806913ae29bc32b8441087e107445a893f0c06289c3fd48b58cae110421b84150e8a14bc14b808501391fee1628a650b11129649983c114de193c54c447b90f61fec41841b7902e24cc32b840d076206dc36686cf0db2129420e8a4908f5129649986570b0622d425241b7902e0ec44998151081a06dc45b8aa308f52aa646785f5002200344ec8aa78a721e9a23dca4b0bea11ec016893c954727742fa8a5f919e25ce36e8a30916f0ec427385fd152a00344b9851c836f205c499865702a222dc36a84ed09de22d43c787a7006e00d43c582e3036e0c543c448b78c9e054454c44a5881a275c252844114bd22d65248311090e2a5c5328586916722dc45988b510d2238441d4a9f927e0b0a40bc41f102d2a46121804e902f24cc1de806913ae054453782e50cae205c36c82d10b12299454b8a9e939f273c43b4817902e2a4454fc4d5153d2a460a88933077a29bc1728441086e1054548852e902f05443278933077a29bc4e582e48f27133427684ef0f261e9c3c887af0a6e205a499c06713ae24ca550c8cf0dc628c254fc89d10fe231c45588c110b60a0c5384a998dae16142c180910803275c2008062952f0a441604a958bfa1b64008800d0e892a4606c8060951f0e1c1214a8d86d61be2544c7a70f1e20444ec48e183a204ea469c8d310e20bac44648d391a62382542c29112c12a0e27684ef00c529de0a488fa944f0f5c5134a65810e299253ac28914e3133c48d4a31919e227446688ab099e28c2537c4ed09de0182513c3d50c69283e44f89af117525be44f8811115913fe408889885af012c026838a82a30b5c0a8896f001e13fc3238657068913fe16b815112de13fc007496f82ee05bc4b744ff89fe01940a884e1002611042868a65141d13fe3258a6682a30b5c0a886470cae0d14007812902ee161c4eb82150a490d1614f825d05f7083c0d9415985f61b7a0a8c64f05ae10fc21b8441081a195c20e834513ae299c007815102ee299c007816f02d205cc2958585119e133436686d50d7219dc10581af009e289c172815909fd29ae51586e289ff007452b887e82b324fc15e815905d2025437184ff1139289e4678173071e0ecc171870505d21bcc37188cb108621fc44688cd04e6289a533c26104b219da1a2c34514ce05dc007805d04b206cc14a829b14d3295c000c84310fe000442d4a678b0e0474007805d04b206cc36a8582868b0d14499c17702de161a1a2c013001e017409682590b121b540d942d785ae24cc220806709c2004c1a2850d14cb051c096493385ae01a4033840d0cae24cc22c84ab094a12b422083c1077a0a6c5248a5b149a297e525862b07b618b252dc4e70db214a252cc2bd05860c4c49646e18dc2296436e8539106e22b445288a714aa220a52cc8c11086223446388cd14ab09cc35289d48dc3232c420888b115214e418586e094a70424085814d017929464668845008a21ca527c8991212225a499c2d700ce01a41e0829b077a195c20689330bfa17d420e8a491496293639086f8949728dc00e8a3e949324fc523c311057928fe43b84cf10e924ce14d865700d2019c009840d147e161c0968049028e05240a282c3088210fc31680770df21bfc1f782e9062a233c371889d1156216c499882a947f139c36c8a3d888210dc29443d38df20f4c3794a29862e099a509cab3118d203e0348067057a0b0c05d81a706260efa307c8bf1212231216bc41f0cae191c14f840d0c1e17f425685f512a628dc26686d705ae1622307c6570c8e10344078a13088210dc21f8a25145213343078a37919e28dc51cc6dd119928de46786dd1463227440b88b894530a7c36b858505af1b6c19b82d7036528963eb8a1783f212da509c6570c8e0a7c03484e70ede161419b81e50365183e315862d07b6183a2f1c8ab0bc622e24a9c6f90de60dac38248178b4613ea407c80f08b2266a407c58706561be2307c459044b266c38041518bee05a43164133844a235a081c2e905e20b8c3b8406b80920044006803302a205540ab806b01461b3c37082e9057e040c3a389530ebd01ae008800d0066028c29a81050ebe151c2a487a712921e4200dc1230db21b3c18f84e70b0a176c2f985ff0a4e148c00681b90a3a01ac19d86f90036205a035c00d00661f140a781530e8e143408287a7036e1d7a00dc00d00d6) (q (ReplayFast.packedGroup 6 0xe1c32b864f0112110421f87bd0c6a17dc2fa814f071607b411a89db062619dc07b880d05b929d636a86cd05ce016c52a80368a772094455889d0a7620aa412c825112215044114a6b8a3a1dc63aa896d0ee11e963c787a512da1e8a50ac149142905160a283ea825b04b40a28441087e18b252ac6d50d9a0774173421781562a7a0c7c061042d04160c78104916721fc42188c1111a0e461c88870908f0d0c52888471165292e14488709493021401a45ed830a17b225ac12d042212d42c3425b8cea096c33d4709801e1c2208ec0650d720472520c0650d7128fe4d78868943b22dc51341279062290c424411d823a049c50e804e93d30b9c16f89e9006928de00e84d510fd28c636c88bd0dae03643258034945f160c4af8588943b29ec02f4a1b94ca0b0a170c2e105be00d40ee80a2939f0c5c085495f82e22992462c5fd0bfe1b6445e86b7014612c43a248bd8db214ba445c9650dbd151645c882b0a8a22723dec441087e18aa1bec37d0d521a9c45e437d917e1ac44624089882a022213dc68111150546106867a8113107c04440dd81ba14aa05fc2930f7902260a88441011212443278657086e10fc13d85b90b6e013c49981f9017e1b5427785770aea15bc25b895f06fa238400c84d5068a0ebc007495f809e1f143cd833f04120062499ca67041a19f633b867b07ab119c35c40bf8b6e02fc1e0c93d06fb0eac19bc4d5066706dc46640bf8b6e0a4c3e287c912661b5c16183d505a21c0405f831a84f71244206867d04f6133436a84e709de15dc2ba856f0666299c3eb867500c61ae2199c1f9146e12dc38c83730eae0cfc382825904120ebc54442d990221e9a13dc3c114ce269c13d82d908ce19ec19b858a85b3299c35c86770666255436d852b02e6028a13dc3b705320eac4aa827b05b20df42ec8a1f024605542c5833f0126119c10a806b0f1d0f061e0893d94ae238646388430f1b23043aec8cb11c221c23a4c86d0d0221ba33ec4910526086c3e485d9000e0f5c38243c185320eac03986d70e0a0b443e483c10e320dcc3ab43c1919e28bc518437d8e32257c1068242836f231c42188c11196295444640bf820218ca044c1510c9e022453380bf002e06dc33e8177002102fe044864f14ce195c0a8849108820f0427085750ade19d433d84370d722a0c05f820b009e16e41be43c182a21104044864f14ce1d742d9897b127a05dc3a483c1116a12d454a86028ebb054422080890c9e299c32b8491086e10fc4d3875d0b7216dc027878d078205cc29586db05ca26fa3c6ca5b0f1a26fe5138001116f20444e7478d925a1e3445b49a78ae219d425a86b8927b02243278a6702a2107c3ae48b793960b4454b475d8cae193c2488441086e0df41e081730a56065c36d82e486fb296c0cb8291125a086c382837c87b321fc4df885a836f13b40db437d8eba1762172c6d70fb20a5c02f41b7802a11a40db4089882a022216ac5b9009d022620f808902ee05442b786570c9e12442208437116e1c642db89a705ca0b540cb42e585ca0f041be872107b224f24d3c245000e1c1449683d9078224f612c8242916f05dc4998a27000229a440886df145a273c45b83b10bfa003a499c56f0b1a23444998291052a0a5c00c49338dae1b6c16882bd0686286a468c56f0be6176410d88c98d9e0a5414b874481131054044480f90b2272442b479b85860af418980ba813b027449f80bb0f270c5c15e421b82aa055c1614089883e022205fc067101d022632b864f02a212441c78441088610dc21f80890e3216dc2e18793017e0df439083d907ae090c0cb82bd04b20a5410d4197919e232205fc8cf0e0a001c517887f1086232c44680bd81ce216a044c491017a0b9405f81550bb21e4c1ea84a5127e0af4044819687ab0f541eb8632817f0b9405f85b90f261294468809c8f27139c3c940bf85ca124420685d9029602fc5188a4b0f3623464688197852a006205fc4e70a5605cc2c583c100d2275a05ec491032e05542ec804f0f1a24b405e80bf010a06544d3492d852229223c6c7010c6605a449683bd04ba09641298243070e0acc0538417836601820cbca5b03f212442068a1d0b72013c0cb83b10766105c36a85751279105e1d8841712661e3416882d9013a042400086dd104a289e43a802d109920962a38539104924f604e84b7127a00b43a341978e0218cc0b48197077a276c12c8253151d28762ec8a4b02ae0a441614a1b8dda101a3cdc79b0dbd276e1898a969267105c3c686d691a30a5c04e48c98dba000245ac20b001e192c50d48ad8dbe21fc42188c1148221c23c9c79314b614ac4eb8173101f01a41e047938a5623ec2c5478d85360a740314417882e275c00681b6882f019c0b789d70b150b5636c805905aa14ba0dbc1b70b15101e44f88ad102223320dbc14b02de04b20a8c41f036e193c533878d02a2105c0bb88c30882107420a80630d721e4c40b857b080d1ef63e282c2880f230c01a8063152a1d1420383bf0d9e006c027820d06ce1ef23c9c6750cf21b4419b85888f1b107c0db864f14ce054420b867d088205dc00680110782205c2738a94882f06dc3278a6702a21cac2208437082e1e1c01a852b102d1e1e2778a1d0019105e0b7805f09de1612195c72b0f4e16140968441087e05143c7862d11a21b720dbc1b70656) (ReplayFast.packedGroup 6 0xa4c0c5818d092214244bd87c513ee02fa0c6c4410319085e1498365145108464c2804e831b062c012808909c2143405780b711ea0a4c20d87c5009e0ce4104878f0f1226ec3c0418b804a02240c584910f8a2704095818c811b139c04685828407003c0ee8202840f225c29c88a484070bec00741ed85260d940d387fe83170094044818b03be06320c8c7d700c6063e33a825b0d71063632b8293083a1f1405f83391382048c35a879b04121a720c5c293090e1f1432b8339138202fc09586b5041a0824200416b80d21f7a07dca490fb503de1d082c8810b096c04889c2804b193c32b80250882021421b80fb0002232c46086a90b7a2274421887f0b6e1c64248858d081a001c1c08705125a21c447081d107420a240b589a7059e198c06080f70a5622aa07dc5b70b7a03ec07eca27003a26bc43c40fb8b6e1c642de838113d6139c4648666810b009422084910b1a021446088cb0d52233443f8657081a107c44e8843000224c4446893f125a21c40e883a1115a24a433182e901ee0af445586d5119103de267851709f5021601284410922163432b840d088610dc20f818b09ce03dc0c688d1127e03f451e852b02aa1b3c04282bd01f602ea0c6c18d0be60074093418d94b6295a07ec4e7088212444688a9f0d9e28f207bc43f086e1104248870109aa234407e852b02aa02142ec80bb01ee18ca07ec4e7087e10dc220849111a228f42958a5b0d9e086c16085d9063603f4319418b943a0514096893f125a062c36e8825014e0c5c15e8295119e065402f88f6831724fc54f82c5052a0a5c18b87af0f4e14ec4ca41458dbe0c2c070412d9102204444140e1906e02964088834811b148c36b4025804a1be420e82450e421354000403d85be03ec1734025807a0094052865711c20234070812d14c6062c0a28a688317139c2fe86df13ae0ba43fd8a2a825b139c21f8437088217cc316852b032623ec2c240e194d2023438080e109ce107c32b81450bfa04b44eb82e9108e1fea0a2c4e7086e110432b8a3d0d9e161453b8a1a81c317cc3de408d883e238420e8657028a129449f818b01c6038404687928317107c206818b023a236436e418b894a110c2208167032a273a0b3c53b0db9051620f841d087e110c22086570c9e10343808a5f11661ef431a812d094a0ba44b28191009e051408482c1052e038a0a2c8b3025a25942528a5f0bea029c53580190716080c0d981c70dc2293a052c0250112029436c84e70cae110421b841d147a2314174812d125a1b7c000412d8dbe0cca045c08b0069029601e865701121034220843f083e1074052892d137d02963808a5f0c5618d42fa89bf05ca053c0f689db01ee0c4c05382dd006e077402d403d804a107c03389d7081a110421f80a5031a00f408ec4e714bd029621f806713ae103401e870109ce297c2fb858702ce18c2021c0b30a190096012818f0cae193c044841f083a08d409686ff023a0514021809188ce182a021c0890c9e195c0c78025083e08d409686ff083a04740a284370882010c30180910d9e14bc21a80d3006a0a5453440918c061b5c2938091001a096c2bf809302d6013c10b80a5029a0c6430c416b840e041613b82428123084434e40438886110432780890b0a0d3c3a98a650db61b5c048804300922854082870906321f6403041458daa13bc195821100d2119c0cb88b50cea19ec25a858700ee051208ec06700ca047435c87d107d6062c0b5804f0b0a29ec195412d846a107c21f8441004a193c0c68387025a17cc36d86d707c60a5c53443e394d20e2e14a8816825b20343278585069e04b436d80910dad0e1e11a843f0882063420f80250cae193c36a84ef0656084423385f5025a161a195c4ef09ce1e9c3c787810f5e1e7c29c82f90dc508d620f8025065622cc4f584e7046a119c50c4235883a009420f832b116627ac1c584e7031e195c3278a37046a0af4161831b0162029c0278a6b040e105a1a7c41d0716139c21b84410cae193c2c28a3d0a561b3c04580350423084420b432b804a1c0432787bd0bee17cc2fa86db06561b5c11a8a68865713bc2bd825b14d5065e23385f0804b063c32b840d088210dc21f841f083a0d3c49680010efe00945188196804b107432b892d083e289c01285f3116d009621f8441031a107420f84370cae02243de8a5b0c5a064c1f1804f0486081c105878700c60094195434f869e0e1c00e8a27000228b45308878870f0a4415e82e914622a821a7c7010c6a18ac2fb85f3137e0b961488a58831f063c53a841d127e29a211ac6cf052a0a5c172806114d5063e1c382d70e0229d432b864f088210dc20f8235069e0e2c53b88b3031e0a543d2418f8bfa139c1c386d7031e149c006825b0afe024c053888a94ef139c2c28a770a550e2e2738067023a17fc2c24235887e11041c3864f0f7a18d42f9814f0db60e2c11a867b0af61b5c3ec87a5852e1e9253aca8314ea298e20f841d127e289c00e8001106221e4531884894eb2a0c2208437083e107449f8a27000229d42f98a5a94eb107449f88b68eff0a6c14e877f005a1e2a406c4670bea160a0c7c417042208d40c744178cee203420b86b8804b1b5436682e1004a29d20c6c5f703192a0e54183870522110421b841f069e28c62738a30869f233c36e88cd11720d3c44e4a838e02))))) (q (q (q (ReplayFast.packedGroup 6 0x1e020d0c215031a19dc53386b882d70a84095816b11fa162c4998a6708c2119c027844300190566234840b0cea12cc0c741498fae08540d984670cee097c35c407b8ac20df40a481b70c6e05643dd87e71182232c46688c712f2062c484868100f619ac33686bd093611d41fb845303421db20acc65105261b7c1748951058219143238a4905d21b2c3ed88db02b2029c3b541b782920df418f8561036e0b6c460884311962334463818b07f21a0431c82350cd619b435e821f093611d41fb871485b7009432d81c1063613b427084e709de29bc02f82da8637009432d81c103860a4c36b80250dba14d418d850b071a04ac1a782bb0126149c36d80d10a750e361498025071a0d3c2c483dd0f890e3601281230afe013c24b84390992102c3c8431b852616342b9897b05aa0d3c4d08a0e836f0524012865b0382070c14983c1119623344638681036e1b34277831a836f23341c6878f13a206da1e0c1c103860f041e9c4ed09c2139c27783d287830e341e086dc87bf25ec288438d852604ac1c688fc878314d41e085850b06048c02783dd88ba121401c8033088d0f0629a8293071a15e44bd82d5119e105c16cc42f081506de2c285830246117402741498782052436586d30c8e00dc095834104020cec10c834304ae0f7c36f8a5705d20b7a01bc03712f105ae09588fd04020cec2c5897b05aa055c24485d8806f191c32286d30d9606c401b878105ce01143b54149878200940a4865b0f6a05ac09483dc82d7196c3da83c106fa07e40db81c5053e06a41a08339024615cc2bf82d9133e125c25c84a70992003c0b5826300e6099436083e282930f0401281490252196c3da83dd84f60a7c1a041498aea00940db81c5053e004c3da833906820d0c0a482d9009e14cc1ee83df919623344fc88c687bb07140d487b503f2130c007826307be0f7429185248a6713844bd85110d76142a292ca5700e627aa291c2d50a49130e01284c308b214cc4bd8118836f1ed40fc804d047208fc0df8523119a06dc2b7838b067204ac36a82990f1e10b42bec1e304c60042291c52306720a6452b442d885a018a2bac0250cb515be1d588e087c318ac1f0862c8a67130c22c8497144a0b5421889ea8a4b18c4222862e8a47135428ec3ab14ad09ee3da827b038912d618b8a0a84ef003c00682770e8d110e0b98442894b003428e444382aa024a21fc2990f7d10d653389fe85ab16d416a44018db2277c200440d82560cea200c6cb036214ca1c6c58b09121f141a7c9c1067e096410c431b92f21b5c32d84ed03821e3a16cc23f071909ee11f833c8363191432380348317230449388c6825b225c40888a4811322341ac885a804b022420a8024823b21fc498888c820b051409640898cae193c20f831b023a1244044818b0e32170c2db83730eae1c140828437087e105416981f904f61054495834f082a110432b864f09ce28f403984170d9e06c4112418b883e0c6c08e84910112062c027812302ae1bc43d8833b0daa0a7c150858b080211a4233821308821d1402f82d88317193c18d811d011210dc21f841505a607e40c5827b896e15d42bc840c8317022408e864f082a0b4c0c58049083e195c18d84910b1a24ac21a840704f604141a7c2d902520d3c02f42d98a3a003c16c89d8886b1054220864f09ce28f403984170d9e294410489a1067109ee37686e9101e10d41ac827a886b215c4b88888840b02fc149823304090b4e0a8820d0af2119c1a7820105a60cf220bc039006a14aa206c58b069e0804150840087c7210445f886f03a2183a1c5c99f06790e1e14880588637105418d432b8db2272a18dc11d011200940c584910ae61ec42b7832b05420a7c18d434f853e08241a0433390d2168c4314105933e041402743318d9e0ce2102c7c5067104161028104865f21c41cc888c823b105408e432d848e098a195c64f0dad0bee42a890910ad0bc614f89f085b72aa436e4091865e15fc0c6809105a60d041068213009e054c18d82db11850b4e150832d00c21492121c18f0afe0cec150892f05e21e3a08ec2d3065604743278091048600940c58089031e15fc19d818d0d9e0bea197c589066219ea195c64f04860b4c08e818b004a0224220843f083a264c048818f0afe0cac0c6c29f03190cae04882fb0d9e0d041068213009e0da400d814f02a61c0431a874f0c060b6e0ba809284870094169811d103e083432786770cae160c23382db0486095435c42db85a6009408e858308ce1614094881f041a193c32b88fd065e105a169c025023a193c195829f0dae195c0c5808905a6254c37c837305b617d42f985f704061b6a16dc5830b0a121c091804e85a7193c14f8657083e107416987e50b12048c027820906720d9c19b42d38886110414f86d7002610342c1858513ae048c034804f0412089419c81e505b60d9c03982d30e02294c3de853b12e50cae08e80250316022443e87e503be0c6e3c7878b05e31b7c01a803705d20bc416e87a285f70bec15086d685f71e3c172c78b04ef290c3c042358d4e1afa112c20903650846140891a823b110408e419386b227e208ec4e1004a10744cd8193081a04720c9c4e709de205c20e86d5004a02240c985f50bee15f4483800e832710fc36a8025011218b4315822507c2064c108418d842a0d020c5c0250112) (ReplayFast.packedGroup 6 0x170438c82450386196c369866680370064012801b0cfe1a54326834b0d3e1954350837d0246170c1ba875701220a4c0a287c9099607f419f83d7068a07d438280e1001e0efc2fa83870b0e112405f866f118d038603385f7081102fe1be866f03bd024600c801b06960dd4091869506fa19fc04888c1118e18e4470829912260cfa048ca570eb61352022c5ad0b561c5a00cc0bf0032011443f88cd1196210c016885b01220ba4188888d0692248a048c0bf008a006443f802d10b60a4442180e10c86232c01281b7012205240e181c1128e1e3c23084ef009e02ac09082bf01260d0c1bc80d1111a20ac139839306120f1a070c045119a02fc00c887f005a216c14888431196231c34088c10c721aa44cb888d062227244fc866b0b1a0d0c1908449057e133451740bf808a21c446088cb0d52006443f81d50742233440a87e70f762384421802d116607440f9885b125219844a18663018218ec17482f7084620ac05f88ab084e0334065824b0e161c1c135877309761ecc35f86c1090612fa05fc02509ce155c0c8852f0d9e06da022c127008a0a4400c80250dba1b7c174807302b21464070882512de04b432181b7029202fc0e181c114ce24d44a383d50ced02fe3218091029202fc0e082dd044b034401a412d8a3204b40f686a90dbe077c340821f8d7e07a448441ed9152204444d41598a6a233c0ac853e83bf13fc45341498522196c16086cb0c8a191c07d4045824e006401280450c861b7436f853505d225940ac81df10e620bc431830b1022255c43088650be6139c0a441df804a1b7429a81590dbe0ba432182f911b6211441a80e1135e139c41d85f3029305244648191036f195434b87c28323190c32d8191038607042338946832f02c4162419189ce190c048865b031e23240e18461141505de31d865e808b0df443d80450dba1b7c29a896502b205dc37586e9032221b443588630c7213cc190419185120be441e883f106a13cc48d41778e920be44208681107d056627088e2808b20c4022885e817f140c05f81dd0cf9052639581590b1a26e2093c0190057295c093802d003a20b428c89bf005601ec36f414589c202dc1ef4097812e1fba05fc1af0a05027631e832480f70c14187881c80e70a4427386d913961914323865101f6281a012c6530049006600d867f0caa006434b8327024601cc03d808d09aa23044658843081e2232046c99f006d01ce09182930f8a086c19f867300e501ee00d8019064e048c34b867f14ae233442d807b13a2267c039867308d20cfc0a4829f0d3901ee231888c80e7077c2c486d509da1384273833f042a205a00cc01b0caa194c326867f00f60064039808d0096122c24a809d118e210c05f831112a102fe465888d04e608d204ec1df052602fc0f6809c817f138428c8511016a269204ec79b06860514375888e811b0a4c35187c5017e1f2402482370626052419c80bb05a213844e5401980f6006c32a86530c9a00640b588e080330a4c00c86a30096122c24a81df011a07b200cc36505260134024823700d6052404e83af075a13840f28225003210b4008416b91be1b7a046c4e10a161b5c04686da80f7006c329864d0cfe0cdc49e829900e60eac03586a3009611cc245849503be14cc03d87bb0fce205446088cb119a231c421885b113a22ac26782351212246c13781cb050e062c4e484250b5a23ba03dc01b0ca60cdc326893d05320eac03586a30096125424581df0a6601cc33f837d0dbe0384182885905f607a435f406b86ce08dc19c40378532279200dc025003600dc321865b012201ac38c8a0106ea013c23081df032101ae321823f12660b4c5004037803601ac36586d30c8a191c01b89790256231c460816b0b6e0d8c03d416b92a61c641b982010eae15bc382407b908616dc37988fd0dfa17d42fb8909001a26dc0e38871076a27a201bc06b0ca2191c32286d3003601ec4a9871906e61d5c38280370c4a254409583d7040100de28e86d3081a00da03dc5b70de60d8c0cb406b82ee231c460801b004a196c03d81f90f6a05ac4a98719047e06fc3ab81490e0a01ac3c7416b908601ec3da85b70de61be437e837506e6091c02781c5136e13240d48871092e11640b581a1876e0ed400741778036009432d807b02ee06fc38c86f312a6065e37e84d482ef196c03d87b503f2071411f86f90eae05242db870505ca01ae3da81c5047e0524276842d00d60ebc1d6801082d70a7c1a082630252003a0a4c2a1121d01ee1b181c30e3101ae0e2823f04721ed419c827b053204a42be401b804a01ec3218149003601aa048c4ed02b101ae0358197031e11842bf84690f1e0a840b580910f8a0cea0b5ca6702ee12920a4c643053e1f5c10a814908c2119c33b81bf009e1ae40918a67031901ae03584ed09de1e3a035c15902d61e3a00dc07b0c8600940d082930cb6070c0e083d302b225540358197031e11842b887c5009e10d44a7801b11861d3c28c881680d7190c0ac816b12aa207c0c8806300be018416a897b08c201ac2ec41a180f6190c0d08197031e11a40488a6702ee09da048c197031e11a42bf857b0ae211840c680910485068603d86430dbe087c27684ef0322119c2c081a1036d087e36e86df00f6190c012815902d60e940db81bf103e25ec16a8a5700e6233a0dbc78b060a)) (q (ReplayFast.packedGroup 6 0x2b402f43fb86d60ce20a4c21502910ebe31d89b0823b0474466430d92922512180c0b70b9214320f9c1f30a89086e1d7833880c70ebc006406189de13b402fc05f00c6018400641e7890a19d20acc6ed1199049e118807682170c4c3ca41098ab2235a081c97b02b1028e33f86ae80d301a41df405b8b1e264201cc29306e21bd437b891d06961a840a5821b03820d3a019c3ab087e0b9a008c6950c86079a006c4a5001a1b72007c2eb07f5003629a8011001e003401980a300b6129401c86cd0daa040c26f87a70a86151c093875f0dbe0ba408582e3032a1dc2081c0390daa1b34007800d0022129429a80330146276429c85410f4e1d7c36f82e90206042405a874685eb13243e74039894a1b7c29a800f0022003401c803301460ba4293875505ea0c0418687a30e8e1d7c45e810913b202d45534527801e0044006878105d214d40078011001a00e401980a3061e0be43af87a3021622f40ca87ca8a4b15642e388d68a47012410689628a3b1a6448644d989b229fa28cc5c513e5132e24882c3043614242e944c389c61064288813f8082196a001c4d10b621ba427d822d027e120438b8713007e1cc43b187850006028415384c309961b22001c0030821130e27d84811516130c3834333866621ca27cc33f067205bc27c44798dd21bb423c813912f90e661cc83f688730a7c21c44ff8386013a0c0c595030113ce2fc89bc89b71bd437983730e6d132e31f868e89870a1434784bb8c821b22259c3430b6112ae20d851289531b4c36a840a8277232c460813b118d129e00a80e285971b5454d415f8c860c9c32d81c30382251c244804e81f303e4295415d82be0574165439f90660c3c41042a382ee1042144c68b0545073644c8539114d015e13981cd00ae0f32037c4bf00de1d343bb41f383e6208c2a18828808b0d4402283a483af0a240ea8177028e129c38381d7073e032c167417f827a05fa10cc2330431129e3918707019629ca245c8750a8621e223dc2f511b911d634a857482030fac08083e6864b0c9446a885a81ff131c255862d01fe111a232c1c10f55114e0e18a6c85fb0bf440d444388ba1622100c201068110e6104833e885b093c19c44278c7219b2212c6cf0d96084c39244178d0208d2206c643041a0c9c33d44098c8e23ca0a2c145067d100637c849713250fde175897e8423133c10843f18096012435143e38c860a4c0e0814e87bf0a4c3e287c9057e070c058804e843b2a2c399821d050a28d2100c20104310e561ca826d079905de212817683370a04175819b133906060c0861087bb192448c43d586261f6a1e9c2bd038612d2157c6c913420bea0cdc19b1301033e38b871b0e0e1cbc04c82ab055e0bf406743c1813e169427e43a586a21eca098c0130261040e0518102866f0dbc19b415b8dfa056c4b4872080db14dc036419b805e066a098c9890261040e02d81028723109c522412d8c4604b21a7c293069d0e3629b83f083fb0a4c0fe41d38c7a074a102c04d0409080e14d8202870f0c4c4ae41978daa065a0dbc4df036d0dfe368840086fb137c2b540558aaa01521a2c49512ed0cde14888a28553191c1544325854a234a190c31115090c6e14a89c6848301a42324041848201020e9c6ab03a619820d8c0d903621b5a012c6810049051e26d89868177096c361867a810f021c0a380ba85f709fc36388ff057d0bb60338a4085cb0a5439a42db85da216a169c0c705ee0b32168ca7911550aa635081bf0cb509e60e1865a84ef0d2c37c865b047e0e12137c63b0821098e31c87e881a70c9c069424782d205cc0854243872223020b1c29102c5034e3218a670cee1b0c32d403581a600d2036c06d133108de0ae818883e715242a3889483bf23b413c84a90ce906e634d86f8836f155c40481b7082623220dbc80902b22824514414f842a06ca0a6c14d029e0afa0cbc6cf13de23220c8c449092d05662ae88f482930a7c19f414584b20cea096c61f032a26a2093c0110371048600980ba820b192c14f875081fb1acc213865e81cf0edc1da84a481c31b6415440c1848a1be205fc93f07d102f618882910db210c421789dd0d6e0b82048c5e50bce23a438685a906b61bb2039c20d009d01661af891e805703042954025864227e200dc30b061a206a00cc019004a006c01586430d2a196c039887f108601641bf80e10039016643f88cb0d2a223405f839300b202f2039c025003200ac34a86430cb6006c039809101c30dec0e18719140102461bf86950c861ed433d8461149a16f407e40738d2a02fc26a8059847e1a5432181c1048a11844a3402b80560064048805900e6006c00040598056006c43f88cb01220df4446839300b2216c44688cb0032009442182730d7e1b0433f84b9017e0d0c12283c70796170424b82e9061205e4379845d029220ac38281c10576157c08380d10f1d016607388428057024400c802b00b201ce148831106f60af432a81c30e321be202cc09100560a4400c802500e619341a5869f0caa1a8402c81450f860ba4189853b0dc501ce00c80bf048a170437987050a321b7c1748073020900ae00d802a8123024447040bf8df21d5c2db87048123295c00d8019004a02441a5865507061b7c174819712c9024604886f906860dec23d87eb017e236c36f40bf90de20bc4f688608123) (q (ReplayFast.packedGroup 6 0x64216413581460be406a8863062e21cc1bd89af10d2065411e40d582be1b542ae81a28147028c06a883b04aa157409a42558146035441d822d026903560af82930daa0c5c0ca855f045a20d406a8343127e0de41bd82b3108a041c47d85b1107216d422140d58abe08b44178195062e006406a823d8dfa1bd41f7823d09d508b60af86d5034702d42ca40d59072157c07283c3106a0a940d1884509a2166406a41a38bb617ac0cb883681470c5c0d188350dba14d429c8543106e20ec0ca82d5014617cc11640a38dba14d40d188350a8620ec0ca82d5062e028c116c62d099224fc1e940d580aa211442087990dda1ba414485690ace08b409c84790e36260c08a872d0ec20ff405084e2814720e436e81a3106a150c41d82c5108a12cc0d186dd106a150c41d82c5108a06544208539106e20e406a84cb0bb617ec2fc800d04b20c5c1f2826504aa093c0518417107d028e051867905b311242b3425984c209644e486e90ace20fc33f84490cf10b5618b86dd034620d42a1883b05b216d416a893f03860af216cc6dd034620d42a1883b058a211418b8539106e21042c688390ade12cc4e4883f0c860af415f84b503821244244843f05b2029a162c195062e1bf416241a3862e157405a8a2912c20d0c49f83b1108900be3ee802f0fc500c632289ca805f00bc01881a28a131b4432386450a110496431853910c9046e10a820d024a046c22f804e89df019403383b502dd015602a87f088330e0428884210832091427744ab8a0e144208fc11f009d0b2e16580ae80ab20542e485a5060a0be4185830f0fea1fe43fe87ed00aa20142a485350a7214f42c08801101612ac28f45498dba205202ac8150dba20542e4830f0fda0c2c3fe82f90ff20c143fa859f0a92015440545d785220dec52345c98dbe20522d7c5df0c25169618282f90fea0a443fc459f8a92202c2c08387100912ae49f85c5095515262a185490a7a20043f681b710091656209850e8b03150429c8801016a1fb22bfc29110a5127e24f86108afb157c083457b854a0c1404245758606210a2b9c7e70f7623aa2b8c6fd0eb115be02680490bad002e148881900161e522b5c2a1067d0b062ae82c08aaf0a44523448d825e153c40483b90a1e1f5401d805f009e10bc2464547816e0d2a29bc4e5083e0e042888507016e0d2c49c86fa894710a41f9c4a10946159a0b2c7130e361cf438783f302c91426054850e801305b400444c3802e192c261438d847e054c027421d93c214dc49b838d043912362468446833b02d40ce44c38cee19ec257846a876b0ce41db83b5001903162cc89c88187031406188ea858b0dec12982bc85830c5c3e6419d8582070c0ce850f057e10640af42c185820b1436984c302bd0e063a183810a11141e32385068a1317443a1834b0386142416186d301a2057a284c743038617441a585090cb60aa428345458e0a0bf229dc04d0d3e1c0a299c5991261000e2cc8002889b07fc226867086fb17e41be45278db217ec3f9451f8626099a25dc59f14050ece2fc85fb00190a2e14584ba8763106c289858d0dd905b61d883b30019022e045816d0025022e045816d002905ce2aa88e681bf05cc06f45078c8a017a166c6c50cba0b32279c53910ed13be0af82c289cb141c0e0812e8007000c2d744e3882214021dfc55b0a1a242c054405785e6015a04ec6c5013900ce163803283670a540d941578522055a081c4e102050a7614c83be82170a44085412f89c60a72057c29b025d017e057805e823f047c02f4125824a017a06cc0d900bd02a6054805e814f029c02f412b8256017a14ec4e500bd04be14e805e811f023c02f4015802a04ba009c013025d037e00980de81c7004c07144cb9072166441a44c5864e129223ac0b30b92156c4ad442d90ce1abc43141b3838206ca129c25307dd0a8614f82a084af065412b44258aa613ca1f6c5df0ad1094e1f482530d590f7634f84210b9e125a1c2c0b513b50c1e0a9823f05760e1217ec98d0e861a843be42e184ba0792128c449017508ee34689fc846308c441082fd103908c6118830305fe20ca118c84b061220b206ac83909a220d2049c09300bd034620c865a810b02145158a2d105a0c1c40d80d101ae1b6449d801d1061034641d8a3b106d02164168307103628b451582e9032a08ec37e884508ea00b4418807706860da44cf836701a21b2c366808510721bb436e85990a6a0c3441a408590820b544fc883f08c20c9c04240d1905a28b41748a2b060e08ec37e8845108200b4418847510360a640ca807706860d9c4cf836901aa24ec16f80d104a204bc11883ed05320f7417043ed85aa13142fa82578abe18b2128c341035e095c0f0423193f220fa03bc29907ca01dc118833880ef0a6421680768477206c0ca882d08ea0fb41f48265047601dc013825108ea2104016883105320dac16f8845107a109435489d5107d11d61d5802d106103ce34a8643098211d4079429785ee23e20bec43f0edd057e14a829700bd055e0588313057d03ce26586f8800f00e434a877b123a001c0ab815e815702ac02f4097860603cc078817d012d13b627f82bc89d70fa41f7825300ed0a86150805e80d3019c03444e985260cfa252c6d1090b19dc257867a887f13ac274805e877f0ed428f416f867e0ce40b783be815b) (ReplayFast.packedGroup 6 0x139416a406f8d0201ba0afc64502bd1036024840c894f158430244a58ac21752250c5610ba5004e2b08012802b158400a446f8ac211ba235c56108d511c62b0847081471624051448f8b06028a245c585014504ae09580a288f316ec05144778b7e028a234c5c30145119e2bc80a28247048c05141298252028a230c577014511762de80a288b31174051444b8b82028a221c5ff014510e62fb80a2886b17d405144338be6028a216c5b9014510ae2db80a2885316d405144198b66028a20bc4670145104e2fe80a28807116405143fd88d2028a1f2c4610145018603080a2874f139c051402f89c2028a00fc01f005d0e961d384d28537192414d4077862a01da07fc55f01fd092e066824a870f156418642d587020e920f0c4d103c10986130842a84371b642164043803e010a005c313001503a610d84ee818703a4061402380460b520afc15f070d04ce28a8132870719241c1439d8ab2146217ac55905e90a7e26f839c82630a7c09841b38c8e06ca1edc48b10fd0216042884287af204444043d58b0e028a1abc58b01450366322864701b1060e0c1861085d71b7c09d411b8cee046c33a421987021bda0d5c1dd076506960d5821880ff0a041758399133a26043dd81a50ad2159c041816107fa095439d807f06ae045a045c20d06720cf436982a102a223c4201808a829f192c0a743b588a2112c0b2416f886a19ec33b816f095e0ed21abc35705550e96288841908421964060439f8c96200a0abc313052209140ab84ec873b153c552438d8da20e0421084aa870f191c365822507a9034632280d0861f0a1c12a430581aa0f9217cc6610cc618ec21442c3827e1b72115c4bd0455085621f8215094904c62e8813084e3083439b42418a9a0c320cec12f153609c2054c0a900be0c7208fc12f1536067208dc213041a046c006845b0482047a0f3c48f03cd018e1d680628147028c33441e5810e00da051c8b105d20c140f282c3112620e418788270ab6028a161c8b1070e209c18281e5058613c417c8838870f0c3c41c42c391620b0c44241e5916220e41878827115e0c1417489af03ca224a182c8b110a20c1441c424b8196092a170c63d04a90b0e1858838829f0a7c0a74295956e0e3419f4271825e142c286841b015a013a0cec12f0339097e06a833c8037006c1cf423b832a0c4c1b283ab00ed082e20a815e83cb157405141e3869602cc1d241e18896165c2b341338a9e04ca0bdc17b073a0f220efc271047504de0f181e505c2097c082407f80fe04dc08b4107897e00fc3bb40f98352078204fc295122d026618481888087026404f8164806b1d6426f8551008615c4161895306d61d0c2e785bd0416083407c82a1015200d419c83db07ae041a07cc55109be104c2178649070615940ef841701f2111a161c2c3109221fc36f830510610e0e2198764858715c400e413f944604fc1c141318b9e1d0c2de8993026210e2105c5cf0e8616f410584c2845b1b44286413f919e14fc05a853512b614fc46780b50a6a08b41c3850f0da204bc0e0813f05850e1e20f88ce8707290c3e342f9912622c436f881105f222841c388668537100c219818e80530a4c014415582aa0e0c15f42538c4e18a412940df8536037a216c0af01b21f6a215c2ed0779068e0d187830d21105e215860087df04bc28843d389be0caa1e2c2910a3d067602f850c814702d4051819c80871bbc021869a82ff05fc36043b18a22108449f43a58a26143c3a182a9025d0dde27f892c84f302dc2838279009d0d863688797025d0c1e183865a84c7157428942498c721aa432f84a104c501be12486390d521ba449386df0cd611dc25089090dba1bac21386bf0d7a183411183c503d201ba124c6a90d7e09244844201853200341db820086670e3c16442db9456210c16d887085bf07040d34165849e049a02ac0550ae500be017805502c90876017821c800700bc02a8002818700bc02a80c2812f015404b41d7805e01540eb405780aa00bc02b417f805e05fa022c0550089051e0178146819f00bc02a80ce85ab00bc51a419b80aa066a023c055008d024602a802f01210446017805502210b1602a8360858301541d2409d805e0272077c02f00aa03ba125c05504950ad60178a5c856701542f04071805e01c2132c02f0e210016017800484b300bc3854255805e1c3a127c02f0e0d08f602a802f0e4506de01780550e51068e02a871e807f015401f417580aa1c6a09ac0550e19049e02a871681bf0b8c06f82de824b2524194410d949621fa071c15f01c5022e045852e820714c402740e3814e0afa06ac24f024d028e18d812e80331b7c06a80e31452028c17c801910d226bc43140e381460be400c886906860dec1bb887301c6040c492886681c7028c17c837b10e600641a183330dd9006606a81950abe038c00c8a290a3224fa00cc0a305f2218c06a82c510e6043400c812481c7028c17c80d5058a21cc0718863021a17cc092c8670b32268418b82bd057e070c0e084b5087e029c20e8645085e102c22f87490dd10436431881110c9038e0ca81b7016a28a4160837702ea129c4e980e3011d035605182f901aa218c51f813501460be40d1855f032a0354431815f0da60c5c20a865b056a00640868867087a13442cc84a90dba112409281970bb6159a0d1c0d50cfe)))) (q (q (ReplayFast.packedGroup 6 0x21fa076c0ed0edd05ee470838f01ce05b444681319426231c46586830d0a238400186070f76230409d8927038e210c000827310321b04415849d097e0c243b9813d02690486095848a81db1b3421f820f14aa077425880d701d903ee2fd85210c5903d626881e104b103b60d9831c815f10a4216804e8153021c090834e813710ac1b14093919618e43528267118101d605780a901f5016e20e8244803f23342d1811c8007230400f889d118e000c02d887f0136024403a80ed074e1b6414c876f0812191406c821b0256024c24584130886039c4f340938db20e9c204876f0c8a04ac14c80d9012604c415b80f5143d01d64218871065e074403a4131874e0a6436c876f081211840a28201088610c41bf40f58896264a04dc05b10fe231c460801f113a000c47083ab0532024448d813b099a1b640e381b105cd024653888aa80f31e34463405b9086231c460805b0eb901d6438888d05e60b2202dc8c71172000c00f889d00f2223400e807500b611f42418313105607cc4094079803a0c4402d4075908622e43dd801d00b60c44189888d00f220aa02dc8c10c720a4416886c90db213344808030803f007c257403f83a20b4a00fc17f118e000c33f801f06d61be422e8131025e230448d84d7115600e646088c7108604ec4db81c710e20eac3b782990db20364173401f803e21fc0bf867f0df20dec00e401f90fe0e0400e4003918e000c01c882b1086007c04d80f5007e12cc23b403f911a22e40c287bb007e0e4c1cd887f0a8a069c46686890122184201fc88d117206143dd805b10fe15140d388cd0d021a24376835b007e1ddc24f405b917206143dd807500b503d601c882b0006223442188b90f76120c07a887f00f30e4c02dc309030a01e41dd87c107920d1c02d40f58072163423b84830136007c4158003111a210c18486c71172231c3dd8545119a1a2437385a9024e23044468185079205ec197839b047a0e4445583d30a0e153c116409b803e210c001888d117200e441581850d8a231c3dd867f10b60074142828710fe069c157858d08ee230404d834306b21be4466409b86121ac41e4817b073601e41e780f5013605d409382550e3a113411e40f581ea07bc15842af8006007c00e887f055e151446642af90b625c444641a78cfe11cc23e84830d0e23344c986f90b5e117200fc0390006231c44e81f3034e216c00e88b9111a158c466887f0cfe232c4a986850d06163400f41a7913a000c36288c70cfe074c4658705119a1a1434181a6834b11a40d242a78256024a10bc4df0a9e107c1dc84650faa0e04246804d0949023e0978505002e06a418e808e807300e444e800302ff074c38288cd05fa14dc0004039842e13c44678a1311821b1401c86d902fd099e4d5884282ff210c4d58870807323044638039038e242201cc67f042e13c446788b91426099c4608003111a1b1413f88c70f76210c0e988cb0e0a23343418273095621fc01c885b0502182443880d712120b9c0e7838f02fd099e15388c6842f000c33f81d3119a085c2c687050de5085e0e98003118e099c10b82a78d0a232a133c6c7090213ea10bc8cd0d8a19fc00f885b0e0a069e01c84ab10fd007e46686c70cfe0a0c142828710fe22e438289530dea264c22583c109fa007c27d41638d0a1a0c093405b807e1e14349400385f6058c00184af021a21fc141885b062a227445c837b0642175c0ab80950382038c1cf88ab119e016c030845908961142001c2fb04fe19fc00188710502216c0d38365062e0b7c1ef80e3009612bc37c8065095a03a2001c163113a0bec45c867f01c2178c4678003042e23342d183150d8e1b1415784fd0dda0a9c42d421781c222ac1b586f90b1a112c4658157043a216a001c163113a22e42c780030eb6043c1f6400382c6227417d80e1119e039446387bb119a1a0400141638cfe058c10b86f9095d085e17d816304ce085c45c834306d623342c9815884cf09fc43f810d05060c5442d8267016a24fc18d842107dd085e0b182fb04fe00bc10b887f021a0a0c18a885b04ce02d41d8421782c619fc0e98a8d1199058e17d827f0cfe12f422e847902c6085c42d8209050221c20b1c87f021a058c141885a897b12f443f82830966216a25ec2fb042e216c1408871097a1d6c25744bd85f6085c42d828110e203842f1858d0d8e26d2259c381095d0bee47082fb095f074c46640318db200c410d44778a6a07cc2c8853e860b00bc55b8a20846711242474209875611e423b899f011a013c19c823304120346068812a85f719fc182887f0506216c188837b0df216341c0889d03e60bea182c82b04fe22e41b583ab0eb61be419c810f033216341f6830506d61be43ad827f07560ce4188885b0f6a12bc104812b0c8a13721f6c6c707d9118609584610c8a1b5a257c58d0d8e1d0c4ba889c834b112c02740e989d205140d2406580ca069407444ad802a112a221c44308260032255c28310b61b1c45c87bb0dea0914379858d0896177c12c4451891e257c05142e38c12210a12cc25908a2159a12cc6c901020a34088408f81be023c17141d3918e1a0446541b78ece1da412c81d3036d11ee3da865a85e711ec43882f3108512a635f847d0d81097640c825d02150e7e00b800a830716a40c14077875601da07fc4ad01fd046e1cf811a85ab) (q (ReplayFast.packedGroup 6 0x2c4e5843f035e016c23240a589aa00540b5800b00361b7a005c15700161a7c20e846480af062c34a855300ae280417887370b9a10fc2f786cf0115015e321899306ea107429d80130319005602b80cb002a0294069888d119621fc46083930d52000434a82e910860c24139882b0d82055c25c804b0b9610740dc84c108ca125c1a182bb08be0f2c11281790af9034e02b80150196029451686430d2a0ba400d81570096172c264841d08ca125c281845f044a0b7413080d2814b062401e806593160f5c18580a4802b032c00a86950c8605bc0428a2d0c12216a00ac1890196015c516829905d20dc415f82bd003602c407481c100ca038c00a815281971b7c44688cb0196062446086a90cca21fc1c987bb0dca210c139840f027a12a448a81a2819700f436f889d1156133c465888d0f76015c30386e50366199434a8643031605bc2f588c11086216c0a286a904e6103c360847d02ee032c25f849909361ae42b6810f053906ce36f8189911a232c0b2ca13000605764cb884281971dcc3ba872702fe0d54348405782f61b7c44688ab00ae01fe43f8243108501a6264841d0365015e01e889d099e21c4197888d0f760c7c02b86950c86062c0b785eb1182216c1cc807f133a18f431d82810196166c2cb822702c9015e18f8871065e00f444e88cb111a1eec30386e50006231c509818910b601a42f581e107ea210c139813d078e0f3416282230cda19bc362844f1302057402b4189899e0a2c140839707ee201c30a84d90d9211fc065824f04ca18e439f874b037606244a681da828b190c34a85230cee1cdc23d83351401026e4b6886280d310ac149837102a6026c19d814503fa1a7c4a08069002e11b41ea41bd874e10cc29441bb84da0e5409e8236820f12a408341b387ca125a0d8c30b106905be149837106c609c40b741af887e1be439b85cd037a1f4a0d4c123009d041e08386c0834f048c0a4418b8c861a54077842b031603d41f28992831710ac37c41538362026a090c061024100f60a9818b007a03fc01e854482ff0a1418741538316135207fc01d10fd037e1da866a81732adc114856a807b169c0d385c70316156416585250da21b34097841f0a260aa405c847503c609dc0278505099206a41ee803d01fe068205cc5590b8e107c2898525025e1b340d382cb031608c418e8ab70172037c0a981af067e1b7c44688cb10b605fc42141b182460d2a0d3c18b034e2234438885b118206ae2d08842834f295c0c5c18b048a173c0d5418b834e062a0d6c54705a906ae122837109ca1a7c210838d060e14420d3c4e50a49062e3828218830b02d420d826282f70bcc46f888c82c7105c247413187ca063a092c6c904de140208bc20d02a2018c233838a81fb105c03140f584b61f5c00680610872123a077c417081a1f5c07740f1809e048c24540ef815e0184076c417086a123a059c30d0166049206dc36706d20c32061c3e5091d028e09180a2812f10640178108800b0014028c57b0dbd0016152841f0f76231c00188c1119620ac45588430d4a0c0c028800502b614fc45c8249121208d40e581cf03d605dc0618096800b000c46680050a22144c017855913f622e2028c8431182000c463841f012a03040ad800502121b4409780b907e2014432d40c191961a94455882b0a7e092448482350396073c047c1eb01e205dc06140518f6a012c02481c5035a0a5400040058b1a231c46589c91199000e33f800311c2074c4668005113a232c2e386f902b62234509884304e6014429286cd0daa04bc272802f002e216c36081bb097221fc4c9808f08420f742ad851301fe11c2028c15b0b8e1b6426f854d04ea2af44858074800b19fc00188e103a6233446388cb0d0a036c4558051118218e434182c70f760304073887f000a163421585eb01e900160ad888d000a1be2060c67f000623840e988cd118e232c06d805102b622340fc88c10d4a18e434182c7018210ac37c800510fe264c1b9841d0992125c224845901da07d433840ed85320d04094812b001a0774196400591821a9431c88ab099e181c3dd82d114660a3c146885b048a10742648497121205dc07e8449000a099433887770e9607ec25f88e503b1030633f800303a6233446388cb0d0a036c45584cf00a2230435286390f7617ac48d827f01821be4076887f01ea0a3c146859b02c605dc12740ed93260d8c20e84c9092e11c400b86450a7503063dd858d0b9603d4040887f021e264c19d40519426231c06d88cb03a6233400188c103f2030426388ab099e19fc43f84db00a21634215861b0bd6159c22484b70846249a028c87f0c72133c34287bb0cfe1be41b1899310b610742008449080617ac48d8285050e159c2b686710b36058c39c871d022e01440ff40c1918e230431c8a1301b6000c26388ab099e232c34281d3119a1eec33f80ed05a228cc146885b0182107424b81770892100c2f580ee81db231c460863901b622ac26788cb0d061a140e988cd00061eec2c6842b0bd6096206dc00311c2036c21885f90db2131c2a984250a52035c21f83a70076005c223841d08de285a06dc0db0846062a06dc1d3000623340ad88e10006154c421817b119622340c281a701b6036400680ed111a21fc1c98130834f1b6429782e70a5606ac21f418585220a6442d817f8376) (ReplayFast.packedGroup 6 0x168c05388711342007a019c071003a000442188c1014e216c019887106320a040e882c9071e0074052829f083e2adc1dc858d0dda0d0c19e80d507cd00ce26f801d1172029414c83ab0db2050c0e989fb00662af403583450a9e0672038c01d0002232c46088430d52029c45c885b0f76029400380e110e207441d282c9071e0ea4038889d00b21aa41fc89ab07a20a2431d804300f501c62a884df003a216c46587bb014a0a7c20f87f70a121634376834306be0d74080807101aa1af419e867f03a6046c32d8239004d02462d1821c80f7168c354822b00a31aa409381750ec204940ea82b4803b00740288090803b007436f857b10a9007636f82db02de0074028806f10ae190c09f8299075601ec42786dd0a6a150429c881d109a065420f847502a601dc193899f01b611ec1ce84c5068205c4253407b85b6038403d413f803a01440b7806f10ae190c549879d0dbe21240a8884f105a01ec09f81530bd6135c0bb83f906a2107c23a83270cb604542ce811104a215b208ac2c10ad20454127413f827e213a0a9c02f08321fda0a8c01d0dbe0b6c03d81458392035c212816d0f421b5421e8172822f0d9c08b82f10241050e36c829909be2552076c05701da0032061c55b032a00bc20c80db077e01dc36d84088117012410686990662022a042c3a701850076042801d14ad050632183ab05321c94106808d0d2e11e421083e503ce125a046c1a9011904fe408884c827b164c44a4129885e284208ec3b70c39040e140803e81b31ba4335858d04650046008889c80eb029449282990db2137c3b784090c8a036403a82a6806703841d582990db2137c3b78abd0412191406c8121060a00cc4fa844281ff0eac4d9401f87560a6407080370672066406a83ea8007000c00f40f3800628e2075c0030239037e001815881a7000c20340c180060b5a05cc00312d5029e00186fe814b000c46640a38006223a048c00310b9020e001889e80f3000c45d40558006176201cc003108900d60a081430561008e42d85751055004600188b9069a2332003c283050221fc0708870800702940088153000e00441bd80791402056c003801106f601e4500858d014e232c44e88b91086000c43887bb078613442ef8023021a21fc1d08983118218f431d81d10d520a5c4948663030e15a4041816107e601540db82f9049a07dc0364023814e227400188711172004400380790bbe13441bd8a010b1a190c34a829301e606d40e081c3004607cc4678317096a038c21f84890922034a011c843000e13f4308809512c22304174831703a220ac07581f08023008c05388b900f21a543218011006a177c45584d70072000203cc0a71086000c03c40398252001c1b586f90b1a1d0c16c81508047008c4678035014e008c467885b000621c414080010072231c156889c8047029c44e885b000621c414088b90f76008c01a88ab0bc6028c2c78a868047029c07f80a7118e227442d800310e20a0401180911181008e00180a710e222e442d889d118e008c01cc3a70072001a011c2810b1e13442ef8a8105162a2c27d81e1004500c631c83f901bd000e00380b90bae0c440e08003087e00c2001c0a70172000c0038321012a054c45584d711722274467898e8007029c09e88c7000602e400385d703860704190809506220a441bd8843119601840d280310df2230434f8909020608d40f480c0827b029c05c80070bae070c0e08321012a0c44148837b0c8628040a9858d034a22740aa84d102ca233c27e40b9814e02e446380031426000414c814503ea109c46040b9814e216c01a80a30002029c2f188ab0d2a22e43dd800706d60eac3ad82990bde1be4087858d0e860fb4543889c8147029c0518000806b029c321803502ca000201ac0a71086145445c885b11961eec16d8871050200d444e80010146177c268858f11821aa40e886c9059218ec1d486170cc6020425183f3010606da01ac0a70002001c01a869506d6254c3a185d1041a02e414f40a7814a001c0b1813f027a0c842eb81c1014e0e7c161413d82c604f409f40a38d2a001c05181a50896055a008c45d000e2804390842107ca00420b7c05110b104fe052816314ae001c00ec01d0dbe15ec42486dd01c204fa0b1c163014a07cc36e4155800e0dec34a86431402251c0aa848909410596003836b07560bc40be416382a602120adc1a508a6070c10580f282af190c08b84170819054e1c0800706f606b437c40f984ba03e440c4145800e0eac1fd413d8032001a074c3a7088603a2094c45d014503a60b1848b02520032069c29b0815028e003836b014606e40d380608147001c1b586f90372028c1fe84170ce60a8403183fa814b056c00340858dbe01ee03d808481371344506403d890e11aa00ac3af05c21b22005c3a714f9001e00a8705007a1a543218007123a1bcc0058993120a12443eb853a801700f400a8705000e002c000403d8312002e00a803d014a002c4d78880801700f400a80a50dba1b7c4d781f3119e28b4005809a814b221c4e6883a80ff22042a1888680b7116424b4057825210e42454015802a029444688cb00fe059434a864300b600040a2876f05da10fc10a81a100ad01fe052888d10e2230403f81ab10b501fe052888d01a61a54321816f00fd034e05288e08197024c463405b8db2))) (q (ReplayFast.packedGroup 6 0x1b7c17480a700460ddc161800102be0a4407c82bd083a0d0c4a5865a8027000436f82e9008200ec4b2829112ce0ddc009801c80d7137c1204013800217142ac813309920bd4009890b04fa07041f08556803b1b7c02082c300020ba44b2829112ce0ddc00e800e80d3000414880f90db2097408580d70aaa276c15e83b3077a05a4123852d0a5602c4060843b017203ea01cc0a3061600e2006c0410035002e00086df0036003412e810b13c6002c36e805d07b624c403f405f8002119432d836108a62524288850b00be09e415c82bb08be094c08c406788be19e202ec5990279016e279887480af00044a48185009d0106000841f016a15745528513025e0d84020809e80ab109402e404b874e190c00a403780020a44188896706ee0004210804d0d2e0d841c3401f8852012c321801f07ca00dc193818e806f019c21a80c907a900d60008421005e11e4288850b08ca111402d805e80670004188814505ca0004321843f028a0c4436c85530a4e00ec10d80bd082a04a429484470706117c096862102da02fa016c001074e013c02a8453091610dc22080dc80470004188829100920de40a684ea803f0134321832707ca251a00ec0010266125410b401586560002009c0010ab2047a008c001074e1b642a98527017a06f2007c4790225003600080f9070900161528001800a004400680a50f76216c446808911962304000832510e20cbc140819b001e201c0c9802d0dda0ffc27b81c7118e21fc177858d036a2274415814f00250006006800510b60b8c006885b0022000444e802d10fe005400680a5000a223446088cb03be22ac354808910b61eec490828902ea05dc0bf82d10c7a033a00ac299113a02940028089111a216c375897109ea074c2c68433074e00741fe848e800300344608011003e22ac00084f1000a223442d80a50c0e118c4b8867f03a616343218015097600d401780ef01da06d402b820301a20a7200ac0a511960014446885b08c61a2c4b881df0d5202243dd82b3026a05d42f584d70ef205dc0bf82ab002a067c2a58ab4803f0034002888d10b60294016846310fe050c0e9401d8c8610cc00380e9024214740df87b88023001400680a50f76216c4468089118200441928871065e066c00786ed099a025427b82ef0b1a227441582690039004600680a5000a022400888b9014a0014044888d10b6007c17f882b00661bb200fc8b9014a0014044885b005a21fc03a801d919622e405280050112223442d85e30dda16340198477105617b4231400d89aa001600e800d00460012006c01f032a007400282db014a210c00080e100ee00341a1899f113a16c400f801d1182232c3548005014a01640e9821f118d007e00e88b9003e2274038801d1172029400f889d0b460f6400282db003a0384011401f803a22e400e885b005a21fc0028023083e001416d801d014a1574019850900d5004e09783be800b0074465885b0f7602944608005113a004c45584cf005a21fc00f80c50bd6166446386af01be190c33f868b0d1a0d7c2b38037024e11244388389031e0a0424c83af08a9010e21486430d2e0f9407780f4803f007442d8005113a004c00f88c700d2010c438406991820844455401f803a216c4658005113a004c016887f1156133c46086a9003e1eec421805900c621c414081d1074a1b2431e86170496198a031c99f011a083407f40598852018a021c01d11962304421885b000a2274009802d10fe22ac354801f0f7602941fc817707a20164144804302ea1d840bf8411055608841a1882b032a01da031c69700d100c62198643000e0134206869907fa105c03181168027007446588c100f6001444e801f10b602942a98031010a21c400981d30d5d021626880a505020164364863b0c7a02942cc84d10f76037c357835d0d16010c0ba87610249004e32183ab0ede10fc08282f1031a0bb41b48012806f02942cc80df06861eb401b4031803a232c35480a5074e10cc01881d3118e18e406c4031800e00c407e840c80630e9c00383670115001e1d38433015e02140784005803a007c42d800711560004421800d000a007441580011182216c018810310e100c620f85590c860eac035858d0212144c0978ab70319003600e88cb1182210c45586a910b61eec05280c309ae17ac1e884bb001a074c463891b050e00c2006c64308ea107c193847b0cf6121432d844900c615b4087818d04f5001e00e88c1003e153426f807b01b6210c0038091001a0744175400d803a007c03d84df0a9a036c00388710db2149c1d584df0a9a0a7c46b837d156e2524481800c8123137c2a6885b02860244438894905020744199808a800f00744608843003e137c2a6807b01b6216c00380e1016621c40e882c9071e022c175409189be1534194890b156e0a840a4833f015a0834186407b803a0002038c5e311560294465809110b5007e00e88b91196216c3dd80a511821aa44218001003e22ac2f18091113a0fe40bb8a0507a208ac20f812702ea051c0bf891b0d92231c31b809d10e201ac2c6859300660c1401781410fc2122a035c01d014a037c37483430cfe11ec07f40338b1a164c01787f6803f007400088431182029c45c885b014a01c4019889d0b46007c163828103a20c6437682c906860e3c1f483e70332097a00fc8b9014a) (q (ReplayFast.packedGroup 6 0x19fc0e9868b001a22ac2f188cf030605d43b082a3045d001e030800111821aa4002888d108609cc35f800100c20024020882b1086107c45c888d0cfe074c06280b5015e013c37387b6800b0004460801110e2032c000800900c200444388007001e230435483c3002a22742cc8843001622ac2f586af13561bb4346868b0c7a0012005c0010012001c0078015113a1abc00480610002003c2a985151182210c0038015113a1664268801110e21aa400b800b0766006c41582f70002210c0e889ab0cc6108c01582cc8037016c321801f016e02b4055843f08be04a200bc00100c20024009868b0d1a21c40e886a910fe043437686c906a618ec09a86630ece128a00ac643083e156402f80b5064e252403a8512802300240008007001e00440e9805d00ee01c4020855900f600ec059804d09920bd42e28387002e0674202805504fa0f840514011800200240308007001e230435483c3006e22744218599002222ac2f586af0dda1a3434583f90009004601b8032800f00044608011118e001c0498870800f0044007809700ee0074003805b0106005405480b0800f00040048061001e025c00888c7118218e444e80071156133c354801a803b00040048061001e230400888c70c72025c44e80071156133c35480b90037009443f40118002230400780071156025c44e88430036016404b80910caa004200dc8710db6074400d80270179006e00080610012004c43886a910fe04341d082cf0cc60114066851703ad0046046864300ee02c405980490122018c04480bb07fa0282003c001002221c4065800900c2000400d801110e210cc354800710fe04341d086e91086163435e82970972095c415401b8012000400888710866154c02381d3000e0164046884303a200bc17482f700de20ac02b808a801f018400480010026230435483c31172003c2ef859313f619fc340868d0d16210c37683f9000a227402080c1105622ac29f84d70bd205dc2ee81810ace2a742494005802613440408139000a04441918020801f0004004801300c222e41e1802310e2003c44e85a3003a006c45585e3119e1bb437483a30d1a0fd4036401d801200040e9803c8037002400088b9001e22742d186e90012018400083a7001e2274011887111722304346868b1086074400d882b05ee00bc005844301d20074016814b007e03f41ab402f800200e4438401b80020e9c46080e5003e006c00580ad0886007200dc0010012018400985a310e221fc08686ed06a601440ba872d125201f4033400f8002008c43888c1008220ac00788ab0bc614fc063851b0d8e006a007c001005e107c460800f0a9e0a7c42180bf0faa0744193813a8047000400480a71172008c0598035113a168c03288ab119e037c1a189a3016101960008009117222742d1804b03a61ba201ac00100c2107446086a9008200bc01a800f08f220ac29f88430cfe1a5c45585110d7e231c04a826b049224240e581e9011d018600088ca80bb1abc44e404f8002178c45c882b0a7e26b201fc08500f2048c043809b009d00f6000800912b2227201cc87f021a03da018c009002616ac2d6813480532234299887e803700fc421401380021eea004c0a50003004c36f800100360004004896480271b7c00080130035001e32180690062001c032820d09f21472013c061026e027200ec64307ca1a5c09887d706ae115c0954019810a01a403c8339024601ca00bc4df0a9a027c0354015809a015c03f400d8c86012c3b7843f042a005c062803d0fad0026004805b00020794058400b875a084c01440018002002c01c86de80030054000800b001a204400c400d803a002c4c586de800300040068008803b00240058001003a05aa000c2c300020056005816a8003010400a805d001201a40138001134201ba00ac00b074e00540b5400181f20002054c0a900010316232800081870d8400040c1842e000205fc279000102f64888000817308ec00040b785be000205ac453000102ce1bb8000805300a400040b18afe0002057c48d000102b61ef80008157038c00040a38aae0002050c0ab0001027e1808000813b0f8c0004047832e0002002c005008d026e1028000812324b4000408d927e0002045c4b5000102261728000810b1f140004083866e000203fc7c9000101ee4b3800080f3270400040778622000203ac0b7000101c6148800080df0af4000406985260002033c005014101961b6800080b70d9400040578386000202ac1c10001009e1898000803f0c5c00040158002057c00a401d80020c4c14988190db21e5406b811d00a9006600e86de801b00041c283c5047e0dbc02b400b80020024006800b0001003611d801880170024053801900020c5c1b283ab07ce035407f40098dbe002400680650dbe002401c88df00360ba4034800a803b06c4440400d8dbe0034004c0090026059c00086df05d200244b2801305ca086c322843f0029002600080190012004c00e814501a5007604180790a8603ca004c6dd0002057c0388049003a004c0a284c9083a013436f82e900b6081c03781cd003e1a5c32d846500ea01dc2d883430012038c06a802700cd01de04d86a908e61ea441a88910bd605dc1fc8351022204542b6858d032101d622d80ba80e30074009814503d90126000829106ee012425a401d8002) (ReplayFast.packedGroup 3 0x403088c1000621c442181d1000a05ec44686a9138a2602001c00100c2001444688c10d520574000800900260184003889d0006181c46086a9000a223433f81d30d1a210c139800b1156133c006800f0b3217ac2d886c106b6159c24d8106801f000402180ef01ce0062006c0010012004c030888d04e621fc0758349072616b40188741020e0f1c1e580530131002e004800103a619fc025800d0051001e0308001000623043548005111a210c4cb80010012107c2ac867f03a6030c05a809f070d000e0038009000222e4002889d000625640308001002600244608005111a077c44e88b90d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465382 : (runProg 6 (evenMask 217) (s2465382,get4 s2465382 0) p2465382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h84 h100 h114 h116 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u114 (R u100 Z2676 100) 114) 116)
  have u120 := (R u116 (R u114 (R u100 Z2685 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2687 100) 114) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2465382 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3993,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),(R u65 Z1673 65),(R Z2432 u127 127)⟩,⟨⟨(R u1 Z377 1),Z4091,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1220 57),(R u6 Z1924 6),Z2755⟩,⟨Z565,Z1388,(R (R Z2142 u58 58) u170 170),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨Z752,Z1525,Z2320,Z3811⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4019,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R u114 Z1736 114),Z2469⟩,⟨⟨Z442,Z4123,Z442,Z442⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R u114 Z2797 114)⟩,⟨Z613,Z1433,Z2198,Z3380⟩,⟨(R u1 Z804 1),(R u63 Z1547 63),Z2340,Z3909⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4044 u84 84) u120 120),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u116 (R u100 Z1839 100) 116),(R u57 Z2506 57)⟩,⟨⟨Z474,(R (R Z4155 u115 115) u124 124),Z474,Z474⟩,(R Z1319 u122 122),(R Z2034 u36 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z651 6),(R Z1480 u125 125),Z2233,Z3470⟩,⟨(R u114 Z880 114),(R Z1586 u127 127),Z2363,Z3939⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4064,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),Z1886,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨Z525,Z1371,(R u121 Z2096 121),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u7 Z697 7),Z1502,Z2276,Z3635⟩,⟨(R (R Z947 u84 84) u115 115),Z1629,Z2387,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,(R u65 Z1684 65),Z2436⟩,⟨⟨(R u65 Z402 65),Z4097,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),(R u70 Z1940 70),Z2762⟩,⟨Z577,Z1392,Z2161,Z3318⟩,⟨Z761,Z1530,(R Z2327 u125 125),Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4024,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),(R Z1768 u36 36),Z2479⟩,⟨⟨Z451,(R Z4128 u120 120),Z451,Z451⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),(R u63 Z2811 63)⟩,⟨Z622,(R (R Z1453 u61 61) u157 157),Z2217,Z3390⟩,⟨(R u65 Z821 65),(R u63 Z1553 63),Z2345,Z3917⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4049,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z1852,(R u121 Z2531 121)⟩,⟨⟨Z487,Z4160,Z487,Z487⟩,(R (R Z1344 u59 59) u155 155),(R u100 Z2048 100),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z667 70),Z1485,Z2242,Z3495⟩,⟨Z900,(R (R Z1610 u64 64) u160 160),Z2368,(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4069,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,Z1895,Z2707⟩,⟨Z537,Z1375,(R u121 Z2104 121),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z720 71),Z1510,(R (R Z2299 u61 61) u173 173),Z3651⟩,⟨Z956,Z1636,Z2393,(R Z3974 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R (R Z1716 u36 36) u50 50),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u65 Z411 65),Z4113,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1246 121),(R u70 Z1949 70),(R Z2778 u50 50)⟩,⟨Z590,Z1402,(R Z2168 u122 122),Z3325⟩,⟨Z778,Z1535,Z2331,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4034 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u100 Z1777 100),Z2485⟩,⟨⟨Z459,(R Z4137 u124 124),Z459,Z459⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),(R u63 Z2817 63)⟩,⟨(R Z631 u69 69),Z1462,Z2221,Z3417⟩,⟨(R u65 Z832 65),Z1565,Z2354,Z3922⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4054,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z1869,(R u116 (R u114 Z2571 114) 116)⟩,⟨Z503,Z1355,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R u70 Z674 70),Z1490,Z2253,Z3524⟩,⟨Z907,Z1614,Z2374,Z3952⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4074 u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1178,(R Z1904 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨(R Z551 u140 140),Z1379,Z2117,Z3204⟩,⟨(R u71 Z727 71),Z1514,Z2304,Z3670⟩,⟨(R (R Z975 u52 52) u148 148),(R u1 Z1644 1),(R u63 Z2401 63),(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),(R u114 Z1727 114),Z2462⟩,⟨⟨Z431,Z4118,Z431,Z431⟩,(R u121 Z1255 121),Z1958,(R u114 Z2786 114)⟩,⟨(R Z602 u5 5),(R (R Z1425 u84 84) u124 124),(R (R Z2191 u59 59) u171 171),Z3373⟩,⟨Z787,(R u63 Z1541 63),Z2335,(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4039 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),(R u116 (R u100 Z1831 100) 116),(R u57 Z2499 57)⟩,⟨⟨Z468,(R Z4144 u124 124),Z468,Z468⟩,Z1309,Z2011,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨(R u6 Z641 6),(R Z1476 u125 125),Z2226,Z3441⟩,⟨Z856,(R Z1582 u127 127),Z2359,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4059 u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),Z1880,(R u114 Z2586 114)⟩,⟨Z516,Z1367,(R u57 Z2078 57),(R u121 Z3041 121)⟩,⟨Z682,Z1494,(R u100 Z2260 100),Z3602⟩,⟨Z919,Z1622,Z2381,Z3962⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4082,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1212 u84 84) u120 120),(R u6 Z1915 6),(R Z2750 u125 125)⟩,⟨Z555,Z1384,Z2130,(R (R Z3209 u122 122) u125 125)⟩,⟨Z739,Z1519,Z2311,Z3726⟩,⟨Z1013,(R u1 Z1655 1),Z2413,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3994,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1031,(R u65 Z1679 65),(R Z2433 u127 127)⟩,⟨⟨(R u1 Z379 1),Z4092,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),(R u6 Z1925 6),Z2756⟩,⟨Z574,Z1389,(R (R Z2143 u58 58) u170 170),(R (R Z3313 u124 124) u127 127)⟩,⟨Z755,Z1526,(R Z2323 u125 125),Z3816⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4021,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1065 6),Z1746,Z2470⟩,⟨⟨Z443,Z4124,Z443,Z443⟩,Z1263,(R u7 Z1976 7),(R Z2803 u120 120)⟩,⟨Z616,Z1434,Z2202,Z3382⟩,⟨(R u1 Z806 1),(R u63 Z1549 63),Z2341,Z3910⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4045 u84 84) u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u116 (R u100 Z1841 100) 116),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z478,(R Z4156 u115 115),Z478,Z478⟩,(R Z1320 u122 122),(R u100 Z2038 100),(R u57 Z2926 57)⟩,⟨(R u6 Z653 6),Z1481,Z2235,Z3472⟩,⟨(R u114 Z889 114),Z1587,Z2365,Z3941⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4066,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,Z1889,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨Z526,Z1372,(R u121 Z2098 121),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188)⟩,⟨(R u7 Z700 7),Z1506,Z2280,Z3641⟩,⟨(R (R Z948 u84 84) u115 115),Z1633,(R u63 Z2388 63),(R Z3971 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1687,Z2439⟩,⟨⟨(R u65 Z405 65),(R Z4098 u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R u70 Z1941 70),Z2767⟩,⟨Z578,Z1393,(R Z2164 u122 122),Z3319⟩,⟨Z768,Z1531,(R Z2328 u125 125),Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4029 u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1076 6),(R Z1769 u36 36),Z2482⟩,⟨⟨Z453,(R Z4129 u124 124),Z453,Z453⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),Z2813⟩,⟨Z625,Z1457,Z2218,Z3412⟩,⟨(R u65 Z824 65),Z1561,Z2346,Z3918⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4050,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z1860,(R u121 Z2532 121)⟩,⟨⟨Z490,(R (R Z4162 u120 120) u124 124),Z490,Z490⟩,(R (R Z1345 u59 59) u155 155),(R Z2061 u120 120),(R u121 Z2936 121)⟩,⟨(R u70 Z668 70),Z1486,(R Z2249 u36 36),Z3505⟩,⟨Z902,(R (R Z1611 u64 64) u160 160),Z2369,(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4071 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1170,(R Z1900 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨Z538,Z1376,(R u121 Z2106 121),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z721 71),Z1511,(R (R Z2301 u61 61) u173 173),Z3661⟩,⟨Z957,Z1637,(R u63 Z2394 63),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4008 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R u100 Z1721 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z417,Z4114,Z417,Z417⟩,(R u121 Z1249 121),(R u70 Z1950 70),(R Z2779 u50 50)⟩,⟨Z596,Z1404,(R Z2169 u122 122),Z3327⟩,⟨Z781,(R u63 Z1538 63),Z2332,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4035 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),Z1783,Z2486⟩,⟨⟨Z460,(R Z4141 u115 115),Z460,Z460⟩,Z1301,(R u71 Z2003 71),(R u63 Z2823 63)⟩,⟨Z633,Z1465,Z2222,Z3422⟩,⟨Z840,Z1566,Z2356,Z3924⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4055,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R Z1874 u5 5),(R u116 (R u114 Z2579 114) 116)⟩,⟨Z504,Z1357,(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨(R u70 Z676 70),Z1491,(R u100 Z2254 100),Z3525⟩,⟨Z911,Z1617,Z2377,Z3954⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4075,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1181,Z1905,Z2736⟩,⟨(R Z552 u140 140),Z1380,Z2118,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z729 71),Z1516,Z2306,Z3690⟩,⟨(R (R Z977 u52 52) u148 148),(R u1 Z1647 1),Z2409,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4015 u84 84),Z35,Z35⟩,(R Z1056 u69 69),(R u100 Z1730 100),Z2464⟩,⟨⟨Z433,(R Z4119 u120 120),Z433,Z433⟩,(R u121 Z1257 121),(R u7 Z1962 7),Z2787⟩,⟨Z609,(R (R Z1426 u84 84) u124 124),(R (R Z2193 u59 59) u171 171),Z3375⟩,⟨(R u1 Z795 1),(R u63 Z1543 63),Z2336,(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4040 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u70 Z1097 70),(R u100 Z1832 100),(R u57 Z2502 57)⟩,⟨⟨Z469,Z4145,Z469,Z469⟩,Z1312,Z2019,Z2875⟩,⟨(R u6 Z642 6),(R Z1477 u125 125),Z2227,Z3445⟩,⟨(R Z868 u50 50),(R Z1583 u127 127),Z2360,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4060 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),Z1881,(R (R u114 Z2592 114) u122 122)⟩,⟨Z519,Z1368,(R u57 Z2080 57),(R (R (R Z3050 u115 115) u124 124) u127 127)⟩,⟨(R u7 Z688 7),Z1497,Z2262,Z3613⟩,⟨Z921,Z1623,Z2382,Z3964⟩⟩,⟨⟨⟨Z368,(R Z4084 u115 115),Z368,Z368⟩,(R (R Z1214 u84 84) u120 120),(R u6 Z1918 6),(R Z2751 u125 125)⟩,⟨Z556,Z1385,(R (R Z2138 u58 58) u170 170),(R Z3210 u122 122)⟩,⟨Z745,Z1520,Z2313,Z3746⟩,⟨Z1019,(R u1 Z1656 1),Z2415,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u65 Z1681 65),(R Z2434 u127 127)⟩,⟨⟨(R u65 Z396 65),Z4093,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2757⟩,⟨Z575,Z1390,Z2148,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨Z758,Z1528,(R Z2325 u125 125),Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4022,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1067 6),Z1760,Z2471⟩,⟨⟨Z448,(R Z4126 u115 115),Z448,Z448⟩,Z1269,(R u71 Z1988 71),Z2807⟩,⟨Z618,(R (R Z1450 u61 61) u157 157),Z2214,Z3384⟩,⟨(R u1 Z808 1),(R u63 Z1550 63),Z2342,Z3912⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4046 u84 84),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1110,(R u116 (R u100 Z1842 100) 116),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z481,(R Z4158 u120 120),Z481,Z481⟩,(R Z1321 u122 122),Z2039,(R u57 Z2927 57)⟩,⟨(R u70 Z661 70),Z1482,Z2236,Z3473⟩,⟨(R Z892 u84 84),Z1598,Z2366,Z3942⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4067,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,Z1890,Z2700⟩,⟨Z527,Z1373,(R u121 Z2100 121),Z3158⟩,⟨(R u7 Z701 7),Z1508,Z2283,Z3642⟩,⟨(R (R Z949 u84 84) u115 115),Z1634,(R u63 Z2390 63),(R Z3972 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1693,Z2446⟩,⟨⟨(R u65 Z408 65),(R Z4099 u124 124),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1234 57),(R u70 Z1946 70),Z2768⟩,⟨Z579,Z1394,(R Z2166 u122 122),Z3320⟩,⟨Z775,Z1533,Z2329,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4032 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),(R u100 Z1773 100),Z2483⟩,⟨⟨Z454,Z4130,Z454,Z454⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),(R u63 Z2814 63)⟩,⟨(R Z627 u69 69),Z1459,Z2219,Z3413⟩,⟨(R u65 Z826 65),Z1562,Z2348,Z3919⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4052,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1132 u151 151),Z1864,(R u116 (R u114 Z2568 114) 116)⟩,⟨⟨Z493,(R Z4165 u124 124),Z493,Z493⟩,(R (R Z1346 u59 59) u155 155),Z2064,(R u121 Z2937 121)⟩,⟨(R u70 Z670 70),Z1487,Z2250,Z3517⟩,⟨Z903,(R (R Z1612 u64 64) u160 160),Z2371,Z3948⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4072,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1172,(R Z1901 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨Z540,Z1377,(R u121 Z2107 121),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z723 71),Z1512,(R (R Z2302 u61 61) u173 173),Z3665⟩,⟨Z962,Z1638,(R u63 Z2396 63),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4009 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u114 (R u100 Z1722 100) 114),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z421,Z4115,Z421,Z421⟩,(R u121 Z1251 121),(R u70 Z1951 70),(R u114 Z2784 114)⟩,⟨Z599,Z1407,Z2170,Z3328⟩,⟨Z784,Z1539,Z2333,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4037 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R Z1798 u115 115),Z2487⟩,⟨⟨Z463,Z4142,Z463,Z463⟩,Z1303,(R u71 Z2004 71),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨(R u6 Z635 6),Z1466,Z2223,Z3424⟩,⟨Z845,Z1571,Z2357,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4057 u115 115),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),(R Z1875 u5 5),(R u116 (R u114 Z2580 114) 116)⟩,⟨Z506,Z1360,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R u70 Z677 70),Z1492,Z2256,Z3546⟩,⟨Z913,Z1619,Z2379,Z3958⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4079,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1184,(R u6 Z1909 6),(R Z2747 u125 125)⟩,⟨(R Z553 u140 140),Z1382,Z2122,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z730 71),Z1517,Z2307,Z3691⟩,⟨Z1004,(R u1 Z1650 1),Z2410,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4016,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R u114 (R u100 Z1731 100) 114),Z2465⟩,⟨⟨Z437,(R Z4120 u124 124),Z437,Z437⟩,(R u121 Z1258 121),(R u7 Z1965 7),Z2788⟩,⟨Z610,(R (R Z1427 u84 84) u124 124),(R (R Z2195 u59 59) u171 171),Z3376⟩,⟨(R u1 Z798 1),(R u63 Z1544 63),Z2337,Z3907⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z4042 u84 84) u115 115),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),(R u116 (R u100 Z1835 100) 116),(R u57 Z2503 57)⟩,⟨⟨Z472,(R Z4153 u115 115),Z472,Z472⟩,(R Z1317 u122 122),Z2025,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z647 6),(R Z1478 u125 125),Z2229,Z3446⟩,⟨Z876,(R Z1584 u127 127),Z2361,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4061,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),Z1883,Z2610⟩,⟨Z521,Z1369,(R u57 Z2081 57),(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u7 Z691 7),Z1499,(R u100 Z2264 100),Z3632⟩,⟨Z935,Z1627,Z2383,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4085,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1215 u84 84) u120 120),(R u6 Z1921 6),(R Z2752 u125 125)⟩,⟨Z559,Z1386,(R (R Z2140 u58 58) u170 170),Z3306⟩,⟨Z746,Z1522,Z2315,Z3749⟩,⟨Z1022,(R u1 Z1659 1),Z2419,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R u65 Z1682 65),Z2435⟩,⟨⟨(R u65 Z399 65),Z4094,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2761⟩,⟨Z576,Z1391,Z2150,Z3317⟩,⟨Z760,Z1529,(R Z2326 u125 125),Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4023,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1069 6),Z1763,Z2478⟩,⟨⟨Z450,Z4127,Z450,Z450⟩,Z1275,(R u71 Z1993 71),(R u63 Z2808 63)⟩,⟨Z619,(R (R Z1451 u61 61) u157 157),Z2215,Z3386⟩,⟨(R u1 Z811 1),(R u63 Z1552 63),Z2343,Z3914⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4048,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1113 7),(R u100 Z1847 100),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z484,(R Z4159 u124 124),Z484,Z484⟩,Z1322,(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨(R u70 Z664 70),Z1484,Z2239,Z3491⟩,⟨Z898,(R (R Z1609 u64 64) u160 160),Z2367,Z3944⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4068,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1164,Z1892,Z2706⟩,⟨Z528,Z1374,(R u121 Z2102 121),Z3178⟩,⟨(R u71 Z714 71),Z1509,(R (R Z2297 u61 61) u173 173),Z3644⟩,⟨Z952,Z1635,(R u63 Z2392 63),(R Z3973 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1698,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u65 Z409 65),Z4100,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1235 57),(R u70 Z1947 70),(R Z2776 u50 50)⟩,⟨Z580,Z1395,(R Z2167 u122 122),Z3321⟩,⟨Z777,Z1534,Z2330,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4033 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1079 u150 150),(R u100 Z1774 100),Z2484⟩,⟨⟨Z457,Z4132,Z457,Z457⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),(R u63 Z2815 63)⟩,⟨(R Z628 u69 69),Z1460,Z2220,Z3415⟩,⟨(R u65 Z830 65),Z1563,Z2351,Z3920⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4053,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1139 71),Z1866,(R u116 (R u114 Z2570 114) 116)⟩,⟨Z495,(R (R Z1348 u59 59) u155 155),(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨(R u70 Z673 70),Z1488,(R u100 Z2251 100),Z3522⟩,⟨Z905,(R (R Z1613 u64 64) u160 160),Z2372,Z3950⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4073 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R Z1903 u69 69),(R (R Z2724 u61 61) u181 181)⟩,⟨Z542,Z1378,(R u121 Z2109 121),Z3198⟩,⟨(R u71 Z726 71),Z1513,Z2303,Z3666⟩,⟨Z963,Z1639,(R u63 Z2399 63),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4010 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R u114 Z1725 114),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z424,(R Z4117 u115 115),Z424,Z424⟩,(R u121 Z1252 121),Z1952,(R u114 Z2785 114)⟩,⟨(R Z601 u5 5),Z1413,Z2179,Z3372⟩,⟨Z786,Z1540,Z2334,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4038 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),(R u116 (R u100 Z1828 100) 116),Z2488⟩,⟨⟨Z466,(R Z4143 u120 120),Z466,Z466⟩,Z1307,Z2005,(R (R (R Z2854 u115 115) u120 120) u127 127)⟩,⟨(R u6 Z638 6),Z1468,Z2224,Z3427⟩,⟨Z847,Z1572,Z2358,Z3930⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4058,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),Z1879,(R u116 (R u114 Z2583 114) 116)⟩,⟨Z510,Z1366,(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u70 Z679 70),Z1493,(R u100 Z2258 100),Z3551⟩,⟨Z916,Z1620,Z2380,Z3960⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4080,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1191,(R u6 Z1914 6),(R Z2748 u125 125)⟩,⟨Z554,Z1383,Z2124,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1518,Z2309,Z3696⟩,⟨Z1006,(R u1 Z1653 1),Z2412,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4017,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1060 6),(R u114 (R u100 Z1733 100) 114),Z2468⟩,⟨⟨Z440,Z4121,Z440,Z440⟩,(R u121 Z1260 121),(R u7 Z1967 7),(R u114 Z2796 114)⟩,⟨Z612,Z1428,(R (R Z2196 u59 59) u171 171),Z3378⟩,⟨(R u1 Z802 1),Z1545,Z2339,Z3908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4043 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u116 (R u100 Z1837 100) 116),(R u57 Z2505 57)⟩,⟨⟨Z473,(R (R Z4154 u115 115) u120 120),Z473,Z473⟩,(R Z1318 u122 122),(R Z2033 u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z650 6),(R Z1479 u125 125),Z2230,Z3469⟩,⟨(R u114 Z878 114),(R Z1585 u127 127),Z2362,Z3936⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4063,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),Z1884,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨Z522,Z1370,(R u121 Z2093 121),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u7 Z694 7),Z1500,(R u100 Z2267 100),Z3633⟩,⟨(R Z945 u84 84),Z1628,(R u63 Z2385 63),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4087 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1216,(R u6 Z1923 6),Z2753⟩,⟨Z564,Z1387,(R (R Z2141 u58 58) u170 170),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨Z749,Z1523,Z2317,Z3756⟩,⟨(R Z1025 u5 5),(R u65 Z1670 65),Z2421,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465382 ok2465382)
